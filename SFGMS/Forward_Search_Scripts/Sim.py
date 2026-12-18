import argparse
import itertools
import copy
import os

# Attempt to import pddlpy
try:
    from pddlpy import DomainProblem
    from pddlpy.problem import Problem
    from pddlpy.domain import Domain
    from pddlpy.predicates import Predicate
    from pddlpy.effects import Effect, ConditionalEffect, UniversalEffect # Check pddlpy's exact effect types
    from pddlpy.conditions import Literal, Conjunction, Disjunction # Check pddlpy's exact condition types
except ImportError:
    print("ERROR: pddlpy library not found. Please install it: pip install pddlpy")
    exit(1)

class PDDLParser:
    """
    PDDL Parser using the pddlpy library.
    Loads and interprets domain and problem files.
    """
    def __init__(self, domain_file, problem_file):
        print(f"INFO: PDDLParser attempting to parse domain '{domain_file}' and problem '{problem_file}' using pddlpy.")
        try:
            self.dp = DomainProblem(domain_file, problem_file)
        except Exception as e:
            print(f"ERROR: pddlpy failed to parse files: {e}")
            # Provide more specific error feedback if pddlpy raises known exceptions for syntax issues
            if "lex.LexError" in str(e) or "yacc.YaccError" in str(e):
                 print("This often indicates a syntax error in your PDDL files.")
            print("Please ensure the PDDL files are valid and pddlpy is correctly installed.")
            raise # Re-raise the exception to stop execution

        self.domain_name = self.dp.domain_name
        self.problem_name = self.dp.problem_name

        self.types = self._extract_types_from_dp()
        self.objects_by_type, self.all_objects_with_types = self._organize_objects_from_dp()
        self.predicates_signatures = self._extract_predicate_signatures()
        self.action_schemas = self._extract_action_schemas()
        self.initial_state = self._extract_initial_state()
        self.goal_state = self._extract_goal_state() # Added goal state extraction

        print(f"INFO: Successfully parsed domain '{self.domain_name}' and problem '{self.problem_name}'.")
        print(f"  Found {len(self.types)} types, {len(self.all_objects_with_types)} objects, {len(self.action_schemas)} action schemas.")


    def _extract_types_from_dp(self):
        """Builds a type hierarchy: type -> set of supertypes (including itself)."""
        # pddlpy domain.types is a dict like {'truck': 'vehicle', 'vehicle': 'object'}
        # or {'type': ['subtype1', 'subtype2']} if :typing with inheritance is used.
        # The DomainProblem object (self.dp) directly provides type information.
        # self.dp.domain.types is often a list of pddlpy.Type objects.
        
        raw_types_info = {} # This will store type -> parent
        if hasattr(self.dp.domain, 'types') and self.dp.domain.types:
            # pddlpy can store types in different ways depending on PDDL structure.
            # Common case: list of Type objects, or dict for simple parentage.
            if isinstance(self.dp.domain.types, dict): # e.g. {'car': 'vehicle'}
                raw_types_info = self.dp.domain.types
            elif isinstance(self.dp.domain.types, list): # e.g. [Type('car', 'vehicle'), Type('vehicle', 'object')]
                for t_obj in self.dp.domain.types:
                    if hasattr(t_obj, 'parent'): # pddlpy.Type object
                        raw_types_info[t_obj.name] = t_obj.parent
                    elif isinstance(t_obj, tuple) and len(t_obj) == 2: # ('car', 'vehicle')
                        raw_types_info[t_obj[0]] = t_obj[1]
                    elif isinstance(t_obj, str): # Just a type name, parent is 'object' by default
                         if t_obj != "object": raw_types_info[t_obj] = "object"


        # Ensure 'object' is the ultimate parent if not explicitly defined as None
        if "object" not in raw_types_info:
             raw_types_info["object"] = None


        hierarchy = {}
        all_defined_types = set(raw_types_info.keys()) | {val for val in raw_types_info.values() if val}
        if not all_defined_types: # Handle domains with no explicit types (everything is 'object')
            hierarchy["object"] = {"object"}
            return hierarchy

        for t in all_defined_types: # Iterate over all mentioned types
            if t not in hierarchy : hierarchy[t] = {t} # Initialize if not already
            
            curr = t
            # Traverse up the parent chain
            while curr in raw_types_info and raw_types_info[curr] is not None:
                parent = raw_types_info[curr]
                if parent not in hierarchy: hierarchy[parent] = {parent} # Ensure parent is in hierarchy
                hierarchy[t].add(parent)
                if curr == parent: break # Avoid infinite loop for self-parenting (should not happen in valid PDDL)
                curr = parent
        
        # Ensure all types include 'object' if 'object' is a defined type.
        if "object" in hierarchy:
            for t in hierarchy:
                if t != "object" and "object" not in hierarchy[t]: # If object is a type, all others inherit from it
                    # This logic depends on whether 'object' is implicitly the root or explicitly typed.
                    # pddlpy might handle this by making 'object' the parent of types without explicit parents.
                    # For safety, if 'object' exists, ensure it's a supertype.
                    is_object_child = False
                    temp_curr = t
                    while temp_curr in raw_types_info and raw_types_info[temp_curr] is not None:
                        if raw_types_info[temp_curr] == "object":
                            is_object_child = True
                            break
                        temp_curr = raw_types_info[temp_curr]
                    if is_object_child or raw_types_info.get(t) == "object" or not raw_types_info.get(t): # if parent is object or no parent
                        hierarchy[t].add("object")


        return hierarchy

    def _organize_objects_from_dp(self):
        """Organizes objects by their type and all their supertypes."""
        objects_by_type = {t: [] for t in self.types}
        if not self.types and "object" not in objects_by_type: # Case for typeless domains
            objects_by_type["object"] = []
            if not self.types: self.types["object"] = {"object"}


        # pddlpy.problem.objects is a set of pddlpy.problem.TypedObject instances
        # Each TypedObject has .name and .type attributes.
        all_objects_with_types_list = [] # (name, type_name)

        for obj in self.dp.problem.objects:
            obj_name = str(obj.name) # Ensure string
            obj_type_name = str(obj.type) if obj.type else "object" # Default to 'object' if untyped
            all_objects_with_types_list.append((obj_name, obj_type_name))

            if obj_type_name not in self.types:
                print(f"Warning: Object '{obj_name}' has unknown type '{obj_type_name}'. Treating as 'object'.")
                # Ensure 'object' type exists in hierarchy and objects_by_type
                if "object" not in self.types: self.types["object"] = {"object"}
                if "object" not in objects_by_type: objects_by_type["object"] = []
                objects_by_type["object"].append(obj_name)
                # Add the unknown type itself, inheriting from object for safety
                self.types[obj_type_name] = {"object", obj_type_name}
                objects_by_type[obj_type_name] = [obj_name]
                continue

            # Add object to its own type list and all its supertypes' lists
            for super_type in self.types.get(obj_type_name, {obj_type_name, "object"}): # Fallback to self and object
                 if super_type not in objects_by_type: objects_by_type[super_type] = []
                 if obj_name not in objects_by_type[super_type]: # Avoid duplicates
                    objects_by_type[super_type].append(obj_name)
        
        # Ensure all types from hierarchy have an entry in objects_by_type, even if empty
        for t in self.types:
            if t not in objects_by_type:
                objects_by_type[t] = []
        return objects_by_type, all_objects_with_types_list

    def _extract_predicate_signatures(self):
        """Extracts predicate names and their parameter types."""
        signatures = {}
        # self.dp.domain.predicates is a list of pddlpy.predicates.Predicate objects
        for pred_obj in self.dp.domain.predicates:
            param_types = []
            for var in pred_obj.variables: # pddlpy.Variable
                param_types.append(str(var.type) if var.type else "object")
            signatures[str(pred_obj.name)] = param_types
        return signatures

    def _convert_pddlpy_condition(self, pddlpy_cond):
        """Converts pddlpy condition (Literal, Conjunction, etc.) to simulator's tuple/list format."""
        # This is a simplified converter. pddlpy might have more complex condition structures.
        # For this simulator, preconditions are lists of (negated) literals.
        # Standard PDDL preconditions are conjunctive. Disjunctions/quantifiers need more handling.
        
        processed_literals = []

        def process_literal(lit):
            # pddlpy.Literal has .predicate (str), .args (tuple of str/Variable), .negated (bool)
            pred_name = str(lit.predicate)
            args = tuple(str(arg.name if hasattr(arg, 'name') else arg) for arg in lit.args) # ?var or const
            
            if lit.negated:
                return ("not", (pred_name,) + args)
            else:
                return (pred_name,) + args

        if isinstance(pddlpy_cond, Literal):
            processed_literals.append(process_literal(pddlpy_cond))
        elif isinstance(pddlpy_cond, Conjunction): # A list of literals, implicitly ANDed
            for lit in pddlpy_cond.parts:
                # Assuming parts are Literals. If they can be nested Conjunctions/Disjunctions,
                # this needs to be recursive. For now, assume flat list of literals from pddlpy.
                if isinstance(lit, Literal):
                     processed_literals.append(process_literal(lit))
                else:
                    print(f"Warning: Unsupported complex precondition part in Conjunction: {type(lit)}. Skipping.")
        elif isinstance(pddlpy_cond, list) or isinstance(pddlpy_cond, set) or isinstance(pddlpy_cond, tuple):
            # pddlpy might return preconditions as simple lists/sets of its Literal objects
            for item in pddlpy_cond:
                if isinstance(item, Literal):
                    processed_literals.append(process_literal(item))
                else: # Direct tuple representation from pddlpy for simple preconditions
                    # e.g. ('at', '?x', '?l') or ('not', ('at', '?x', '?l'))
                    # This part needs to be robust based on pddlpy's actual output for preconditions
                    if isinstance(item, tuple) and len(item) > 0:
                        if item[0] == "not" and isinstance(item[1], tuple): # ('not', ('pred', ...))
                            processed_literals.append(item)
                        elif isinstance(item[0], str) and all(isinstance(t, str) for t in item[1:]): # ('pred', ...)
                            processed_literals.append(item)
                        else:
                             print(f"Warning: Precondition item {item} has unexpected format. Skipping.")
                    else:
                        print(f"Warning: Unsupported precondition item type: {type(item)}. Skipping.")
        else:
            print(f"Warning: Unsupported precondition structure type: {type(pddlpy_cond)}. Preconditions may be incomplete.")
            
        return processed_literals


    def _convert_pddlpy_effect(self, pddlpy_effects, action_params_map):
        """
        Converts pddlpy effects to simulator's list of tuples/dicts format.
        action_params_map: dict of {'?varname': 'type'} for the current action.
        """
        # pddlpy effects can be simple (add/del lists) or pddlpy.effects.ConditionalEffect, etc.
        # For this simulator: list of effect tuples or dicts for 'when'/'oneof'.
        # `oneof` is not directly parsed by standard pddlpy.
        
        sim_effects = []

        def process_effect_literal(lit, is_negated_effect): # lit is a pddlpy Literal for effect
            pred_name = str(lit.predicate)
            args = tuple(str(arg.name if hasattr(arg, 'name') else arg) for arg in lit.args)
            
            # Check if args are parameters; if so, ensure they are variable names (e.g., ?x)
            # pddlpy might give them as '?x' or just 'x'. Standardize to '?x'.
            grounded_args = []
            for arg_val in args:
                if arg_val in action_params_map or ("?"+arg_val) in action_params_map :
                    grounded_args.append("?" + arg_val.lstrip("?"))
                else: # Constant
                    grounded_args.append(arg_val)
            
            effect_tuple = (pred_name,) + tuple(grounded_args)
            return ("not", effect_tuple) if is_negated_effect else effect_tuple

        # pddlpy usually gives effects as a list of Effect objects or similar structures
        # For an operator `op`, op.effects might be a list.
        # Each item could be a simple Literal (implicitly add), a ('not', Literal) (for del),
        # or a ConditionalEffect object.

        if not isinstance(pddlpy_effects, (list, tuple, set)):
            pddlpy_effects = [pddlpy_effects] # Ensure iterable

        for eff_item in pddlpy_effects:
            if isinstance(eff_item, Literal): # Simple add effect
                sim_effects.append(process_effect_literal(eff_item, is_negated_effect=eff_item.negated))
            elif isinstance(eff_item, ConditionalEffect): # pddlpy.effects.ConditionalEffect
                # ConditionalEffect has .condition and .effect (which is a list of Literals)
                condition_literals = self._convert_pddlpy_condition(eff_item.condition) # Convert its condition
                
                # The effect part of ConditionalEffect needs to be processed too
                # It's usually a list of simple (add/del) literals
                cond_eff_list = []
                # eff_item.effect might be a single Literal or a list/Conjunction of them
                sub_effects_to_process = eff_item.effect
                if not isinstance(sub_effects_to_process, (list, tuple, set, Conjunction)):
                    sub_effects_to_process = [sub_effects_to_process]
                elif isinstance(sub_effects_to_process, Conjunction):
                    sub_effects_to_process = sub_effects_to_process.parts


                for sub_eff_lit in sub_effects_to_process:
                    if isinstance(sub_eff_lit, Literal):
                         cond_eff_list.append(process_effect_literal(sub_eff_lit, is_negated_effect=sub_eff_lit.negated))
                    else:
                        print(f"Warning: Unsupported sub-effect type in ConditionalEffect: {type(sub_eff_lit)}. Skipping.")

                if condition_literals and cond_eff_list:
                    sim_effects.append({
                        "type": "when",
                        "condition": condition_literals,
                        "effects": cond_eff_list
                    })
                elif not condition_literals:
                     print(f"Warning: ConditionalEffect found with empty condition. Treating effects as unconditional: {cond_eff_list}")
                     sim_effects.extend(cond_eff_list)

            # Handling for ('add', Literal) or ('del', Literal) if pddlpy structures it that way
            elif isinstance(eff_item, tuple) and len(eff_item) == 2:
                op_type, lit = eff_item
                if isinstance(lit, Literal):
                    if op_type == 'add':
                        sim_effects.append(process_effect_literal(lit, is_negated_effect=False))
                    elif op_type == 'del' or op_type == 'delete' or (op_type == 'not' and not lit.negated): # 'not' can mean delete
                        sim_effects.append(process_effect_literal(lit, is_negated_effect=True))
                    else:
                        print(f"Warning: Unknown effect operation '{op_type}' in tuple. Skipping {lit}.")
                else:
                    print(f"Warning: Effect tuple {eff_item} has non-Literal content. Skipping.")
            else:
                # This is where one might try to detect 'oneof' if pddlpy had a representation for it.
                # Since it typically doesn't, this path is unlikely to be hit for 'oneof'.
                print(f"Warning: Unsupported effect item type: {type(eff_item)}. Effect may be incomplete. Value: {eff_item}")
        return sim_effects


    def _extract_action_schemas(self):
        """Extracts action schemas from pddlpy DomainProblem object."""
        action_schemas = []
        # self.dp.operators() returns a generator of pddlpy.Action objects
        for op in self.dp.operators(): # op is pddlpy.Action
            action_name = str(op.name)
            
            # Parameters: list of ('?varname', 'type')
            parameters = []
            param_map_for_effects = {} # To help standardize effect variable names
            for var in op.parameters: # pddlpy.Variable
                param_name = "?" + str(var.name).lstrip("?") # Ensure starts with ?
                param_type = str(var.type) if var.type else "object"
                parameters.append((param_name, param_type))
                param_map_for_effects[str(var.name).lstrip("?")] = param_type # Store without '?' for matching effect args

            # Preconditions:
            # op.precondition is usually a pddlpy.conditions.Conjunction or similar
            # We need to convert it to our list-of-tuples format.
            preconditions = self._convert_pddlpy_condition(op.precondition)

            # Effects:
            # op.effects is usually a list of pddlpy.effects.Effect objects (simple or conditional)
            # We need to convert these.
            effects = self._convert_pddlpy_effect(op.effects, param_map_for_effects)

            action_schemas.append({
                "name": action_name,
                "parameters": parameters,
                "precondition": preconditions,
                "effect": effects
            })
        return action_schemas

    def _extract_initial_state(self):
        """Extracts initial state from pddlpy Problem object."""
        # self.dp.initialstate() returns a set of predicate tuples, e.g., {('at', 'obj1', 'loc1'), ...}
        # The tuples are already in the format the simulator expects (predicate_name, arg1, arg2, ...)
        # Ensure all elements are strings.
        initial_state_set = set()
        for pred_tuple in self.dp.initialstate():
            initial_state_set.add(tuple(map(str, pred_tuple)))
        return initial_state_set

    def _extract_goal_state(self):
        """Extracts goal state from pddlpy Problem object."""
        # self.dp.goals() might return a Condition object (e.g., Conjunction of Literals)
        # Convert to the same set-of-tuples format as initial_state for consistency,
        # though the simulator doesn't use it for termination yet.
        goal_state_set = set()
        raw_goals = self.dp.goals() # This is often a Conjunction or similar

        # Use the condition converter, assuming goals are positive literals for simple check
        # For a full goal check, _evaluate_preconditions logic would be better.
        if raw_goals:
            converted_goals = self._convert_pddlpy_condition(raw_goals)
            for goal_item in converted_goals:
                if goal_item[0] == "not": # Assuming goals are positive for this simple extraction
                    print(f"Warning: Negated goal literal {goal_item} found. Simulator currently checks for positive goal achievement.")
                else:
                    goal_state_set.add(goal_item)
        return goal_state_set


    def get_objects_of_type(self, type_name):
        """Returns a list of object names for a given type (includes subtypes)."""
        # This now relies on self.objects_by_type which is built considering hierarchy.
        return list(set(self.objects_by_type.get(type_name, []))) # Ensure unique if objects were added multiple times

    def is_subtype(self, child_type_name, parent_type_name):
        """Checks if child_type_name is a subtype of parent_type_name (or the same)."""
        if child_type_name == parent_type_name:
            return True
        # Relies on self.types where self.types[child_type_name] is a set of its supertypes
        return parent_type_name in self.types.get(child_type_name, set())


class Simulator:
    def __init__(self, pddl_parser):
        self.parser = pddl_parser
        self.current_state = set(self.parser.initial_state) # Use a mutable set for the state
        self.goal_state = set(self.parser.goal_state) # Store goal for potential check

    def display_state(self):
        print("\n--- Current State ---")
        if not self.current_state:
            print("  (empty)")
        else:
            for pred_tuple in sorted(list(self.current_state), key=lambda p: str(p)):
                print(f"  {pred_tuple[0]}({', '.join(map(str, pred_tuple[1:]))})")
        print("---------------------\n")

    def _get_valid_bindings(self, parameters):
        param_names = [p[0] for p in parameters]
        candidate_objects_for_params = []
        for _, param_type in parameters:
            objects = self.parser.get_objects_of_type(param_type)
            if not objects:
                return [] # No objects for this type, so no valid bindings for the action
            candidate_objects_for_params.append(objects)

        if not parameters:
            yield {} 
            return

        for object_combination in itertools.product(*candidate_objects_for_params):
            binding = dict(zip(param_names, object_combination))
            # Check for distinctness if needed (PDDL standard doesn't require it unless :constants-in-quantifiers or similar)
            # For now, assume parameters can bind to the same object if types allow.
            # if len(set(object_combination)) == len(object_combination): # Enforce distinct objects
            yield binding
            
    def _check_precondition_atom(self, precon_atom, binding, state):
        is_negated = precon_atom[0] == "not"
        predicate_tuple = precon_atom[1] if is_negated else precon_atom
        
        ground_pred_list = [predicate_tuple[0]]
        for term in predicate_tuple[1:]: # term is like '?x' or a constant 'obj1'
            # If term is a variable (starts with ?), get its binding. Otherwise, it's a constant.
            if term.startswith("?"):
                ground_pred_list.append(binding.get(term, term)) 
            else: # It's a constant from the PDDL precondition itself
                ground_pred_list.append(term)
        ground_pred = tuple(ground_pred_list)

        if is_negated:
            return ground_pred not in state
        else:
            return ground_pred in state

    def _evaluate_preconditions(self, preconditions, binding, state):
        # Standard PDDL preconditions (after parsing by pddlpy) are typically a list
        # of literals (positive or negative) that are implicitly ANDed.
        # The custom 'either' type is removed as pddlpy won't produce it from standard PDDL.
        for precon_item in preconditions: # Each item should be a literal tuple
            if not self._check_precondition_atom(precon_item, binding, state):
                return False
        return True

    def get_applicable_actions(self):
        applicable_actions = []
        for action_schema in self.parser.action_schemas:
            parameters = action_schema.get("parameters", [])
            for binding in self._get_valid_bindings(parameters):
                # Ensure all bound objects are distinct if action requires it (not typical PDDL base)
                # bound_values = list(binding.values())
                # if len(set(bound_values)) != len(bound_values) and action_schema.get("requires_distinct_params", False):
                #    continue
                if self._evaluate_preconditions(action_schema.get("precondition", []), binding, self.current_state):
                    applicable_actions.append({"schema": action_schema, "binding": binding})
        return applicable_actions

    def display_actions(self, actions_list):
        print("--- Applicable Actions ---")
        if not actions_list:
            print("  No actions applicable.")
            return
        for i, action_instance in enumerate(actions_list):
            schema_name = action_instance["schema"]["name"]
            binding_str_parts = []
            # Parameters in schema are like [("?pkg", "package"), ...]
            # Binding is like {"?pkg": "pkg1", ...}
            for p_name_var, _ in action_instance["schema"].get("parameters",[]):
                 # Display as param_name=value, e.g. pkg=pkg1
                 binding_str_parts.append(f"{p_name_var.lstrip('?')}{action_instance['binding'][p_name_var]}")
            
            if not binding_str_parts and action_instance['binding']: # Fallback for no-param actions with (empty) binding
                 binding_str = ""
            else:
                 binding_str = ", ".join(binding_str_parts)

            print(f"  {i+1}: {schema_name}({binding_str})")
        print("------------------------\n")

    def _apply_effect_list(self, effects_list, binding, state_for_eval, add_effects_set, del_effects_set, user_input_func):
        for effect_item in effects_list:
            if isinstance(effect_item, tuple): 
                is_negated = effect_item[0] == "not"
                predicate_tuple = effect_item[1] if is_negated else effect_item
                
                ground_pred_list = [predicate_tuple[0]]
                for term in predicate_tuple[1:]:
                    if term.startswith("?"):
                        ground_pred_list.append(binding.get(term, term))
                    else: # Constant in effect
                        ground_pred_list.append(term)
                ground_pred = tuple(ground_pred_list)

                if is_negated:
                    del_effects_set.add(ground_pred)
                    if ground_pred in add_effects_set: 
                        add_effects_set.remove(ground_pred)
                else:
                    add_effects_set.add(ground_pred)
                    if ground_pred in del_effects_set: 
                        del_effects_set.remove(ground_pred)

            elif isinstance(effect_item, dict): 
                effect_type = effect_item.get("type")
                if effect_type == "when":
                    condition = effect_item.get("condition", [])
                    # Evaluate 'when' condition against state_for_eval (state before this action's main effects)
                    if self._evaluate_preconditions(condition, binding, state_for_eval): 
                        self._apply_effect_list(effect_item.get("effects", []), binding, state_for_eval, add_effects_set, del_effects_set, user_input_func)
                
                elif effect_type == "oneof": # This part is for simulation if 'oneof' structure is manually created or parsed by a more advanced parser.
                    options = effect_item.get("options", [])
                    if not options: continue

                    print("\n--- Nondeterministic Choice ('oneof') ---")
                    print(f"Action part requires choosing one of the following outcomes:")
                    for i, option_effects_list in enumerate(options):
                        print(f"  Option {i+1}:")
                        temp_adds, temp_dels = set(), set()
                        self._apply_effect_list(option_effects_list, binding, state_for_eval, temp_adds, temp_dels, lambda _: "1") 
                        
                        if not temp_adds and not temp_dels: print("    (No immediate change from this option's listed effects)")
                        if temp_adds: print(f"      Adds: {', '.join(map(str,sorted(list(temp_adds))))}")
                        if temp_dels: print(f"      Deletes: {', '.join(map(str,sorted(list(temp_dels))))}")

                    choice_idx = -1
                    while choice_idx < 0 or choice_idx >= len(options):
                        try:
                            raw_choice = user_input_func(f"Select outcome option (1-{len(options)}): ")
                            choice_idx = int(raw_choice) - 1
                            if not (0 <= choice_idx < len(options)): print("Invalid choice. Try again.")
                        except ValueError: print("Invalid input. Please enter a number.")
                    
                    self._apply_effect_list(options[choice_idx], binding, state_for_eval, add_effects_set, del_effects_set, user_input_func)
                else:
                    print(f"Warning: Unknown complex effect type '{effect_type}'. Skipping.")


    def apply_action(self, action_instance, user_input_func=input):
        schema = action_instance["schema"]
        binding = action_instance["binding"]
        
        add_effects = set()
        del_effects = set()

        state_at_decision_time = self.current_state.copy() 

        self._apply_effect_list(schema.get("effect", []), binding, state_at_decision_time, add_effects, del_effects, user_input_func)
        
        self.current_state.difference_update(del_effects)
        self.current_state.update(add_effects)      

        param_strs = []
        for p_name_var, _ in schema.get("parameters", []):
            param_strs.append(f"{p_name_var.lstrip('?')}={binding[p_name_var]}")
        action_name_str = schema['name'] + "(" + ", ".join(param_strs) + ")"
        
        print(f"\nAction '{action_name_str}' applied.")
        if del_effects: print(f"  Deleted: {sorted(list(del_effects))}")
        if add_effects: print(f"  Added:   {sorted(list(add_effects))}")

    def check_goal(self):
        """Checks if the current state satisfies the goal conditions."""
        if not self.goal_state: # No goal defined or extracted
            return False 
        # Assumes goal_state is a set of positive literals that must all be true.
        return self.goal_state.issubset(self.current_state)


def main_simulation_loop(simulator):
    turn_count = 1
    while True:
        print(f"\n--- Turn {turn_count} ---")
        simulator.display_state()

        if simulator.check_goal():
            print("SUCCESS: Goal state achieved!")
            break
        
        applicable_actions = simulator.get_applicable_actions()
        if not applicable_actions:
            print("No applicable actions. Simulation ends.")
            if not simulator.check_goal():
                 print("Goal not achieved.")
            break
            
        simulator.display_actions(applicable_actions)
        
        user_choice_idx = -1
        while user_choice_idx < 0 or user_choice_idx >= len(applicable_actions):
            try:
                raw_input_str = input(f"Select action (1-{len(applicable_actions)}) or 'q' to quit: ")
                if raw_input_str.lower() == 'q':
                    print("Quitting simulation by user request.")
                    return
                user_choice_idx = int(raw_input_str) - 1
                if not (0 <= user_choice_idx < len(applicable_actions)):
                    print("Invalid choice number. Please try again.")
            except ValueError:
                print("Invalid input. Please enter a number or 'q'.")

        chosen_action_instance = applicable_actions[user_choice_idx]
        simulator.apply_action(chosen_action_instance)
        turn_count += 1

if __name__ == "__main__":
    arg_parser_obj = argparse.ArgumentParser(description="PDDL Simulator with pddlpy, supporting conditional effects.")
    arg_parser_obj.add_argument("domain_file", help="Path to the PDDL domain file.")
    arg_parser_obj.add_argument("problem_file", help="Path to the PDDL problem file.")
    cmd_args = arg_parser_obj.parse_args()

    print("####################################################################")
    print("# PDDL SIMULATOR - Using pddlpy for parsing                      #")
    print("# Note: 'oneof' nondeterministic effects from PDDL files may not #")
    print("# be automatically parsed by standard pddlpy. Conditional 'when' #")
    print("# effects are supported.                                         #")
    print("####################################################################\n")

    try:
        pddl_parser_instance = PDDLParser(cmd_args.domain_file, cmd_args.problem_file)
        game_simulator = Simulator(pddl_parser_instance)
        main_simulation_loop(game_simulator)
        
    except KeyboardInterrupt:
        print("\nSimulation interrupted by user (Ctrl+C).")
    except FileNotFoundError as e:
        print(f"\nERROR: PDDL file not found: {e.filename}")
    except Exception as e:
        print(f"\nAn unexpected error occurred during simulation: {e}")
        import traceback
        traceback.print_exc()
    finally:
        print("\nSimulation finished.")

