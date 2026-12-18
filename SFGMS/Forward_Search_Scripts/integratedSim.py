import re
from typing import List, Dict, Set, Tuple
from collections import defaultdict
from SASGen import SASSimulator
from LTLParse import *

class IntegratedLTLfSAS:
    """Minimal integration adding LTLf progression to SASSimulator"""
    
    def __init__(self, sas_file: str, ltlf_file: str):
        # Use existing SASSimulator unchanged
        self.sim = SASSimulator(sas_file)  
        
        # Initialize LTLf components
        self.ltlf_parser = LTLfParser()
        self.original_formulas = self.ltlf_parser.parse_file(ltlf_file)
        self.active_formulas = self.original_formulas.copy()
        
        # Build proposition mappings
        self._build_proposition_mappings()

    def _build_proposition_mappings(self):
        """Create mappings between SAS+ atoms and LTLf propositions"""
        self.prop_to_vars = defaultdict(list)  # prop → [(var_idx, val_idx, is_negated)]
        self.var_to_props = {}  # (var_idx, val_idx) → prop
        
        # Use sim.variables directly
        for var_idx, (var_name, values) in enumerate(self.sim.variables):
            for val_idx, value_desc in enumerate(values):
                if value_desc.startswith("Atom "):
                    prop = self._normalize_prop(value_desc[5:])
                    self._add_mapping(var_idx, val_idx, prop, False)
                elif value_desc.startswith("NegatedAtom "):
                    prop = self._normalize_prop(value_desc[11:])
                    self._add_mapping(var_idx, val_idx, prop, True)

    def _normalize_prop(self, atom: str) -> str:
        """Convert SAS+ atom to proper proposition name, handling all cases:
        - emptyhand() → emptyhand
        - on(b1, b2) → on_b1_b2
        - clear(table) → clear_table
        """
        # Handle empty parentheses case first
        if atom.endswith("()"):
            return atom[:-2]
    
        # Process atoms with arguments
        if "(" in atom:
            base = atom.split("(")[0]
            args = atom.split("(")[1].rstrip(")").replace(", ", "_").replace(",", "_")
            return f"{base}_{args}"
    
        # For atoms without parentheses
        return atom

    def _add_mapping(self, var_idx: int, val_idx: int, prop: str, is_negated: bool):
        """Store a single proposition mapping"""
        prop_name = f"¬{prop}" if is_negated else prop
        self.var_to_props[(var_idx, val_idx)] = prop_name
        self.prop_to_vars[prop].append((var_idx, val_idx, is_negated))

    def _get_current_propositions(self) -> Set[str]:
        """Convert current state to LTLf propositions"""
        props = set()
        for var_idx, val_idx in enumerate(self.sim.current_state):
            if (var_idx, val_idx) in self.var_to_props:
                prop = self.var_to_props[(var_idx, val_idx)]
                if not prop.startswith("¬"):
                    props.add(prop)
                    print(prop)
        return props

    def progress_formulas(self):
        """Progress formulas using current state"""
        current_props = self._get_current_propositions()
        self.active_formulas = [
            f.prog(current_props).simplify()
            for f in self.active_formulas
            if not isinstance(f.prog(current_props), LTLfFalse)
        ]


    def run_interactive(self):
        """Enhanced version of SASSimulator.run_interactive() with LTLf progression"""
        while True:
            # Print current state using original method
            self.sim.print_state()
            
            # Display active LTLf formulas
            print("\nActive LTLf Formulas:")
            for i, formula in enumerate(self.active_formulas, 1):
                print(f"{i}: {formula}")
            
            # Check termination conditions
            if self._should_terminate():
                break
                
            # Get applicable actions using original methods
            grouped_ops = self.sim._group_operator_variants()
            applicable_groups = [
                (base, ops) for base, ops in grouped_ops.items() 
                if any(self.sim._is_applicable(op) for _, op in ops)
            ]
            
            if not applicable_groups:
                print("\nNo applicable actions available!")
                if not self.sim._is_state_valid(self.sim.current_state):
                    print("Current state is invalid!")
                if self.sim.is_goal_reached():
                    print("GOAL REACHED!")
                break
                
            # Action selection
            print("\nApplicable Actions:")
            for i, (base, ops) in enumerate(applicable_groups):
                print(f"{i}: {base} (variants: {len(ops)})")
                
            choice = input("\nChoose action (or 'quit'): ").strip()
            if choice == 'quit':
                break
                
            try:
                idx = int(choice)
                if idx < 0 or idx >= len(applicable_groups):
                    print("Invalid choice.")
                    continue
                    
                base_name, variants = applicable_groups[idx]
                applicable = [(i, op) for i, op in variants if self.sim._is_applicable(op)]
                
                if len(applicable) == 1:
                    self._execute_action(applicable[0][1])
                else:
                    print(f"\nAction '{base_name}' has multiple variants:")
                    for i, (_, op) in enumerate(applicable):
                        print(f" {i}: {op['name']}")
                    var_choice = input("Choose variant: ").strip()
                    var_idx = int(var_choice)
                    if var_idx < 0 or var_idx >= len(applicable):
                        print("Invalid variant.")
                        continue
                    self._execute_action(applicable[var_idx][1])
                    
            except ValueError:
                print("Invalid input.")

    def _execute_action(self, operator: Dict):
        """Execute action and progress formulas"""
        success, changes = self.sim._apply_operator_variant(operator)
        if success:
            print(f"\nAction '{operator['name']}' executed.")
            for c in changes:
                print(" -", c)
            self.progress_formulas()
        else:
            print("Execution failed:", changes[0])

    def _should_terminate(self) -> bool:
        """Check termination conditions including LTLf satisfaction"""
        # Check SAS+ goals using original method
        sas_goal = self.sim.is_goal_reached()
    
        # Check LTLf satisfaction
        ltlf_satisfied = all(
            isinstance(f, LTLfTrue)
            for f in self.active_formulas
        )
    
        # Check if all formulas are unsatisfiable
        all_unsatisfiable = all(
            isinstance(f, LTLfFalse) or
            (isinstance(f, LTLfNegation) and isinstance(f.formula, LTLfTrue))
            for f in self.active_formulas
        )
    
        if sas_goal:
            print("\nSAS+ GOAL REACHED!")
            return True
        if ltlf_satisfied:
            print("\nLTLf GOAL SATISFIED!")
            return True
        if all_unsatisfiable:
            print("\nNO SATISFIABLE FORMULAS REMAIN")
            return True
        if not self.sim._is_state_valid(self.sim.current_state):
            print("\nINVALID STATE REACHED")
            return True
        
        return False
    
if __name__ == "__main__":
    import sys
    if len(sys.argv) != 3:
        print("Usage: python integrated.py domain.sas formulas.ltlf")
        sys.exit(1)
    
    system = IntegratedLTLfSAS(sys.argv[1], sys.argv[2])
    system.run_interactive()
