#!/usr/bin/env python3
"""
SAS+ to PRISM MDP Translator
Converts SAS+ nondeterministic planning problems to MDP models in PRISM language.
"""

import re
from typing import List, Dict, Tuple, Optional

class SASVariable:
    def __init__(self, index: int, name: str, range_val: int, atoms: List[str]):
        self.index = index
        self.name = name
        self.range = range_val
        self.atoms = atoms  # The actual atom strings

class SASOperator:
    def __init__(self, name: str):
        self.name = name
        self.preconditions = []  # List of (var, value)
        self.nondet_effects = []  # List of lists of effects (each inner list is an outcome)
        self.probability = None  # Will be set to equal probability for all outcomes

class SASToPRISMTranslator:
    def __init__(self):
        self.variables = []
        self.operators = []
        self.initial_state = []
        self.goal_conditions = []
        self.var_name_to_index = {}
        self.atom_to_label = {}
        
    def parse_sas_file(self, filename: str):
        """Parse a SAS+ file and extract variables and operators."""
        with open(filename, 'r') as f:
            content = f.read()
        
        lines = content.split('\n')
        i = 0
        
        # Skip to begin_version
        while i < len(lines) and 'begin_version' not in lines[i]:
            i += 1
        i += 1  # Skip 'begin_version'
        
        # Read version (ignore)
        i += 1  # Skip version line
        
        # Skip end_version
        while i < len(lines) and 'end_version' not in lines[i]:
            i += 1
        i += 1  # Skip 'end_version'
        
        # Skip begin_metric
        while i < len(lines) and 'begin_metric' not in lines[i]:
            i += 1
        i += 1  # Skip 'begin_metric'
        
        # Read metric value (0 usually)
        i += 1  # Skip metric line
        
        # Skip end_metric
        while i < len(lines) and 'end_metric' not in lines[i]:
            i += 1
        i += 1  # Skip 'end_metric'
        
        # Read number of variables
        while i < len(lines) and lines[i].strip() == '':
            i += 1
        num_vars = int(lines[i].strip())
        i += 1
        
        # Parse variables
        for var_idx in range(num_vars):
            # Skip to begin_variable
            while i < len(lines) and 'begin_variable' not in lines[i]:
                i += 1
            i += 1  # Skip 'begin_variable'
            
            # Read variable name
            var_name = lines[i].strip()
            i += 1
            
            # Read variable range (ignore the -1 line)
            i += 1  # Skip the -1 line
            
            # Read actual range value
            var_range = int(lines[i].strip())
            i += 1
            
            # Read atoms
            atoms = []
            for _ in range(var_range):
                atom = lines[i].strip()
                # Keep the original atom string with 'Atom' or 'NegatedAtom' prefix
                atoms.append(atom)
                i += 1
            
            self.variables.append(SASVariable(var_idx, var_name, var_range, atoms))
            self.var_name_to_index[var_name] = var_idx
            
            # Skip to end_variable
            while i < len(lines) and 'end_variable' not in lines[i]:
                i += 1
            i += 1  # Skip 'end_variable'
        
        # Parse mutex groups
        while i < len(lines) and 'begin_mutex_group' in lines[i]:
            i += 1  # Skip 'begin_mutex_group'
            # Skip mutex group content
            while i < len(lines) and 'end_mutex_group' not in lines[i]:
                i += 1
            i += 1  # Skip 'end_mutex_group'
        
        # Parse initial state
        while i < len(lines) and 'begin_state' not in lines[i]:
            i += 1
        i += 1  # Skip 'begin_state'
        
        self.initial_state = []
        for var_idx in range(num_vars):
            while i < len(lines) and lines[i].strip() == '':
                i += 1
            if i < len(lines):
                val = int(lines[i].strip())
                self.initial_state.append(val)
                i += 1
        
        # Skip to end_state
        while i < len(lines) and 'end_state' not in lines[i]:
            i += 1
        i += 1  # Skip 'end_state'
        
        # Parse goal
        while i < len(lines) and 'begin_goal' not in lines[i]:
            i += 1
        i += 1  # Skip 'begin_goal'
        
        # Read number of goals
        while i < len(lines) and lines[i].strip() == '':
            i += 1
        num_goals = int(lines[i].strip())
        i += 1
        
        self.goal_conditions = []
        for _ in range(num_goals):
            while i < len(lines) and lines[i].strip() == '':
                i += 1
            if i < len(lines):
                parts = lines[i].strip().split()
                if len(parts) == 2:
                    var, val = parts
                    self.goal_conditions.append((int(var), int(val)))
                i += 1
        
        # Skip to end_goal
        while i < len(lines) and 'end_goal' not in lines[i]:
            i += 1
        i += 1  # Skip 'end_goal'
        
        # Read number of operators
        while i < len(lines) and lines[i].strip() == '':
            i += 1
        num_ops = int(lines[i].strip())
        i += 1
        
        # Parse operators
        for op_idx in range(num_ops):
            # Skip to begin_operator
            while i < len(lines) and 'begin_operator' not in lines[i]:
                i += 1
            i += 1  # Skip 'begin_operator'
            
            # Read operator name
            op_name = lines[i].strip()
            i += 1
            
            op = SASOperator(op_name)
            
            # Read number of preconditions
            while i < len(lines) and lines[i].strip() == '':
                i += 1
            num_pre = int(lines[i].strip())
            i += 1
            
            # Read preconditions
            for _ in range(num_pre):
                while i < len(lines) and lines[i].strip() == '':
                    i += 1
                parts = lines[i].strip().split()
                if len(parts) >= 2:
                    var = int(parts[0])
                    val = int(parts[1])
                    op.preconditions.append((var, val))
                i += 1
            
            # Read number of nondeterministic effects
            while i < len(lines) and lines[i].strip() == '':
                i += 1
            num_nondet = int(lines[i].strip())
            i += 1
            
            # Read each outcome
            for outcome_idx in range(num_nondet):
                # Read number of effects in this outcome
                while i < len(lines) and lines[i].strip() == '':
                    i += 1
                num_effects = int(lines[i].strip())
                i += 1
                
                effects = []
                for _ in range(num_effects):
                    while i < len(lines) and lines[i].strip() == '':
                        i += 1
                    parts = lines[i].strip().split()
                    if len(parts) >= 4:
                        cond = int(parts[0])
                        var = int(parts[1])
                        pre = int(parts[2])
                        post = int(parts[3])
                        effects.append((cond, var, pre, post))
                    i += 1
                
                op.nondet_effects.append(effects)
            
            # Set equal probability for all outcomes
            if num_nondet > 0:
                op.probability = 1.0 / num_nondet
            
            self.operators.append(op)
            
            # Skip to end_operator
            while i < len(lines) and 'end_operator' not in lines[i]:
                i += 1
            i += 1  # Skip 'end_operator'
    
    def format_label(self, atom: str) -> str:
        """Format an atom string into a valid PRISM label."""
        # Handle negated atoms (they start with 'NegatedAtom ' in the raw form)
        if atom.startswith('NegatedAtom '):
            # Remove the 'NegatedAtom ' prefix
            base_atom = atom.replace('NegatedAtom ', '', 1)
            # Format the base atom
            formatted_base = self.format_base_label(base_atom)
            return f"negated_{formatted_base}"
        else:
            # Remove 'Atom ' prefix if present
            if atom.startswith('Atom '):
                atom = atom.replace('Atom ', '', 1)
            return self.format_base_label(atom)
    
    def format_base_label(self, atom: str) -> str:
        """Format a non-negated atom string."""
        # Replace parentheses and clean up
        # Check if there are parentheses (indicating arguments)
        if '(' in atom and ')' in atom:
            # Extract predicate and arguments
            pred = atom[:atom.index('(')]
            args = atom[atom.index('(')+1:atom.index(')')].split(',')
            # Clean up args
            args = [arg.strip() for arg in args if arg.strip()]
            
            if args:
                # Join predicate and args with underscores
                return f"{pred}_{'_'.join(args)}"
            else:
                return pred
        else:
            # No parentheses, just return the atom as is, removing any trailing underscores
            return atom.strip('_')
    
    def create_atom_labels(self):
        """Create labels for each atom in the SAS+ problem."""
        labels = []
        
        for var in self.variables:
            for idx, atom in enumerate(var.atoms):
                # Create labels for both positive and negative atoms
                label = self.format_label(atom)
                
                # Create condition string
                condition = f"var{var.index}={idx}"
                
                labels.append((label, condition))
                self.atom_to_label[(var.index, idx)] = label
        
        return labels
    
    def generate_prism_code(self) -> str:
        """Generate PRISM MDP code from parsed SAS+ problem."""
        lines = []
        
        # Header
        lines.append("// MDP model generated from SAS+ nondeterministic planning problem")
        lines.append("mdp\n")
        
        # Module definition
        lines.append("module Planning\n")
        
        # Variable declarations
        lines.append("    // State variables")
        for var in self.variables:
            lines.append(f"    var{var.index} : [0..{var.range-1}] init {self.initial_state[var.index]};")
        lines.append("")
        
        # Add terminal state variable (like in the example)
        lines.append("    // Terminal state (for end action)")
        lines.append("    terminal : [0..1] init 0;\n")
        
        # Generate actions from operators
        lines.append("    // Actions from SAS+ operators")
        for op in self.operators:
            if not op.nondet_effects:
                continue
                
            action_name = op.name.replace(' ', '_').lower()
            action_name = re.sub(r'[^a-zA-Z0-9_]', '', action_name)
            
            # Build precondition
            preconditions = ["terminal=0"]  # Can't act in terminal state
            for var, val in op.preconditions:
                preconditions.append(f"var{var}={val}")
            
            precondition = " & ".join(preconditions) if preconditions else "true"
            
            # Build probabilistic transitions for each outcome
            transitions = []
            for outcome_idx, effects in enumerate(op.nondet_effects):
                # Build updates for this outcome
                # First, determine which variables are affected
                affected_vars = set()
                var_updates = {}
                
                for _, var, pre, post in effects:
                    affected_vars.add(var)
                    var_updates[var] = post
                
                # Build updates for all variables
                all_updates = []
                for var_idx in range(len(self.variables)):
                    if var_idx in affected_vars:
                        # This variable is updated by the effect
                        all_updates.append(f"(var{var_idx}'={var_updates[var_idx]})")
                    else:
                        # This variable keeps its current value
                        all_updates.append(f"(var{var_idx}'=var{var_idx})")
                
                # Add terminal state update (terminal stays 0 unless end action is taken)
                all_updates.append("(terminal'=0)")
                
                update_str = " & ".join(all_updates)
                transitions.append(f"        {op.probability:.3f} : {update_str}")
            
            # Add the action with proper formatting for multiple transitions
            lines.append(f"    [{action_name}] {precondition} ->")
            for i, transition in enumerate(transitions):
                if i == len(transitions) - 1:
                    # Last transition ends with semicolon
                    lines.append(f"{transition};")
                else:
                    # Non-last transitions end with plus on new line
                    lines.append(f"{transition} +")
            lines.append("")
        
        # Add END action (like in the example)
        lines.append("    // END action - available in all non-terminal states")
        lines.append("    [end] terminal=0 -> (terminal'=1);\n")
        
        # Terminal state loop
        lines.append("    // Terminal state")
        lines.append("    [] terminal=1 -> (terminal'=1);\n")
        
        lines.append("endmodule\n")
        
        # Generate labels for atoms
        lines.append("// Labels for atoms")
        labels = self.create_atom_labels()
        for label, condition in labels:
            lines.append(f'label "{label}" = {condition};')
        
        # Add label for terminal state (like 'e' in the example)
        lines.append('label "e" = terminal=1;')
        
        return "\n".join(lines)
    
    def translate(self, input_file: str, output_file: str):
        """Translate SAS+ file to PRISM MDP file."""
        print(f"Translating {input_file} to {output_file}...")
        
        self.parse_sas_file(input_file)
        prism_code = self.generate_prism_code()
        
        with open(output_file, 'w') as f:
            f.write(prism_code)
        
        print(f"Translation complete. Found {len(self.variables)} variables and {len(self.operators)} operators.")
        print(f"Generated {len(self.create_atom_labels())} atom labels.")

def main():
    import sys
    
    if len(sys.argv) != 3:
        print("Usage: python sas_to_prism.py <input.sas> <output.prism>")
        sys.exit(1)
    
    input_file = sys.argv[1]
    output_file = sys.argv[2]
    
    translator = SASToPRISMTranslator()
    translator.translate(input_file, output_file)

if __name__ == "__main__":
    main()
