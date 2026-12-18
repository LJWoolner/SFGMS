import re
from typing import List, Dict, Tuple
from collections import defaultdict

class SASSimulator:
    def __init__(self, sas_file: str):
        self.variables: List[Tuple[str, List[str]]] = []
        self.operators: List[Dict] = []
        self.mutex_groups: List[List[Tuple[int, int]]] = []
        self.initial_state: List[int] = []
        self.goal_state: Dict[int, int] = {}
        self.current_state: List[int] = []
        self._parse_sas(sas_file)
        self._validate_initial_state()
        print(f"Loaded {len(self.variables)} variables, {len(self.operators)} operator variants, and {len(self.mutex_groups)} mutex groups")

    def _parse_sas(self, sas_file: str):
        with open(sas_file, 'r') as f:
            content = f.read()

        var_blocks = re.finditer(r'begin_variable\n(.*?)\nend_variable', content, re.DOTALL)
        for block in var_blocks:
            lines = block.group(1).strip().split('\n')
            if not lines:
                continue
            var_name = lines[0].strip()
            try:
                num_values = int(lines[2])
                values = [line.strip() for line in lines[3:3+num_values]]
                self.variables.append((var_name, values))
            except (IndexError, ValueError):
                self.variables.append((var_name, ["False", "True"]))

        mutex_blocks = re.finditer(r'begin_mutex_group\n(.*?)\nend_mutex_group', content, re.DOTALL)
        for block in mutex_blocks:
            lines = block.group(1).strip().split('\n')
            if not lines:
                continue
            try:
                num_entries = int(lines[0])
                mutex_entries = []
                for line in lines[1:1+num_entries]:
                    var, val = map(int, line.strip().split())
                    mutex_entries.append((var, val))
                self.mutex_groups.append(mutex_entries)
            except (ValueError, IndexError):
                continue

        init_match = re.search(r'begin_state\n(.*?)\nend_state', content, re.DOTALL)
        if init_match:
            try:
                self.initial_state = [int(x) for x in init_match.group(1).strip().split('\n')]
                self.current_state = self.initial_state.copy()
            except ValueError:
                raise ValueError("Invalid initial state values")

        goal_match = re.search(r'begin_goal\n(.*?)\nend_goal', content, re.DOTALL)
        if goal_match:
            try:
                goal_lines = goal_match.group(1).strip().split('\n')
                num_goal_entries = int(goal_lines[0])
                for entry in goal_lines[1:1+num_goal_entries]:
                    var, val = map(int, entry.strip().split())
                    self.goal_state[var] = val
            except (ValueError, IndexError):
                print("Warning: Could not parse goal state")

        op_blocks = re.finditer(r'begin_operator\n(.*?)\nend_operator', content, re.DOTALL)
        for block in op_blocks:
            lines = block.group(1).strip().split('\n')
            if not lines:
                continue
            operator = {
                'name': lines[0],
                'preconditions': [],
                'effects': []
            }
            try:
                num_preconds = int(lines[1])
                for i in range(num_preconds):
                    var, val = map(int, lines[2 + i].split())
                    operator['preconditions'].append((var, val))
                effects_start = 2 + num_preconds
                num_effects = int(lines[effects_start])
                effects_lines = lines[effects_start + 1: effects_start + 1 + num_effects]
                for eff_line in effects_lines:
                    parts = eff_line.strip().split()
                    n_conds = int(parts[0])
                    conds = []
                    idx = 1
                    for _ in range(n_conds):
                        cond_var = int(parts[idx])
                        cond_val = int(parts[idx + 1])
                        conds.append((cond_var, cond_val))
                        idx += 2
                    var = int(parts[idx])
                    old_val = int(parts[idx + 1])
                    new_val = int(parts[idx + 2])
                    effect = {
                        'conds': conds,
                        'var': var,
                        'old_val': old_val,
                        'new_val': new_val
                    }
                    operator['effects'].append(effect)
                unique_effects = []
                seen = set()
                for eff in operator['effects']:
                    key = (tuple(eff['conds']), eff['var'], eff['old_val'], eff['new_val'])
                    if key not in seen:
                        seen.add(key)
                        unique_effects.append(eff)
                operator['effects'] = unique_effects
                self.operators.append(operator)
            except (ValueError, IndexError):
                print(f"Warning: failed to parse operator {lines[0]}")
                continue

    def _validate_initial_state(self):
        if not self._is_state_valid(self.initial_state):
            invalid_reasons = self._get_invalid_state_reasons(self.initial_state)
            raise ValueError(f"Initial state invalid: {invalid_reasons}")

    def _is_state_valid(self, state: List[int]) -> bool:
        for var_idx, value in enumerate(state):
            if var_idx >= len(self.variables):
                return False
            if value >= len(self.variables[var_idx][1]):
                return False
        for mutex_group in self.mutex_groups:
            true_count = 0
            for var, val in mutex_group:
                if var < len(state) and state[var] == val:
                    true_count += 1
                    if true_count > 1:
                        return False
        return True

    def _get_invalid_state_reasons(self, state: List[int]) -> List[str]:
        reasons = []
        for var_idx, value in enumerate(state):
            if var_idx >= len(self.variables):
                reasons.append(f"Variable {var_idx} out of range (max {len(self.variables)-1})")
            elif value >= len(self.variables[var_idx][1]):
                reasons.append(f"Value {value} out of range for variable {var_idx} (max {len(self.variables[var_idx][1])-1})")
        for group_idx, mutex_group in enumerate(self.mutex_groups):
            true_count = 0
            conflicting = []
            for var, val in mutex_group:
                if var < len(state) and state[var] == val:
                    true_count += 1
                    var_name = self.variables[var][0] if var < len(self.variables) else f"var_{var}"
                    conflicting.append(f"{var_name}={val}")
            if true_count > 1:
                reasons.append(f"Mutex group {group_idx} violation: Multiple true values ({', '.join(conflicting)})")
        return reasons

    def _is_applicable(self, operator: Dict) -> bool:
        # 1. Preconditions check
        if not self._is_state_valid(self.current_state):
            return False
        for var, val in operator['preconditions']:
            if var >= len(self.current_state) or self.current_state[var] != val:
                return False

        # 2. Find effects whose conditions are met
        applicable_effects = []
        for eff in operator['effects']:
            if all(self.current_state[cvar] == cval for cvar, cval in eff['conds']):
                applicable_effects.append(eff)

        if not applicable_effects:
            return False  # No effect would trigger

        # 3. Simulate applying effects synchronously
        new_state = self.current_state.copy()
        for eff in applicable_effects:
            var = eff['var']
            new_val = eff['new_val']
            if var >= len(self.variables):
                return False  # Variable out of bounds
            if new_val >= len(self.variables[var][1]):
                return False  # New value out of range
            new_state[var] = new_val

        # 4. Ensure new state is still valid
        return self._is_state_valid(new_state)


    def _apply_operator_variant(self, operator: Dict) -> Tuple[bool, List[str]]:
        new_state = self.current_state.copy()
        changes = []
        for eff in operator['effects']:
            cond_met = all(self.current_state[cvar] == cval for cvar, cval in eff['conds'])
            if not cond_met:
                continue
            var = eff['var']
            old_val = eff['old_val']
            if old_val != -1 and self.current_state[var] != old_val:
                continue
            if new_state[var] != eff['new_val']:
                changes.append(f"Variable {self.variables[var][0]}: {self.variables[var][1][new_state[var]]} -> {self.variables[var][1][eff['new_val']]}")
                new_state[var] = eff['new_val']
        if self._is_state_valid(new_state):
            self.current_state = new_state
            return True, changes
        else:
            return False, ["Resulting state invalid due to mutex or variable domain violation"]

    def is_goal_reached(self) -> bool:
        return all(self.current_state[var] == val for var, val in self.goal_state.items())

    def print_state(self):
        print("\n--- Current State ---")
        for i, (name, values) in enumerate(self.variables):
            if i < len(self.current_state):
                val = self.current_state[i]
                print(f"{name}: {values[val] if val < len(values) else '[INVALID VALUE]'}")
        if self.goal_state:
            print("\nGoal Status:", "SATISFIED" if self.is_goal_reached() else "NOT SATISFIED")

    def _group_operator_variants(self):
        groups = defaultdict(list)
        for idx, op in enumerate(self.operators):
            # Remove DETDUP_X to get base action name
            stripped_name = re.sub(r'_DETDUP_\d+$', '', op['name'])
            # Extract parameters (everything after the last space) for grouping
            match = re.match(r'(.+?)(?:_DETDUP_\d+)?\s+(.*)', op['name'])
            if match:
                base, args = match.groups()
                display_name = f"{base} {args}".strip()
            else:
                display_name = stripped_name
            groups[display_name].append((idx, op))
        return groups

    def run_interactive(self):
        while True:
            self.print_state()
            grouped_ops = self._group_operator_variants()
            applicable_groups = [(base, ops) for base, ops in grouped_ops.items() if any(self._is_applicable(op) for _, op in ops)]
            if not applicable_groups:
                print("\nNo applicable actions available!")
                if not self._is_state_valid(self.current_state):
                    print("Current state is invalid!")
                if self.is_goal_reached():
                    print("GOAL REACHED!")
                break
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
                applicable = [(i, op) for i, op in variants if self._is_applicable(op)]
                if len(applicable) == 1:
                    success, changes = self._apply_operator_variant(applicable[0][1])
                    if success:
                        print(f"\nAction '{applicable[0][1]['name']}' executed.")
                        for c in changes:
                            print(" -", c)
                        if self.is_goal_reached():
                            print("GOAL REACHED!")
                            break
                    else:
                        print("Execution failed:", changes[0])
                else:
                    print(f"\nAction '{base_name}' has multiple variants:")
                    for i, (_, op) in enumerate(applicable):
                        print(f" {i}: {op['name']}")
                    var_choice = input("Choose variant: ").strip()
                    var_idx = int(var_choice)
                    if var_idx < 0 or var_idx >= len(applicable):
                        print("Invalid variant.")
                        continue
                    success, changes = self._apply_operator_variant(applicable[var_idx][1])
                    if success:
                        print(f"\nAction '{applicable[var_idx][1]['name']}' executed.")
                        for c in changes:
                            print(" -", c)
                        if self.is_goal_reached():
                            print("GOAL REACHED!")
                            break
                    else:
                        print("Execution failed:", changes[0])
            except ValueError:
                print("Invalid input.")

if __name__ == "__main__":
    import sys
    if len(sys.argv) < 2:
        print("Usage: python sas_simulator.py <output.sas>")
        exit(1)
    sim = SASSimulator(sys.argv[1])
    sim.run_interactive()

