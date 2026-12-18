import re
from collections import OrderedDict, defaultdict

def remove_duplicate_conditional_effects(pddl_content):
    action_pattern = re.compile(
        r'\(:action\s+(.*?)\s+:parameters\s+(.*?)\s+:precondition\s+(.*?)\s+:effect\s+(.*?)\)\s*(?=\(:action|$)', re.DOTALL
    )

    def match_when_blocks(effect_str):
        matches = []
        start = 0
        while True:
            when_pos = effect_str.find('(when', start)
            if when_pos == -1:
                break
            open_parens = 1
            pos = when_pos + 5
            while pos < len(effect_str) and open_parens > 0:
                if effect_str[pos] == '(':
                    open_parens += 1
                elif effect_str[pos] == ')':
                    open_parens -= 1
                pos += 1
            if open_parens == 0:
                matches.append((when_pos, pos, effect_str[when_pos:pos]))
                start = pos
            else:
                start = when_pos + 5
        return matches

    def is_empty_effect(when_block):
        # More robust check for empty effects
        # Look for (when ... (and )) or (when ... (and))
        effect_part = re.search(r'\(when.*?\(and\s*\)', when_block, re.DOTALL)
        return effect_part is not None

    lines = pddl_content.split('\n')
    i = 0
    all_when_blocks = defaultdict(list)
    action_info = {}

    while i < len(lines):
        line = lines[i]
        if line.strip().startswith('(:action'):
            action_start = i
            brace_count = 0
            in_action = False
            action_lines = []

            for j in range(i, len(lines)):
                current_line = lines[j]
                action_lines.append(current_line)
                if not in_action and current_line.strip().startswith('(:action'):
                    in_action = True
                if in_action:
                    brace_count += current_line.count('(')
                    brace_count -= current_line.count(')')
                    if brace_count == 0:
                        break

            action_block = '\n'.join(action_lines)
            action_match = action_pattern.search(action_block)

            if action_match:
                action_name = action_match.group(1).strip()
                parameters = action_match.group(2)
                precondition = action_match.group(3)
                effect = action_match.group(4)

                conditional_matches = match_when_blocks(effect)
                original_blocks = [match[2] for match in conditional_matches]
                all_when_blocks[action_name] = original_blocks

                new_effect = effect
                cleaned_block_lines = action_lines

                if conditional_matches:
                    unique_effects = OrderedDict()
                    for start, end, effect_str in conditional_matches:
                        normalized = ' '.join(effect_str.split())
                        if normalized not in unique_effects and not is_empty_effect(effect_str):
                            unique_effects[normalized] = (start, end, effect_str)

                    removed_count = len(conditional_matches) - len(unique_effects)
                    if removed_count > 0:
                        print(f"Action '{action_name}': removed {removed_count} duplicate or empty effect(s)")

                        effect_parts = []
                        last_pos = 0
                        for start, end, effect_str in conditional_matches:
                            if last_pos < start:
                                effect_parts.append(effect[last_pos:start])
                            normalized = ' '.join(effect_str.split())
                            if normalized in unique_effects:
                                effect_parts.append(effect_str)
                                del unique_effects[normalized]
                            last_pos = end
                        if last_pos < len(effect):
                            effect_parts.append(effect[last_pos:])
                        new_effect = ''.join(effect_parts)

                action_text = f"""(:action {action_name}
  :parameters {parameters}
  :precondition {precondition}
  :effect {new_effect}
)"""
                cleaned_block_lines = [l for l in action_text.split('\n') if l.strip()]
                lines[action_start:action_start + len(action_lines)] = cleaned_block_lines
                i = action_start + len(cleaned_block_lines) - 1

                action_info[action_name] = {
                    'parameters': parameters,
                    'precondition': precondition,
                    'effect': new_effect,
                    'start_pos': action_start,
                    'end_pos': action_start + len(cleaned_block_lines) - 1,
                    'lines': cleaned_block_lines
                }
        i += 1

    if not all_when_blocks:
        return '\n'.join(lines)

    all_blocks = [block for blocks in all_when_blocks.values() for block in blocks]
    block_counts = defaultdict(int)
    for block in all_blocks:
        block_counts[block] += 1

    common_blocks = [block for block, count in block_counts.items() if count > 1 and 'prev_autstate' in block]

    if not common_blocks:
        return '\n'.join(lines)

    print(f"Found {len(common_blocks)} common conditional effects to move to check action")

    # Filter out empty effects from common blocks
    filtered_common_blocks = []
    empty_effect_blocks = []
    
    for block in common_blocks:
        if is_empty_effect(block):
            empty_effect_blocks.append(block)
        else:
            filtered_common_blocks.append(block)
    
    if empty_effect_blocks:
        print(f"Found {len(empty_effect_blocks)} conditional effects with empty effects that will be removed")

    check_action_effect = '\n    '.join(filtered_common_blocks)
    check_action = f"""(:action check
  :parameters ()
  :precondition (and (not (flag)))
  :effect (and (flag)
    {check_action_effect}
  )
)"""

    action_positions = []
    for i, line in enumerate(lines):
        if line.strip().startswith('(:action'):
            action_name = line.strip()[8:].split()[0].strip()
            action_positions.append((i, action_name))

    check_action_insert_pos = 0
    for pos, action_name in reversed(action_positions):
        if action_name not in action_info:
            continue

        info = action_info[action_name]
        original_precond = info['precondition'].strip()
        if original_precond.lower() == '(and)':
            new_precond = '(flag)'
        elif original_precond.startswith('(and'):
            new_precond = original_precond[:-1].strip() + ' (flag))'
        else:
            new_precond = f'(and {original_precond} (flag))'

        original_effect = info['effect'].strip()
        if original_effect.lower() == '(and)':
            new_effect = '(not (flag))'
        elif original_effect.startswith('(and'):
            new_effect = original_effect[:-1].strip() + ' (not (flag)))'
        else:
            new_effect = f'(and {original_effect} (not (flag)))'

        effect_without_common = new_effect
        for block in common_blocks:  # Remove all common blocks, including empty ones
            effect_without_common = effect_without_common.replace(block, '')

        # Clean up any remaining empty AND clauses
        effect_without_common = re.sub(r'\(and\s*\)', '', effect_without_common)
        effect_without_common = effect_without_common.replace('(and )', '').replace('(and  )', '')

        modified_action = f"""(:action {action_name}
  :parameters {info['parameters']}
  :precondition {new_precond}
  :effect {effect_without_common}
)"""

        start = info['start_pos']
        end = info['end_pos']
        lines[start:end + 1] = modified_action.split('\n')

        if end > check_action_insert_pos:
            check_action_insert_pos = end + 1

    # Insert check action before the final domain closing parenthesis
    for i in reversed(range(len(lines))):
        if lines[i].strip() == ')':
            lines[i:i+1] = check_action.split('\n') + [')']
            break

    # Insert (flag) into the predicates block
    predicates_start = -1
    predicates_end = -1
    for i, line in enumerate(lines):
        if ':predicates' in line:
            predicates_start = i
            brace_count = line.count('(') - line.count(')')
            predicates_end = i
            while predicates_end < len(lines) and brace_count > 0:
                predicates_end += 1
                brace_count += lines[predicates_end].count('(')
                brace_count -= lines[predicates_end].count(')')
            break

    if predicates_start != -1 and predicates_end != -1:
        if predicates_start == predicates_end:
            line = lines[predicates_start].rstrip()
            if line.endswith(')'):
                line = line[:-1].rstrip() + ' (flag))'
                lines[predicates_start] = line
        else:
            for j in reversed(range(predicates_start, predicates_end + 1)):
                if ')' in lines[j].strip():
                    indent = re.match(r'\s*', lines[j]).group()
                    lines.insert(j, f'{indent}(flag)')
                    break
    else:
        for i, line in enumerate(lines):
            if line.strip().startswith('(:action'):
                lines[i:i] = ['(:predicates', '    (flag)', ')', '']
                break

    # Remove duplicate actions
    seen_actions = set()
    i = 0
    while i < len(lines):
        if lines[i].strip().startswith('(:action'):
            action_name = lines[i].strip()[8:].split()[0].strip()
            if action_name in seen_actions:
                brace_count = 0
                j = i
                while j < len(lines):
                    brace_count += lines[j].count('(')
                    brace_count -= lines[j].count(')')
                    if brace_count == 0:
                        break
                    j += 1
                del lines[i:j+1]
                continue
            seen_actions.add(action_name)
        i += 1

    # Remove duplicate blank lines
    cleaned_lines = []
    prev_blank = False
    for line in lines:
        current_blank = line.strip() == ''
        if not (prev_blank and current_blank):
            cleaned_lines.append(line)
        prev_blank = current_blank

    def check_balanced_parens(text):
        count = 0
        for char in text:
            if char == '(':
                count += 1
            elif char == ')':
                count -= 1
            if count < 0:
                return False
        return count == 0

    result = '\n'.join(cleaned_lines)
    assert check_balanced_parens(result), "❌ Unbalanced parentheses in final output!"
    return result


def process_pddl_file(input_file, output_file):
    with open(input_file, 'r') as f:
        pddl_content = f.read()

    processed_content = remove_duplicate_conditional_effects(pddl_content)

    with open(output_file, 'w') as f:
        f.write(processed_content)

    print(f"✅ Processed PDDL file written to {output_file}")


if __name__ == "__main__":
    import sys
    if len(sys.argv) != 3:
        print("Usage: python remove_duplicate_effects.py input.pddl output.pddl")
        sys.exit(1)

    input_file = sys.argv[1]
    output_file = sys.argv[2]
    process_pddl_file(input_file, output_file)
