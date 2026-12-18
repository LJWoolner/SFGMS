def count_duplicate_lines(file_path):
    total_duplicates = 0
    total_lines_all_actions = 0
    current_action_name = ""
    current_action_duplicates = 0
    current_action_lines = 0
    in_action = False
    seen_lines = set()
    action_reports = []
    
    with open(file_path, 'r') as file:
        for line in file:
            line = line.strip()
            
            if line.startswith("begin_operator"):
                # Save previous action's data if exists
                if in_action:
                    percentage = (current_action_duplicates / current_action_lines) * 100 if current_action_lines > 0 else 0
                    action_reports.append((current_action_name, current_action_duplicates, current_action_lines, percentage))
                    total_lines_all_actions += current_action_lines
                
                # Reset for new action
                in_action = True
                seen_lines = set()
                current_action_duplicates = 0
                current_action_lines = 0
                current_action_name = ""
                action_name_next_line = True  # Flag to capture the next line as action name
            elif in_action:
                if action_name_next_line:
                    current_action_name = line
                    action_name_next_line = False
                elif line and not line.startswith("end_operator"):
                    current_action_lines += 1
                    if line in seen_lines:
                        current_action_duplicates += 1
                        total_duplicates += 1
                    else:
                        seen_lines.add(line)
                elif line.startswith("end_operator"):
                    # Action ended, prepare its report
                    percentage = (current_action_duplicates / current_action_lines) * 100 if current_action_lines > 0 else 0
                    action_reports.append((current_action_name, current_action_duplicates, current_action_lines, percentage))
                    total_lines_all_actions += current_action_lines
                    in_action = False
    
    # Print results
    print("{:<40} {:<15} {:<15} {:<15}".format("Action Name", "Duplicates", "Total Lines", "Percentage"))
    print("-" * 85)
    for report in action_reports:
        print("{:<40} {:<15} {:<15} {:<15.2f}%".format(report[0], report[1], report[2], report[3]))
    
    # Print summary
    print("\nSummary:")
    total_percentage = (total_duplicates / total_lines_all_actions) * 100 if total_lines_all_actions > 0 else 0
    print(f"Total duplicates across all actions: {total_duplicates}")
    print(f"Total lines across all actions: {total_lines_all_actions}")
    print(f"Overall duplicate percentage: {total_percentage:.2f}%")

# Example usage:
count_duplicate_lines("output.sas")
