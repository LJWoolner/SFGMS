import java.io.*;
import java.util.*;
import java.util.regex.*;

public class FiniteToBuchiConverter {
    
    public static void main(String[] args) {
        if (args.length < 1) {
            System.out.println("Usage: java FiniteToBuchiConverter <input_file> [output_file]");
            System.out.println("   or: java FiniteToBuchiConverter (reads from stdin)");
            return;
        }
        
        try {
            String input;
            if (args[0].equals("-")) {
                input = readStdin();
            } else {
                input = readFile(args[0]);
            }
            
            String buchiOutput = convertToBuchi(input);
            
            if (args.length > 1) {
                writeFile(args[1], buchiOutput);
                System.out.println("Büchi HOA saved to: " + args[1]);
            } else {
                System.out.println(buchiOutput);
            }
            
        } catch (Exception e) {
            System.err.println("Error: " + e.getMessage());
            e.printStackTrace();
        }
    }
    
    private static String readStdin() throws IOException {
        StringBuilder sb = new StringBuilder();
        BufferedReader br = new BufferedReader(new InputStreamReader(System.in));
        String line;
        while ((line = br.readLine()) != null) {
            sb.append(line).append("\n");
        }
        return sb.toString();
    }
    
    private static String readFile(String filename) throws IOException {
        BufferedReader br = new BufferedReader(new FileReader(filename));
        StringBuilder sb = new StringBuilder();
        String line;
        while ((line = br.readLine()) != null) {
            sb.append(line).append("\n");
        }
        br.close();
        return sb.toString();
    }
    
    private static void writeFile(String filename, String content) throws IOException {
        BufferedWriter bw = new BufferedWriter(new FileWriter(filename));
        bw.write(content);
        bw.close();
    }
    
    public static String convertToBuchi(String hoaInput) {
        HOA automaton = parseHOA(hoaInput);
        return transformToBuchi(automaton);
    }
    
    private static HOA parseHOA(String hoaInput) {
        HOA automaton = new HOA();
        String[] lines = hoaInput.split("\n");
        
        boolean inBody = false;
        int currentState = -1;
        List<HOATransition> currentTransitions = null;
        
        for (String line : lines) {
            line = line.trim();
            
            if (line.equals("--BODY--")) {
                inBody = true;
                continue;
            } else if (line.equals("--END--")) {
                break;
            }
            
            if (!inBody) {
                // Parse header
                if (line.startsWith("States:")) {
                    automaton.numStates = Integer.parseInt(line.substring(7).trim());
                } else if (line.startsWith("Start:")) {
                    automaton.startState = Integer.parseInt(line.substring(6).trim());
                } else if (line.startsWith("AP:")) {
                    String apPart = line.substring(3).trim();
                    String[] parts = apPart.split("\\s+");
                    automaton.numAPs = Integer.parseInt(parts[0]);
                    automaton.apNames = new ArrayList<>();
                    for (int i = 1; i < parts.length; i++) {
                        automaton.apNames.add(parts[i].replace("\"", ""));
                    }
                } else if (line.startsWith("Acceptance:")) {
                    automaton.acceptance = line.substring(11).trim();
                } else if (line.contains("trans-acc")) {
                    automaton.transitionBased = true;
                } else if (line.contains("state-acc")) {
                    automaton.stateBased = true;
                }
            } else {
                // Parse body
                if (line.startsWith("State:")) {
                    // Save previous state's transitions
                    if (currentState != -1 && currentTransitions != null) {
                        automaton.transitions.put(currentState, currentTransitions);
                        automaton.allStates.add(currentState);
                    }
                    
                    String stateLine = line.substring(6).trim();
                    String[] parts = stateLine.split("\\s+");
                    currentState = Integer.parseInt(parts[0]);
                    
                    // Parse state acceptance if any
                    if (parts.length > 1 && parts[1].startsWith("{")) {
                        String accSet = parts[1].substring(1, parts[1].length() - 1);
                        automaton.acceptingStates.add(currentState);
                    }
                    
                    currentTransitions = new ArrayList<>();
                } else if (line.contains("]") && currentState != -1) {
                    // Parse transition line
                    HOATransition trans = parseTransition(line);
                    if (trans != null) {
                        currentTransitions.add(trans);
                    }
                }
            }
        }
        
        // Save last state's transitions
        if (currentState != -1 && currentTransitions != null) {
            automaton.transitions.put(currentState, currentTransitions);
            automaton.allStates.add(currentState);
        }
        
        return automaton;
    }
    
    private static HOATransition parseTransition(String line) {
        // Format: [label] dest {acc} or [t] dest {acc}
        line = line.trim();
        
        HOATransition trans = new HOATransition();
        
        // Parse acceptance sets
        if (line.contains("{")) {
            int braceStart = line.indexOf("{");
            int braceEnd = line.indexOf("}");
            String accSet = line.substring(braceStart + 1, braceEnd);
            trans.acceptanceSet = Integer.parseInt(accSet);
            line = line.substring(0, braceStart).trim();
        } else {
            trans.acceptanceSet = -1; // No acceptance
        }
        
        // Parse destination
        String[] parts = line.split("\\s+");
        trans.destination = Integer.parseInt(parts[parts.length - 1]);
        
        // Parse label
        if (line.startsWith("[t]")) {
            trans.isTrue = true;
            trans.label = "t";
        } else if (line.startsWith("[")) {
            int endBracket = line.indexOf("]");
            trans.label = line.substring(1, endBracket);
        }
        
        return trans;
    }
    
    private static String transformToBuchi(HOA automaton) {
        // Add end-of-trace proposition "e" at the end
        int newNumAPs = automaton.numAPs + 1;
        List<String> newAPNames = new ArrayList<>(automaton.apNames);
        newAPNames.add("e");
        
        // Create mapping from proposition name to index
        Map<String, Integer> apIndexMap = new HashMap<>();
        for (int i = 0; i < newAPNames.size(); i++) {
            apIndexMap.put(newAPNames.get(i), i);
        }
        
        // Create mapping from original state numbers to new 0-indexed numbers
        // Original states are sorted and mapped to 0, 1, 2, ...
        List<Integer> sortedOriginalStates = new ArrayList<>(automaton.allStates);
        Collections.sort(sortedOriginalStates);
        Map<Integer, Integer> stateRemapping = new HashMap<>();
        int newStateIndex = 0;
        for (Integer origState : sortedOriginalStates) {
            stateRemapping.put(origState, newStateIndex++);
        }
        
        // New sink and accepting states (will be last two states)
        int newSinkState = sortedOriginalStates.size();
        int newAcceptingState = sortedOriginalStates.size() + 1;
        int totalStates = sortedOriginalStates.size() + 2; // original + sink + accepting
        
        // Remap start state
        int newStartState = stateRemapping.get(automaton.startState);
        
        // Determine which states are accepting (destinations of accepting transitions)
        Set<Integer> acceptingStates = new HashSet<>();
        for (Integer state : automaton.acceptingStates) {
            if (stateRemapping.containsKey(state)) {
                acceptingStates.add(stateRemapping.get(state));
            }
        }
        
        // Also check all transitions to find accepting destinations
        for (Map.Entry<Integer, List<HOATransition>> entry : automaton.transitions.entrySet()) {
            Integer origSource = entry.getKey();
            for (HOATransition trans : entry.getValue()) {
                if (trans.acceptanceSet >= 0) {
                    // This is an accepting transition, mark its DESTINATION as accepting
                    Integer origDest = trans.destination;
                    if (stateRemapping.containsKey(origDest)) {
                        acceptingStates.add(stateRemapping.get(origDest));
                    }
                }
            }
        }
        
        StringBuilder hoa = new StringBuilder();
        hoa.append("HOA: v1\n");
        hoa.append("States: ").append(totalStates).append("\n");
        hoa.append("Start: ").append(newStartState).append("\n");
        
        hoa.append("AP: ").append(newNumAPs);
        for (String ap : newAPNames) {
            hoa.append(" \"").append(ap).append("\"");
        }
        hoa.append("\n");
        
        // Büchi acceptance: Inf(0) - only one accepting transition
        hoa.append("acc-name: Buchi\n");
        hoa.append("Acceptance: 1 Inf(0)\n");
        
        // Transition-based acceptance
        hoa.append("properties: trans-labels explicit-labels trans-acc\n");
        hoa.append("properties: deterministic complete\n");
        hoa.append("--BODY--\n");
        
        // First, process all original states (now renumbered)
        for (Integer origState : sortedOriginalStates) {
            int newState = stateRemapping.get(origState);
            hoa.append("State: ").append(newState).append("\n");
            
            List<HOATransition> stateTrans = automaton.transitions.get(origState);
            boolean isAccepting = acceptingStates.contains(newState);
            
            if (stateTrans != null) {
                // For each original transition, create two versions
                for (HOATransition trans : stateTrans) {
                    String label = trans.label;
                    int newDest = stateRemapping.get(trans.destination);
                    
                    if (trans.isTrue) {
                        // [t] transition - need to enumerate all combinations
                        List<String> minterms = generateAllMinterms(automaton.apNames);
                        
                        for (String minterm : minterms) {
                            // Convert minterm to indexed format
                            String indexedMinterm = convertToIndexedFormat(minterm, apIndexMap);
                            
                            // For each minterm, create !e and e versions
                            hoa.append("[").append(indexedMinterm).append(" & !").append(automaton.numAPs).append("] ").append(newDest).append("\n");
                            
                            if (isAccepting) {
                                hoa.append("[").append(indexedMinterm).append(" & ").append(automaton.numAPs).append("] ").append(newAcceptingState).append("\n");
                            } else {
                                hoa.append("[").append(indexedMinterm).append(" & ").append(automaton.numAPs).append("] ").append(newSinkState).append("\n");
                            }
                        }
                    } else {
                        // Convert original label to indexed format
                        String indexedLabel = convertToIndexedFormat(label, apIndexMap);
                        
                        // Labeled transition: [label] becomes [label & !e] and [label & e]
                        hoa.append("[").append(indexedLabel).append(" & !").append(automaton.numAPs).append("] ").append(newDest).append("\n");
                        
                        if (isAccepting) {
                            hoa.append("[").append(indexedLabel).append(" & ").append(automaton.numAPs).append("] ").append(newAcceptingState).append("\n");
                        } else {
                            hoa.append("[").append(indexedLabel).append(" & ").append(automaton.numAPs).append("] ").append(newSinkState).append("\n");
                        }
                    }
                }
            } else {
                // State has no transitions - should self-loop on all combinations
                List<String> minterms = generateAllMinterms(automaton.apNames);
                
                for (String minterm : minterms) {
                    // Convert minterm to indexed format
                    String indexedMinterm = convertToIndexedFormat(minterm, apIndexMap);
                    
                    // For each minterm, create !e and e versions
                    hoa.append("[").append(indexedMinterm).append(" & !").append(automaton.numAPs).append("] ").append(newState).append("\n");
                    
                    if (isAccepting) {
                        hoa.append("[").append(indexedMinterm).append(" & ").append(automaton.numAPs).append("] ").append(newAcceptingState).append("\n");
                    } else {
                        hoa.append("[").append(indexedMinterm).append(" & ").append(automaton.numAPs).append("] ").append(newSinkState).append("\n");
                    }
                }
            }
        }
        
        // New sink state (non-accepting)
        hoa.append("State: ").append(newSinkState).append("\n");
        // Sink loops on everything without acceptance
        hoa.append("[t] ").append(newSinkState).append("\n");
        
        // New accepting state - ONLY THIS STATE HAS ACCEPTING TRANSITIONS
        hoa.append("State: ").append(newAcceptingState).append("\n");
        // Only transition with acceptance {0}
        hoa.append("[t] ").append(newAcceptingState).append(" {0}\n");
        
        hoa.append("--END--\n");
        return hoa.toString();
    }
    
    private static String convertToIndexedFormat(String expression, Map<String, Integer> apIndexMap) {
        if (expression.equals("t")) {
            return "t";
        }
        
        // Split by operators &, |, (, ), !, space
        String[] parts = expression.split("(?=[&|!()\\s])|(?<=[&|!()\\s])");
        StringBuilder result = new StringBuilder();
        
        for (String part : parts) {
            part = part.trim();
            if (part.isEmpty()) continue;
            
            // Check if it's a proposition name
            if (apIndexMap.containsKey(part)) {
                result.append(apIndexMap.get(part));
            } else if (part.startsWith("!") && apIndexMap.containsKey(part.substring(1))) {
                // Negated proposition
                result.append("!").append(apIndexMap.get(part.substring(1)));
            } else {
                // Keep operators and parentheses as is
                result.append(part);
            }
        }
        
        return result.toString();
    }
    
    private static List<String> generateAllMinterms(List<String> apNames) {
        List<String> minterms = new ArrayList<>();
        int n = apNames.size();
        
        if (n == 0) {
            minterms.add("t");
            return minterms;
        }
        
        // Generate all binary combinations
        int total = 1 << n; // 2^n
        
        for (int i = 0; i < total; i++) {
            List<String> literals = new ArrayList<>();
            for (int j = 0; j < n; j++) {
                boolean bitIsSet = ((i >> (n - 1 - j)) & 1) == 1;
                if (bitIsSet) {
                    literals.add(apNames.get(j));
                } else {
                    literals.add("!" + apNames.get(j));
                }
            }
            minterms.add(String.join("&", literals));
        }
        
        return minterms;
    }
    
    static class HOA {
        int numStates;
        int startState;
        int numAPs;
        List<String> apNames = new ArrayList<>();
        String acceptance;
        boolean transitionBased = false;
        boolean stateBased = false;
        Set<Integer> acceptingStates = new HashSet<>();
        Set<Integer> allStates = new TreeSet<>();
        Map<Integer, List<HOATransition>> transitions = new HashMap<>();
    }
    
    static class HOATransition {
        String label;
        int destination;
        int acceptanceSet = -1; // -1 means no acceptance
        boolean isTrue = false;
    }
    
    // Test method
    public static void test() {
        System.out.println("=== Testing Finite to Büchi Converter ===\n");
        
        // Your test input with non-zero starting states
        String exampleHOA = """
            HOA: v1
            States: 3
            Start: 1
            AP: 2 "a" "b"
            acc-name: fin
            Acceptance: 1 Fin(0)
            properties: trans-labels explicit-labels trans-acc
            properties: deterministic complete
            --BODY--
            State: 1
            [!a&!b] 2
            [a&!b] 1
            [a&b] 3 {0}
            [!a&b] 3 {0}
            State: 2
            [t] 2
            State: 3
            [t] 3 {0}
            --END--
            """;
        
        System.out.println("Input HOA (states 1,2,3):");
        System.out.println(exampleHOA);
        System.out.println("\nConverted Büchi HOA (states 0,1,2,3,4):");
        System.out.println(convertToBuchi(exampleHOA));
    }
    
    public static void main2(String[] args) {
        // Run test if no args
        if (args.length == 0) {
            test();
        } else {
            main(args);
        }
    }
}
