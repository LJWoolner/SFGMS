import java.io.*;
import java.util.*;
import java.util.regex.*;

public class MonaToHOAConverter {
    
    public static void main(String[] args) {
        if (args.length < 1) {
            System.out.println("Usage: java MonaToHOAConverter <input_file> [output_file]");
            System.out.println("   or: java MonaToHOAConverter - (reads from stdin)");
            System.out.println("   or: java MonaToHOAConverter --test (to run test)");
            return;
        }
        
        if (args[0].equals("--test")) {
            test();
            return;
        }
        
        try {
            String input;
            if (args[0].equals("-")) {
                input = readStdin();
            } else {
                input = readFile(args[0]);
            }
            
            String hoaOutput = convertToCompleteHOA(input);
            
            if (args.length > 1) {
                writeFile(args[1], hoaOutput);
                System.out.println("Complete HOA saved to: " + args[1]);
            } else {
                System.out.println(hoaOutput);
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
    
    public static String convertToCompleteHOA(String input) {
        if (input.contains("DFA for formula")) {
            return convertMonaTextToHOA(input);
        } else if (input.contains("digraph") || input.contains("->")) {
            return convertDOTToHOA(input);
        } else {
            throw new IllegalArgumentException("Unknown input format");
        }
    }
    
    public static String convertMonaTextToHOA(String monaText) {
        // Not implementing MONA text parsing for now
        throw new UnsupportedOperationException("MONA text parsing not implemented");
    }
    
    public static String convertDOTToHOA(String dotText) {
        // Parse DOT file
        Set<String> variables = extractVariablesFromDOT(dotText);
        List<String> sortedVars = new ArrayList<>(variables);
        Collections.sort(sortedVars);
        
        // Parse states and transitions
        Map<Integer, Boolean> acceptingStates = new HashMap<>();
        Map<Integer, List<Edge>> transitions = new HashMap<>();
        Set<Integer> allStates = new HashSet<>();
        int initialState = -1;
        
        // Parse accepting states
        Pattern accPattern = Pattern.compile("node \\[shape = doublecircle\\];\\s*([\\d\\s]+);");
        Matcher accMatcher = accPattern.matcher(dotText);
        if (accMatcher.find()) {
            String[] states = accMatcher.group(1).trim().split("\\s+");
            for (String s : states) {
                if (!s.isEmpty()) {
                    int state = Integer.parseInt(s);
                    acceptingStates.put(state, true);
                    allStates.add(state);
                }
            }
        }
        
        // Parse initial state
        Pattern initPattern = Pattern.compile("init\\s*->\\s*(\\d+)");
        Matcher initMatcher = initPattern.matcher(dotText);
        if (initMatcher.find()) {
            initialState = Integer.parseInt(initMatcher.group(1));
            allStates.add(initialState);
        }
        
        // Parse transitions with quoted labels
        Pattern edgePattern = Pattern.compile("(\\d+)\\s*->\\s*(\\d+)\\s*\\[label=\"([^\"]*)\"\\]");
        Matcher edgeMatcher = edgePattern.matcher(dotText);
        
        while (edgeMatcher.find()) {
            int from = Integer.parseInt(edgeMatcher.group(1));
            int to = Integer.parseInt(edgeMatcher.group(2));
            String label = edgeMatcher.group(3).trim();
            
            allStates.add(from);
            allStates.add(to);
            
            transitions.computeIfAbsent(from, k -> new ArrayList<>())
                      .add(new Edge(from, to, label));
        }
        
        // Parse transitions with unquoted labels
        Pattern edgePattern2 = Pattern.compile("(\\d+)\\s*->\\s*(\\d+)\\s*\\[label=([^\\]]*)\\]");
        Matcher edgeMatcher2 = edgePattern2.matcher(dotText);
        
        while (edgeMatcher2.find()) {
            int from = Integer.parseInt(edgeMatcher2.group(1));
            int to = Integer.parseInt(edgeMatcher2.group(2));
            String label = edgeMatcher2.group(3).replace("\"", "").trim();
            
            allStates.add(from);
            allStates.add(to);
            
            transitions.computeIfAbsent(from, k -> new ArrayList<>())
                      .add(new Edge(from, to, label));
        }
        
        // Generate HOA
        return generateCompleteHOA(sortedVars, allStates, initialState, acceptingStates, transitions);
    }
    
    private static String generateCompleteHOA(List<String> variables, Set<Integer> allStates, 
                                             int initialState, Map<Integer, Boolean> acceptingStates,
                                             Map<Integer, List<Edge>> transitions) {
        int n = variables.size();
        int totalCombinations = (int) Math.pow(2, n);
        
        // For each state, build a complete transition map
        Map<Integer, Map<String, TransitionInfo>> completeTransitions = new HashMap<>();
        
        for (Integer state : allStates) {
            completeTransitions.put(state, new HashMap<>());
        }
        
        // First, fill in transitions from the DOT file
        for (Integer state : allStates) {
            List<Edge> stateTrans = transitions.get(state);
            if (stateTrans != null) {
                for (Edge edge : stateTrans) {
                    List<String> combs = labelToCombinations(edge.label, variables);
                    for (String comb : combs) {
                        // Check if the target state is accepting
                        boolean isAccepting = acceptingStates.containsKey(edge.to);
                        completeTransitions.get(state).put(comb, 
                            new TransitionInfo(edge.to, isAccepting));
                    }
                }
            }
        }
        
        // Now ensure completeness - add missing transitions
        for (Integer state : allStates) {
            Map<String, TransitionInfo> stateTrans = completeTransitions.get(state);
            
            // Find all combinations not covered
            List<String> allCombinations = generateAllCombinations(n);
            Set<String> missingCombinations = new HashSet<>(allCombinations);
            missingCombinations.removeAll(stateTrans.keySet());
            
            if (!missingCombinations.isEmpty()) {
                // We need to add transitions for these combinations
                TransitionInfo mostCommonDest = null;
                if (!stateTrans.isEmpty()) {
                    // Find the most common destination
                    Map<TransitionInfo, Integer> destCount = new HashMap<>();
                    for (TransitionInfo dest : stateTrans.values()) {
                        destCount.put(dest, destCount.getOrDefault(dest, 0) + 1);
                    }
                    mostCommonDest = destCount.entrySet().stream()
                        .max(Map.Entry.comparingByValue())
                        .map(Map.Entry::getKey)
                        .orElse(null);
                }
                
                // Use the most common destination for missing combinations
                if (mostCommonDest != null) {
                    for (String comb : missingCombinations) {
                        stateTrans.put(comb, mostCommonDest);
                    }
                } else {
                    // No existing transitions - default to self-loop
                    boolean isAccepting = acceptingStates.containsKey(state);
                    TransitionInfo selfLoop = new TransitionInfo(state, isAccepting);
                    for (String comb : missingCombinations) {
                        stateTrans.put(comb, selfLoop);
                    }
                }
            }
        }
        
        // Now generate HOA output
        StringBuilder hoa = new StringBuilder();
        hoa.append("HOA: v1\n");
        hoa.append("States: ").append(allStates.size()).append("\n");
        hoa.append("Start: ").append(initialState).append("\n");
        
        hoa.append("AP: ").append(n);
        for (String var : variables) {
            hoa.append(" \"").append(var).append("\"");
        }
        hoa.append("\n");
        
        hoa.append("acc-name: all\n");
        hoa.append("Acceptance: 1 Fin(0)\n");
        
        // Using transition-based acceptance
        hoa.append("properties: trans-labels explicit-labels trans-acc\n");
        hoa.append("properties: deterministic complete\n");
        hoa.append("--BODY--\n");
        
        // Output states in sorted order
        List<Integer> sortedStates = new ArrayList<>(allStates);
        Collections.sort(sortedStates);
        
        for (Integer state : sortedStates) {
            // State line WITHOUT acceptance sets (transition-based)
            hoa.append("State: ").append(state).append("\n");
            
            Map<String, TransitionInfo> stateTrans = completeTransitions.get(state);
            
            // Group transitions by destination AND acceptance
            Map<TransitionInfo, List<String>> destToCombinations = new HashMap<>();
            for (Map.Entry<String, TransitionInfo> entry : stateTrans.entrySet()) {
                String comb = entry.getKey();
                TransitionInfo destInfo = entry.getValue();
                destToCombinations.computeIfAbsent(destInfo, k -> new ArrayList<>()).add(comb);
            }
            
            // For each destination, create appropriate labels
            for (Map.Entry<TransitionInfo, List<String>> entry : destToCombinations.entrySet()) {
                TransitionInfo destInfo = entry.getKey();
                List<String> combs = entry.getValue();
                
                // Check if this covers all combinations
                if (combs.size() == totalCombinations) {
                    // All combinations go to this destination - use [t]
                    hoa.append("[t] ").append(destInfo.destination);
                    if (destInfo.isAccepting) {
                        hoa.append(" {0}");
                    }
                    hoa.append("\n");
                } else {
                    // Need to create explicit labels
                    List<String> labels = combinationsToLabels(combs, variables);
                    for (String label : labels) {
                        hoa.append(label).append(" ").append(destInfo.destination);
                        if (destInfo.isAccepting) {
                            hoa.append(" {0}");
                        }
                        hoa.append("\n");
                    }
                }
            }
        }
        
        hoa.append("--END--\n");
        return hoa.toString();
    }
    
    private static List<String> generateAllCombinations(int n) {
        List<String> allCombinations = new ArrayList<>();
        int totalCombinations = (int) Math.pow(2, n);
        for (int i = 0; i < totalCombinations; i++) {
            String binary = Integer.toBinaryString(i);
            // Pad with leading zeros to length n
            while (binary.length() < n) {
                binary = "0" + binary;
            }
            allCombinations.add(binary);
        }
        return allCombinations;
    }
    
    private static List<String> combinationsToLabels(List<String> combs, List<String> variables) {
        List<String> labels = new ArrayList<>();
        int n = variables.size();
        
        // If all combinations are covered, return [t]
        if (combs.size() == Math.pow(2, n)) {
            labels.add("[t]");
            return labels;
        }
        
        // For each combination, create a label
        for (String comb : combs) {
            List<String> literals = new ArrayList<>();
            for (int i = 0; i < n; i++) {
                char bit = comb.charAt(i);
                if (bit == '0') {
                    literals.add("!" + variables.get(i));
                } else if (bit == '1') {
                    literals.add(variables.get(i));
                }
            }
            labels.add("[" + String.join("&", literals) + "]");
        }
        
        return labels;
    }
    
    private static List<String> labelToCombinations(String label, List<String> variables) {
        List<String> combs = new ArrayList<>();
        label = label.trim();
        
        if (label.equals("true") || label.equals("t") || label.isEmpty()) {
            return generateAllCombinations(variables.size());
        }
        
        // Handle OR expressions - FIXED: properly split on | operator
        if (label.contains("|")) {
            // Split on | but handle possible spaces
            String[] orParts = label.split("\\s*\\|\\s*");
            for (String orPart : orParts) {
                combs.addAll(labelToCombinations(orPart.trim(), variables));
            }
            // Remove duplicates
            Set<String> uniqueCombs = new LinkedHashSet<>(combs);
            return new ArrayList<>(uniqueCombs);
        }
        
        // Handle AND expressions
        char[] guard = new char[variables.size()];
        Arrays.fill(guard, 'X');
        
        // FIXED: Better parsing for multi-character proposition names
        String processedLabel = label.replace("~", "!");
        
        // Handle AND expressions - split on & but preserve multi-char identifiers
        String[] parts = processedLabel.split("\\s*&\\s*");
        
        for (String part : parts) {
            part = part.trim();
            if (part.isEmpty()) continue;
            
            boolean negated = part.startsWith("!");
            String varName = negated ? part.substring(1) : part;
            
            // Find the variable index
            int idx = -1;
            for (int i = 0; i < variables.size(); i++) {
                if (variables.get(i).equals(varName)) {
                    idx = i;
                    break;
                }
            }
            
            if (idx >= 0) {
                guard[idx] = negated ? '0' : '1';
            }
        }
        
        // Expand X's (don't care positions)
        List<Integer> xPositions = new ArrayList<>();
        for (int i = 0; i < guard.length; i++) {
            if (guard[i] == 'X') {
                xPositions.add(i);
            }
        }
        
        if (xPositions.isEmpty()) {
            combs.add(new String(guard));
        } else {
            int xCount = xPositions.size();
            int total = (int) Math.pow(2, xCount);
            for (int i = 0; i < total; i++) {
                char[] expandedGuard = guard.clone();
                // Fill X positions with bits from i
                for (int j = 0; j < xCount; j++) {
                    int bit = (i >> (xCount - j - 1)) & 1;
                    expandedGuard[xPositions.get(j)] = (char) ('0' + bit);
                }
                combs.add(new String(expandedGuard));
            }
        }
        
        return combs;
    }
    
    private static Set<String> extractVariablesFromDOT(String dotText) {
        Set<String> variables = new TreeSet<>(); // Use TreeSet for automatic sorting
        
        // FIXED: Better pattern to extract variable names from labels
        // First, find all labels
        Pattern labelPattern = Pattern.compile("label=\"([^\"]*)\"");
        Matcher labelMatcher = labelPattern.matcher(dotText);
        
        while (labelMatcher.find()) {
            String label = labelMatcher.group(1);
            extractVariablesFromLabel(label, variables);
        }
        
        // Also check unquoted labels
        Pattern labelPattern2 = Pattern.compile("label=([^\\]\\s][^\\]]*)");
        Matcher labelMatcher2 = labelPattern2.matcher(dotText);
        
        while (labelMatcher2.find()) {
            String label = labelMatcher2.group(1).replace("\"", "");
            extractVariablesFromLabel(label, variables);
        }
        
        return variables;
    }
    
    private static void extractVariablesFromLabel(String label, Set<String> variables) {
        if (label.equals("true") || label.equals("t") || label.isEmpty()) {
            return;
        }
        
        // Handle OR expressions
        if (label.contains("|")) {
            String[] orParts = label.split("\\s*\\|\\s*");
            for (String part : orParts) {
                extractVariablesFromLabel(part, variables);
            }
            return;
        }
        
        // Handle AND expressions
        if (label.contains("&")) {
            String[] andParts = label.split("\\s*&\\s*");
            for (String part : andParts) {
                extractVariablesFromLabel(part, variables);
            }
            return;
        }
        
        // Handle single literal with possible negation
        String varName = label.replace("~", "").replace("!", "").trim();
        if (!varName.isEmpty() && !varName.equals("true") && !varName.equals("t")) {
            // Check if it's a valid variable name (alphanumeric and underscore)
            if (varName.matches("[a-zA-Z_][a-zA-Z0-9_]*")) {
                variables.add(varName);
            }
        }
    }
    
    static class Edge {
        int from;
        int to;
        String label;
        
        Edge(int from, int to, String label) {
            this.from = from;
            this.to = to;
            this.label = label;
        }
    }
    
    static class TransitionInfo {
        int destination;
        boolean isAccepting;
        
        TransitionInfo(int destination, boolean isAccepting) {
            this.destination = destination;
            this.isAccepting = isAccepting;
        }
        
        @Override
        public boolean equals(Object o) {
            if (this == o) return true;
            if (o == null || getClass() != o.getClass()) return false;
            TransitionInfo that = (TransitionInfo) o;
            return destination == that.destination && isAccepting == that.isAccepting;
        }
        
        @Override
        public int hashCode() {
            return Objects.hash(destination, isAccepting);
        }
        
        @Override
        public String toString() {
            return "->" + destination + (isAccepting ? "*" : "");
        }
    }
    
    public static void test() {
        System.out.println("=== Testing DOT to HOA Converter ===\n");
        
        // Test with single-character propositions
        String dot1 = """
            digraph MONA_DFA {
             rankdir = LR;
             center = true;
             size = "7.5,10.5";
             edge [fontname = Courier];
             node [height = .5, width = .5];
             node [shape = doublecircle]; 1;
             node [shape = circle]; 2 3;
             init [shape = plaintext, label = ""];
             init -> 1;
             1 -> 1 [label="~a"];
             1 -> 2 [label="a"];
             2 -> 3 [label="~b"];
             2 -> 1 [label="b & ~a"];
             2 -> 2 [label="a & b"];
             3 -> 3 [label="true"];
            }
            """;
        
        System.out.println("Test 1 - Single-character propositions:");
        System.out.println(convertDOTToHOA(dot1));
        System.out.println();
        
        // Test with multi-character propositions
        String dot2 = """
            digraph MONA_DFA {
             rankdir = LR;
             center = true;
             size = "7.5,10.5";
             edge [fontname = Courier];
             node [height = .5, width = .5];
             node [shape = doublecircle]; 4;
             node [shape = circle]; 1 2 3;
             init [shape = plaintext, label = ""];
             init -> 1;
             1 -> 2 [label="true"];
             2 -> 3 [label="~p0"];
             2 -> 4 [label="p0"];
             3 -> 3 [label="true"];
             4 -> 4 [label="true"];
            }
            """;
        
        System.out.println("Test 2 - Multi-character propositions (p0):");
        System.out.println(convertDOTToHOA(dot2));
        System.out.println();
        
        // Test with multiple multi-character propositions
        String dot3 = """
            digraph MONA_DFA {
             rankdir = LR;
             center = true;
             size = "7.5,10.5";
             edge [fontname = Courier];
             node [height = .5, width = .5];
             node [shape = doublecircle]; 3;
             node [shape = circle]; 1 2;
             init [shape = plaintext, label = ""];
             init -> 1;
             1 -> 2 [label="p0 & ~p1"];
             1 -> 3 [label="~p0 & p1"];
             2 -> 2 [label="true"];
             3 -> 3 [label="true"];
            }
            """;
        
        System.out.println("Test 3 - Multiple multi-character propositions:");
        System.out.println(convertDOTToHOA(dot3));
    }
}
