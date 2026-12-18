package automata;

import java.util.*;
import java.util.regex.*;

public class HOACompleter {

    /**
     * Completes a HOA automaton by adding missing transitions to a sink state
     */
    public static String completeHoaAutomaton(String hoaContent) {
        StringBuilder completed = new StringBuilder();
        String[] lines = hoaContent.split("\n");

        // Parse basic information
        int numAPs = 1; // default
        int numStates = 0;
        int startState = 0;
        List<String> aps = new ArrayList<>();
        Map<Integer, List<String>> stateTransitions = new HashMap<>();
        Set<Integer> states = new HashSet<>();

        // First pass: collect information
        boolean inBody = false;
        int currentState = -1;

        for (String line : lines) {
            line = line.trim();

            if (line.startsWith("AP:")) {
                // Parse AP count
                String[] parts = line.split(" ");
                numAPs = Integer.parseInt(parts[1]);
                // Extract AP names
                for (int i = 2; i < parts.length; i++) {
                    if (parts[i].startsWith("\"")) {
                        aps.add(parts[i].replace("\"", ""));
                    }
                }
            }
            else if (line.startsWith("States:")) {
                numStates = Integer.parseInt(line.split(" ")[1]);
            }
            else if (line.startsWith("Start:")) {
                startState = Integer.parseInt(line.split(" ")[1]);
            }
            else if (line.equals("--BODY--")) {
                inBody = true;
            }
            else if (line.equals("--END--")) {
                inBody = false;
            }
            else if (inBody && line.startsWith("State:")) {
                currentState = Integer.parseInt(line.split(" ")[1]);
                states.add(currentState);
                stateTransitions.put(currentState, new ArrayList<>());
            }
            else if (inBody && !line.isEmpty() && currentState != -1) {
                stateTransitions.get(currentState).add(line);
            }
        }

        // Find max state number to create new sink state
        int maxState = states.stream().max(Integer::compareTo).orElse(0);
        int sinkState = maxState + 1;
        numStates = Math.max(numStates, sinkState + 1);

        // Second pass: build completed automaton
        inBody = false;
        currentState = -1;
        boolean statesLineUpdated = false;
        boolean bodyProcessed = false;

        for (String line : lines) {
            if (line.startsWith("States:")) {
                completed.append("States: ").append(numStates).append("\n");
                statesLineUpdated = true;
            }
            else if (line.contains("properties:") && line.contains("colored")) {
                // Remove the colored property but keep the rest
                String cleaned = line.replace("colored", "").replaceAll(" +", " ").trim();
                completed.append(cleaned).append("\n");
            }
            else if (line.equals("--BODY--")) {
                completed.append(line).append("\n");
                inBody = true;
                // Process body transitions
                for (int state : states) {
                    completed.append("State: ").append(state).append("\n");
                    List<String> transitions = stateTransitions.get(state);

                    // Parse all conditions and find missing ones
                    Set<BitSet> coveredBitSets = new HashSet<>();
                    for (String trans : transitions) {
                        String condition = extractCondition(trans);
                        Set<BitSet> conditionBitSets = parseCondition(condition, numAPs);
                        coveredBitSets.addAll(conditionBitSets);
                        completed.append(trans).append("\n");
                    }

                    // Add missing transitions to sink
                    Set<BitSet> missingBitSets = findMissingBitSets(coveredBitSets, numAPs);
                    if (!missingBitSets.isEmpty()) {
                        // Group missing bitsets into minimal conditions
                        List<String> missingConditions = minimizeConditions(missingBitSets, numAPs);
                        for (String missingCond : missingConditions) {
                            completed.append("[").append(missingCond).append("] ").append(sinkState).append(" {}\n");
                        }
                    }
                }

                // Add the sink state itself
                completed.append("State: ").append(sinkState).append("\n");
                // Sink state transitions: all go back to sink
                completed.append("[t] ").append(sinkState).append(" {}\n");
                bodyProcessed = true;
            }
            else if (line.equals("--END--")) {
                if (!bodyProcessed) {
                    // If we never processed the body, do it now
                    completed.append("--BODY--\n");
                    for (int state : states) {
                        completed.append("State: ").append(state).append("\n");
                        List<String> transitions = stateTransitions.get(state);
                        Set<BitSet> coveredBitSets = new HashSet<>();

                        for (String trans : transitions) {
                            String condition = extractCondition(trans);
                            Set<BitSet> conditionBitSets = parseCondition(condition, numAPs);
                            coveredBitSets.addAll(conditionBitSets);
                            completed.append(trans).append("\n");
                        }

                        Set<BitSet> missingBitSets = findMissingBitSets(coveredBitSets, numAPs);
                        if (!missingBitSets.isEmpty()) {
                            List<String> missingConditions = minimizeConditions(missingBitSets, numAPs);
                            for (String missingCond : missingConditions) {
                                completed.append("[").append(missingCond).append("] ").append(sinkState).append(" {}\n");
                            }
                        }
                    }

                    completed.append("State: ").append(sinkState).append("\n");
                    completed.append("[t] ").append(sinkState).append(" {}\n");
                }
                completed.append(line).append("\n");
                inBody = false;
            }
            else if (inBody && line.startsWith("State:")) {
                // Skip - we already processed states
                currentState = Integer.parseInt(line.split(" ")[1]);
            }
            else if (inBody && !line.isEmpty() && currentState != -1) {
                // Skip - we already processed transitions
            }
            else {
                completed.append(line).append("\n");
            }
        }

        // If we never found a States line, add it
        if (!statesLineUpdated) {
            String result = completed.toString();
            completed = new StringBuilder();
            boolean added = false;
            for (String line : result.split("\n")) {
                if (line.startsWith("AP:") && !added) {
                    completed.append("States: ").append(numStates).append("\n");
                    added = true;
                }
                completed.append(line).append("\n");
            }
            if (!added) {
                completed.insert(0, "States: " + numStates + "\n");
            }
        }

        return completed.toString();
    }

    /**
     * Parses a HOA condition into the set of bitsets it represents
     */
    private static Set<BitSet> parseCondition(String condition, int numAPs) {
        Set<BitSet> bitSets = new HashSet<>();

        if (condition.equals("t")) {
            // "t" covers all possible combinations
            for (int i = 0; i < (1 << numAPs); i++) {
                BitSet bs = new BitSet(numAPs);
                for (int j = 0; j < numAPs; j++) {
                    if (((i >> j) & 1) == 1) {
                        bs.set(j);
                    }
                }
                bitSets.add(bs);
            }
            return bitSets;
        }

        // Parse complex conditions using recursive descent
        try {
            ConditionNode root = parseConditionNode(condition, numAPs);
            bitSets = root.evaluate();
        } catch (Exception e) {
            // Fallback: if parsing fails, assume it covers everything
            for (int i = 0; i < (1 << numAPs); i++) {
                BitSet bs = new BitSet(numAPs);
                for (int j = 0; j < numAPs; j++) {
                    if (((i >> j) & 1) == 1) {
                        bs.set(j);
                    }
                }
                bitSets.add(bs);
            }
        }

        return bitSets;
    }

    /**
     * Recursive descent parser for HOA conditions
     */
    private static ConditionNode parseConditionNode(String expr, int numAPs) {
        expr = expr.trim();

        // Handle parentheses
        if (expr.startsWith("(") && expr.endsWith(")")) {
            return parseConditionNode(expr.substring(1, expr.length() - 1), numAPs);
        }

        // Split by top-level OR operators (lowest precedence)
        String[] orParts = splitByOperator(expr, "|");
        if (orParts.length > 1) {
            OrNode orNode = new OrNode();
            for (String part : orParts) {
                orNode.addChild(parseConditionNode(part, numAPs));
            }
            return orNode;
        }

        // Split by top-level AND operators
        String[] andParts = splitByOperator(expr, "&");
        if (andParts.length > 1) {
            AndNode andNode = new AndNode();
            for (String part : andParts) {
                andNode.addChild(parseConditionNode(part, numAPs));
            }
            return andNode;
        }

        // Handle atomic expressions (AP indices with optional negation)
        if (expr.startsWith("!")) {
            String apStr = expr.substring(1);
            try {
                int apIndex = Integer.parseInt(apStr);
                return new NotNode(new APNode(apIndex, numAPs));
            } catch (NumberFormatException e) {
                // Not a simple AP index, treat as unknown
                return new TrueNode(numAPs);
            }
        } else {
            try {
                int apIndex = Integer.parseInt(expr);
                return new APNode(apIndex, numAPs);
            } catch (NumberFormatException e) {
                // Not a simple AP index, treat as unknown
                return new TrueNode(numAPs);
            }
        }
    }

    private static String[] splitByOperator(String expr, String operator) {
        List<String> parts = new ArrayList<>();
        int depth = 0;
        int start = 0;

        for (int i = 0; i < expr.length(); i++) {
            char c = expr.charAt(i);
            if (c == '(') depth++;
            else if (c == ')') depth--;
            else if (depth == 0 && i + operator.length() <= expr.length()) {
                if (expr.substring(i, i + operator.length()).equals(operator)) {
                    parts.add(expr.substring(start, i));
                    start = i + operator.length();
                    i += operator.length() - 1;
                }
            }
        }

        if (start <= expr.length()) {
            parts.add(expr.substring(start));
        }

        return parts.toArray(new String[0]);
    }

    /**
     * Finds the bitsets not covered by any condition
     */
    private static Set<BitSet> findMissingBitSets(Set<BitSet> covered, int numAPs) {
        Set<BitSet> missing = new HashSet<>();
        int totalCombinations = 1 << numAPs;

        for (int i = 0; i < totalCombinations; i++) {
            BitSet bs = new BitSet(numAPs);
            for (int j = 0; j < numAPs; j++) {
                if (((i >> j) & 1) == 1) {
                    bs.set(j);
                }
            }
            if (!covered.contains(bs)) {
                missing.add(bs);
            }
        }

        return missing;
    }

    /**
     * Groups bitsets into minimal HOA conditions
     */
    private static List<String> minimizeConditions(Set<BitSet> bitSets, int numAPs) {
        if (bitSets.isEmpty()) {
            return new ArrayList<>();
        }

        // If all combinations are missing, just use "t"
        if (bitSets.size() == (1 << numAPs)) {
            return Arrays.asList("t");
        }

        // Try to group bitsets into minimal expressions
        List<String> conditions = new ArrayList<>();
        Set<BitSet> remaining = new HashSet<>(bitSets);

        while (!remaining.isEmpty()) {
            BitSet current = remaining.iterator().next();
            remaining.remove(current);

            // Try to find the largest group that can be expressed as a simple condition
            String bestCondition = bitsetToCondition(current, numAPs);
            Set<BitSet> coveredByBest = parseCondition(bestCondition, numAPs);

            // Remove all bitsets covered by this condition
            Set<BitSet> toRemove = new HashSet<>();
            for (BitSet bs : remaining) {
                if (coveredByBest.contains(bs)) {
                    toRemove.add(bs);
                }
            }
            remaining.removeAll(toRemove);

            conditions.add(bestCondition);
        }

        return conditions;
    }

    private static String bitsetToCondition(BitSet bs, int numAPs) {
        if (bs.isEmpty()) {
            // All APs are false
            StringBuilder cond = new StringBuilder();
            for (int i = 0; i < numAPs; i++) {
                if (i > 0) cond.append("&");
                cond.append("!").append(i);
            }
            return cond.toString();
        }

        StringBuilder cond = new StringBuilder();
        for (int i = 0; i < numAPs; i++) {
            if (cond.length() > 0) {
                cond.append("&");
            }
            if (bs.get(i)) {
                cond.append(i);
            } else {
                cond.append("!").append(i);
            }
        }
        return cond.toString();
    }

    private static String extractCondition(String transition) {
        if (transition.startsWith("[")) {
            int endBracket = transition.indexOf("]");
            if (endBracket != -1) {
                return transition.substring(1, endBracket);
            }
        }
        return transition;
    }

    // Abstract syntax tree nodes for condition parsing
    private abstract static class ConditionNode {
        abstract Set<BitSet> evaluate();
    }

    private static class APNode extends ConditionNode {
        private final int apIndex;
        private final int numAPs;

        APNode(int apIndex, int numAPs) {
            this.apIndex = apIndex;
            this.numAPs = numAPs;
        }

        Set<BitSet> evaluate() {
            Set<BitSet> result = new HashSet<>();
            for (int i = 0; i < (1 << numAPs); i++) {
                if (((i >> apIndex) & 1) == 1) {
                    BitSet bs = new BitSet(numAPs);
                    for (int j = 0; j < numAPs; j++) {
                        if (((i >> j) & 1) == 1) {
                            bs.set(j);
                        }
                    }
                    result.add(bs);
                }
            }
            return result;
        }
    }

    private static class NotNode extends ConditionNode {
        private final ConditionNode child;

        NotNode(ConditionNode child) {
            this.child = child;
        }

        Set<BitSet> evaluate() {
            Set<BitSet> childSets = child.evaluate();
            Set<BitSet> result = new HashSet<>();
            int numAPs = childSets.iterator().next().size();

            for (int i = 0; i < (1 << numAPs); i++) {
                BitSet bs = new BitSet(numAPs);
                for (int j = 0; j < numAPs; j++) {
                    if (((i >> j) & 1) == 1) {
                        bs.set(j);
                    }
                }
                if (!childSets.contains(bs)) {
                    result.add(bs);
                }
            }
            return result;
        }
    }

    private static class AndNode extends ConditionNode {
        private final List<ConditionNode> children = new ArrayList<>();

        void addChild(ConditionNode child) {
            children.add(child);
        }

        Set<BitSet> evaluate() {
            if (children.isEmpty()) return new HashSet<>();

            Set<BitSet> result = children.get(0).evaluate();
            for (int i = 1; i < children.size(); i++) {
                Set<BitSet> current = children.get(i).evaluate();
                result.retainAll(current);
            }
            return result;
        }
    }

    private static class OrNode extends ConditionNode {
        private final List<ConditionNode> children = new ArrayList<>();

        void addChild(ConditionNode child) {
            children.add(child);
        }

        Set<BitSet> evaluate() {
            Set<BitSet> result = new HashSet<>();
            for (ConditionNode child : children) {
                result.addAll(child.evaluate());
            }
            return result;
        }
    }

    private static class TrueNode extends ConditionNode {
        private final int numAPs;

        TrueNode(int numAPs) {
            this.numAPs = numAPs;
        }

        Set<BitSet> evaluate() {
            Set<BitSet> result = new HashSet<>();
            for (int i = 0; i < (1 << numAPs); i++) {
                BitSet bs = new BitSet(numAPs);
                for (int j = 0; j < numAPs; j++) {
                    if (((i >> j) & 1) == 1) {
                        bs.set(j);
                    }
                }
                result.add(bs);
            }
            return result;
        }
    }
}