from typing import List, Set, Dict

class LTLfFormula:
    """Base class for all LTLf formulas"""
    def prog(self, w: set[str]) -> 'LTLfFormula':
        """Progress the formula given current state propositions"""
        raise NotImplementedError
    
    def final(self) -> bool:
        """Check if formula is satisfied on empty trace"""
        raise NotImplementedError
    
    def __str__(self) -> str:
        raise NotImplementedError
    
    def simplify(self) -> 'LTLfFormula':
        """Return a simplified version of the formula"""
        return self

class LTLfProposition(LTLfFormula):
    """Atomic proposition (e.g., 'on_table')"""
    def __init__(self, prop: str):
        self.prop = prop
    
    def prog(self, w: set[str]) -> LTLfFormula:
        return LTLfTrue() if self.prop in w else LTLfFalse()
    
    def final(self) -> bool:
        return False
    
    def __str__(self) -> str:
        return self.prop

class LTLfNegation(LTLfFormula):
    """Negation (¬φ)"""
    def __init__(self, formula: LTLfFormula):
        self.formula = formula
    
    def prog(self, w: set[str]) -> LTLfFormula:
        progressed = self.formula.prog(w)
        if isinstance(progressed, LTLfTrue):
            return LTLfFalse()
        elif isinstance(progressed, LTLfFalse):
            return LTLfTrue()
        return LTLfNegation(progressed)
    
    def final(self) -> bool:
        return not self.formula.final()
    
    def __str__(self) -> str:
        return f"(!({self.formula}))"

class LTLfNext(LTLfFormula):
    """Next (Xφ)"""
    def __init__(self, formula: LTLfFormula):
        self.formula = formula
    
    def prog(self, w: set[str]) -> LTLfFormula:
        return self.formula
    
    def final(self) -> bool:
        return False
    
    def __str__(self) -> str:
        return f"X({self.formula})"

class LTLfWeakNext(LTLfFormula):
    """Weak Next (WXφ)"""
    def __init__(self, formula: LTLfFormula):
        self.formula = formula
    
    def prog(self, w: set[str]) -> LTLfFormula:
        return self.formula
    
    def final(self) -> bool:
        return True
    
    def __str__(self) -> str:
        return f"WX({self.formula})"

class LTLfUntil(LTLfFormula):
    """Until (φ1 U φ2)"""
    def __init__(self, left: LTLfFormula, right: LTLfFormula):
        self.left = left
        self.right = right
    
    def prog(self, w: set[str]) -> LTLfFormula:
        return LTLfOr([
            self.right.prog(w),
            LTLfAnd([self.left.prog(w), self])
        ])
    
    def final(self) -> bool:
        return False
    
    def __str__(self) -> str:
        return f"(({self.left})U({self.right}))"

class LTLfEventually(LTLfFormula):
    def __init__(self, formula: LTLfFormula):
        self.formula = formula
    
    def prog(self, w: set[str]) -> LTLfFormula:
        inner_prog = self.formula.prog(w)
        if isinstance(inner_prog, LTLfTrue):
            return LTLfTrue()
        return LTLfOr([inner_prog, self]).simplify()
    
    def simplify(self) -> LTLfFormula:
        if isinstance(self.formula, LTLfFalse):
            return LTLfFalse()
        if isinstance(self.formula, LTLfEventually):
            return self.formula.simplify()
        return self

    def final(self) -> bool:
        return False
    
    def __str__(self) -> str:
        return f"F({self.formula})"


class LTLfAlways(LTLfFormula):
    def __init__(self, formula: LTLfFormula):
        self.formula = formula
    
    def prog(self, w: set[str]) -> LTLfFormula:
        inner_prog = self.formula.prog(w)
        if isinstance(inner_prog, LTLfTrue):
            return self
        return LTLfAnd([inner_prog, self]).simplify()
    
    def simplify(self) -> LTLfFormula:
        if isinstance(self.formula, LTLfTrue):
            return LTLfTrue()
        if isinstance(self.formula, LTLfAlways):
            return self.formula.simplify()
        return self

    def final(self) -> bool:
        return True
    
    def __str__(self) -> str:
        return f"G({self.formula})"


    
class LTLfAnd(LTLfFormula):
    def __init__(self, formulas: list[LTLfFormula]):
        self.formulas = formulas

    def prog(self, w: set[str]) -> LTLfFormula:
        return LTLfAnd([f.prog(w) for f in self.formulas]).simplify()

    def final(self) -> bool:
        return all(f.final() for f in self.formulas)

    def simplify(self) -> LTLfFormula:
        # Step 1: Flatten nested ANDs and simplify children
        flattened = []
        for f in self.formulas:
            simplified = f.simplify()
            if isinstance(simplified, LTLfFalse):
                return LTLfFalse()
            elif isinstance(simplified, LTLfTrue):
                continue
            elif isinstance(simplified, LTLfAnd):
                flattened.extend(simplified.formulas)
            else:
                flattened.append(simplified)

        # Step 2: Remove syntactic duplicates
        unique = []
        seen = set()
        for f in flattened:
            key = str(f)
            if key not in seen:
                seen.add(key)
                unique.append(f)

        # Step 3: Remove formulas that are strict supersets of others
        def is_superset(f1, f2):
            if isinstance(f1, LTLfAnd):
                return any(str(subf) == str(f2) for subf in f1.formulas)
            return False

        pruned = []
        for f in unique:
            # Keep f only if it's not already included in another
            if not any(is_superset(other, f) for other in unique if other != f):
                pruned.append(f)

        if not pruned:
            return LTLfTrue()
        if len(pruned) == 1:
            return pruned[0]
        return LTLfAnd(pruned)

    def __str__(self) -> str:
        if len(self.formulas) == 1:
            return str(self.formulas[0])
        return "&&".join(
            f"({str(f)})" if isinstance(f, (LTLfOr, LTLfUntil)) else str(f)
            for f in self.formulas
        )



class LTLfOr(LTLfFormula):
    def __init__(self, formulas: list[LTLfFormula]):
        self.formulas = formulas
    
    def prog(self, w: set[str]) -> LTLfFormula:
        return LTLfOr([f.prog(w) for f in self.formulas]).simplify()
    
    def final(self) -> bool:
        return any(f.final() for f in self.formulas)
    
    def simplify(self) -> LTLfFormula:
        flattened = []
        for f in self.formulas:
            fs = f.simplify()
            if isinstance(fs, LTLfTrue):
                return LTLfTrue()
            elif isinstance(fs, LTLfFalse):
                continue
            elif isinstance(fs, LTLfOr):
                flattened.extend(fs.formulas)
            else:
                flattened.append(fs)
        
        # Remove syntactic duplicates
        unique = []
        seen = set()
        for f in flattened:
            s = str(f)
            if s not in seen:
                seen.add(s)
                unique.append(f)

        if not unique:
            return LTLfFalse()
        if len(unique) == 1:
            return unique[0]
        return LTLfOr(unique)
    
    def __str__(self) -> str:
        if len(self.formulas) == 1:
            return str(self.formulas[0])
        return "||".join(
            f"({str(f)})" if isinstance(f, (LTLfAnd, LTLfUntil)) else str(f)
            for f in self.formulas
        )


class LTLfTrue(LTLfFormula):
    """Boolean true"""
    def prog(self, w: set[str]) -> LTLfFormula:
        return self
    
    def final(self) -> bool:
        return True
    
    def __str__(self) -> str:
        return "True"

class LTLfFalse(LTLfFormula):
    """Boolean false"""
    def prog(self, w: set[str]) -> LTLfFormula:
        return self
    
    def final(self) -> bool:
        return False
    
    def __str__(self) -> str:
        return "False"


import re
from typing import List, Set, Dict, Optional

class LTLfParser:
    """Complete LTLf formula parser with space preservation and line continuations"""
    
    def __init__(self):
        self.propositions: Set[str] = set()
        self.original_propositions: Dict[str, str] = {}
    
    def parse_file(self, filename: str) -> List[LTLfFormula]:
        """Parse a file containing LTLf formulas, one per line (with possible continuations)"""
        formulas = []
        current_formula = []
        
        with open(filename, 'r') as f:
            for line in f:
                line = line.strip()
                if not line or line.startswith('#'):
                    continue
                
                if line.endswith('\\'):
                    current_formula.append(line[:-1])
                    continue
                
                current_formula.append(line)
                full_formula = ' '.join(current_formula)
                current_formula = []
                
                try:
                    parsed = self._parse_formula(full_formula)
                    formulas.append(parsed)
                except Exception as e:
                    print(f"Error parsing formula: '{full_formula}'\nError: {str(e)}")
        
        if current_formula:
            print(f"Warning: Unfinished formula (ends with \\): {' '.join(current_formula)}")
        
        return formulas
    
    def _parse_formula(self, formula_str: str) -> LTLfFormula:
        """Parse a single formula string with space preservation"""
        # Handle line continuations
        formula_str = formula_str.replace('\\', ' ')
        
        # Protect propositions with spaces
        protected = []
        buffer = []
        in_prop = False
        
        for char in formula_str:
            if char.isalnum() or char in ['_', ' ']:
                buffer.append(char)
                in_prop = True
            else:
                if in_prop:
                    prop = ''.join(buffer)
                    if ' ' in prop:
                        protected.append(prop.replace(' ', '\x00'))
                        self.original_propositions[prop.replace(' ', '_')] = prop
                    else:
                        protected.append(prop)
                    buffer = []
                protected.append(char)
                in_prop = False
        
        if buffer:
            prop = ''.join(buffer)
            if ' ' in prop:
                protected.append(prop.replace(' ', '\x00'))
                self.original_propositions[prop.replace(' ', '_')] = prop
            else:
                protected.append(prop)
        
        protected_str = ''.join(protected)
        
        # Remove non-proposition whitespace
        protected_str = re.sub(r'(?<!\x00)\s+(?!\x00)', '', protected_str)
        
        # Restore spaces in propositions
        formula_str = protected_str.replace('\x00', ' ')
        
        return self._parse_expression(formula_str)
    
    def _parse_expression(self, s: str) -> LTLfFormula:
        """Recursively parse an LTLf expression with all operators"""
        s = s.strip()
        if s.lower() == 'true':
            return LTLfTrue()
        if s.lower() == 'false':
            return LTLfFalse()
    
        if s.startswith(('¬', '!')):
            inner = self._parse_expression(s[1:])
            if isinstance(inner, LTLfTrue):
                return LTLfFalse()  # ¬True → False
            if isinstance(inner, LTLfFalse):
                return LTLfTrue()   # ¬False → True
            return LTLfNegation(inner)
    
        # Implication (lowest precedence)
        if '->' in s:
            parts = self._split_outer(s, '->')
            if parts:
                left, right = parts
                return LTLfOr([
                    LTLfNegation(self._parse_expression(left)).simplify(),
                    self._parse_expression(right).simplify()
                ]).simplify()
    
        # Boolean OR (check multi-char first)
        for op in ['∨', '||', '|']:
            parts = self._split_outer(s, op)
            if parts:
                left, right = parts
                return LTLfOr([
                    self._parse_expression(left),
                    self._parse_expression(right)
                ])
    
        # Boolean AND (check multi-char first)
        for op in ['∧', '&&', '&']:
            parts = self._split_outer(s, op)
            if parts:
                left, right = parts
                return LTLfAnd([
                    self._parse_expression(left),
                    self._parse_expression(right)
                ])
    
        # Until operator - added this section to handle U like && and ||
        parts = self._split_outer(s, 'U')
        if parts:
            left, right = parts
            return LTLfUntil(
                self._parse_expression(left),
                self._parse_expression(right)
            )
    
        # Temporal operators (functional form)
        temporal_ops = {
            'X': LTLfNext,
            'F': LTLfEventually,
            'G': LTLfAlways,
        }
    
        for op, cls in temporal_ops.items():
            if s.startswith(op + '(') and s.endswith(')'):
                inner = s[len(op)+1:-1]
                return cls(self._parse_expression(inner))
    
        # Parentheses
        if s.startswith('(') and s.endswith(')'):
            return self._parse_expression(s[1:-1])
    
        # Atomic proposition
        if self._is_valid_proposition(s):
            normalized = s.replace(' ', '_')
            self.propositions.add(normalized)
            if normalized in self.original_propositions:
                return LTLfProposition(self.original_propositions[normalized])
            return LTLfProposition(s)
    
        raise ValueError(f"Could not parse expression: {s}")
    
    def _split_outer(self, s: str, op: str) -> Optional[tuple[str, str]]:
        """Split string on outermost occurrence of operator"""
        depth = 0
        op_len = len(op)
        
        for i in range(len(s) - op_len + 1):
            char = s[i]
            if char == '(':
                depth += 1
            elif char == ')':
                depth -= 1
            elif depth == 0 and s.startswith(op, i):
                # Check if complete operator match
                prev_ok = i == 0 or not s[i-1].isalnum()
                next_ok = (i + op_len == len(s)) or not s[i+op_len].isalnum()
                if prev_ok and next_ok:
                    left = s[:i].strip()
                    right = s[i+op_len:].strip()
                    return left, right
        
        return None
    
    def _is_valid_proposition(self, s: str) -> bool:
        """Check if string is a valid proposition (may contain spaces)"""
        return bool(re.fullmatch(r'[a-zA-Z0-9_ ]+', s))

# Example usage
if __name__ == "__main__":
    parser = LTLfParser()
    
    # Example .ltlf file content:
    # F(G(on_table_b1))
    # (has_coffee U delivered_package)
    # G(¬collision)
    
    formulas = parser.parse_file("./benchmarks/single-coffee/coffee_1B_1.ltlf")
    w = {"emptyhand"}
    
    print("Parsed formulas:")
    for i, formula in enumerate(formulas, 1):
        p1 = formula.prog(w)
        print(p1)  # G(F(emptyhand))

        # Second progression
        p2 = p1.prog(w)
        print(p2)  # G(F(emptyhand)) 

        # Now with w = {}
        w_empty = {"b"}
        p3 = p2.prog(w_empty)
        print(p3)  # F(emptyhand) ∧ G(F(emptyhand))

        p4 = p3.prog(w)
        print(p4) 
    
    print("\nPropositions used:")
    print(parser.propositions)
