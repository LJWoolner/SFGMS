#!/usr/bin/env python3
import os
import subprocess
import logging
import argparse
import time
from pathlib import Path
from typing import List, Optional, Tuple

class ProbabilisticIMS:
    def __init__(
        self,
        domain_file: str,
        ltlf_file: str,
        num_goals: Optional[int] = None,
        prism_lib_path: str = 'prism/lib',
        prism_classpath: str = 'out/production/prism:prism/lib/*',
        working_dir: str = 'ims_data',
        max_memory: str = '12g'
    ):
        self.domain_file = Path(domain_file)
        self.ltlf_file = Path(ltlf_file)
        self.num_goals = num_goals
        self.prism_lib_path = prism_lib_path
        self.prism_classpath = prism_classpath
        self.ims_dir = Path(working_dir)
        self.max_memory = max_memory
        
        # Validate input files
        if not self.domain_file.exists():
            raise FileNotFoundError(f"Domain file not found: {self.domain_file}")
        if not self.ltlf_file.exists():
            raise FileNotFoundError(f"LTLf file not found: {self.ltlf_file}")

        self.ims_dir.mkdir(exist_ok=True)
        self.logger = logging.getLogger(__name__)

        # Initialize state
        self.all_intentions: List[str] = []  # Store all loaded goals
        self.intentions: List[str] = []      # Store only realizable goals
        self.realizable_indices: List[int] = []
        self.total_model_construction_time = 0.0
        self.total_model_checking_time = 0.0

    def load_goals(self) -> None:
        """Load LTLf goals from file (without checking realizability)."""
        # Read formulas directly from file (one per line)
        with open(self.ltlf_file, 'r') as f:
            self.all_intentions = [line.strip() for line in f if line.strip()]
        
        if not self.all_intentions:
            raise ValueError("No valid LTLf formulas found in input file")
        
        # Apply num_goals restriction if specified
        if self.num_goals is not None:
            self.all_intentions = self.all_intentions[:self.num_goals]
            self.logger.info(f"Loaded first {len(self.all_intentions)} goals from file (limited by -n {self.num_goals})")
        else:
            self.logger.info(f"Loaded all {len(self.all_intentions)} goals from file")

    def build_prism_command(self, goal_formulas: List[str]) -> List[str]:
        """Build PRISM command with conjuncted goals."""
        if not goal_formulas:
            # Empty goal set is trivially realizable, but we shouldn't call PRISM
            return []
        
        # Conjunct all goals with & and wrap in Pmax=? [ ... ] = 1
        conjuncted = ' & '.join([f'({formula})' for formula in goal_formulas])
        property_spec = f'Pmax=? [ {conjuncted} ] = 1'
        
        # Build the full command
        cmd = [
            'java',
            f'-Djava.library.path={self.prism_lib_path}',
            '-cp', self.prism_classpath,
            'prism.PrismCL',
            '-mtbdd',
            '-javamaxmem', self.max_memory,
            '-pathviaautomata',
            str(self.domain_file),
            '-pf', property_spec
        ]
        
        return cmd

    def extract_prism_info(self, output: str) -> Tuple[Optional[float], Optional[float], bool]:
        """Extract model construction time, model checking time, and result from PRISM output."""
        lines = output.split('\n')
        model_construction_time = None
        model_checking_time = None
        result = False
        
        # Search through all lines for relevant information
        for line in lines:
            line = line.strip()
            
            # Check for result
            if "Result:" in line:
                result = "true" in line.lower()
            
            # Check for model construction time
            if "Time for model construction:" in line:
                parts = line.split(':')
                if len(parts) >= 2:
                    time_part = parts[1].strip().split()[0]
                    try:
                        model_construction_time = float(time_part)
                    except ValueError:
                        pass
            
            # Check for model checking time
            if "Time for model checking:" in line:
                parts = line.split(':')
                if len(parts) >= 2:
                    time_part = parts[1].strip().split()[0]
                    try:
                        model_checking_time = float(time_part)
                    except ValueError:
                        pass
            
            # Also capture property satisfaction line
            if "Property satisfied" in line:
                self.logger.info(f"PRISM: {line}")
        
        return model_construction_time, model_checking_time, result

    def check_realizability_for_formulas(self, formulas: List[str], is_incremental: bool = False) -> Tuple[bool, Optional[float], Optional[float]]:
        """
        Check if the given set of formulas is realizable using PRISM.
        
        Returns:
            Tuple of (is_realizable, model_construction_time, model_checking_time)
        """
        # Empty formula set is trivially realizable
        if not formulas:
            return True, 0.0, 0.0
        
        try:
            # Build command
            cmd = self.build_prism_command(formulas)
            
            # Log the command (without showing the full property if it's too long)
            cmd_display = cmd.copy()
            for i, arg in enumerate(cmd_display):
                if arg == '-pf' and i+1 < len(cmd_display):
                    prop = cmd_display[i+1]
                    if len(prop) > 80:
                        cmd_display[i+1] = prop[:77] + "..."
            
            if not is_incremental:
                self.logger.info(f"Running PRISM command: {' '.join(cmd_display)}")
            
            # Run PRISM
            result = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                env={**os.environ, 'LD_LIBRARY_PATH': self.prism_lib_path}
            )
            
            # Get combined output
            output = result.stdout + result.stderr
            
            # Extract PRISM's timing information and result
            model_construction_time, model_checking_time, is_realizable = self.extract_prism_info(output)
            
            # Print PRISM's output summary
            if not is_incremental or is_realizable:
                output_lines = output.split('\n')
                print("\n--- PRISM Output Summary ---")
                printed_lines = 0
                for line in output_lines[-15:]:  # Look at last 15 lines
                    if line.strip():
                        print(line.strip())
                        printed_lines += 1
                        if printed_lines >= 10:  # Print about 10 relevant lines
                            break
                print("----------------------------")
            
            # Log timing information
            if model_construction_time:
                print(f"PRISM model construction time: {model_construction_time:.3f}s")
                self.logger.info(f"PRISM model construction time: {model_construction_time:.3f}s")
                self.total_model_construction_time += model_construction_time
            
            if model_checking_time:
                print(f"PRISM model checking time: {model_checking_time:.3f}s")
                self.logger.info(f"PRISM model checking time: {model_checking_time:.3f}s")
                self.total_model_checking_time += model_checking_time
            
            if is_realizable:
                self.logger.info("✓ Goal set is realizable")
            else:
                self.logger.info("✗ Goal set is not realizable")
                
            return is_realizable, model_construction_time, model_checking_time
            
        except subprocess.CalledProcessError as e:
            self.logger.error(f"PRISM failed with exit code {e.returncode}")
            self.logger.error(f"Stderr: {e.stderr}")
            return False, None, None
        except Exception as e:
            self.logger.error(f"Unexpected error during realizability check: {str(e)}")
            return False, None, None

    def check_realizability(self) -> List[int]:
        """
        Check which goals are realizable.
        
        Returns:
            List of indices of realizable goals
        """
        goals_to_check = self.all_intentions
        
        if not goals_to_check:
            self.logger.warning("No goals to check")
            return []
        
        print(f"\n--- Checking {len(goals_to_check)} goal(s) ---")
        
        # First try checking all goals together
        print(f"\n[Check 1] Testing all {len(goals_to_check)} goals together:")
        is_realizable, const_time, check_time = self.check_realizability_for_formulas(goals_to_check, is_incremental=False)
        
        if is_realizable:
            print(f"\n✓ All {len(goals_to_check)} goals are jointly realizable")
            return list(range(len(goals_to_check)))
        
        # If all goals together are not realizable, check incrementally
        print("\nFull goal set not realizable, checking incrementally...")
        realizable_indices = []
        
        for i, formula in enumerate(goals_to_check):
            # Check if formula is realizable with already realizable ones
            test_set = [goals_to_check[j] for j in realizable_indices] + [formula]
            
            formula_preview = formula[:50] + "..." if len(formula) > 50 else formula
            print(f"\n[Check {i+2}] Testing goals: indices {realizable_indices + [i]} (adding goal {i}: {formula_preview})")
            
            is_realizable, const_time, check_time = self.check_realizability_for_formulas(test_set, is_incremental=True)
            
            if is_realizable:
                realizable_indices.append(i)
                print(f"  ✓ Goal {i} added to realizable set")
            else:
                print(f"  ✗ Goal {i} not realizable with current set")
        
        return realizable_indices

    def filter_realizable_goals(self) -> None:
        """Filter self.all_intentions to keep only realizable goals based on self.realizable_indices."""
        if self.realizable_indices:
            self.intentions = [self.all_intentions[i] for i in self.realizable_indices]
        else:
            self.intentions = []
        
        self.logger.info(f"Filtered to {len(self.intentions)} realizable goals")

    def get_current_intentions(self) -> List[str]:
        """Get list of currently active intentions."""
        return self.intentions.copy()

    def get_current_intentions_as_strings(self) -> List[str]:
        """Get list of currently active intentions as strings."""
        return self.intentions.copy()
    
    def get_total_model_construction_time(self) -> float:
        """Get total PRISM model construction time across all checks."""
        return self.total_model_construction_time
    
    def get_total_model_checking_time(self) -> float:
        """Get total PRISM model checking time across all checks."""
        return self.total_model_checking_time


def main():
    # Set up argument parser
    parser = argparse.ArgumentParser(
        description="Run Probabilistic IMS with PRISM for LTLf goal realizability checking",
        epilog="Example: imspr.py coffee7.pm goals.ltlf -n 5"
    )
    
    parser.add_argument("domain_file", help="Path to the PRISM domain file (.pm)")
    parser.add_argument("ltlf_file", help="Path to the LTLf goal file (one formula per line)")
    parser.add_argument("-n", "--num-goals", type=int, default=None,
                       help="Number of goals to read from file (default: read all lines)")
    parser.add_argument("--prism-lib", default="prism/lib",
                       help="Path to PRISM library directory (default: prism/lib)")
    parser.add_argument("--prism-classpath", default="out/production/prism:prism/lib/*",
                       help="PRISM classpath (default: out/production/prism:prism/lib/*)")
    parser.add_argument("--max-memory", default="12g",
                       help="Maximum memory for Java (default: 12g)")
    parser.add_argument("--working-dir", default="ims_data",
                       help="Working directory for temporary files (default: ims_data)")
    parser.add_argument("--log-level", default="INFO",
                       choices=["DEBUG", "INFO", "WARNING", "ERROR", "CRITICAL"],
                       help="Set the logging level (default: INFO)")
    
    args = parser.parse_args()

    # Configure logging
    logging.basicConfig(
        level=args.log_level,
        format='%(asctime)s - %(name)s - %(levelname)s - %(message)s'
    )

    print("\n" + "="*60)
    print("Probabilistic IMS with PRISM")
    print("="*60)
    
    total_start_time = time.time()

    # Create IMS instance
    ims_init_start = time.time()
    ims = ProbabilisticIMS(
        domain_file=args.domain_file,
        ltlf_file=args.ltlf_file,
        num_goals=args.num_goals,
        prism_lib_path=args.prism_lib,
        prism_classpath=args.prism_classpath,
        working_dir=args.working_dir,
        max_memory=args.max_memory
    )
    ims_init_end = time.time()
    setup_time = ims_init_end - ims_init_start
    print(f"\n✓ IMS object created in {setup_time:.3f} seconds")
    
    # Load goals
    load_start = time.time()
    ims.load_goals()
    load_end = time.time()
    load_time = load_end - load_start
    print(f"✓ Goals loaded in {load_time:.3f} seconds")
    
    # Check realizability
    realizability_start = time.time()
    realizable_indices = ims.check_realizability()
    realizability_end = time.time()
    wallclock_realizability_time = realizability_end - realizability_start
    
    # Filter to keep only realizable goals
    ims.realizable_indices = realizable_indices
    ims.filter_realizable_goals()

    # Get results
    current_goals = ims.get_current_intentions_as_strings()
    total_construction_time = ims.get_total_model_construction_time()
    total_checking_time = ims.get_total_model_checking_time()
    
    print("\n" + "="*60)
    print("FINAL RESULTS")
    print("="*60)
    print(f"Total realizable goals: {len(current_goals)}")
    print(f"Realizable indices: {realizable_indices}")
    
    if current_goals:
        print("\nRealizable goals:")
        for i, goal in enumerate(current_goals):
            display_goal = goal[:77] + "..." if len(goal) > 80 else goal
            print(f"  {i}: {display_goal}")
    else:
        print("\n⚠ Warning: No realizable goals found!")
    
    # Print timing summary
    total_time = time.time() - total_start_time
    print("\n" + "="*60)
    print("TIMING SUMMARY")
    print("="*60)
    print(f"IMS object creation:                {setup_time:.3f}s")
    print(f"Goal file loading:                  {load_time:.3f}s")
    print(f"PRISM realizability checks (wall-clock): {wallclock_realizability_time:.3f}s")
    if total_construction_time > 0 or total_checking_time > 0:
        print(f"\nPRISM internal timings (summed across all checks):")
        if total_construction_time > 0:
            print(f"  - Model construction:           {total_construction_time:.3f}s")
        if total_checking_time > 0:
            print(f"  - Model checking:               {total_checking_time:.3f}s")
        if total_construction_time + total_checking_time > 0:
            print(f"  - Total PRISM work:             {total_construction_time + total_checking_time:.3f}s")
        print(f"\nOverhead (Python + PRISM parsing + disk I/O):")
        overhead = wallclock_realizability_time - (total_construction_time + total_checking_time)
        print(f"  - Overhead:                     {overhead:.3f}s")
    print(f"\nTotal execution time:                {total_time:.3f}s")
    print("="*60)


if __name__ == "__main__":
    main()
