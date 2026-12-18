import os
import subprocess
import shutil
import logging
import argparse
import time
from pathlib import Path
from typing import List, Optional
from LTLParse import * 

class IMS:
    def __init__(
        self,
        domain_file: str,
        problem_file: str,
        ltlf_file: str,
        ltlfond2fond_script: str,
        prp_script: str,
        dedup_script: str,
        working_dir: str = 'ims_data',
        use_paladinus: bool = False,
        use_pr2: bool = False,
        use_mynd: bool = False,  # New myND flag
        paladinus_path: Optional[str] = None,
        pr2_path: Optional[str] = None,
        mynd_path: Optional[str] = None  # New myND path
    ):
        self.domain_file = Path(domain_file)
        self.problem_file = Path(problem_file)
        self.ltlf_file = Path(ltlf_file)
        self.ltlfond2fond_script = Path(ltlfond2fond_script)
        self.prp_script = Path(prp_script)
        self.dedup_script = Path(dedup_script)
        self.ims_dir = Path(working_dir)
        self.use_paladinus = use_paladinus
        self.use_pr2 = use_pr2
        self.use_mynd = use_mynd  # Store myND flag
        
        # Set default paths if not specified
        self.paladinus_path = Path(paladinus_path) if paladinus_path else Path("../paladinus/paladinus")
        self.pr2_path = Path(pr2_path) if pr2_path else Path("../code/pr2/pr2")
        self.mynd_path = Path(mynd_path) if mynd_path else Path("../myND/src/main/java")  # Default myND path

        # Validate input files
        for f in [self.domain_file, self.problem_file, self.ltlf_file, 
                 self.ltlfond2fond_script, self.prp_script, self.dedup_script]:
            if not f.exists():
                raise FileNotFoundError(f"Input file not found: {f}")

        # Validate planner paths if specified
        if self.use_paladinus and not self.paladinus_path.exists():
            raise FileNotFoundError(f"Paladinus executable not found: {self.paladinus_path}")
        if self.use_pr2 and not self.pr2_path.exists():
            raise FileNotFoundError(f"PR2 executable not found: {self.pr2_path}")
        if self.use_mynd and not self.mynd_path.exists():
            raise FileNotFoundError(f"myND directory not found: {self.mynd_path}")

        self.ims_dir.mkdir(exist_ok=True)
        self.logger = logging.getLogger(__name__)
        self.ltlf_parser = LTLfParser()

        # Initialize state
        self.intentions: List[LTLfFormula] = []
        self.realizable_indices: List[int] = []
        self._load_initial_state()

    def _load_initial_state(self) -> None:
        """Load initial LTLf goals and check realizability."""
        try:
            # Parse LTLf formulas from file
            self.intentions = self.ltlf_parser.parse_file(self.ltlf_file)
            
            if not self.intentions:
                raise ValueError("No valid LTLf formulas found in input file")

            self.realizable_indices = self.check_realizability()
            self.intentions = [self.intentions[i] for i in self.realizable_indices]

        except Exception as e:
            self.logger.error(f"Failed to initialize IMS: {str(e)}")
            raise
    
    def write_ltl_file(self, formulas: List[LTLfFormula]) -> Path:
        """Create temporary LTL file with given formulas."""
        text = '&&'.join(f'({str(f)})' for f in formulas)
        path = self.ims_dir / "temp_goal.ltl"
        try:
            with open(path, 'w') as f:
                f.write(text)
            return path
        except IOError as e:
            self.logger.error(f"Failed to write LTL file: {str(e)}")
            raise

    def run_ltlfond2fond(self, goal_file: Path) -> None:
        """Run ltlfond2fond with proper working directory and output location"""
        # Get absolute paths
        abs_script = self.ltlfond2fond_script.resolve()
        abs_domain = self.domain_file.resolve()
        abs_problem = self.problem_file.resolve()
        abs_goal = goal_file.resolve()
        abs_ims_dir = self.ims_dir.resolve()

        # Prepare command - use absolute paths for inputs
        cmd = [
            "python3",
            str(abs_script),
            str(abs_domain),
            str(abs_problem),
            str(abs_goal)
        ]

        self.logger.info(f"Running ltlfond2fond: {' '.join(cmd)}")

        try:
            start1 = time.time()
            # Run from ltlfond2fond directory but redirect output
            result = subprocess.run(
                cmd,
                check=True,
                capture_output=True,
                text=True,
                cwd=str(abs_script.parent),  # Run from ltlfond2fond directory
                env={**os.environ, "OUTPUT_DIR": str(abs_ims_dir)}  # Pass output dir
            )
            end1 = time.time()
            print(f"[Encode] Time: {end1 - start1:.4f}s")

            # Verify outputs went to ims_dir
            expected_outputs = [
                abs_ims_dir / "compiled_domain.pddl",
                abs_ims_dir / "compiled_problem.pddl"
            ]
        
            possible_outputs = ["compiled_domain.pddl", "compiled_problem.pddl"]
            for filename in possible_outputs:
                found = list(abs_script.parent.glob(filename))
                if found:
                    dest = abs_ims_dir / filename
                    found[0].rename(dest)
        except subprocess.CalledProcessError as e:
            self.logger.error(
                f"ltlfond2fond failed (exit {e.returncode}):\n"
                f"Command: {e.cmd}\n"
                f"Stderr: {e.stderr}\n"
                f"Stdout: {e.stdout}"
            )
            raise

    def run_dedup(self) -> None:
        """Run dedup.py to clean the compiled domain file."""
        # Get absolute paths
        abs_script = self.dedup_script.resolve()
        abs_ims_dir = self.ims_dir.resolve()
        input_file = abs_ims_dir / "compiled_domain.pddl"
        output_file = abs_ims_dir / "compiled_domain_dedup.pddl"

        if not input_file.exists():
            raise FileNotFoundError(f"Input file not found: {input_file}")

        # Prepare command
        cmd = [
            "python3",
            str(abs_script),
            str(input_file),
            str(output_file)
        ]

        self.logger.info(f"Running dedup: {' '.join(cmd)}")

        try:
            start = time.time()
            result = subprocess.run(
                cmd,
                check=True,
                capture_output=True,
                text=True,
                cwd=str(abs_script.parent)
            )
            end = time.time()
            print(f"[Dedup] Time: {end - start:.4f}s")

            # Replace original with deduplicated version
            if output_file.exists():
                input_file.unlink()
                output_file.rename(input_file)
            else:
                raise FileNotFoundError(f"Dedup failed to create output file: {output_file}")

        except subprocess.CalledProcessError as e:
            self.logger.error(
                f"dedup failed (exit {e.returncode}):\n"
                f"Command: {e.cmd}\n"
                f"Stderr: {e.stderr}\n"
                f"Stdout: {e.stdout}"
            )
            raise
    
    def run_prp(self) -> bool:
        """Run PRP planner and return True if plan found."""
        try:
            # Get absolute paths
            abs_prp = self.prp_script.resolve()
            abs_domain = (self.ims_dir / "compiled_domain.pddl").resolve()
            abs_problem = (self.ims_dir / "compiled_problem.pddl").resolve()

            if not abs_domain.exists() or not abs_problem.exists():
                self.logger.error("Required input files not found for PRP")
                return False
    
            # Run PRP planner
            result = subprocess.run(
                [str(abs_prp), str(abs_domain), str(abs_problem)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                cwd=str(self.ims_dir.parent)
            )
    
            # Move expected PRP output files into ims_dir
            parent_dir = self.ims_dir.parent
            output_files = ["output", "output.sas", "plan_numbers_and_cost", "sas_plan"]
            for fname in output_files:
                src = parent_dir / fname
                dst = self.ims_dir / fname
                if src.exists():
                    src.rename(dst)
                    self.logger.debug(f"Moved {src.name} to ims_dir")
                else:
                    self.logger.debug(f"Expected output {src.name} not found in {parent_dir}")

            # Check for plan file in ims_dir after moving
            plan_file = self.ims_dir / "sas_plan"
            if plan_file.exists():
                self.logger.info("PRP found a plan")
                return True

            self.logger.info("PRP did not find a plan")
            return False

        except Exception as e:
            self.logger.error(f"PRP failed: {str(e)}")
            raise
    
    def run_mynd(self) -> bool:
        """Run myND planner and return True if plan found."""
        try:
            # Get absolute paths
            abs_mynd_dir = self.mynd_path.resolve()
            src_domain = (self.ims_dir / "compiled_domain.pddl").resolve()
            src_problem = (self.ims_dir / "compiled_problem.pddl").resolve()

            if not src_domain.exists() or not src_problem.exists():
                self.logger.error("Required input files not found for myND")
                return False

            # Copy domain and problem files to myND directory
            dst_domain = abs_mynd_dir / "compiled_domain.pddl"
            dst_problem = abs_mynd_dir / "compiled_problem.pddl"
            
            shutil.copy2(src_domain, dst_domain)
            shutil.copy2(src_problem, dst_problem)

            # Prepare myND command
            cmd = [
                "java", "-ea", "-Xmx4g", "mynd.MyNDPlanner",
                "-search", "LAOSTAR", "-t", "FOND", "-exportPlan", "output.txt",
                "compiled_domain.pddl", "compiled_problem.pddl"
            ]

            self.logger.info(f"Running myND: {' '.join(cmd)}")

            # Run myND from its directory
            result = subprocess.run(
                cmd,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                cwd=str(abs_mynd_dir)
            )

            # Move output files back to ims_dir
            output_files = ["output.txt", "compiled_domain.pddl", "compiled_problem.pddl", "output.sas"]
            for fname in output_files:
                src = abs_mynd_dir / fname
                dst = self.ims_dir / fname
                if src.exists():
                    shutil.move(src, dst)
                    self.logger.debug(f"Moved {fname} to ims_dir")
                else:
                    self.logger.debug(f"Expected output {fname} not found in {abs_mynd_dir}")

            # Check for output file
            output_file = self.ims_dir / "output.txt"
            if output_file.exists():
                self.logger.info("myND found a plan")
                return True

            self.logger.info("myND did not find a plan")
            return False

        except Exception as e:
            self.logger.error(f"myND failed: {str(e)}")
            return False
    
    def run_paladinus(self) -> bool:
        """Run Paladinus planner and return True if plan found."""
        try:
            # Get absolute paths
            abs_paladinus = self.paladinus_path.resolve()
            abs_domain = (self.ims_dir / "compiled_domain.pddl").resolve()
            abs_problem = (self.ims_dir / "compiled_problem.pddl").resolve()
            paladinus_dir = abs_paladinus.parent.resolve()

            if not abs_domain.exists() or not abs_problem.exists():
                self.logger.error("Required input files not found for Paladinus")
                return False

            # Run Paladinus planner with export policy flag
            result = subprocess.run(
                [str(abs_paladinus), str(abs_domain), str(abs_problem), "-exportPolicy", "policy.out"],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                cwd=str(paladinus_dir)
            )

            # Move output files to ims_dir
            output_files = ["policy.out", "output.sas"]
            for fname in output_files:
                src = paladinus_dir / fname
                dst = self.ims_dir / fname
                if src.exists():
                    src.rename(dst)
                    self.logger.debug(f"Moved {src.name} to ims_dir")
                else:
                    self.logger.debug(f"Expected output {src.name} not found in {paladinus_dir}")

            # Check for policy file in ims_dir after moving
            policy_file = self.ims_dir / "policy.out"
            if policy_file.exists():
                self.logger.info("Paladinus found a plan")
                return True

            self.logger.info("Paladinus did not find a plan")
            return False

        except Exception as e:
            self.logger.error(f"Paladinus failed: {str(e)}")
            raise
    
    def run_pr2(self) -> bool:
        """Run PR2 planner in Docker with automated command execution."""
        try:
            # Get paths
            src_domain = self.ims_dir / "compiled_domain.pddl"
            src_problem = self.ims_dir / "compiled_problem.pddl"
            pr2_dir = Path("../code/pr2").resolve()
            
            # Validate files and directories
            if not src_domain.exists() or not src_problem.exists():
                self.logger.error("PR2 input files not found in ims_dir")
                return False
            
            if not pr2_dir.exists():
                self.logger.error(f"PR2 directory not found at {pr2_dir}")
                return False

            # Step 1: Copy files to PR2 directory
            self.logger.info("Copying domain/problem files to PR2 directory...")
            dst_domain = pr2_dir / "compiled_domain.pddl"
            dst_problem = pr2_dir / "compiled_problem.pddl"
            
            shutil.copy2(src_domain, dst_domain)
            shutil.copy2(src_problem, dst_problem)
    
            # Step 2: Start Docker container in detached mode
            self.logger.info("Starting Docker container...")
            container_id = subprocess.run(
                [
                    "sudo", "docker", "run", "-d", "--rm",
                    "-v", f"{pr2_dir.resolve()}:/PROJECT",
                    "pr2", "tail", "-f", "/dev/null"
                ],
                stdout=subprocess.PIPE,
                text=True,
                check=True
            ).stdout.strip()
    
            try:
                # Step 3: Execute PR2 command in the container
                self.logger.info("Executing PR2 in container...")
                pr2_cmd = [
                    "sudo", "docker", "exec",
                    container_id,
                    "/bin/bash", "-c", 
                    "cd /PROJECT && ./pr2 --strong --disable-object-sampling compiled_domain.pddl compiled_problem.pddl"
                ]
                
                subprocess.run(pr2_cmd, check=True)
    
                # Step 4: Move results back to ims_dir
                self.logger.info("Moving results back to ims_dir...")
                result_files = [
                    "output.sas", "policy.out", "policy.fsap",
                    "compiled_domain.pddl", "compiled_problem.pddl"
                ]
                
                for fname in result_files:
                    src = pr2_dir / fname
                    if src.exists():
                        dst = self.ims_dir / fname
                        shutil.move(src, dst)
                        self.logger.debug(f"Moved {fname} to ims_dir")
    
                # Verify essential output
                if not (self.ims_dir / "policy.out").exists():
                    self.logger.error("PR2 did not generate policy.out")
                    return False
    
                self.logger.info("PR2 execution completed successfully")
                return True
    
            finally:
                # Step 5: Stop container (--rm will handle cleanup)
                self.logger.info("Stopping Docker container...")
                start_time = time.time()
    
                # Send SIGKILL for immediate termination (safe for PR2)
                subprocess.run(
                    ["sudo", "docker", "kill", container_id],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL
                )
    
                self.logger.debug(f"Container terminated in {time.time()-start_time:.2f}s")

        except subprocess.CalledProcessError as e:
            self.logger.error(f"PR2 execution failed: {e.stderr}")
            return False
        except Exception as e:
            self.logger.error(f"Unexpected error: {str(e)}")
            return False
    
    def run_planner(self) -> bool:
        """Run the appropriate planner based on configuration."""
        if self.use_paladinus:
            return self.run_paladinus()
        elif self.use_pr2:
            return self.run_pr2()
        elif self.use_mynd:  # Add myND to planner selection
            return self.run_mynd()
        else:
            return self.run_prp()
    
    def check_realizability(self) -> List[int]:
        """Returns indices of realizable formulas in the LTLf list."""
        
        # Full goal check first
        ltl_path = self.write_ltl_file(self.intentions)
        try:
            start1 = time.time()
            self.run_ltlfond2fond(ltl_path)
            end1 = time.time()
            print(f"[Encode] Time: {end1 - start1:.4f}s")
            
            # Run deduplication
            start_dedup = time.time()
            self.run_dedup()
            end_dedup = time.time()
            print(f"[Dedup] Time: {end_dedup - start_dedup:.4f}s")
            
            start2 = time.time()
            if self.run_planner():
                end2 = time.time()
                planner_name = "Paladinus" if self.use_paladinus else "PR2" if self.use_pr2 else "myND" if self.use_mynd else "PRP"
                print(f"[{planner_name}] Time: {end2 - start2:.4f}s")
                return list(range(len(self.intentions)))
            else:
                end2 = time.time()
                print(f"[STEP2] Time: {end2 - start2:.4f}s")
                return []
        except Exception:
            self.logger.warning("Full goal set not realizable, trying incrementally")

        # Incremental realization check
        realizable_indices = []
        for i in range(0, len(self.intentions)):
            try:
                candidate = [self.intentions[j] for j in realizable_indices] + [self.intentions[i]]
                ltl_path = self.write_ltl_file(candidate)
                self.run_ltlfond2fond(ltl_path)
                
                # Run deduplication for each incremental check
                self.run_dedup()
                
                if self.run_planner():
                    realizable_indices.append(i)
                    self.logger.info(f"Added formula {i} to realizable set")
                else:
                    self.logger.info(f"Formula {i} not realizable with current set")
            except Exception:
                self.logger.warning(f"Failed to check formula {i} for realizability")
                continue

        return realizable_indices

    def get_current_policy(self) -> Path:
        """Get path to current policy file."""
        if self.use_paladinus or self.use_pr2:
            return self.ims_dir / "policy.out"
        elif self.use_mynd:  # myND uses output.txt
            return self.ims_dir / "output.txt"
        return self.ims_dir / "sas_plan"

    def get_current_sas(self) -> Path:
        """Get path to current SAS+ domain file."""
        return self.ims_dir / "output.sas"

    def get_current_intentions(self) -> List[LTLfFormula]:
        """Get list of currently active intentions."""
        return self.intentions.copy()  # Return copy to prevent modification

    def get_current_intentions_as_strings(self) -> List[str]:
        """Get list of currently active intentions as strings."""
        return [str(f) for f in self.intentions]

    def cleanup(self) -> None:
        """Clean up working directory."""
        try:
            shutil.rmtree(self.ims_dir)
        except Exception as e:
            self.logger.warning(f"Failed to clean up working directory: {str(e)}")

    def update_intentions(self, new_ltlf_file: str) -> bool:
        """Update intentions with new LTLf formulas and check realizability."""
        try:
            new_file = Path(new_ltlf_file)
            if not new_file.exists():
                raise FileNotFoundError(f"LTLf file not found: {new_file}")
            
            # Parse new formulas
            new_intentions = self.ltlf_parser.parse_file(new_file)
            if not new_intentions:
                self.logger.warning("No valid formulas in new LTLf file")
                return False
            
            # Combine with existing intentions
            combined_intentions = self.intentions + new_intentions
            temp_ltl_path = self.ims_dir / "temp_combined_goal.ltl"
            
            # Write combined formulas
            with open(temp_ltl_path, 'w') as f:
                f.write('&&'.join(f'({str(f)})' for f in combined_intentions))
            
            # Check realizability
            self.intentions = combined_intentions
            self.realizable_indices = self.check_realizability()
            self.intentions = [self.intentions[i] for i in self.realizable_indices]
            
            return True
            
        except Exception as e:
            self.logger.error(f"Failed to update intentions: {str(e)}")
            return False


def main():
    # Set up argument parser
    parser = argparse.ArgumentParser(description="Run IMS with given domain, problem, and LTLf goal files")
    parser.add_argument("domain_file", help="Path to the domain PDDL file")
    parser.add_argument("problem_file", help="Path to the problem PDDL file")
    parser.add_argument("ltlf_file", help="Path to the LTLf goal file")
    parser.add_argument("--ltlfond2fond", default="../ltlfond2fond/convert-finite.py",
                      help="Path to ltlfond2fond script (default: ../ltlfond2fond/convert-finite.py)")
    parser.add_argument("--prp", default="src/prp",
                      help="Path to PRP script (default: src/prp)")
    parser.add_argument("--dedup", default="dedup2.py",
                      help="Path to deduplication script (default: dedup.py)")
    parser.add_argument("--log-level", default="INFO",
                      choices=["DEBUG", "INFO", "WARNING", "ERROR", "CRITICAL"],
                      help="Set the logging level (default: INFO)")
    
    # Planner selection flags
    planner_group = parser.add_mutually_exclusive_group()
    planner_group.add_argument("--paladinus", action='store_true', 
                             help="Use Paladinus planner (default: ../paladinus/paladinus)")
    planner_group.add_argument("--pr2", action='store_true', 
                             help="Use PR2 planner (default: ../code/pr2/pr2)")
    planner_group.add_argument("--mynd", action='store_true',  # New myND flag
                             help="Use myND planner (default: ../myND/src/main/java)")
    
    # Optional custom paths
    parser.add_argument("--paladinus-path", 
                       help="Custom path to Paladinus executable (overrides default)")
    parser.add_argument("--pr2-path", 
                       help="Custom path to PR2 executable (overrides default)")
    parser.add_argument("--mynd-path",  # New myND path argument
                       help="Custom path to myND directory (overrides default)")
    
    args = parser.parse_args()

    # Configure logging
    logging.basicConfig(
        level=args.log_level,
        format='%(asctime)s - %(name)s - %(levelname)s - %(message)s'
    )

    # Initialize timing dictionary
    timings = {}

    print("\n=== IMS Execution Timings ===")
    start_time = time.time()

    # Initialize IMS
    ims_init_start = time.time()
    ims = IMS(
        domain_file=args.domain_file,
        problem_file=args.problem_file,
        ltlf_file=args.ltlf_file,
        ltlfond2fond_script=args.ltlfond2fond,
        prp_script=args.prp,
        dedup_script=args.dedup,
        use_paladinus=args.paladinus,
        use_pr2=args.pr2,
        use_mynd=args.mynd,  # Pass myND flag
        paladinus_path=args.paladinus_path,
        pr2_path=args.pr2_path,
        mynd_path=args.mynd_path  # Pass myND path
    )
    ims_init_end = time.time()
    timings["IMS Initialization"] = ims_init_end - ims_init_start
    print(f"Initialization completed in {ims_init_end - ims_init_start:.2f} seconds")

    # Get realizable intentions
    intentions_start = time.time()
    current_goals = ims.get_current_intentions_as_strings()
    intentions_end = time.time()
    timings["Realizability Check"] = intentions_end - intentions_start
    print(f"Realizability check completed in {intentions_end - intentions_start:.2f} seconds")
    print("Current goals:", current_goals)

    # Get policy and SAS paths
    paths_start = time.time()
    policy_path = ims.get_current_policy()
    sas_path = ims.get_current_sas()
    paths_end = time.time()
    timings["Result Retrieval"] = paths_end - paths_start
    print(f"Result retrieval completed in {paths_end - paths_start:.2f} seconds")

    # Print final paths
    print("\n=== Results ===")
    print("Policy path:", policy_path)
    print("SAS path:", sas_path)

    # Print summary timings
    total_time = time.time() - start_time
    print("\n=== Timing Summary ===")
    for step, duration in timings.items():
        print(f"{step}: {duration:.2f} seconds ({duration/total_time*100:.1f}%)")
    print(f"Total execution time: {total_time:.2f} seconds")

if __name__ == "__main__":
    main()
