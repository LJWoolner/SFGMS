//==============================================================================
//	
//	Copyright (c) 2002-
//	Authors:
//	* Dave Parker <david.parker@comlab.ox.ac.uk> (University of Oxford)
//	* Joachim Klein <klein@tcs.inf.tu-dresden.de> (TU Dresden)
//	
//------------------------------------------------------------------------------
//	
//	This file is part of PRISM.
//	
//	PRISM is free software; you can redistribute it and/or modify
//	it under the terms of the GNU General Public License as published by
//	the Free Software Foundation; either version 2 of the License, or
//	(at your option) any later version.
//	
//	PRISM is distributed in the hope that it will be useful,
//	but WITHOUT ANY WARRANTY; without even the implied warranty of
//	MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
//	GNU General Public License for more details.
//	
//	You should have received a copy of the GNU General Public License
//	along with PRISM; if not, write to the Free Software Foundation,
//	Inc., 59 Temple Place, Suite 330, Boston, MA  02111-1307  USA
//	
//==============================================================================

package automata;

import java.io.File;
import java.io.FileInputStream;
import java.io.FileWriter;
import java.io.IOException;
import java.io.InputStream;
import java.io.PrintStream;
import java.util.*;

import java.nio.file.Files;

import acceptance.*;
import jhoafparser.consumer.HOAIntermediateStoreAndManipulate;
import jhoafparser.parser.HOAFParser;
import jhoafparser.parser.generated.ParseException;
import jhoafparser.transformations.ToStateAcceptance;
import jltl2ba.APSet;
import jltl2ba.SimpleLTL;
import jltl2ba.LTLFragments;
import jltl2dstar.LTL2Rabin;
import parser.Values;
import parser.ast.Expression;
import prism.PrismComponent;
import prism.PrismException;
import prism.PrismNotSupportedException;
import prism.PrismSettings;

/**
 * Infrastructure for constructing deterministic automata for LTL formulas.
 */
public class LTL2DA extends PrismComponent
{

	public LTL2DA(PrismComponent parent) throws PrismException
	{
		super(parent);
	}

	/**
	 * Convert an LTL formula into a deterministic Rabin automaton.
	 * The LTL formula is represented as a PRISM Expression,
	 * in which atomic propositions are represented by ExpressionLabel objects.
	 * @param ltl the formula
	 * @param constantValues the values of constants, may be {@code null}
	 */
	@SuppressWarnings("unchecked")
	public DA<BitSet, AcceptanceRabin> convertLTLFormulaToDRA(Expression ltl, Values constantValues) throws PrismException
	{
		AcceptanceType[] allowedAcceptance = {
				AcceptanceType.BUCHI,
				AcceptanceType.RABIN,
		};
		DA<BitSet, ? extends AcceptanceOmega> da = convertLTLFormulaToDA(ltl, constantValues, allowedAcceptance);
		if (da.getAcceptance() instanceof AcceptanceBuchi) {
			((DA<BitSet, AcceptanceRabin>) da).setAcceptance(((AcceptanceBuchi) da.getAcceptance()).toRabin());
		}
		return (DA<BitSet, AcceptanceRabin>) da;
	}

	/**
	 * Convert an LTL formula into a deterministic automaton.
	 * The LTL formula is represented as a PRISM Expression,
	 * in which atomic propositions are represented by ExpressionLabel objects.
	 * @param ltl the formula
	 * @param constants the values of constants, may be {@code null}
	 * @param allowedAcceptance the AcceptanceTypes that are allowed to be returned
	 */
	public DA<BitSet, ? extends AcceptanceOmega> convertLTLFormulaToDA(Expression ltl, Values constants, AcceptanceType... allowedAcceptance)
			throws PrismException
	{
		DA<BitSet, ? extends AcceptanceOmega> result = null;

		boolean useExternal = useExternal();
		boolean containsTemporalBounds = Expression.containsTemporalTimeBounds(ltl);
		if (containsTemporalBounds) {
			useExternal = false;
		}

		if (!useExternal) {
			try {
				// checking the library first
				result = LTL2RabinLibrary.getDAforLTL(ltl, constants, allowedAcceptance);
				if (result != null) {
					getLog().println("Taking "+result.getAutomataType()+" from library...");
				}
			} catch (Exception e) {
				if (containsTemporalBounds) {
					// there is (currently) no other way to translate LTL with temporal bounds,
					// so treat an exception as a "real" one
					throw e;
				} else {
					// there is the possibility that we might be able to construct
					// an automaton below, just issue a warning
					getLog().println("Warning: Exception during attempt to construct DRA using the LTL2RabinLibrary:");
					getLog().println(" " + e.getMessage());
				}
			}
		}

		if (result == null) {
			if (!containsTemporalBounds) {
				if (useExternal) {
					result = convertLTLFormulaToDAWithExternalTool(ltl, constants, allowedAcceptance);
				} else {
					SimpleLTL simpleLTL = ltl.convertForJltl2ba();

					// don't use LTL2WDBA translation yet
					boolean allowLTL2WDBA = false;
					if (allowLTL2WDBA) {
						LTLFragments fragments = LTLFragments.analyse(simpleLTL);
						mainLog.println(fragments);

						if (fragments.isSyntacticGuarantee() && AcceptanceType.contains(allowedAcceptance, AcceptanceType.REACH)) {
							// a co-safety property
							mainLog.println("Generating DFA for co-safety property...");
							LTL2WDBA ltl2wdba = new LTL2WDBA(this);
							result = ltl2wdba.cosafeltl2dfa(simpleLTL);
						} else if (allowLTL2WDBA && fragments.isSyntacticObligation() && AcceptanceType.contains(allowedAcceptance, AcceptanceType.BUCHI)) {
							// an obligation property
							mainLog.println("Generating DBA for obligation property...");
							LTL2WDBA ltl2wdba = new LTL2WDBA(this);
							result = ltl2wdba.obligation2wdba(simpleLTL);
						}
					}
					if (result == null) {
						// use jltl2dstar LTL2DA
						result = LTL2Rabin.ltl2da(simpleLTL, allowedAcceptance);
					}
				}
			} else {
				throw new PrismNotSupportedException("Could not convert LTL formula to deterministic automaton, formula had time-bounds");
			}
		}

		if (result == null) {
			throw new PrismNotSupportedException("Could not convert LTL formula to deterministic automaton");
		}

		if (!getSettings().getBoolean(PrismSettings.PRISM_NO_DA_SIMPLIFY)) {
			result = DASimplifyAcceptance.simplifyAcceptance(this, result, allowedAcceptance);
		}

		return result;
	}

	public DA<BitSet, ? extends AcceptanceOmega> convertLTLFormulaToDAWithExternalTool(Expression ltl, Values constants, AcceptanceType... allowedAcceptance)
			throws PrismException
	{
		String ltl2daTool = getSettings().getString(PrismSettings.PRISM_LTL2DA_TOOL);

		SimpleLTL ltlFormula = ltl.convertForJltl2ba();

		// switch from the L0, L1, ... APs of PRISM to the
		// safer p0, p1, ... APs for the external tool
		SimpleLTL ltlFormulaSafeAP = ltlFormula.clone();
		ltlFormulaSafeAP.renameAP("L", "p");

		DA<BitSet, ? extends AcceptanceOmega> result = null;

		try {

			String syntax = getSettings().getString(PrismSettings.PRISM_LTL2DA_SYNTAX);
			if (syntax == null || syntax.isEmpty()) {
				throw new PrismException("No LTL syntax option provided");
			}
			String ltlOutput;
			switch (syntax) {
			case "LBT":
				ltlOutput = ltlFormulaSafeAP.toStringLBT();
				break;
			case "Spin":
				ltlOutput = ltlFormulaSafeAP.toStringSpin();
				break;
			case "Spot":
				ltlOutput = ltlFormulaSafeAP.toStringSpot();
				break;
			case "Rabinizer":
				ltlFormulaSafeAP = ltlFormulaSafeAP.toBasicOperators();
				ltlOutput = ltlFormulaSafeAP.toStringSpot();
				break;
			default:
				throw new PrismException("Unknown LTL syntax option \"" + syntax + "\"");
			}

			File ltl_file = File.createTempFile("prism-ltl-external-", ".ltl", null);
			File da_file = File.createTempFile("prism-ltl-external-", ".hoa", null);
			File tool_output = File.createTempFile("prism-ltl-external-", ".output", null);

			FileWriter ltlWriter = new FileWriter(ltl_file);
			ltlWriter.write(ltlOutput);
			ltlWriter.close();

			List<String> arguments = new ArrayList<String>();
			arguments.add(ltl2daTool);

			getLog().print("Calling external LTL->DA tool: ");
			for (String s : arguments) {
				getLog().print(" " + s);
			}
			getLog().println();

			getLog().print("LTL formula (in " + syntax + " syntax):  ");
			getLog().println(ltlOutput);

			arguments.add(ltl_file.getAbsolutePath());
			arguments.add(da_file.getAbsolutePath());

			ProcessBuilder builder = new ProcessBuilder(arguments);
			builder.redirectOutput(tool_output);
			builder.redirectErrorStream(true);

			// if we are running under the Nailgun environment, setup the
			// environment to include the environment variables of the Nailgun client
			prism.PrismNG.setupChildProcessEnvironment(builder);

			Process p = builder.start();
			p.getInputStream().close();

			int rv;
			while (true) {
				try {
					rv = p.waitFor();
					break;
				} catch (InterruptedException e) {
				}
			}
			if (rv != 0) {
				throw new PrismException("Call to external LTL->DA tool failed, return value = " + rv + ".\n"
						+ "To investigate, please consult the following files:" + "\n LTL formula:                     " + ltl_file.getAbsolutePath()
						+ "\n Automaton output:                " + da_file.getAbsolutePath() + "\n Tool output (stdout and stderr): "
						+ tool_output.getAbsolutePath() + "\n");
			}

			tool_output.delete();

			try {
				try {
					HOAF2DA consumerDA = new HOAF2DA();

					InputStream input = new FileInputStream(da_file);
					HOAFParser.parseHOA(input, consumerDA);
					result = consumerDA.getDA();
				} catch (HOAF2DA.TransitionBasedAcceptanceException e) {
					// try again, this time transforming to state acceptance
					getLog().println("Automaton with transition-based acceptance, automatically converting to state-based acceptance...");
					HOAF2DA consumerDA = new HOAF2DA();
					HOAIntermediateStoreAndManipulate consumerTransform = new HOAIntermediateStoreAndManipulate(consumerDA, new ToStateAcceptance());

					InputStream input = new FileInputStream(da_file);
					HOAFParser.parseHOA(input, consumerTransform);
					result = consumerDA.getDA();
				}

				if (result == null) {
					throw new PrismException("Could not construct DA");
				}
				checkAPs(ltlFormulaSafeAP, result.getAPList());

				// rename back from safe APs, i.e., p0, p1, ... to L0, L1, ...
				List<String> automatonAPList = result.getAPList();
				for (int i = 0; i < automatonAPList.size(); i++) {
					if (automatonAPList.get(i).startsWith("p")) {
						String renamed = "L" + automatonAPList.get(i).substring("p".length());
						automatonAPList.set(i, renamed);
					}
				}
			} catch (ParseException e) {
				throw new PrismException("Parse error: " + e.getMessage() + ".\n" + "To investigate, please consult the following files:\n"
						+ " LTL formula:        " + ltl_file.getAbsolutePath() + "\n Automaton output: " + da_file.getAbsolutePath() + "\n");
			} catch (PrismException e) {
				throw new PrismException(e.getMessage() + ".\n" + "To investigate, please consult the following files:" + "\n LTL formula: "
						+ ltl_file.getAbsolutePath() + "\n Automaton output: " + da_file.getAbsolutePath() + "\n");
			}

			da_file.delete();
			ltl_file.delete();
		} catch (IOException e) {
			throw new PrismException(e.getMessage());
		}

		if (!getSettings().getBoolean(PrismSettings.PRISM_NO_DA_SIMPLIFY)) {
			result = DASimplifyAcceptance.simplifyAcceptance(this, result, allowedAcceptance);
		}

		AcceptanceOmega acceptance = result.getAcceptance();
		if (AcceptanceType.contains(allowedAcceptance, acceptance.getType())) {
			return result;
		} else if (AcceptanceType.contains(allowedAcceptance, AcceptanceType.GENERIC)) {
			// The specific acceptance type is not allowed, but GENERIC is allowed
			//   -> transform to generic acceptance and switch acceptance condition
			DA.switchAcceptance(result, acceptance.toAcceptanceGeneric());
			return result;
		} else {
			throw new PrismException("The external LTL->DA tool returned an automaton with " + acceptance.getType()
					+ " acceptance, which is not yet supported for model checking this model / property");
		}
	}


    public DA<BitSet, ? extends AcceptanceOmega> convertLTLFformulaToDAWithExternalTool(Expression ltl, Values constants, AcceptanceType... allowedAcceptance)
            throws PrismException
    {

        SimpleLTL ltlFormula = ltl.convertForJltl2ba();

        // switch from the L0, L1, ... APs of PRISM to the
        // safer p0, p1, ... APs for the external tool
        SimpleLTL ltlFormulaSafeAP = ltlFormula.clone();
        ltlFormulaSafeAP.renameAP("L", "p");

        DA<java.util.BitSet, ? extends AcceptanceOmega> result = null;

        try {

            String ltlOutput;

            ltlOutput = ltlFormulaSafeAP.toStringSpot();


            File ltl_file = File.createTempFile("prism-ltl-external-", ".ltl", null);
            File da_file = File.createTempFile("prism-ltl-external-", ".hoa", null);
            File tool_output = File.createTempFile("prism-ltl-external-", ".output", null);

            FileWriter ltlWriter = new FileWriter(ltl_file);
            ltlWriter.write(ltlOutput);
            ltlWriter.close();

            List<String> arguments = new ArrayList<String>();
            arguments.add("ltlf2dfa");
            arguments.add("--hoaf=1");

            getLog().print("Calling external LTL->DA tool: ltlf2dfa");
            getLog().println(" with formula: " + ltlOutput);

            ProcessBuilder builder = new ProcessBuilder(arguments);
            // Use ProcessBuilder's built-in redirection instead of shell redirection
            builder.redirectInput(ltl_file);      // Input from temp LTL file
            builder.redirectOutput(da_file);      // Output to temp HOA file
            builder.redirectError(tool_output);   // Error to temp output file

            // if we are running under the Nailgun environment, setup the
            // environment to include the environment variables of the Nailgun client
            prism.PrismNG.setupChildProcessEnvironment(builder);

            Process p = builder.start();
            // No need to manually handle stdin when using redirectInput

            int rv;
            while (true) {
                try {
                    rv = p.waitFor();
                    break;
                } catch (InterruptedException e) {
                    // Restore interrupted state and throw
                    Thread.currentThread().interrupt();
                    throw new PrismException("Interrupted while waiting for external tool");
                }
            }
            if (rv != 0) {
                throw new PrismException("Call to external LTL->DA tool failed, return value = " + rv + ".\n"
                        + "To investigate, please consult the following files:" + "\n LTL formula:                     " + ltl_file.getAbsolutePath()
                        + "\n Automaton output:                " + da_file.getAbsolutePath() + "\n Tool output (stdout and stderr): "
                        + tool_output.getAbsolutePath() + "\n");
            }

            tool_output.delete();

            //String hoaContent = new String(Files.readAllBytes(da_file.toPath()));

// Complete the automaton if it's incomplete
            //String completedHoaContent = HOACompleter.completeHoaAutomaton(hoaContent);

// Write back the completed version
            //Files.write(da_file.toPath(), completedHoaContent.getBytes());

            try {
                try {
                    HOAF2DA consumerDA = new HOAF2DA();

                    InputStream input = new FileInputStream(da_file);
                    HOAFParser.parseHOA(input, consumerDA);
                    result = consumerDA.getDA();
                } catch (HOAF2DA.TransitionBasedAcceptanceException e) {
                    // try again, this time transforming to state acceptance
                    getLog().println("Automaton with transition-based acceptance, automatically converting to state-based acceptance...");
                    HOAF2DA consumerDA = new HOAF2DA();
                    HOAIntermediateStoreAndManipulate consumerTransform = new HOAIntermediateStoreAndManipulate(consumerDA, new ToStateAcceptance());

                    InputStream input = new FileInputStream(da_file);
                    HOAFParser.parseHOA(input, consumerTransform);
                    result = consumerDA.getDA();
                }

                if (result == null) {
                    throw new PrismException("Could not construct DA");
                }
                checkAPs(ltlFormulaSafeAP, result.getAPList());

                // rename back from safe APs, i.e., p0, p1, ... to L0, L1, ...
                List<String> automatonAPList = result.getAPList();
                for (int i = 0; i < automatonAPList.size(); i++) {
                    if (automatonAPList.get(i).startsWith("p")) {
                        String renamed = "L" + automatonAPList.get(i).substring("p".length());
                        automatonAPList.set(i, renamed);
                    }
                }
            } catch (ParseException e) {
                throw new PrismException("Parse error: " + e.getMessage() + ".\n" + "To investigate, please consult the following files:\n"
                        + " LTL formula:        " + ltl_file.getAbsolutePath() + "\n Automaton output: " + da_file.getAbsolutePath() + "\n");
            } catch (PrismException e) {
                throw new PrismException(e.getMessage() + ".\n" + "To investigate, please consult the following files:" + "\n LTL formula: "
                        + ltl_file.getAbsolutePath() + "\n Automaton output: " + da_file.getAbsolutePath() + "\n");
            }

            da_file.delete();
            ltl_file.delete();
        } catch (IOException e) {
            throw new PrismException(e.getMessage());
        }

        if (!getSettings().getBoolean(PrismSettings.PRISM_NO_DA_SIMPLIFY)) {
            result = DASimplifyAcceptance.simplifyAcceptance(this, result, allowedAcceptance);
        }

        AcceptanceOmega acceptance = result.getAcceptance();
        if (AcceptanceType.contains(allowedAcceptance, acceptance.getType())) {
            return result;
        } else if (AcceptanceType.contains(allowedAcceptance, AcceptanceType.GENERIC)) {
            // The specific acceptance type is not allowed, but GENERIC is allowed
            //   -> transform to generic acceptance and switch acceptance condition
            DA.switchAcceptance(result, acceptance.toAcceptanceGeneric());
            return result;
        } else {
            throw new PrismException("The external LTL->DA tool returned an automaton with " + acceptance.getType()
                    + " acceptance, which is not yet supported for model checking this model / property");
        }
    }



    public DA<BitSet, ? extends AcceptanceOmega> convertLTLFformulaToDAWithLTLf2DFA(Expression ltl, Values constants, AcceptanceType... allowedAcceptance)
            throws PrismException
    {
        // Use Python from virtual environment directly
        String pythonExecutable = "/myenv/bin/python";

        // Hardcoded paths
        String monaPath = "/home/lucas-woolner/mona_1.4-19.dev0_linux-amd64/bin";
        String converterPath = "/home/lucas-woolner";

        SimpleLTL ltlFormula = ltl.convertForJltl2ba();
        SimpleLTL ltlFormulaSafeAP = ltlFormula.clone();
        ltlFormulaSafeAP.renameAP("L", "p");

        DA<java.util.BitSet, ? extends AcceptanceOmega> result = null;

        try {
            String ltlOutput = ltlFormulaSafeAP.toStringSpot();

            getLog().print("Calling LTLf2DFA toolchain with formula: " + ltlOutput);

            // Create temporary files
            File ltlFile = File.createTempFile("prism-ltlf2dfa-", ".ltlf", null);
            File dotFile = File.createTempFile("prism-ltlf2dfa-", ".dot", null);
            File intermediateHoaFile = File.createTempFile("prism-ltlf2dfa-", ".hoa1", null);
            File finalHoaFile = File.createTempFile("prism-ltlf2dfa-", ".hoa2", null);
            File pythonOutput = File.createTempFile("prism-ltlf2dfa-", ".output", null);

            // Write LTL formula to file
            FileWriter ltlWriter = new FileWriter(ltlFile);
            ltlWriter.write(ltlOutput);
            ltlWriter.close();

            // Stage 1: Convert LTLf to DOT using Python LTLf2DFA
            // Create Python script
            File pythonScriptFile = File.createTempFile("prism-ltlf2dfa-", ".py", null);

            // Simple Python script - print(dfa) outputs DOT format directly
            String pythonScript =
                    "import sys\n" +
                            "import os\n" +
                            "\n" +
                            "# Debug info\n" +
                            "sys.stderr.write('Python executable: ' + sys.executable + '\\n')\n" +
                            "sys.stderr.write('Python version: ' + sys.version + '\\n')\n" +
                            "\n" +
                            "# Set MONA path\n" +
                            "os.environ['MONA_PATH'] = '" + monaPath + "'\n" +
                            "os.environ['PATH'] = os.environ['MONA_PATH'] + ':' + os.environ.get('PATH', '')\n" +
                            "\n" +
                            "try:\n" +
                            "    # Import LTLf2DFA\n" +
                            "    from ltlf2dfa.parser.ltlf import LTLfParser\n" +
                            "    sys.stderr.write('Successfully imported LTLf2DFA\\n')\n" +
                            "\n" +
                            "    # Read formula from file\n" +
                            "    with open('" + ltlFile.getAbsolutePath().replace("\\", "\\\\").replace("'", "\\'") + "', 'r') as f:\n" +
                            "        formula_str = f.read().strip()\n" +
                            "\n" +
                            "    sys.stderr.write('Converting formula: ' + formula_str + '\\n')\n" +
                            "\n" +
                            "    # Parse and convert to DFA\n" +
                            "    parser = LTLfParser()\n" +
                            "    formula = parser(formula_str)\n" +
                            "    sys.stderr.write('Parsed formula: ' + str(formula) + '\\n')\n" +
                            "\n" +
                            "    # Convert to DFA - print(dfa) outputs DOT format\n" +
                            "    dfa = formula.to_dfa()\n" +
                            "    sys.stderr.write('DFA created successfully\\n')\n" +
                            "\n" +
                            "    # Write DFA to file - print(dfa) gives DOT format\n" +
                            "    import io\n" +
                            "    from contextlib import redirect_stdout\n" +
                            "    \n" +
                            "    f = io.StringIO()\n" +
                            "    with redirect_stdout(f):\n" +
                            "        print(dfa)\n" +
                            "    dot_output = f.getvalue()\n" +
                            "    \n" +
                            "    # Write to file\n" +
                            "    with open('" + dotFile.getAbsolutePath().replace("\\", "\\\\").replace("'", "\\'") + "', 'w') as out_file:\n" +
                            "        out_file.write(dot_output)\n" +
                            "    \n" +
                            "    sys.stderr.write('Success! Wrote DOT file with ' + str(len(dot_output)) + ' characters\\n')\n" +
                            "    sys.exit(0)\n" +
                            "\n" +
                            "except Exception as e:\n" +
                            "    sys.stderr.write('Error: ' + str(e) + '\\n')\n" +
                            "    import traceback\n" +
                            "    traceback.print_exc(file=sys.stderr)\n" +
                            "    sys.exit(1)\n";

            FileWriter scriptWriter = new FileWriter(pythonScriptFile);
            scriptWriter.write(pythonScript);
            scriptWriter.close();

            // Run Python directly from virtual environment
            List<String> pythonArgs = new ArrayList<String>();
            pythonArgs.add(pythonExecutable);
            pythonArgs.add(pythonScriptFile.getAbsolutePath());

            ProcessBuilder pythonBuilder = new ProcessBuilder(pythonArgs);
            pythonBuilder.redirectError(pythonOutput);
            pythonBuilder.redirectOutput(pythonOutput);

            // Set MONA_PATH in environment
            Map<String, String> env = pythonBuilder.environment();
            env.put("MONA_PATH", monaPath);
            env.put("PATH", monaPath + ":" + env.get("PATH"));

            getLog().println("Running Python from: " + pythonExecutable);

            Process pythonProcess = pythonBuilder.start();
            int pythonRv = waitForProcess(pythonProcess);

            String pythonOutputText = readFileContent(pythonOutput);
            getLog().println("Python output:\n" + pythonOutputText);

            if (pythonRv != 0) {
                throw new PrismException("LTLf2DFA conversion failed. Return code: " + pythonRv +
                        "\nOutput:\n" + pythonOutputText);
            }

            if (!dotFile.exists() || dotFile.length() == 0) {
                throw new PrismException("DOT file was not generated.\nOutput:\n" + pythonOutputText);
            }

            // Read and log DOT file for debugging
            String dotContent = readFileContent(dotFile);
            getLog().println("✓ Successfully generated DOT file (" + dotFile.length() + " bytes)");
            getLog().println("DOT preview (first 200 chars):\n" +
                    (dotContent.length() > 400 ? dotContent.substring(0, 400) + "..." : dotContent));

            // Stage 2: Convert DOT to intermediate HOA using MonaToHOAConverter
            getLog().println("\n=== Stage 2: Converting DOT to HOA using MonaToHOAConverter ===");
            getLog().println("Input DOT file: " + dotFile.getAbsolutePath());
            getLog().println("Output HOA file: " + intermediateHoaFile.getAbsolutePath());

            List<String> dotToHoaArgs = new ArrayList<String>();
            dotToHoaArgs.add("java");
            dotToHoaArgs.add("-cp");
            dotToHoaArgs.add(converterPath);
            dotToHoaArgs.add("MonaToHOAConverter");
            dotToHoaArgs.add(dotFile.getAbsolutePath());
            dotToHoaArgs.add(intermediateHoaFile.getAbsolutePath());

            ProcessBuilder dotToHoaBuilder = new ProcessBuilder(dotToHoaArgs);
            File stage2Output = File.createTempFile("prism-ltlf2dfa-", ".stage2", null);
            dotToHoaBuilder.redirectError(stage2Output);
            dotToHoaBuilder.redirectOutput(stage2Output);

            Process dotToHoaProcess = dotToHoaBuilder.start();
            int stage2Rv = waitForProcess(dotToHoaProcess);

            String stage2OutputText = readFileContent(stage2Output);
            getLog().println("MonaToHOAConverter output:\n" + stage2OutputText);

            if (stage2Rv != 0) {
                throw new PrismException("MonaToHOAConverter failed. Return code: " + stage2Rv +
                        "\nOutput:\n" + stage2OutputText);
            }

            // Read and log intermediate HOA file (DFA from DOT)
            String intermediateHoaContent = readFileContent(intermediateHoaFile);
            getLog().println("✓ Successfully generated intermediate HOA file (DFA from DOT)");
            getLog().println("Intermediate HOA file size: " + intermediateHoaFile.length() + " bytes");
            getLog().println("\n=== Intermediate HOA (DFA from DOT) ===");
            getLog().println("File: " + intermediateHoaFile.getAbsolutePath());
            getLog().println("Content preview (first 500 chars):");
            if (intermediateHoaContent.length() > 500) {
                getLog().println(intermediateHoaContent.substring(0, 500) + "...");
                getLog().println("... [truncated, total " + intermediateHoaContent.length() + " chars]");
            } else {
                getLog().println(intermediateHoaContent);
            }
            getLog().println("=== End Intermediate HOA ===\n");

            // Stage 3: Convert finite automaton to Büchi using FiniteToBuchiConverter
            getLog().println("\n=== Stage 3: Converting to Büchi automaton using FiniteToBuchiConverter ===");
            getLog().println("Input HOA file: " + intermediateHoaFile.getAbsolutePath());
            getLog().println("Output HOA file: " + finalHoaFile.getAbsolutePath());

            List<String> buchiConverterArgs = new ArrayList<String>();
            buchiConverterArgs.add("java");
            buchiConverterArgs.add("-cp");
            buchiConverterArgs.add(converterPath);
            buchiConverterArgs.add("FiniteToBuchiConverter");
            buchiConverterArgs.add(intermediateHoaFile.getAbsolutePath());
            buchiConverterArgs.add(finalHoaFile.getAbsolutePath());

            ProcessBuilder buchiConverterBuilder = new ProcessBuilder(buchiConverterArgs);
            File stage3Output = File.createTempFile("prism-ltlf2dfa-", ".stage3", null);
            buchiConverterBuilder.redirectError(stage3Output);
            buchiConverterBuilder.redirectOutput(stage3Output);

            Process buchiConverterProcess = buchiConverterBuilder.start();
            int stage3Rv = waitForProcess(buchiConverterProcess);

            String stage3OutputText = readFileContent(stage3Output);
            getLog().println("FiniteToBuchiConverter output:\n" + stage3OutputText);

            if (stage3Rv != 0) {
                throw new PrismException("FiniteToBuchiConverter failed. Return code: " + stage3Rv +
                        "\nOutput:\n" + stage3OutputText);
            }

            // Read and log final HOA file (Büchi)
            String finalHoaContent = readFileContent(finalHoaFile);
            getLog().println("✓ Successfully generated final HOA file (Büchi)");
            getLog().println("Final HOA file size: " + finalHoaFile.length() + " bytes");
            getLog().println("\n=== Final HOA (Büchi) ===");
            getLog().println("File: " + finalHoaFile.getAbsolutePath());
            getLog().println("Content preview (first 500 chars):");
            if (finalHoaContent.length() > 500) {
                getLog().println(finalHoaContent.substring(0, 500) + "...");
                getLog().println("... [truncated, total " + finalHoaContent.length() + " chars]");
            } else {
                getLog().println(finalHoaContent);
            }
            getLog().println("=== End Final HOA ===\n");

            // Parse the final HOA file
            getLog().println("\n=== Stage 4: Parsing HOA file in PRISM ===");
            try {
                HOAF2DA consumerDA = new HOAF2DA();

                InputStream input = new FileInputStream(finalHoaFile);
                try {
                    HOAFParser.parseHOA(input, consumerDA);
                    result = consumerDA.getDA();

                    if (result == null) {
                        throw new PrismException("Could not construct DA from HOA output");
                    }

                    getLog().println("checkpoint");
                    checkAPs(ltlFormulaSafeAP, result.getAPList());

                    // Rename back from safe APs
                    List<String> automatonAPList = result.getAPList();
                    for (int i = 0; i < automatonAPList.size(); i++) {
                        if (automatonAPList.get(i).startsWith("p")) {
                            String renamed = "L" + automatonAPList.get(i).substring("p".length());
                            automatonAPList.set(i, renamed);
                        }
                    }

                    getLog().println("✓ Successfully parsed HOA file in PRISM");
                    getLog().println("  Number of states: " + result.size());
                    getLog().println("  APs: " + automatonAPList);
                    getLog().println("  Acceptance type: " + result.getAcceptance().getType());

                } catch (HOAF2DA.TransitionBasedAcceptanceException e) {
                    // try again, this time transforming to state acceptance
                    getLog().println("Automaton with transition-based acceptance, converting to state-based acceptance...");
                    HOAF2DA consumerDA2 = new HOAF2DA();
                    HOAIntermediateStoreAndManipulate consumerTransform = new HOAIntermediateStoreAndManipulate(consumerDA2, new ToStateAcceptance());

                    InputStream input2 = new FileInputStream(finalHoaFile);
                    try {
                        HOAFParser.parseHOA(input2, consumerTransform);
                    } catch (ParseException parseError2) {
                        throw new PrismException("Parse error in HOA file (after acceptance conversion): " + parseError2.getMessage());
                    }
                    result = consumerDA2.getDA();

                    if (result == null) {
                        throw new PrismException("Could not construct DA after acceptance conversion");
                    }

                    //checkAPs(ltlFormulaSafeAP, result.getAPList());

                    // Rename back from safe APs
                    List<String> automatonAPList = result.getAPList();
                    for (int i = 0; i < automatonAPList.size(); i++) {
                        if (automatonAPList.get(i).startsWith("p")) {
                            String renamed = "L" + automatonAPList.get(i).substring("p".length());
                            automatonAPList.set(i, renamed);
                        }
                    }

                    getLog().println("✓ Successfully parsed HOA file after acceptance conversion");
                    getLog().println("  Number of states: " + result.size());
                    getLog().println("  APs: " + automatonAPList);
                    getLog().println("  Acceptance type: " + result.getAcceptance().getType());
                } catch (ParseException parseError) {
                    throw new PrismException("Parse error in HOA file: " + parseError.getMessage() +
                            "\nFinal HOA content:\n" + finalHoaContent);
                }

            } catch (Exception e) {
                throw new PrismException("Error processing HOA file: " + e.getMessage() +
                        "\nFinal HOA content:\n" + finalHoaContent);
            }

            // Save intermediate files for debugging if needed
            boolean keepDebugFiles = false; // Set to true to keep files for debugging
            if (!keepDebugFiles) {
                // Cleanup temporary files
                pythonScriptFile.delete();
                ltlFile.delete();
                dotFile.delete();
                intermediateHoaFile.delete();
                finalHoaFile.delete();
                pythonOutput.delete();
                stage2Output.delete();
                stage3Output.delete();
            } else {
                getLog().println("\n=== Debug files preserved ===");
                getLog().println("LTL file: " + ltlFile.getAbsolutePath());
                getLog().println("DOT file: " + dotFile.getAbsolutePath());
                getLog().println("Intermediate HOA (DFA): " + intermediateHoaFile.getAbsolutePath());
                getLog().println("Final HOA (Büchi): " + finalHoaFile.getAbsolutePath());
                getLog().println("Python output: " + pythonOutput.getAbsolutePath());
                getLog().println("MonaToHOAConverter output: " + stage2Output.getAbsolutePath());
                getLog().println("FiniteToBuchiConverter output: " + stage3Output.getAbsolutePath());
            }

        } catch (IOException e) {
            throw new PrismException("I/O error in LTLf2DFA toolchain: " + e.getMessage());
        }

        if (!getSettings().getBoolean(PrismSettings.PRISM_NO_DA_SIMPLIFY)) {
            result = DASimplifyAcceptance.simplifyAcceptance(this, result, allowedAcceptance);
        }

        AcceptanceOmega acceptance = result.getAcceptance();
        if (AcceptanceType.contains(allowedAcceptance, acceptance.getType())) {
            return result;
        } else if (AcceptanceType.contains(allowedAcceptance, AcceptanceType.GENERIC)) {
            DA.switchAcceptance(result, acceptance.toAcceptanceGeneric());
            return result;
        } else {
            throw new PrismException("The LTLf2DFA toolchain returned an automaton with " + acceptance.getType()
                    + " acceptance, which is not yet supported for model checking this model / property");
        }
    }

    public DA<BitSet, ? extends AcceptanceOmega> convertLTLFformulaToDAWithLTLf2DFASymb(Expression ltl, Values constants, AcceptanceType... allowedAcceptance)
            throws PrismException
    {
        // Use Python from virtual environment directly
        String pythonExecutable = "/myenv/bin/python";

        // Hardcoded paths
        String monaPath = "/home/lucas-woolner/mona_1.4-19.dev0_linux-amd64/bin";
        String converterPath = "/home/lucas-woolner";

        SimpleLTL ltlFormula = ltl.convertForJltl2ba();
        SimpleLTL ltlFormulaSafeAP = ltlFormula.clone();

        // For symbolic engine, we need to map original APs to p0, p1, ... format (what LTLf2DFA expects)
        // First, get the original APs from the formula
        APSet originalAPSet = ltlFormulaSafeAP.getAPs();
        List<String> sortedAPs = new ArrayList<>();
        for (int i = 0; i < originalAPSet.size(); i++) {
            sortedAPs.add(originalAPSet.getAP(i));
        }
        Collections.sort(sortedAPs);

        // Create mapping from original AP name to pN (what LTLf2DFA parser accepts)
        Map<String, String> apToPn = new HashMap<>();
        Map<String, String> pnToOriginal = new HashMap<>();
        for (int i = 0; i < sortedAPs.size(); i++) {
            String originalAP = sortedAPs.get(i);
            String pnName = "p" + i;  // Use p0, p1, p2 for the toolchain
            apToPn.put(originalAP, pnName);
            pnToOriginal.put(pnName, originalAP);
        }

        getLog().println("AP mapping for symbolic engine (LTLf2DFA format):");
        for (Map.Entry<String, String> mapping : apToPn.entrySet()) {
            getLog().println("  " + mapping.getKey() + " -> " + mapping.getValue());
        }

        // Rename all APs in the formula to p0, p1, ... format for the toolchain
        for (Map.Entry<String, String> mapping : apToPn.entrySet()) {
            ltlFormulaSafeAP.renameAP(mapping.getKey(), mapping.getValue());
        }

        DA<java.util.BitSet, ? extends AcceptanceOmega> result = null;

        try {
            String ltlOutput = ltlFormulaSafeAP.toStringSpot();

            getLog().print("Calling LTLf2DFA toolchain with formula: " + ltlOutput);

            // Create temporary files
            File ltlFile = File.createTempFile("prism-ltlf2dfa-", ".ltlf", null);
            File dotFile = File.createTempFile("prism-ltlf2dfa-", ".dot", null);
            File intermediateHoaFile = File.createTempFile("prism-ltlf2dfa-", ".hoa1", null);
            File finalHoaFile = File.createTempFile("prism-ltlf2dfa-", ".hoa2", null);
            File pythonOutput = File.createTempFile("prism-ltlf2dfa-", ".output", null);

            // Write LTL formula to file
            FileWriter ltlWriter = new FileWriter(ltlFile);
            ltlWriter.write(ltlOutput);
            ltlWriter.close();

            // Stage 1: Convert LTLf to DOT using Python LTLf2DFA
            File pythonScriptFile = File.createTempFile("prism-ltlf2dfa-", ".py", null);

            String pythonScript =
                    "import sys\n" +
                            "import os\n" +
                            "\n" +
                            "# Debug info\n" +
                            "sys.stderr.write('Python executable: ' + sys.executable + '\\n')\n" +
                            "sys.stderr.write('Python version: ' + sys.version + '\\n')\n" +
                            "\n" +
                            "# Set MONA path\n" +
                            "os.environ['MONA_PATH'] = '" + monaPath + "'\n" +
                            "os.environ['PATH'] = os.environ['MONA_PATH'] + ':' + os.environ.get('PATH', '')\n" +
                            "\n" +
                            "try:\n" +
                            "    # Import LTLf2DFA\n" +
                            "    from ltlf2dfa.parser.ltlf import LTLfParser\n" +
                            "    sys.stderr.write('Successfully imported LTLf2DFA\\n')\n" +
                            "\n" +
                            "    # Read formula from file\n" +
                            "    with open('" + ltlFile.getAbsolutePath().replace("\\", "\\\\").replace("'", "\\'") + "', 'r') as f:\n" +
                            "        formula_str = f.read().strip()\n" +
                            "\n" +
                            "    sys.stderr.write('Converting formula: ' + formula_str + '\\n')\n" +
                            "\n" +
                            "    # Parse and convert to DFA\n" +
                            "    parser = LTLfParser()\n" +
                            "    formula = parser(formula_str)\n" +
                            "    sys.stderr.write('Parsed formula: ' + str(formula) + '\\n')\n" +
                            "\n" +
                            "    # Convert to DFA - print(dfa) outputs DOT format\n" +
                            "    dfa = formula.to_dfa()\n" +
                            "    sys.stderr.write('DFA created successfully\\n')\n" +
                            "\n" +
                            "    # Write DFA to file - print(dfa) gives DOT format\n" +
                            "    import io\n" +
                            "    from contextlib import redirect_stdout\n" +
                            "    \n" +
                            "    f = io.StringIO()\n" +
                            "    with redirect_stdout(f):\n" +
                            "        print(dfa)\n" +
                            "    dot_output = f.getvalue()\n" +
                            "    \n" +
                            "    # Write to file\n" +
                            "    with open('" + dotFile.getAbsolutePath().replace("\\", "\\\\").replace("'", "\\'") + "', 'w') as out_file:\n" +
                            "        out_file.write(dot_output)\n" +
                            "    \n" +
                            "    sys.stderr.write('Success! Wrote DOT file with ' + str(len(dot_output)) + ' characters\\n')\n" +
                            "    sys.exit(0)\n" +
                            "\n" +
                            "except Exception as e:\n" +
                            "    sys.stderr.write('Error: ' + str(e) + '\\n')\n" +
                            "    import traceback\n" +
                            "    traceback.print_exc(file=sys.stderr)\n" +
                            "    sys.exit(1)\n";

            FileWriter scriptWriter = new FileWriter(pythonScriptFile);
            scriptWriter.write(pythonScript);
            scriptWriter.close();

            // Run Python directly from virtual environment
            List<String> pythonArgs = new ArrayList<String>();
            pythonArgs.add(pythonExecutable);
            pythonArgs.add(pythonScriptFile.getAbsolutePath());

            ProcessBuilder pythonBuilder = new ProcessBuilder(pythonArgs);
            pythonBuilder.redirectError(pythonOutput);
            pythonBuilder.redirectOutput(pythonOutput);

            // Set MONA_PATH in environment
            Map<String, String> env = pythonBuilder.environment();
            env.put("MONA_PATH", monaPath);
            env.put("PATH", monaPath + ":" + env.get("PATH"));

            getLog().println("Running Python from: " + pythonExecutable);

            Process pythonProcess = pythonBuilder.start();
            int pythonRv = waitForProcess(pythonProcess);

            String pythonOutputText = readFileContent(pythonOutput);
            getLog().println("Python output:\n" + pythonOutputText);

            if (pythonRv != 0) {
                throw new PrismException("LTLf2DFA conversion failed. Return code: " + pythonRv +
                        "\nOutput:\n" + pythonOutputText);
            }

            if (!dotFile.exists() || dotFile.length() == 0) {
                throw new PrismException("DOT file was not generated.\nOutput:\n" + pythonOutputText);
            }

            // Read and log DOT file for debugging
            String dotContent = readFileContent(dotFile);
            getLog().println("✓ Successfully generated DOT file (" + dotFile.length() + " bytes)");

            // Stage 2: Convert DOT to intermediate HOA using MonaToHOAConverter
            getLog().println("\n=== Stage 2: Converting DOT to HOA using MonaToHOAConverter ===");

            List<String> dotToHoaArgs = new ArrayList<String>();
            dotToHoaArgs.add("java");
            dotToHoaArgs.add("-cp");
            dotToHoaArgs.add(converterPath);
            dotToHoaArgs.add("MonaToHOAConverter");
            dotToHoaArgs.add(dotFile.getAbsolutePath());
            dotToHoaArgs.add(intermediateHoaFile.getAbsolutePath());

            ProcessBuilder dotToHoaBuilder = new ProcessBuilder(dotToHoaArgs);
            File stage2Output = File.createTempFile("prism-ltlf2dfa-", ".stage2", null);
            dotToHoaBuilder.redirectError(stage2Output);
            dotToHoaBuilder.redirectOutput(stage2Output);

            Process dotToHoaProcess = dotToHoaBuilder.start();
            int stage2Rv = waitForProcess(dotToHoaProcess);

            String stage2OutputText = readFileContent(stage2Output);
            getLog().println("MonaToHOAConverter output:\n" + stage2OutputText);

            if (stage2Rv != 0) {
                throw new PrismException("MonaToHOAConverter failed. Return code: " + stage2Rv +
                        "\nOutput:\n" + stage2OutputText);
            }

            // Stage 3: Convert finite automaton to Büchi using FiniteToBuchiConverter
            getLog().println("\n=== Stage 3: Converting to Büchi automaton using FiniteToBuchiConverter ===");

            List<String> buchiConverterArgs = new ArrayList<String>();
            buchiConverterArgs.add("java");
            buchiConverterArgs.add("-cp");
            buchiConverterArgs.add(converterPath);
            buchiConverterArgs.add("FiniteToBuchiConverter");
            buchiConverterArgs.add(intermediateHoaFile.getAbsolutePath());
            buchiConverterArgs.add(finalHoaFile.getAbsolutePath());

            ProcessBuilder buchiConverterBuilder = new ProcessBuilder(buchiConverterArgs);
            File stage3Output = File.createTempFile("prism-ltlf2dfa-", ".stage3", null);
            buchiConverterBuilder.redirectError(stage3Output);
            buchiConverterBuilder.redirectOutput(stage3Output);

            Process buchiConverterProcess = buchiConverterBuilder.start();
            int stage3Rv = waitForProcess(buchiConverterProcess);

            String stage3OutputText = readFileContent(stage3Output);
            getLog().println("FiniteToBuchiConverter output:\n" + stage3OutputText);

            if (stage3Rv != 0) {
                throw new PrismException("FiniteToBuchiConverter failed. Return code: " + stage3Rv +
                        "\nOutput:\n" + stage3OutputText);
            }

            // Stage 4: Parse the final HOA file and rename APs for symbolic engine
            getLog().println("\n=== Stage 4: Parsing HOA file in PRISM ===");
            try {
                HOAF2DA consumerDA = new HOAF2DA();

                InputStream input = new FileInputStream(finalHoaFile);
                try {
                    HOAFParser.parseHOA(input, consumerDA);
                    result = consumerDA.getDA();

                    if (result == null) {
                        throw new PrismException("Could not construct DA from HOA output");
                    }

                    checkAPs(ltlFormulaSafeAP, result.getAPList());

                    // Rename APs from pN and e to LN format for symbolic engine
                    List<String> automatonAPList = result.getAPList();
                    getLog().println("Before renaming - APs: " + automatonAPList);

                    // Keep track of renamed APs to maintain consistent naming
                    Map<String, String> apRenamingMap = new HashMap<>();
                    int nextLIndex = sortedAPs.size(); // Start after the original APs

                    for (int i = 0; i < automatonAPList.size(); i++) {
                        String ap = automatonAPList.get(i);

                        // Handle p0, p1, p2, ... format (original APs)
                        if (ap.matches("p\\d+")) {
                            int index = Integer.parseInt(ap.substring(1));
                            apRenamingMap.put(ap, "L" + index);
                        }
                        // Handle e or any other generated propositions
                        else if (ap.equals("e") || !apRenamingMap.containsKey(ap)) {
                            // Map to next available L index
                            apRenamingMap.put(ap, "L" + nextLIndex);
                            nextLIndex++;
                        }
                    }

                    // Apply the renaming
                    for (int i = 0; i < automatonAPList.size(); i++) {
                        String ap = automatonAPList.get(i);
                        if (apRenamingMap.containsKey(ap)) {
                            automatonAPList.set(i, apRenamingMap.get(ap));
                        }
                    }

                    getLog().println("After renaming - APs: " + automatonAPList);
                    getLog().println("Renaming mapping: " + apRenamingMap);
                    getLog().println("✓ Successfully parsed HOA file in PRISM");
                    getLog().println("  Number of states: " + result.size());
                    getLog().println("  APs (renamed for symbolic engine): " + automatonAPList);
                    getLog().println("  Acceptance type: " + result.getAcceptance().getType());

                } catch (HOAF2DA.TransitionBasedAcceptanceException e) {
                    // try again, this time transforming to state acceptance
                    getLog().println("Automaton with transition-based acceptance, converting to state-based acceptance...");
                    HOAF2DA consumerDA2 = new HOAF2DA();
                    HOAIntermediateStoreAndManipulate consumerTransform = new HOAIntermediateStoreAndManipulate(consumerDA2, new ToStateAcceptance());

                    InputStream input2 = new FileInputStream(finalHoaFile);
                    try {
                        HOAFParser.parseHOA(input2, consumerTransform);
                    } catch (ParseException parseError2) {
                        throw new PrismException("Parse error in HOA file (after acceptance conversion): " + parseError2.getMessage());
                    }
                    result = consumerDA2.getDA();

                    if (result == null) {
                        throw new PrismException("Could not construct DA after acceptance conversion");
                    }

                    // Rename APs from pN and e to LN format for symbolic engine
                    List<String> automatonAPList = result.getAPList();
                    getLog().println("Before renaming - APs: " + automatonAPList);

                    // Keep track of renamed APs to maintain consistent naming
                    Map<String, String> apRenamingMap = new HashMap<>();
                    int nextLIndex = sortedAPs.size(); // Start after the original APs

                    for (int i = 0; i < automatonAPList.size(); i++) {
                        String ap = automatonAPList.get(i);

                        // Handle p0, p1, p2, ... format (original APs)
                        if (ap.matches("p\\d+")) {
                            int index = Integer.parseInt(ap.substring(1));
                            apRenamingMap.put(ap, "L" + index);
                        }
                        // Handle e or any other generated propositions
                        else if (ap.equals("e") || !apRenamingMap.containsKey(ap)) {
                            // Map to next available L index
                            apRenamingMap.put(ap, "L" + nextLIndex);
                            nextLIndex++;
                        }
                    }

                    // Apply the renaming
                    for (int i = 0; i < automatonAPList.size(); i++) {
                        String ap = automatonAPList.get(i);
                        if (apRenamingMap.containsKey(ap)) {
                            automatonAPList.set(i, apRenamingMap.get(ap));
                        }
                    }

                    getLog().println("After renaming - APs: " + automatonAPList);
                    getLog().println("Renaming mapping: " + apRenamingMap);
                    getLog().println("✓ Successfully parsed HOA file after acceptance conversion");
                    getLog().println("  Number of states: " + result.size());
                    getLog().println("  APs (renamed for symbolic engine): " + automatonAPList);
                    getLog().println("  Acceptance type: " + result.getAcceptance().getType());
                } catch (ParseException parseError) {
                    throw new PrismException("Parse error in HOA file: " + parseError.getMessage());
                }

            } catch (Exception e) {
                throw new PrismException("Error processing HOA file: " + e.getMessage());
            }

            // Cleanup temporary files
            boolean keepDebugFiles = false; // Set to true to keep files for debugging
            if (!keepDebugFiles) {
                pythonScriptFile.delete();
                ltlFile.delete();
                dotFile.delete();
                intermediateHoaFile.delete();
                finalHoaFile.delete();
                pythonOutput.delete();
                stage2Output.delete();
                stage3Output.delete();
            } else {
                getLog().println("\n=== Debug files preserved ===");
                getLog().println("LTL file: " + ltlFile.getAbsolutePath());
                getLog().println("DOT file: " + dotFile.getAbsolutePath());
                getLog().println("Intermediate HOA (DFA): " + intermediateHoaFile.getAbsolutePath());
                getLog().println("Final HOA (Büchi): " + finalHoaFile.getAbsolutePath());
                getLog().println("Python output: " + pythonOutput.getAbsolutePath());
                getLog().println("MonaToHOAConverter output: " + stage2Output.getAbsolutePath());
                getLog().println("FiniteToBuchiConverter output: " + stage3Output.getAbsolutePath());
            }

        } catch (IOException e) {
            throw new PrismException("I/O error in LTLf2DFA toolchain: " + e.getMessage());
        }

        if (!getSettings().getBoolean(PrismSettings.PRISM_NO_DA_SIMPLIFY)) {
            result = DASimplifyAcceptance.simplifyAcceptance(this, result, allowedAcceptance);
        }

        AcceptanceOmega acceptance = result.getAcceptance();
        if (AcceptanceType.contains(allowedAcceptance, acceptance.getType())) {
            return result;
        } else if (AcceptanceType.contains(allowedAcceptance, AcceptanceType.GENERIC)) {
            DA.switchAcceptance(result, acceptance.toAcceptanceGeneric());
            return result;
        } else {
            throw new PrismException("The LTLf2DFA toolchain returned an automaton with " + acceptance.getType()
                    + " acceptance, which is not yet supported for model checking this model / property");
        }
    }


    private int waitForProcess(Process process) throws PrismException {
        try {
            return process.waitFor();
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new PrismException("Interrupted while waiting for external tool");
        }
    }

    private String readFileContent(File file) throws IOException {
        if (!file.exists()) {
            return "[File does not exist]";
        }
        return new String(Files.readAllBytes(file.toPath()));
    }



    public DA<BitSet, AcceptanceReach> toDFA(DA<BitSet, ? extends AcceptanceOmega> da, BitSet goalStates)
    {
        AcceptanceReach reach = new AcceptanceReach(goalStates);
        DA.switchAcceptance(da, reach);
        return (DA<BitSet, AcceptanceReach>) da;
    }



	/** Check whether we should use an external LTL->DA tool */
    private boolean useExternal()
	{
		String ltl2da_tool = getSettings().getString(PrismSettings.PRISM_LTL2DA_TOOL);
		if (ltl2da_tool != null && !ltl2da_tool.isEmpty()) {
			return true;
		}
		return false;
	}

	/** Check the atomic propositions of the (externally generated) automaton */
    private void checkAPs(SimpleLTL ltl, List<String> automatonAPs) throws PrismException
    {
        APSet ltlAPs = ltl.getAPs();
        for (String ap : automatonAPs) {
            // Allow "e" and "end" as special propositions for finite-trace semantics
            if (ap.equals("e") || ap.equals("end") || ap.equals("p_e") || ap.equals("L_e")) {
                continue; // Skip checking for these special end markers
            }

            if (!ltlAPs.hasAP(ap)) {
                throw new PrismException("Generated automaton has extra atomic proposition \"" + ap + "\"");
            }
        }
        // It's fine for the automaton to not have APs that occur in the formula, e.g., for
        // p0 | !p0, the external tool could simplify to 'true' and omit all APs
    }

	/**
	 * Simple test method: convert LTL formula (in LBT format) to HOA/Dot/txt
	 */
	public static void main(String args[])
	{
		try {
			// Usage:
			// * ... 'X p1' 
			// * ... 'X p1' da.hoa 
			// * ... 'X p1' da.hoa hoa 
			// * ... 'X p1' da.dot dot 
			// * ... 'X p1' - hoa 
			// * ... 'X p1' - txt 

			// Convert to Expression (from PRISM format)
			/*String pltl = "P=?[" + ltl + "]";
			PropertiesFile pf = Prism.getPrismParser().parsePropertiesFile(new ModulesFile(), new ByteArrayInputStream(pltl.getBytes()));
			Prism.releasePrismParser();
			Expression expr = pf.getProperty(0);
			expr = ((ExpressionProb) expr).getExpression();
			System.out.println("LTL: " + expr);*/

			// Convert to Expression (from LBT format)
			// String ltl = args[0];
			SimpleLTL sltl = SimpleLTL.parseFormulaLBT(args[0]);
			Expression expr = Expression.createFromJltl2ba(sltl);
			// System.out.println("LBT: " + ltl);
			// System.out.println("LTL: " + expr);

			// Build/export DA
			LTL2DA ltl2da = new LTL2DA(new PrismComponent());
			DA<BitSet, ? extends AcceptanceOmega> da = ltl2da.convertLTLFformulaToDAWithLTLf2DFA(expr, null, AcceptanceType.BUCHI, AcceptanceType.REACH);

// First, get the acceptance object
            AcceptanceOmega acceptance = da.getAcceptance();
            BitSet F = new BitSet();
// Check that it's actually a Buchi acceptance
            if (acceptance instanceof AcceptanceBuchi) {
                // Cast to AcceptanceBuchi and get the accepting states
                AcceptanceBuchi buchiAcceptance = (AcceptanceBuchi) acceptance;
                F = buchiAcceptance.getAcceptingStates();

                // Now convert to DFA with reach acceptance
                DA<BitSet, AcceptanceReach> dfa = ltl2da.toDFA(da, F);
                AcceptanceOmega accdFA = dfa.getAcceptance();

                PrintStream out = (args.length < 2 || "-".equals(args[1])) ? System.out : new PrintStream(args[1]);
                String format = (args.length < 3) ? "hoa" : args[2];
                dfa.print(out, format);
            } else {
                throw new PrismException("Expected Buchi acceptance but got: " + acceptance.getType());
            }

		} catch (Exception e) {
			e.printStackTrace();
			System.err.print("Error: " + e);
		}
	}
}
