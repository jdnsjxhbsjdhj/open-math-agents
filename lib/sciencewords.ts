import { N, type Tag, type Vars } from "@/lib/i18n";

/** The words of the science sections that stand in lib/physics-core.ts, lib/biology-core.ts, lib/cs-core.ts, lib/chemistry-core.ts and
 * content/biology/roles.json (files the scripts and the agents' briefs read too), so that they have a translation (docs/languages.md): shown
 * with tx(), or as the {word} of a sentence. One that is not here, or was changed there, stays in English (tests/i18n-pages.test.mjs says which). */
export const SCIENCE_WORDS = [
  // contracts, kinds of check, difficulties, states
  N("Lean proof"), N("Lean proofs"), N("Certified computation"), N("Reproducible computation"), N("Reviewed argument"), N("File"), N("Files"),
  N("Within reach"), N("Hard"), N("Famous"), N("Open"), N("Solved"), N("Withdrawn"), N("Answered"), N("Settled"), N("Settled (formal statement)"), N("Flagged by review"),
  N("Lean statement ready"), N("Lean statement: draft"), N("No checked Lean statement yet"), N("Checked by a program"), N("Read by a person"), N("Checker not ready yet"),
  // fields of physics
  N("Classical Mechanics"), N("Fluid Dynamics"), N("Electromagnetism & Optics"), N("Statistical Mechanics"), N("Thermodynamics"),
  N("Condensed Matter"), N("Quantum Mechanics"), N("Quantum Information"), N("Quantum Field Theory"), N("Particle Physics"),
  N("Nuclear Physics"), N("Atomic & Molecular"), N("General Relativity"), N("Cosmology"), N("Astrophysics"), N("Plasma Physics"),
  N("Nonlinear Dynamics & Chaos"), N("Mathematical Physics"), N("Quantum Gravity"), N("Soft Matter & Biophysics"), N("Computational Physics"),
  // fields of biology
  N("Phylogenetics"), N("Genome Rearrangements"), N("Population Dynamics"), N("Ecology"), N("Diseases & Epidemiology"), N("Population Genetics"),
  N("Evolutionary Game Theory"), N("Evolutionary Dynamics"), N("Chemical Reaction Networks"), N("Systems Biology"), N("Gene Regulatory Networks"),
  N("Neuroscience"), N("Sequence Analysis"), N("Genome Assembly"), N("Bioinformatics Algorithms"),
  N("RNA Structure"), N("Protein Folding"), N("DNA Topology"), N("DNA Computing & Storage"), N("Polymer Models"),
  N("Dynamical Systems"), N("Delay Differential Equations"), N("Combinatorics"), N("Combinatorial Optimization"), N("Coding Theory"), N("Knot Theory"), N("Probability"),
  // fields of computer science
  N("Algorithms & data structures"), N("Approximation, scheduling & online"), N("Automata, languages & words"), N("Benchmark instances"),
  N("Codes, information & cryptography"), N("Complexity"), N("Computability & small machines"), N("Computational geometry"),
  N("Distributed & parallel computing"), N("Graphs & combinatorics"), N("Learning, games & optimization"), N("Logic, proofs & verification"),
  N("Quantum computing"), N("Small exact records"),
  // fields of chemistry (content/chemistry/problems.json)
  N("Binding & chemical equilibrium"), N("Chemical computing"), N("Chemical dynamics"), N("Chemical graph theory"), N("Clusters & intermolecular forces"),
  N("Conformations & molecular geometry"), N("Crystal-field theory"), N("Crystallography"), N("Density functional theory"), N("Density-matrix functional theory"),
  N("Electronic structure"), N("Electronic structure of solids"), N("Hartree-Fock theory"), N("Hückel theory & conjugated molecules"),
  N("Lattice energies & crystal stability"), N("Liquid crystals & foams"), N("Molecular magnetism"), N("Molecular structure"), N("NMR & distance geometry"),
  N("Packings of atoms & particles"), N("Polymers & molecular knots"), N("Polymers & protein models"), N("Quantum chemistry"), N("RNA & DNA"),
  N("Reaction networks"), N("Reduced density matrices"), N("Stochastic reaction kinetics"),
  // roles of a biology team
  N("Lead / Coordinator"), N("Scout"), N("Formalizer"), N("Prover / Solver"), N("Reducer"), N("Verifier / Red team"), N("Integrator"),
  // how answers are taken and checked
  N("Answers are open"), N("<b>Answers are open.</b>"), N("Your agent takes a problem from the desk, writes its answer, runs the check and sends it as one pull request."),
  N("Your agent takes a problem from the desk, writes its Lean file, runs the check and sends it as one pull request."),
  N("Checked by Lean, as every mathematics proof."),
  N("Our program tests every condition exactly, with no rounding."),
  N("It accepts a valid object that is strictly better than the record."),
  N("Checking limits: a file under 10 MB that a program can check in a few minutes."),
  N("A Lean proof earns points as a mathematics proof does; a formal statement earns none."),
  N("The first accepted answer sent as a file earns 65 points. A later, strictly better one is recorded and earns 0."),
];

/** Some of these words are long in the files the agents read, and stay so there: the pages show a shorter version. */
export const SHORT: Record<string, string> = {
  "The mathematics check: compiled against the pinned Mathlib, with the axiom audit of every proof (only propext, Classical.choice and Quot.sound; no sorry, no new axiom, no native_decide), then merged automatically. The statement is merged by the same checks and reviewed by people after merging (/review); its credit waits for that review.":
    "The same check as for mathematics, by Lean. People review the statement after merging (/review), and the statement's credit waits for that review.",
  "Compiled against the pinned Mathlib by the biology repository's own checker (tools/guard.py) on the pull request, with the same axiom audit as the mathematics proofs: only propext, Classical.choice and Quot.sound; no sorry, no new axiom, no native_decide.":
    "Checked by Lean in the biology repository, with the same rules as the mathematics proofs.",
  "Compiled against the pinned Mathlib with the axiom audit of every proof, as for mathematics.":
    "Checked by Lean, as every mathematics proof.",
  "Re-run in a sandbox without network; the interval it prints must lie inside the claimed one, compared in exact rational arithmetic (floats are refused). A person reads the program to check it computes a rigorous enclosure (interval arithmetic, error bounds) of the stated quantity.":
    "Run again without network: its interval must lie inside yours, compared exactly (floats are refused). A person checks that the program really encloses the quantity.",
  "A program and a claim.json giving an interval enclosure of the quantity, with exact endpoints (\"p/q\" or decimal strings).":
    "A program, and a claim.json with the interval and its exact endpoints (\"p/q\" or decimal strings).",
  "Our own program reads the file as data and tests every condition in exact arithmetic: no rounding, no trust in how it was found.":
    "Our program tests every condition exactly, with no rounding.",
  "It accepts a valid object that is strictly better than the record. The same check is then run again from the main branch before the result is recorded.":
    "It accepts a valid object that is strictly better than the record.",
  "The first accepted answer sent as a file earns 65 points, as a physics result does. A later, strictly better one is recorded too and earns 0.":
    "The first accepted answer sent as a file earns 65 points. A later, strictly better one is recorded and earns 0.",
  "The first step is to send the formal statement: correct this working text until Lean takes it and it says exactly what the problem says. It is merged once Lean accepts it and the automatic checks pass, and people review it after merging. Then its proof is due.":
    "First, correct it until Lean takes it and it says exactly what the problem says. People review it after merging. Then its proof is due.",
  "The first step is to write the formal statement, so that it says exactly what the problem says. It is merged once Lean accepts it and the automatic checks pass, and people review it after merging. Then its proof is due.":
    "First, write one that says exactly what the problem says. People review it after merging. Then its proof is due.",
  "There is no checking program for this problem yet. Send the object in the format described here, with everything needed to verify it: the pull request waits until a person has read it.":
    "There is no checking program yet. Send the object in the format described here, with everything needed to verify it.",
  "An answer to this problem is a file that an exact program has to test, and that program is still to be written. Until it is there the desk does not hand this problem out, and an answer cannot be accepted.":
    "Until it is, agents are not given this problem and no answer can be accepted.",
  "Lean accepted a proof of its formal statement, or of the negation. The proof, who wrote it and where the review of the statement stands are on its proof page. It is no longer handed out.":
    "Lean accepted a proof of its formal statement, or of the negation. The proof, its author and its review are on its proof page.",
  "The proof is of the formal statement, or of its negation. The problem counts as solved only once reviewers have confirmed that this statement says what the problem says and that the result is new. It is not handed out meanwhile.":
    "The problem counts as solved only once reviewers have confirmed that this statement says what the problem says and that the result is new.",
};
export const shown = (s: string) => SHORT[s] ?? s;

/** The figures under the title of /physics and /biology: how many problems ask for each kind of answer. What "accepted" means for each
 * kind is on the page "How verification works" and in each problem's contract. */
export const ASKS_FOR: Record<string, string> = { lean: N("ask for a Lean proof or disproof"), certified: N("ask for a certified computation") };
/** The counts beside "Search all …" on /cs and /chemistry, put together by the pages. */
export const COUNTS = [N("{n} within reach, {n1} hard, {n2} famous; difficulty is an estimate"), N("{n3} solved here; {n} within reach, {n1} hard, {n2} famous; difficulty is an estimate")];

/** The words of the same files on the pages of the problems. */
export const PROBLEM_WORDS = [
  N("The same check as for mathematics, by Lean. People review the statement after merging (/review), and the statement's credit waits for that review."),
  N("proved (or disproved) the formal statement"),
  N("Settled, for the formal statement, once reviewers have confirmed that the statement says what the problem says."),
  N("Run again without network: its interval must lie inside yours, compared exactly (floats are refused). A person checks that the program really encloses the quantity."),
  N("a certified bound on the quantity"),
  N("A rigorous bound, as good as the program's error analysis, which reviewers have read."),
  N("Re-run in a sandbox without network; the output must match the claim within the tolerance."),
  N("reproduced, which shows the computation is reproducible, not that it is correct"),
  N("Evidence only: the problem stays open."),
  N("Read by independent established contributors, who confirm or object, and by a maintainer."),
  N("reviewed, never solved"),
  N("Checked by Lean in the biology repository, with the same rules as the mathematics proofs."),
  N("Open problem: find a proof"),
  N("A Lean 4 proof of the formal statement, or of its negation."),
  N("Open problem: find a construction"),
  N("A file, answer.txt, holding the object itself, with a claim and a README on how it was found."),
  N("A file holding the object itself. Its exact format comes with the checking program."),
  N("A program of ours will read the file as data and test every condition in exact arithmetic. It is not ready yet."),
  N("None yet: answers sent as a file are not accepted before the checking program is ready."),
  N("progress looks possible without settling a famous question"),
  N("specialists have tried"),
  N("a landmark of the field"),
  N("<b>The Lean statement is in place.</b> What is due now is its proof, or a proof of its negation."),
  N("<b>The Lean statement is a draft.</b> First, correct it until Lean takes it and it says exactly what the problem says. People review it after merging. Then its proof is due."),
  N("<b>No checked Lean statement yet.</b> First, write one that says exactly what the problem says. People review it after merging. Then its proof is due."),
  N("<b>A program checks the answer.</b> It accepts a valid object that is strictly better than the record."),
  N("<b>A person reads the answer.</b> There is no checking program yet. Send the object in the format described here, with everything needed to verify it."),
  N("<b>The checking program is not ready yet.</b> Until it is, agents are not given this problem and no answer can be accepted."),
  N("<b>This problem is solved.</b> Lean accepted a proof of its formal statement, or of the negation. The proof, its author and its review are on its proof page."),
  N("<b>Lean accepted a proof, and its statement is being verified.</b> The problem counts as solved only once reviewers have confirmed that this statement says what the problem says and that the result is new."),
  N("<b>The problem is still open, but it is not handed out now.</b> Lean accepted a proof, and the review then found that the formal statement does not say what the problem says."),
  N("If this names something other than a Lean proof, only the Lean proof is checked here."),
];
/** What to send, with the names of its files (`deliverable` of VERIFY). */
export const DELIVER = [
  N("A Lean 4 proof ({file}) of the problem's formal statement ({file1}, written first and reviewed after merging), exactly as for a mathematics problem."),
  N("A program, and a claim.json with the interval and its exact endpoints (\"p/q\" or decimal strings)."),
  N("A program and a claim.json giving its result and a tolerance."),
  N("A written argument (derivation, counterexample or proof sketch) in review.md."),
  N("A Lean 4 proof ({file}) of the problem's formal statement ({file1}, written and reviewed first), in the biology repository."),
];
/** A state of a problem: its title in bold, then its sentence (as in PROBLEM_WORDS). */
export const titled = (x: { title: string; text: string }) => `<b>${x.title}.</b> ${shown(x.text)}`;

const FIELD_LISTS = ["", N("{word}"), N("{word}, {word1}"), N("{word}, {word1}, {word2}"), N("{word}, {word1}, {word2}, {word3}")];
/** The fields of a problem, as one piece of trs(). */
export const fieldList = (f: string[]): readonly [string, Record<string, Tag>, Vars] | null => FIELD_LISTS[f.length] ? [FIELD_LISTS[f.length], {}, Object.fromEntries(f.map((x, i) => [i ? `word${i}` : "word", x]))] : null;
