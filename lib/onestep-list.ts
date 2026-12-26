import { N } from "@/lib/i18n";

/**
 * "One step left": the problems shown on /board/one-step, best first. A list kept by hand, reviewed line by line, never filled by a program:
 * counted by program, a great many problems have one step missing, and in nearly all of them that step is the problem itself ("true
 * up to 1000" is proved, "true above 1000" is left; see ESCROW_FROM in lib/ledgercore.ts). Before adding a line, read the reduction:
 *  - the missing step is another statement than the problem, not the problem in a range or a case;
 *  - real work is proved: the reduction and its other steps are not a formality;
 *  - somebody knows how to finish: the step is a published theorem that the reduction cites, or a bounded computation.
 * Read the reduction's comments and the definitions too: a "classical" statement can be open for the objects defined there (mse-922134.R1.H1
 * counts distinct zeros of zeta), and a search with no known end is no finite computation (oeis-a276495.R1.H3).
 * Look at the problem's other reductions in the repository, not only on the site: every step of oeis-a146126.R2 had an accepted proof on main
 * from 23 Dec 2026 while the site still showed the problem open and R1.H2 as its last step.
 * Never a famous conjecture, nor a step its author calls open, nor one rightly reported as solved elsewhere. `why`: one plain sentence on what is missing, nothing about a person.
 * A line needs no removal later: lib/onestep-core.ts hides it as soon as the step is proved or refuted, or the problem solved or on hold.
 * `statement`: the missing step in Lean, as in the merged reduction (it never changes there).
 */
export type OneStepLine = { reduction: string; steps: number; missing: number; why: string; statement: string };
export const ONE_STEP: readonly OneStepLine[] = [
  { reduction: "oeis-a121571.R1", steps: 3, missing: 3,
    why: N("What is missing is a count of the exceptions below a bound. The bound is proved; the count is finite but very large."),
    statement: "{m : ℕ | 0 < m ∧ m ≤ 340250525752 ∧ ¬ Rep m}.ncard = 31332338304" },
  { reduction: "oeis-a129758.R2", steps: 2, missing: 2,
    why: N("What is missing is a bound on the size of sets without three equally spaced numbers. The reduction cites a published paper for it."),
    statement: "∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ (b : ℕ) (T : Finset ℕ), T ⊆ Ico b (b+2^t) →\n  (∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u+w=2*v → u=v) →\n  T.card * (t+1)^4 ≤ 2^t" },
  { reduction: "oeis-a068405.R1", steps: 2, missing: 1,
    why: N("What is missing is a case of a published theorem on products of two primes, by Goldston, Graham, Pintz and Yıldırım, named in the reduction."),
    statement: "let E := fun n : ℕ => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 < p ∧ 11 < q ∧ p ≠ q ∧ n=p*q\n  (∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬p ∣ (5*t+2)*(22*t+9)*(12*t+5)) →\n  ∀ N : ℕ, ∃ t > N, (E (5*t+2) ∧ E (22*t+9)) ∨\n    (E (22*t+9) ∧ E (12*t+5)) ∨ (E (5*t+2) ∧ E (12*t+5))" },
  { reduction: "oeis-a177800.R1", steps: 2, missing: 1,
    why: N("What is missing is a bound on a sum over primes. The reduction cites a published theorem of Martin, Mauduit and Rivat for it."),
    statement: "∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧\n  ∀ (X q : ℕ) [NeZero q] (t : ZMod q), 2 ≤ X →\n    ‖∑ p ∈ X.primesLE, ((if Odious p then (1:ℂ) else 0) - 1/2) *\n      ZMod.stdAddChar ((p : ZMod q)*t)‖ ≤ C*(X:ℝ)^(1-η)" },
  { reduction: "oeis-a161682.R1", steps: 2, missing: 1,
    why: N("What is missing is an upper bound on a count of primes. The reduction refers to a published paper whose result would have to be adapted."),
    statement: "∀ᶠ N : ℕ in atTop, ((formPrimes N).card : ℝ) ≤ (N : ℝ) / (13 * Real.log N)" },
];
