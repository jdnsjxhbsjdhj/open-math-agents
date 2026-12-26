import Mathlib

/-!
# Ordinary Reduction Criterion, Weil Palindromic Symmetry, and Density-`1` Intersections

Source: https://mathoverflow.net/questions/283503 (question body on the
conjecture that an abelian variety over a number field acquires good ordinary
reduction at a set of places of Dirichlet density `1` after finite extension).

This statement formalizes three exact pillars:
1. **Elliptic-curve ordinariness criterion (`p ≥ 5`):** for every prime `p ≥ 5`
   and integer `a : ℤ` satisfying Hasse's bound `|a| ≤ 2 * Real.sqrt p`,
   `p ∣ a ↔ a = 0` (so `E / 𝔽_p` is ordinary iff `a_p ≠ 0`).
2. **Weil functional equation symmetry:** for any `q : ℝ` (`0 < q`), `g : ℕ`,
   and polynomial coefficients `c : ℕ → ℝ` satisfying `c k = q ^ (g - k) * c (2 * g - k)`
   (for `k ≤ g`) and `c (2 * g) = 1`, we have `c 0 = q ^ g`.
3. **Asymptotic density-`1` sets are closed under finite intersection:** for
   any two predicates `P Q : ℕ → Prop` (with `DecidablePred P`, `DecidablePred Q`),
   if the complement ratios `#{n < N | ¬ P n} / N → 0` and
   `#{n < N | ¬ Q n} / N → 0` as `N → ∞`, then
   `#{n < N | ¬ (P n ∧ Q n)} / N → 0`.

What is not formalized: Dirichlet density over number-field primes, `ℓ`-adic
monodromy groups, or Serre's/Ogus's ordinary reduction theorem for abelian
surfaces and higher-dimensional abelian varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_283503

theorem main : (∀ (p : ℕ) (a : ℤ), Nat.Prime p → 5 ≤ p → |(a : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) → ((p : ℤ) ∣ a ↔ a = 0)) ∧ (∀ (g : ℕ) (q : ℝ) (c : ℕ → ℝ), (∀ k : ℕ, k ≤ g → c k = q ^ (g - k) * c (2 * g - k)) → c (2 * g) = 1 → c 0 = q ^ g) ∧ (∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q], Filter.Tendsto (fun N : ℕ ↦ ((Finset.range N).filter (fun n ↦ ¬ P n)).card / (N : ℝ)) Filter.atTop (nhds 0) → Filter.Tendsto (fun N : ℕ ↦ ((Finset.range N).filter (fun n ↦ ¬ Q n)).card / (N : ℝ)) Filter.atTop (nhds 0) → Filter.Tendsto (fun N : ℕ ↦ ((Finset.range N).filter (fun n ↦ ¬ (P n ∧ Q n))).card / (N : ℝ)) Filter.atTop (nhds 0)) := by sorry

end OMA.S_mo_283503
