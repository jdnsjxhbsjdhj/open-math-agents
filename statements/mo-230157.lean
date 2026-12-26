import Mathlib

/-!
# Totaro's Fano Hypersurface Degree Range and Universal `CH₀`-Triviality

Source: https://mathoverflow.net/questions/230157 (question body citing
Totaro's bound `d ≥ 2 ⌈(n + 2) / 3⌉` for Fano hypersurfaces `X_d ⊂ ℙ^{n+1}`
with `d ≤ n + 1` whose `CH₀` is not universally trivial).

Writing `totaroLow n := 2 * ((n + 4) / 3)` (exact integer form of
`2 ⌈(n + 2) / 3⌉`):
1. Nonemptiness: for every `n ≥ 3`, `totaroLow n ≤ n + 1`.
2. Small dimensions: for `n = 2` (surfaces in `ℙ³`), no integer `d` satisfies
   `totaroLow 2 ≤ d ∧ d ≤ 3`; for `n = 3` (threefolds in `ℙ⁴`), the unique
   degree is `d = 4` (the smooth quartic threefold).
3. Growth: for every `k : ℕ`, there exists `n ≥ 3` with at least `k` degrees
   in `[totaroLow n, n + 1]`.
4. Algebraic criterion for universal `CH₀`-triviality: for a family of
   abelian groups `CH i` with degree maps `deg i : CH i →+ ℤ`, all `deg i` are
   bijective iff all are surjective and have trivial kernel; moreover, any
   nonzero torsion cycle (`m • x = 0` with `m ≥ 1`, `x ≠ 0`) lies automatically
   in `ker(deg i)`, obstructing universal `CH₀`-triviality.

What is not formalized: constructing Chow groups of varieties, degeneration to
characteristic `2`, or proving Totaro's theorem itself.

Credit: @yhay81
-/

namespace OMA.S_mo_230157

theorem main : let totaroLow : ℕ → ℕ := fun n ↦ 2 * ((n + 4) / 3); (∀ n : ℕ, 3 ≤ n → totaroLow n ≤ n + 1) ∧ (¬ ∃ d : ℕ, totaroLow 2 ≤ d ∧ d ≤ 3) ∧ (∀ d : ℕ, totaroLow 3 ≤ d ∧ d ≤ 4 ↔ d = 4) ∧ (∀ k : ℕ, ∃ n : ℕ, 3 ≤ n ∧ k ≤ (n + 2) - totaroLow n) ∧ (∀ (Idx : Type) (CH : Idx → Type) [∀ i, AddCommGroup (CH i)] (deg : ∀ i, CH i →+ ℤ), ((∀ i, Function.Bijective (deg i)) ↔ (∀ i, Function.Surjective (deg i)) ∧ (∀ i (x : CH i), deg i x = 0 → x = 0)) ∧ (∀ i (x : CH i) (m : ℕ), 1 ≤ m → x ≠ 0 → m • x = 0 → deg i x = 0 ∧ ¬ Function.Bijective (deg i))) := by sorry

end OMA.S_mo_230157
