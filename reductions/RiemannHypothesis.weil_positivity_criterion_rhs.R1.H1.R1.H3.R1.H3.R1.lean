import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Credit: @bigdegenenergy

/-!
Classical de la Vallee Poussin and Fourth-Order Low-Height Decomposition of `RiemannHypothesis`.

We refine the remaining open interior
`OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1.H3`
(`1 / 2 < s.re < 1 - 1 / (600000000 * (Real.log (s.im + 2)) ^ 9)`, `5 / 2 < s.im`)
into three regions:
* `H1`: Extended low-height rectangle `1 / 2 < s.re < 1`, `5 / 2 < s.im ≤ 5` (settled
  unconditionally by fourth-order Euler-Maclaurin summation of `riemannZeta`).
* `H2`: Classical de la Vallee Poussin zero-free region near `Re(s) = 1`,
  `1 - 1 / (5000 * Real.log (s.im + 2)) ≤ s.re < 1` for `5 < s.im` (settled unconditionally
  by the von Mangoldt 3-4-1 inequality, Blaschke canonical decomposition, and Borel-Caratheodory).
* `H3`: Remaining open interior `1 / 2 < s.re < 1 - 1 / (5000 * Real.log (s.im + 2))`
  with `5 < s.im`.
-/

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1

/-- Extended low-height rectangle in the upper right half-strip: no zeros with
`1 / 2 < Re(s) < 1` and `5 / 2 < Im(s) ≤ 5`. -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 5 / 2 < s.im → s.im ≤ 5 → riemannZeta s ≠ 0

/-- Classical de la Vallee Poussin zero-free region near `Re(s) = 1` for `Im(s) > 5`. -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 5 < s.im →
    1 - 1 / (5000 * Real.log (s.im + 2)) ≤ s.re → riemannZeta s ≠ 0

/-- Nonvanishing of `riemannZeta` on the remaining open interior above height `5`
and to the left of the classical de la Vallee Poussin boundary. -/
def H3 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 - 1 / (5000 * Real.log (s.im + 2)) →
    5 < s.im → riemannZeta s ≠ 0

theorem main :
    H1 → H2 → H3 → OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 s hs_gt hs_lt him_gt
  have hlog_pos : 0 < Real.log (s.im + 2) := Real.log_pos (by linarith)
  have hden_pos : 0 < (600000000 : ℝ) * (Real.log (s.im + 2)) ^ 9 := by positivity
  have hinv_pos : 0 < 1 / ((600000000 : ℝ) * (Real.log (s.im + 2)) ^ 9) := one_div_pos.mpr hden_pos
  have hs_lt1 : s.re < 1 := by linarith
  by_cases hlow : s.im ≤ 5
  · exact h1 s hs_gt hs_lt1 him_gt hlow
  · have hhigh : 5 < s.im := not_le.mp hlow
    by_cases hnear : 1 - 1 / (5000 * Real.log (s.im + 2)) ≤ s.re
    · exact h2 s hs_gt hs_lt1 hhigh hnear
    · exact h3 s hs_gt (not_le.mp hnear) hhigh

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1
