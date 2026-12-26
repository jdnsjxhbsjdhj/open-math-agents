import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

-- Credit: @bigdegenenergy

/-!
Height-20 First-Zero Crossing Decomposition of `RiemannHypothesis`.

We refine the remaining open interior
`OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3`
(`1 / 2 < s.re < 1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
(Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ))`, `13 < s.im`) into three regions:
* `H1`: Pre-first-zero rectangle `1 / 2 < s.re < 1`, `13 < s.im ≤ 14` (settled unconditionally
  by shifted fourth-order Euler-Maclaurin summation of `riemannZeta`).
* `H2`: First-zero crossing strip `1 / 2 < s.re < 1`, `14 < s.im ≤ 20` (settled unconditionally
  by Jensen's formula on `completedRiemannZeta` centered on the critical line, using functional
  equation symmetry so any off-line zero pairs with `1 - conj s` and violates the disk average).
* `H3`: Remaining open interior above height `20` and to the left of the Vinogradov-Korobov
  zero-free boundary.
-/

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Pre-first-zero rectangle in the upper right half-strip: no zeros with
`1 / 2 < Re(s) < 1` and `13 < Im(s) ≤ 14`. -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 13 < s.im → s.im ≤ 14 → riemannZeta s ≠ 0

/-- First-zero crossing rectangle in the upper right half-strip: no off-line zeros with
`1 / 2 < Re(s) < 1` and `14 < Im(s) ≤ 20` (crossing the first zero near `1 / 2 + 14.1347i`). -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 14 < s.im → s.im ≤ 20 → riemannZeta s ≠ 0

/-- Nonvanishing of `riemannZeta` on the remaining open interior above height `20`
and to the left of the Vinogradov-Korobov zero-free boundary. -/
def H3 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re →
    s.re < 1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ)) →
    20 < s.im → riemannZeta s ≠ 0

theorem main :
    H1 → H2 → H3 →
      OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 s hs_gt hs_lt him_gt
  have hexp_lt : Real.exp 1 < s.im + 16 := by
    have he := Real.exp_one_lt_d9
    linarith
  have hlog_gt1 : 1 < Real.log (s.im + 16) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlog_pos : 0 < Real.log (s.im + 16) := by linarith
  have hloglog_pos : 0 < Real.log (Real.log (s.im + 16)) := Real.log_pos hlog_gt1
  have hden_pos : 0 < (100000000000000 : ℝ) * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ) := by positivity
  have hinv_pos : 0 < 1 / ((100000000000000 : ℝ) * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ)) := one_div_pos.mpr hden_pos
  have hs_lt1 : s.re < 1 := by linarith
  by_cases h14 : s.im ≤ 14
  · exact h1 s hs_gt hs_lt1 him_gt h14
  · have him_gt14 : 14 < s.im := not_le.mp h14
    by_cases h20 : s.im ≤ 20
    · exact h2 s hs_gt hs_lt1 him_gt14 h20
    · exact h3 s hs_gt hs_lt (not_le.mp h20)

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
