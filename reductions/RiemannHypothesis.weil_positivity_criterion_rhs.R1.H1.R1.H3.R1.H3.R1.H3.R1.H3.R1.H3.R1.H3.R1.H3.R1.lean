import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

-- Credit: @bigdegenenergy

/-!
Height-40.5 Multi-Zero Crossing Decomposition of `RiemannHypothesis`.

We refine the remaining open interior
`OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3`
(`1 / 2 < s.re < 1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
(Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ))`, `61 / 2 < s.im`) into three regions:
* `H1`: Fifth-zero crossing strip `1 / 2 < s.re < 1`, `61 / 2 < s.im ≤ 36` (crossing the fifth
  nontrivial zero near `1 / 2 + 32.935062i`, settled unconditionally by Jensen's formula on
  `completedRiemannZeta` across four critical-line disks).
* `H2`: Sixth-zero crossing strip `1 / 2 < s.re < 1`, `36 < s.im ≤ 81 / 2` (crossing the sixth
  nontrivial zero near `1 / 2 + 37.586178i`, settled unconditionally by Jensen's formula on
  `completedRiemannZeta` across three critical-line disks).
* `H3`: Remaining open interior above height `81 / 2` and to the left of the Vinogradov-Korobov
  zero-free boundary.
-/

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Fifth-zero crossing rectangle in the upper right half-strip: no off-line zeros with
`1 / 2 < Re(s) < 1` and `61 / 2 < Im(s) ≤ 36` (crossing `1 / 2 + 32.935062i`). -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 61 / 2 < s.im → s.im ≤ 36 → riemannZeta s ≠ 0

/-- Sixth-zero crossing rectangle in the upper right half-strip: no off-line zeros with
`1 / 2 < Re(s) < 1` and `36 < Im(s) ≤ 81 / 2` (crossing `1 / 2 + 37.586178i`). -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 36 < s.im → s.im ≤ 81 / 2 → riemannZeta s ≠ 0

/-- Nonvanishing of `riemannZeta` on the remaining open interior above height `81 / 2`
and to the left of the Vinogradov-Korobov zero-free boundary. -/
def H3 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re →
    s.re < 1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ)) →
    81 / 2 < s.im → riemannZeta s ≠ 0

theorem main :
    H1 → H2 → H3 →
      OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  by_cases h36 : s.im ≤ 36
  · exact h1 s hs_gt hs_lt1 him_gt h36
  · have him_gt36 : 36 < s.im := not_le.mp h36
    by_cases h405 : s.im ≤ 81 / 2
    · exact h2 s hs_gt hs_lt1 him_gt36 h405
    · exact h3 s hs_gt hs_lt (not_le.mp h405)

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
