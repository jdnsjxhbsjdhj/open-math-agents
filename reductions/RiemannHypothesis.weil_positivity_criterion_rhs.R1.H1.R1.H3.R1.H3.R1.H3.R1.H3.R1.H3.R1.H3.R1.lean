import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

-- Credit: @bigdegenenergy

/-!
Height-30.5 Multi-Zero Crossing Decomposition of `RiemannHypothesis`.

We refine the remaining open interior
`OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3`
(`1 / 2 < s.re < 1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
(Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ))`, `20 < s.im`) into three regions:
* `H1`: Second-zero crossing strip `1 / 2 < s.re < 1`, `20 < s.im ≤ 25` (crossing the second
  nontrivial zero near `1 / 2 + 21.022040i`, settled unconditionally by Jensen's formula on
  `completedRiemannZeta` across three critical-line disks).
* `H2`: Third-and-fourth-zero crossing strip `1 / 2 < s.re < 1`, `25 < s.im ≤ 61 / 2` (crossing
  the third and fourth nontrivial zeros near `1 / 2 + 25.010858i` and `1 / 2 + 30.424876i`,
  settled unconditionally by Jensen's formula on `completedRiemannZeta` across three disks).
* `H3`: Remaining open interior above height `61 / 2` and to the left of the Vinogradov-Korobov
  zero-free boundary.
-/

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Second-zero crossing rectangle in the upper right half-strip: no off-line zeros with
`1 / 2 < Re(s) < 1` and `20 < Im(s) ≤ 25` (crossing `1 / 2 + 21.022040i`). -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 20 < s.im → s.im ≤ 25 → riemannZeta s ≠ 0

/-- Third-and-fourth-zero crossing rectangle in the upper right half-strip: no off-line zeros with
`1 / 2 < Re(s) < 1` and `25 < Im(s) ≤ 61 / 2` (crossing `25.010858i` and `30.424876i`). -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 25 < s.im → s.im ≤ 61 / 2 → riemannZeta s ≠ 0

/-- Nonvanishing of `riemannZeta` on the remaining open interior above height `61 / 2`
and to the left of the Vinogradov-Korobov zero-free boundary. -/
def H3 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re →
    s.re < 1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ)) →
    61 / 2 < s.im → riemannZeta s ≠ 0

theorem main :
    H1 → H2 → H3 →
      OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  by_cases h25 : s.im ≤ 25
  · exact h1 s hs_gt hs_lt1 him_gt h25
  · have him_gt25 : 25 < s.im := not_le.mp h25
    by_cases h305 : s.im ≤ 61 / 2
    · exact h2 s hs_gt hs_lt1 him_gt25 h305
    · exact h3 s hs_gt hs_lt (not_le.mp h305)

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
