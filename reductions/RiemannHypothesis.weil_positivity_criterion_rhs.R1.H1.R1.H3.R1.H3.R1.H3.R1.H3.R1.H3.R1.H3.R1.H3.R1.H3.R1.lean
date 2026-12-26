import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

-- Credit: @bigdegenenergy

/-!
Height-56.5 Shifted-Center Multi-Zero Crossing Decomposition of `RiemannHypothesis`.

We refine the remaining open interior
`OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3`
(`1 / 2 < s.re < 1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
(Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ))`, `81 / 2 < s.im`) into four regions:
* `H1`: Seventh-and-eighth-zero crossing strip `1 / 2 < s.re < 1`, `81 / 2 < s.im ≤ 93 / 2`
  (crossing `1 / 2 + 40.918719i` and `1 / 2 + 43.327073i`, settled unconditionally by
  shifted-center Jensen disks at `Re(c) = 1` on `completedRiemannZeta`).
* `H2`: Ninth-and-tenth-zero crossing strip `1 / 2 < s.re < 1`, `93 / 2 < s.im ≤ 50`
  (crossing `1 / 2 + 48.005151i` and `1 / 2 + 49.773832i`, settled unconditionally by
  shifted-center Jensen disks at `Re(c) = 1` on `completedRiemannZeta`).
* `H3`: Eleventh-and-twelfth-zero crossing strip `1 / 2 < s.re < 1`, `50 < s.im ≤ 113 / 2`
  (crossing `1 / 2 + 52.970321i` and `1 / 2 + 56.446248i`, settled unconditionally by
  shifted-center Jensen disks at `Re(c) = 1` on `completedRiemannZeta`).
* `H4`: Remaining open interior above height `113 / 2` and to the left of the Vinogradov-Korobov
  zero-free boundary.
-/

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Seventh-and-eighth-zero crossing rectangle in the upper right half-strip: no off-line zeros
with `1 / 2 < Re(s) < 1` and `81 / 2 < Im(s) ≤ 93 / 2`. -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 81 / 2 < s.im → s.im ≤ 93 / 2 → riemannZeta s ≠ 0

/-- Ninth-and-tenth-zero crossing rectangle in the upper right half-strip: no off-line zeros
with `1 / 2 < Re(s) < 1` and `93 / 2 < Im(s) ≤ 50`. -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 93 / 2 < s.im → s.im ≤ 50 → riemannZeta s ≠ 0

/-- Eleventh-and-twelfth-zero crossing rectangle in the upper right half-strip: no off-line zeros
with `1 / 2 < Re(s) < 1` and `50 < Im(s) ≤ 113 / 2`. -/
def H3 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 50 < s.im → s.im ≤ 113 / 2 → riemannZeta s ≠ 0

/-- Nonvanishing of `riemannZeta` on the remaining open interior above height `113 / 2`
and to the left of the Vinogradov-Korobov zero-free boundary. -/
def H4 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re →
    s.re < 1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ)) →
    113 / 2 < s.im → riemannZeta s ≠ 0

theorem main :
    H1 → H2 → H3 → H4 →
      OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 s hs_gt hs_lt him_gt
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
  by_cases h465 : s.im ≤ 93 / 2
  · exact h1 s hs_gt hs_lt1 him_gt h465
  · have him_gt465 : 93 / 2 < s.im := not_le.mp h465
    by_cases h50 : s.im ≤ 50
    · exact h2 s hs_gt hs_lt1 him_gt465 h50
    · have him_gt50 : 50 < s.im := not_le.mp h50
      by_cases h565 : s.im ≤ 113 / 2
      · exact h3 s hs_gt hs_lt1 him_gt50 h565
      · exact h4 s hs_gt hs_lt (not_le.mp h565)

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
