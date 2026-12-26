import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

-- Credit: @bigdegenenergy

/-!
Vinogradov-Korobov Zero-Free Region and Low-Height Decomposition of `RiemannHypothesis`.

We refine the remaining open interior
`OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3`
(`1 / 2 < s.re < 1 - Real.log (Real.log (s.im + 16)) / (20000 * Real.log (s.im + 16))`, `10 < s.im`)
into three regions:
* `H1`: Extended low-height rectangle `1 / 2 < s.re < 1`, `10 < s.im ≤ 13` (settled unconditionally
  by shifted fourth-order Euler-Maclaurin summation of `riemannZeta` from `N = 4`).
* `H2`: Explicit Vinogradov-Korobov zero-free region near `Re(s) = 1`,
  `1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) * (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ)) ≤ s.re < 1`
  for `13 < s.im` (settled unconditionally by Vinogradov's mean value theorem, Richert's zeta growth
  bound, Landau's lemma, and the 3-4-1 inequality).
* `H3`: Remaining open interior above height `13` and to the left of the Vinogradov-Korobov
  zero-free boundary.
-/

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Extended low-height rectangle in the upper right half-strip: no zeros with
`1 / 2 < Re(s) < 1` and `10 < Im(s) ≤ 13`. -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 10 < s.im → s.im ≤ 13 → riemannZeta s ≠ 0

/-- Explicit Vinogradov-Korobov zero-free region near `Re(s) = 1` for `Im(s) > 13`. -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 13 < s.im →
    1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ)) ≤ s.re →
    riemannZeta s ≠ 0

/-- Nonvanishing of `riemannZeta` on the remaining open interior above height `13`
and to the left of the Vinogradov-Korobov zero-free boundary. -/
def H3 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re →
    s.re < 1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ)) →
    13 < s.im → riemannZeta s ≠ 0

theorem main :
    H1 → H2 → H3 →
      OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 s hs_gt hs_lt him_gt
  have hexp_lt : Real.exp 1 < s.im + 16 := by
    have he := Real.exp_one_lt_d9
    linarith
  have hlog_gt1 : 1 < Real.log (s.im + 16) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlog_pos : 0 < Real.log (s.im + 16) := by linarith
  have hloglog_pos : 0 < Real.log (Real.log (s.im + 16)) := Real.log_pos hlog_gt1
  have hfrac_pos : 0 < Real.log (Real.log (s.im + 16)) / (20000 * Real.log (s.im + 16)) := by
    positivity
  have hs_lt1 : s.re < 1 := by linarith
  by_cases hlow : s.im ≤ 13
  · exact h1 s hs_gt hs_lt1 him_gt hlow
  · have hhigh : 13 < s.im := not_le.mp hlow
    by_cases hnear :
        1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
          (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ)) ≤ s.re
    · exact h2 s hs_gt hs_lt1 hhigh hnear
    · exact h3 s hs_gt (not_le.mp hnear) hhigh

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
