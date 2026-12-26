import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Credit: @bigdegenenergy

/-!
Littlewood Zero-Free Region and Shifted Fourth-Order Low-Height Decomposition of `RiemannHypothesis`.

We refine the remaining open interior
`OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1.H3`
(`1 / 2 < s.re < 1 - 1 / (5000 * Real.log (s.im + 2))`, `5 < s.im`)
into three regions:
* `H1`: Extended low-height rectangle `1 / 2 < s.re < 1`, `5 < s.im ≤ 10` (settled
  unconditionally by shifted fourth-order Euler-Maclaurin summation of `riemannZeta` from `N = 2`).
* `H2`: Explicit Littlewood zero-free region near `Re(s) = 1`,
  `1 - Real.log (Real.log (s.im + 16)) / (20000 * Real.log (s.im + 16)) ≤ s.re < 1` for `10 < s.im`
  (settled unconditionally by `q`-fold Weyl differencing, Kusmin-Landau exponential sum bounds,
  truncated Euler-Maclaurin, Landau's lemma, and the 3-4-1 inequality).
* `H3`: Remaining open interior
  `1 / 2 < s.re < 1 - Real.log (Real.log (s.im + 16)) / (20000 * Real.log (s.im + 16))`
  with `10 < s.im`.
-/

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1

/-- Extended low-height rectangle in the upper right half-strip: no zeros with
`1 / 2 < Re(s) < 1` and `5 < Im(s) ≤ 10`. -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 5 < s.im → s.im ≤ 10 → riemannZeta s ≠ 0

/-- Explicit Littlewood zero-free region near `Re(s) = 1` for `Im(s) > 10`. -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 10 < s.im →
    1 - Real.log (Real.log (s.im + 16)) / (20000 * Real.log (s.im + 16)) ≤ s.re →
    riemannZeta s ≠ 0

/-- Nonvanishing of `riemannZeta` on the remaining open interior above height `10`
and to the left of Littlewood's zero-free boundary. -/
def H3 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re →
    s.re < 1 - Real.log (Real.log (s.im + 16)) / (20000 * Real.log (s.im + 16)) →
    10 < s.im → riemannZeta s ≠ 0

theorem main :
    H1 → H2 → H3 → OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 s hs_gt hs_lt him_gt
  have hlog_pos : 0 < Real.log (s.im + 2) := Real.log_pos (by linarith)
  have hden_pos : 0 < (5000 : ℝ) * Real.log (s.im + 2) := by positivity
  have hinv_pos : 0 < 1 / ((5000 : ℝ) * Real.log (s.im + 2)) := one_div_pos.mpr hden_pos
  have hs_lt1 : s.re < 1 := by linarith
  by_cases hlow : s.im ≤ 10
  · exact h1 s hs_gt hs_lt1 him_gt hlow
  · have hhigh : 10 < s.im := not_le.mp hlow
    by_cases hnear :
        1 - Real.log (Real.log (s.im + 16)) / (20000 * Real.log (s.im + 16)) ≤ s.re
    · exact h2 s hs_gt hs_lt1 hhigh hnear
    · exact h3 s hs_gt (not_le.mp hnear) hhigh

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1
