import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing

-- Credit: @bigdegenenergy

/-!
# Upper Right Half-Strip Decomposition of `RiemannHypothesis`

Using nonvanishing on `1 ≤ s.re` (`riemannZeta_ne_zero_of_one_le_re`), the functional equation
(`completedRiemannZeta_one_sub`), and conjugation symmetry (`riemannZeta_conj`), any nontrivial
zero of `riemannZeta` off the critical line reflects to a zero `w` in the upper right half-strip
`1 / 2 < w.re < 1`, `0 ≤ w.im`.

We split this upper right half-strip into three disjoint regions:
* `H1`: Low-height rectangle `1 / 2 < s.re < 1`, `0 ≤ s.im ≤ 4 / 5` (settled unconditionally by
  the Euler-Maclaurin continuation of `riemannZeta`).
* `H2`: Explicit polynomial zero-free region near `Re(s) = 1`,
  `1 - 1 / (200000000 * (s.im + 2) ^ 5) ≤ s.re < 1` for `4 / 5 < s.im` (settled unconditionally
  by the Hadamard-de la Vallee Poussin 3-4-1 product bound and Cauchy derivative estimate).
* `H3`: Remaining interior of the upper right half-strip,
  `1 / 2 < s.re < 1 - 1 / (200000000 * (s.im + 2) ^ 5)` and `4 / 5 < s.im`.
-/

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1

private lemma nontrivial_zero_strip {s : ℂ} (hs0 : riemannZeta s = 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) (hs1 : s ≠ 1) :
    0 < s.re ∧ s.re < 1 ∧ riemannZeta (1 - s) = 0 := by
  have hs_lt : s.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hs0
  have hs_ne0 : s ≠ 0 := by
    intro h0
    rw [h0, riemannZeta_zero] at hs0
    norm_num at hs0
  have hgamma_ne0 : Complex.Gammaℝ s ≠ 0 := by
    intro hg0
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg0
    cases n with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, neg_zero] at hn
      exact hs_ne0 hn
    | succ k =>
      apply htriv
      refine ⟨k, ?_⟩
      rw [hn]
      push_cast
      ring
  have hcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs_ne0] at hs0
    exact (div_eq_zero_iff.mp hs0).resolve_right hgamma_ne0
  have h1s_ne0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h1s_zero : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero h1s_ne0, completedRiemannZeta_one_sub, hcomp, zero_div]
  have hs_pos : 0 < s.re := by
    by_contra hle
    have h1s_ge : 1 ≤ (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact riemannZeta_ne_zero_of_one_le_re h1s_ge h1s_zero
  exact ⟨hs_pos, hs_lt, h1s_zero⟩

/-- Low-height rectangle in the upper right half-strip: no zeros with `1/2 < Re(s) < 1`
and `0 ≤ Im(s) ≤ 4/5`. -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → s.im ≤ 4 / 5 → riemannZeta s ≠ 0

/-- Explicit polynomial zero-free region near `Re(s) = 1` for `Im(s) > 4/5`. -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 4 / 5 < s.im →
    1 - 1 / (200000000 * (s.im + 2) ^ 5) ≤ s.re → riemannZeta s ≠ 0

/-- Nonvanishing of `riemannZeta` on the remaining open interior of the upper right half-strip. -/
def H3 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 - 1 / (200000000 * (s.im + 2) ^ 5) →
    4 / 5 < s.im → riemannZeta s ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1.H1 := by
  intro h1 h2 h3 s hs0 htriv hs1
  have hupper : ∀ w : ℂ, 1 / 2 < w.re → w.re < 1 → 0 ≤ w.im → riemannZeta w ≠ 0 := by
    intro w hw_gt hw_lt hw_im
    by_cases hlow : w.im ≤ 4 / 5
    · exact h1 w hw_gt hw_lt hw_im hlow
    · have hhigh : 4 / 5 < w.im := not_le.mp hlow
      by_cases hnear : 1 - 1 / (200000000 * (w.im + 2) ^ 5) ≤ w.re
      · exact h2 w hw_gt hw_lt hhigh hnear
      · exact h3 w hw_gt (not_le.mp hnear) hhigh
  have hright : ∀ w : ℂ, 1 / 2 < w.re → w.re < 1 → riemannZeta w ≠ 0 := by
    intro w hw_gt hw_lt
    by_cases him : 0 ≤ w.im
    · exact hupper w hw_gt hw_lt him
    · intro hw0
      have hconj0 : riemannZeta (starRingEnd ℂ w) = 0 := by
        rw [riemannZeta_conj, hw0, map_zero]
      have hcre : (starRingEnd ℂ w).re = w.re := Complex.conj_re w
      have hcim : 0 ≤ (starRingEnd ℂ w).im := by
        rw [Complex.conj_im]
        linarith
      exact hupper (starRingEnd ℂ w) (by linarith) (by linarith) hcim hconj0
  obtain ⟨hs_pos, hs_lt, h1s_zero⟩ := nontrivial_zero_strip hs0 htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1s_gt : 1 / 2 < (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have h1s_lt : (1 - s).re < 1 := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact hright (1 - s) h1s_gt h1s_lt h1s_zero
  · exact hright s hgt hs_lt hs0

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1
