import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Unconditional proof of the effective truncated Perron formula
  OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1.

For every N >= 2, modulus d >= 1, Dirichlet character chi mod d, and 1 <= x <= N,
at y = x + 1/2, c = 1 + 1 / log(N + 2), T = N^(1/2):
  ||sum_{1 <= m <= x} Lambda(m) chi(m) - (1 / (2 pi)) int_{-T}^{T} (-L'/L(c + it, chi)) y^{c+it}/(c+it) dt||
    <= C * N^(17/32).

Proof outline:
  1. Exact rectangle boundary integral int_{partial([-R, c] x [-T, T])} (1 / s) ds = 2 pi I
     via arctan antiderivatives and arctan(x) + arctan(1/x) = pi / 2.
  2. Single-term effective truncated Perron bound for u > 0, u != 1:
     ||(1 / (2 pi)) int_{-T}^{T} u^{c+it}/(c+it) dt - 1_{u > 1}|| <= u^c / (pi * T * |log u|),
     via Cauchy-Goursat on rectangles [c, R] x [-T, T] (for u < 1) and [-R, c] x [-T, T] (for u > 1).
  3. Term-by-term integration of LSeries (chi * Lambda) = -L'/L on Re(s) = c > 1.
  4. Dyadic Chebyshev bound sum_{m >= 1} Lambda(m) / m^c <= 48 * log(N + 2), harmonic near-term
     bound, and elementary log(N + 2) <= 128 * N^(1/64) to close the O(sqrt(N) (log N)^2) bound.
-/

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1

open Filter MeasureTheory Complex
open scoped BigOperators Topology Interval

section ElementaryIntegrals

private lemma integral_div_sq_add_sq {d a b : ℝ} (hd : d ≠ 0) :
    ∫ t in a..b, d / (d ^ 2 + t ^ 2) = Real.arctan (b / d) - Real.arctan (a / d) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.arctan (x / d)) (d / (d ^ 2 + t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x / d) (1 / d) t := (hasDerivAt_id t).div_const d
    have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / d))
        ((1 + (t / d) ^ 2)⁻¹ * (1 / d)) t := by
      simpa [div_eq_mul_inv, mul_comm] using h1.arctan
    have heq : (1 + (t / d) ^ 2)⁻¹ * (1 / d) = d / (d ^ 2 + t ^ 2) := by
      have hd2 : d ^ 2 + t ^ 2 ≠ 0 := by positivity
      field_simp [hd, hd2]
    rwa [heq] at h2
  have hcont : Continuous (fun t : ℝ => d / (d ^ 2 + t ^ 2)) := by
    refine continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun t => ?_
    positivity
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)

private lemma integral_odd_div_sq_add_sq {d T : ℝ} (_hd : d ≠ 0) :
    ∫ t in (-T)..T, t / (d ^ 2 + t ^ 2) = 0 := by
  have hneg : ∫ t in (-T)..T, (-t) / (d ^ 2 + (-t) ^ 2) =
      ∫ t in (-T)..T, t / (d ^ 2 + t ^ 2) := by
    have h := intervalIntegral.integral_comp_neg (f := fun t : ℝ => t / (d ^ 2 + t ^ 2))
      (a := -T) (b := T)
    simpa [neg_neg] using h
  have hsimp : (fun t : ℝ => (-t) / (d ^ 2 + (-t) ^ 2)) =
      fun t : ℝ => -(t / (d ^ 2 + t ^ 2)) := by
    ext t; ring
  rw [hsimp, intervalIntegral.integral_neg] at hneg
  linarith

private lemma integral_vertical_inv {a T : ℝ} (ha : a ≠ 0) :
    ∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I)⁻¹ = ((2 * Real.arctan (T / a) : ℝ) : ℂ) := by
  have hrew : ∀ t : ℝ, ((a : ℂ) + (t : ℂ) * I)⁻¹ =
      ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) + ((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I := by
    intro t
    have hden_r : a ^ 2 + t ^ 2 ≠ 0 := by positivity
    have hden_c : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_r
    apply inv_eq_of_mul_eq_one_right
    push_cast
    field_simp [hden_c]
    ring_nf
    simp [I_sq]
  simp_rw [hrew]
  have hc1 : Continuous (fun t : ℝ => ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun t => by positivity
  have hc2 : Continuous (fun t : ℝ => ((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * I) := by
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
    exact continuous_neg.div (continuous_const.add (continuous_id.pow 2)) fun t => by positivity
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have h1 : ∫ t in (-T)..T, a / (a ^ 2 + t ^ 2) = 2 * Real.arctan (T / a) := by
    rw [integral_div_sq_add_sq ha, neg_div, Real.arctan_neg]
    ring
  have h2 : ∫ t in (-T)..T, -t / (a ^ 2 + t ^ 2) = 0 := by
    have hneg_eq : (fun t : ℝ => -t / (a ^ 2 + t ^ 2)) = fun t : ℝ => -(t / (a ^ 2 + t ^ 2)) := by
      ext t; ring
    rw [hneg_eq, intervalIntegral.integral_neg, integral_odd_div_sq_add_sq ha, neg_zero]
  rw [h1, h2]
  simp

private lemma integral_horiz_inv_diff {R c T : ℝ} (hT : 0 < T) :
    (∫ σ in (-R)..c, ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹) -
      (∫ σ in (-R)..c, ((σ : ℂ) + (T : ℂ) * I)⁻¹) =
      (2 * I) * ((Real.arctan (c / T) + Real.arctan (R / T) : ℝ) : ℂ) := by
  have hc1 : Continuous (fun σ : ℝ => ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun σ => ?_
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hc2 : Continuous (fun σ : ℝ => ((σ : ℂ) + (T : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun σ => ?_
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hsub : ∀ σ : ℝ, ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹ - ((σ : ℂ) + (T : ℂ) * I)⁻¹ =
      (2 * I) * ((T / (T ^ 2 + σ ^ 2) : ℝ) : ℂ) := by
    intro σ
    have hden_r : T ^ 2 + σ ^ 2 ≠ 0 := by positivity
    have hden_c : (T : ℂ) ^ 2 + (σ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_r
    have hz1 : (σ : ℂ) - (T : ℂ) * I ≠ 0 := by
      intro h; have him := congrArg Complex.im h; simp at him; linarith
    have hz2 : (σ : ℂ) + (T : ℂ) * I ≠ 0 := by
      intro h; have him := congrArg Complex.im h; simp at him; linarith
    rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
    push_cast
    field_simp [hz1, hz2, hden_c]
    ring_nf
    simp
  simp_rw [hsub]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_div_sq_add_sq hT.ne', neg_div, Real.arctan_neg, sub_neg_eq_add]

private lemma rect_boundary_inv {R c T : ℝ} (hR : 0 < R) (hc : 0 < c) (hT : 0 < T) :
    (∫ σ in (-R)..c, ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹) -
      (∫ σ in (-R)..c, ((σ : ℂ) + (T : ℂ) * I)⁻¹) +
      I • (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I)⁻¹) -
      I • (∫ t in (-T)..T, (((-R : ℝ) : ℂ) + (t : ℂ) * I)⁻¹) =
      2 * (Real.pi : ℂ) * I := by
  rw [integral_horiz_inv_diff hT, integral_vertical_inv hc.ne',
    integral_vertical_inv (neg_ne_zero.mpr hR.ne')]
  have h1 : Real.arctan (c / T) + Real.arctan (T / c) = Real.pi / 2 := by
    have hinv : Real.arctan (T / c) = Real.arctan (c / T)⁻¹ := by rw [inv_div]
    rw [hinv, Real.arctan_inv_of_pos (div_pos hc hT)]
    ring
  have h2 : Real.arctan (R / T) + Real.arctan (T / R) = Real.pi / 2 := by
    have hinv : Real.arctan (T / R) = Real.arctan (R / T)⁻¹ := by rw [inv_div]
    rw [hinv, Real.arctan_inv_of_pos (div_pos hR hT)]
    ring
  have hneg : Real.arctan (T / -R) = -Real.arctan (T / R) := by
    rw [div_neg, Real.arctan_neg]
  rw [hneg, smul_eq_mul, smul_eq_mul]
  have hsum_r : Real.arctan (c / T) + Real.arctan (R / T) +
      Real.arctan (T / c) + Real.arctan (T / R) = Real.pi := by linarith
  have hsum_c : ((Real.arctan (c / T) + Real.arctan (R / T) +
      Real.arctan (T / c) + Real.arctan (T / R) : ℝ) : ℂ) = (Real.pi : ℂ) := by
    exact_mod_cast hsum_r
  calc (2 * I) * ↑(Real.arctan (c / T) + Real.arctan (R / T)) +
        I * ↑(2 * Real.arctan (T / c)) -
        I * ↑(2 * -Real.arctan (T / R))
      = 2 * ((Real.arctan (c / T) + Real.arctan (R / T) +
          Real.arctan (T / c) + Real.arctan (T / R) : ℝ) : ℂ) * I := by
        push_cast; ring
    _ = 2 * (Real.pi : ℂ) * I := by rw [hsum_c]

end ElementaryIntegrals

section SingleTermPerron

private lemma cpow_ofReal_eq_exp {u : ℝ} (hu : 0 < u) (s : ℂ) :
    (u : ℂ) ^ s = Complex.exp (s * (Real.log u : ℂ)) := by
  have hu_ne : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.ofReal_log hu.le, mul_comm]

private lemma norm_cpow_div_le {u σ t : ℝ} (hu : 0 < u) :
    ‖(u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ =
      u ^ σ / ‖(σ : ℂ) + (t : ℂ) * I‖ := by
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp

private lemma horiz_rpow_integral_lt_one {u c R T : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hcR : c ≤ R) (hT : 0 < T) (ε : ℝ) (hε : |ε| = T) :
    ‖∫ σ in c..R, (u : ℂ) ^ ((σ : ℂ) + (ε : ℂ) * I) / ((σ : ℂ) + (ε : ℂ) * I)‖ ≤
      u ^ c / (T * |Real.log u|) := by
  have hlog_neg : Real.log u < 0 := Real.log_neg hu0 hu1
  have habs_log : |Real.log u| = -Real.log u := abs_of_neg hlog_neg
  have habs_log_pos : 0 < |Real.log u| := abs_pos.mpr hlog_neg.ne
  have hnorm_le : ∀ σ ∈ Set.Icc c R,
      ‖(u : ℂ) ^ ((σ : ℂ) + (ε : ℂ) * I) / ((σ : ℂ) + (ε : ℂ) * I)‖ ≤ u ^ σ / T := by
    intro σ _
    rw [norm_cpow_div_le hu0]
    have hT_le : T ≤ ‖(σ : ℂ) + (ε : ℂ) * I‖ := by
      have h1 := Complex.abs_im_le_norm ((σ : ℂ) + (ε : ℂ) * I)
      simpa [hε] using h1
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu0.le σ) hT hT_le
  have hint_rhs : IntervalIntegrable (fun σ : ℝ => u ^ σ / T) volume c R := by
    have hc_rpow : Continuous (fun σ : ℝ => u ^ σ / T) :=
      (continuous_const.rpow continuous_id fun _ => Or.inl hu0.ne').div_const T
    exact hc_rpow.intervalIntegrable c R
  have h1 : ‖∫ σ in c..R, (u : ℂ) ^ ((σ : ℂ) + (ε : ℂ) * I) / ((σ : ℂ) + (ε : ℂ) * I)‖ ≤
      ∫ σ in c..R, u ^ σ / T := by
    refine intervalIntegral.norm_integral_le_of_norm_le hcR ?_ hint_rhs
    filter_upwards with σ hσ
    exact hnorm_le σ ⟨le_of_lt hσ.1, hσ.2⟩
  have h2 : ∫ σ in c..R, u ^ σ / T = (u ^ c - u ^ R) / (T * (-Real.log u)) := by
    have hderiv : ∀ σ ∈ Set.uIcc c R,
        HasDerivAt (fun x : ℝ => u ^ x / (T * Real.log u)) (u ^ σ / T) σ := by
      intro σ _
      have hd1 : HasDerivAt (fun x : ℝ => u ^ x) (u ^ σ * Real.log u) σ := by
        simpa [mul_comm] using (hasDerivAt_id σ).const_rpow (a := u) hu0
      have hd2 := hd1.div_const (T * Real.log u)
      have heq : u ^ σ * Real.log u / (T * Real.log u) = u ^ σ / T := by
        field_simp [hT.ne', hlog_neg.ne]
      rwa [heq] at hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs]
    field_simp [hT.ne', hlog_neg.ne]
    ring
  have huR_nn : 0 ≤ u ^ R := Real.rpow_nonneg hu0.le R
  have h3 : (u ^ c - u ^ R) / (T * (-Real.log u)) ≤ u ^ c / (T * |Real.log u|) := by
    rw [habs_log]
    exact div_le_div_of_nonneg_right (by linarith) (by nlinarith)
  exact le_trans h1 (h2 ▸ h3)

private lemma horiz_rpow_integral_gt_one {u R c T : ℝ}
    (hu1 : 1 < u) (hRc : -R ≤ c) (hT : 0 < T) (ε : ℝ) (hε : |ε| = T) :
    ‖∫ σ in (-R)..c, (u : ℂ) ^ ((σ : ℂ) + (ε : ℂ) * I) / ((σ : ℂ) + (ε : ℂ) * I)‖ ≤
      u ^ c / (T * |Real.log u|) := by
  have hu0 : 0 < u := by linarith
  have hlog_pos : 0 < Real.log u := Real.log_pos hu1
  have habs_log : |Real.log u| = Real.log u := abs_of_pos hlog_pos
  have hnorm_le : ∀ σ ∈ Set.Icc (-R) c,
      ‖(u : ℂ) ^ ((σ : ℂ) + (ε : ℂ) * I) / ((σ : ℂ) + (ε : ℂ) * I)‖ ≤ u ^ σ / T := by
    intro σ _
    rw [norm_cpow_div_le hu0]
    have hT_le : T ≤ ‖(σ : ℂ) + (ε : ℂ) * I‖ := by
      have h1 := Complex.abs_im_le_norm ((σ : ℂ) + (ε : ℂ) * I)
      simpa [hε] using h1
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu0.le σ) hT hT_le
  have hint_rhs : IntervalIntegrable (fun σ : ℝ => u ^ σ / T) volume (-R) c := by
    have hc_rpow : Continuous (fun σ : ℝ => u ^ σ / T) :=
      (continuous_const.rpow continuous_id fun _ => Or.inl hu0.ne').div_const T
    exact hc_rpow.intervalIntegrable (-R) c
  have h1 : ‖∫ σ in (-R)..c, (u : ℂ) ^ ((σ : ℂ) + (ε : ℂ) * I) / ((σ : ℂ) + (ε : ℂ) * I)‖ ≤
      ∫ σ in (-R)..c, u ^ σ / T := by
    refine intervalIntegral.norm_integral_le_of_norm_le hRc ?_ hint_rhs
    filter_upwards with σ hσ
    exact hnorm_le σ ⟨le_of_lt hσ.1, hσ.2⟩
  have h2 : ∫ σ in (-R)..c, u ^ σ / T = (u ^ c - u ^ (-R)) / (T * Real.log u) := by
    have hderiv : ∀ σ ∈ Set.uIcc (-R) c,
        HasDerivAt (fun x : ℝ => u ^ x / (T * Real.log u)) (u ^ σ / T) σ := by
      intro σ _
      have hd1 : HasDerivAt (fun x : ℝ => u ^ x) (u ^ σ * Real.log u) σ := by
        simpa [mul_comm] using (hasDerivAt_id σ).const_rpow (a := u) hu0
      have hd2 := hd1.div_const (T * Real.log u)
      have heq : u ^ σ * Real.log u / (T * Real.log u) = u ^ σ / T := by
        field_simp [hT.ne', hlog_pos.ne']
      rwa [heq] at hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs]
    ring
  have huR_nn : 0 ≤ u ^ (-R) := Real.rpow_nonneg hu0.le (-R)
  have h3 : (u ^ c - u ^ (-R)) / (T * Real.log u) ≤ u ^ c / (T * |Real.log u|) := by
    rw [habs_log]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact le_trans h1 (h2 ▸ h3)

private lemma single_term_perron_lt_one {u c T : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖(1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-T)..T, (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
      u ^ c / (Real.pi * T * |Real.log u|) := by
  set f : ℂ → ℂ := fun s => (u : ℂ) ^ s / s
  have hbound_R : ∀ R : ℝ, c < R →
      ‖∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)‖ ≤
        2 * (u ^ c / (T * |Real.log u|)) + (2 * T) * (u ^ R / R) := by
    intro R hR
    have hRpos : 0 < R := by linarith
    have hdiff : DifferentiableOn ℂ f (Set.uIcc c R ×ℂ Set.uIcc (-T) T) := by
      intro s hs
      have hre : c ≤ s.re := by
        have h1 : s.re ∈ Set.uIcc c R := hs.1
        rw [Set.uIcc_of_le hR.le] at h1
        exact h1.1
      have hs_ne : s ≠ 0 := fun h => by rw [h] at hre; simp at hre; linarith
      have hd_pow : DifferentiableAt ℂ (fun z : ℂ => (u : ℂ) ^ z) s := by
        have : (fun z : ℂ => (u : ℂ) ^ z) = fun z : ℂ => Complex.exp (z * (Real.log u : ℂ)) := by
          ext z; exact cpow_ofReal_eq_exp hu0 z
        rw [this]
        exact (differentiableAt_id.mul (differentiableAt_const _)).cexp
      exact (hd_pow.div differentiableAt_id hs_ne).differentiableWithinAt
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((c : ℂ) + ((-T : ℝ) : ℂ) * I) ((R : ℂ) + (T : ℂ) * I) (by simpa using hdiff)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at hrect
    have hrearr :
        I * (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) =
          (∫ σ in c..R, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ σ in c..R, f ((σ : ℂ) + (T : ℂ) * I)) +
          I * (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)) := by
      simp only [smul_eq_mul] at hrect
      linear_combination -hrect
    have hnorm_eq : ‖∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)‖ =
        ‖I * (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I))‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    rw [hnorm_eq, hrearr]
    have hbot := horiz_rpow_integral_lt_one hu0 hu1 hR.le hT (-T) (by rw [abs_neg, abs_of_pos hT])
    have htop := horiz_rpow_integral_lt_one hu0 hu1 hR.le hT T (abs_of_pos hT)
    have hright : ‖I * (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I))‖ ≤ (2 * T) * (u ^ R / R) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hconst : ∀ t ∈ Set.uIoc (-T) T, ‖f ((R : ℂ) + (t : ℂ) * I)‖ ≤ u ^ R / R := by
        intro t _
        simp only [f]
        rw [norm_cpow_div_le hu0]
        have hRle : R ≤ ‖(R : ℂ) + (t : ℂ) * I‖ := by
          have h1 := Complex.abs_re_le_norm ((R : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hRpos] using h1
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu0.le R) hRpos hRle
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hconst
      rw [show |T - (-T)| = 2 * T by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hle
      linarith
    have htri1 := norm_add_le
      ((∫ σ in c..R, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ σ in c..R, f ((σ : ℂ) + (T : ℂ) * I)))
      (I * (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)))
    have htri2 := norm_sub_le
      (∫ σ in c..R, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I))
      (∫ σ in c..R, f ((σ : ℂ) + (T : ℂ) * I))
    linarith
  have htend : Tendsto (fun R : ℝ => 2 * (u ^ c / (T * |Real.log u|)) + (2 * T) * (u ^ R / R))
      atTop (𝓝 (2 * (u ^ c / (T * |Real.log u|)))) := by
    have huR_zero : Tendsto (fun R : ℝ => u ^ R) atTop (𝓝 0) := by
      have h1 : (fun R : ℝ => u ^ R) = fun R : ℝ => Real.exp (Real.log u * R) := by
        ext R; rw [Real.rpow_def_of_pos hu0]
      rw [h1]
      have hlog_neg : Real.log u < 0 := Real.log_neg hu0 hu1
      have hmul : Tendsto (fun R : ℝ => Real.log u * R) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg hlog_neg tendsto_id
      exact Real.tendsto_exp_atBot.comp hmul
    have hinv_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hdiv_zero : Tendsto (fun R : ℝ => u ^ R / R) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using huR_zero.mul hinv_zero
    have hmul_zero : Tendsto (fun R : ℝ => (2 * T) * (u ^ R / R)) atTop (𝓝 0) := by
      simpa using hdiv_zero.const_mul (2 * T)
    simpa using tendsto_const_nhds.add hmul_zero
  have hmain : ‖∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)‖ ≤
      2 * (u ^ c / (T * |Real.log u|)) := by
    refine ge_of_tendsto htend ?_
    filter_upwards [Filter.eventually_gt_atTop c] with R hR
    exact hbound_R R hR
  rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog_pos : 0 < |Real.log u| := abs_pos.mpr (Real.log_neg hu0 hu1).ne
  calc (1 / (2 * Real.pi)) * ‖∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)‖
      ≤ (1 / (2 * Real.pi)) * (2 * (u ^ c / (T * |Real.log u|))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = u ^ c / (Real.pi * T * |Real.log u|) := by field_simp [hpi.ne', hT.ne', hlog_pos.ne']

private lemma single_term_perron_gt_one {u c T : ℝ}
    (hu1 : 1 < u) (hc : 0 < c) (hT : 0 < T) :
    ‖(1 / (2 * (Real.pi : ℂ))) *
        (∫ t in (-T)..T, (u : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) - 1‖ ≤
      u ^ c / (Real.pi * T * |Real.log u|) := by
  have hu0 : 0 < u := by linarith
  set f : ℂ → ℂ := fun s => (u : ℂ) ^ s / s
  set g : ℂ → ℂ := fun s => if s = 0 then (Real.log u : ℂ) else ((u : ℂ) ^ s - 1) / s
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : s = 0
    · subst hs
      have hd : HasDerivAt (fun z : ℂ => (u : ℂ) ^ z) (Real.log u : ℂ) 0 := by
        have heq : (fun z : ℂ => (u : ℂ) ^ z) = fun z : ℂ => Complex.exp (z * (Real.log u : ℂ)) := by
          ext z; exact cpow_ofReal_eq_exp hu0 z
        rw [heq]
        have h1 : HasDerivAt (fun z : ℂ => z * (Real.log u : ℂ)) (Real.log u : ℂ) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).mul_const (Real.log u : ℂ)
        simpa using h1.cexp
      have htend := hasDerivAt_iff_tendsto_slope_zero.mp hd
      have hg0 : g 0 = (Real.log u : ℂ) := by simp [g]
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hg0]
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z ≠ 0 := hz
      simp [g, hz0, smul_eq_mul, inv_mul_eq_div]
    · have hcont_quot : ContinuousAt (fun z : ℂ => ((u : ℂ) ^ z - 1) / z) s := by
        have hc_pow : Continuous (fun z : ℂ => (u : ℂ) ^ z) := by
          have heq : (fun z : ℂ => (u : ℂ) ^ z) = fun z : ℂ => Complex.exp (z * (Real.log u : ℂ)) := by
            ext z; exact cpow_ofReal_eq_exp hu0 z
          rw [heq]; fun_prop
        exact ((hc_pow.continuousAt.sub continuousAt_const).div continuousAt_id hs)
      refine hcont_quot.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hs] with z hz
      simp [g, hz]
  have hg_diff : ∀ s : ℂ, s ≠ 0 → DifferentiableAt ℂ g s := by
    intro s hs
    have hd_quot : DifferentiableAt ℂ (fun z : ℂ => ((u : ℂ) ^ z - 1) / z) s := by
      have hd_pow : DifferentiableAt ℂ (fun z : ℂ => (u : ℂ) ^ z) s := by
        have heq : (fun z : ℂ => (u : ℂ) ^ z) = fun z : ℂ => Complex.exp (z * (Real.log u : ℂ)) := by
          ext z; exact cpow_ofReal_eq_exp hu0 z
        rw [heq]
        exact (differentiableAt_id.mul (differentiableAt_const _)).cexp
      exact (hd_pow.sub (differentiableAt_const _)).div differentiableAt_id hs
    refine hd_quot.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    simp [g, hz]
  have hbound_R : ∀ R : ℝ, 0 < R →
      ‖(∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) - 2 * (Real.pi : ℂ)‖ ≤
        2 * (u ^ c / (T * |Real.log u|)) + (2 * T) * (u ^ (-R) / R) := by
    intro R hR
    have hg_rect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g
      (((-R : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I) ((c : ℂ) + (T : ℂ) * I)
      ({0} : Set ℂ) (Set.countable_singleton 0) hg_cont.continuousOn
      (fun z hz => hg_diff z hz.2)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at hg_rect
    have hinv_rect := rect_boundary_inv hR hc hT
    -- On all four boundary edges, s != 0, so f s = g s + s⁻¹
    have hf_eq : ∀ s : ℂ, s ≠ 0 → f s = g s + s⁻¹ := by
      intro s hs; simp only [f, g, if_neg hs]; ring
    have hedge_bot : ∫ σ in (-R)..c, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) =
        (∫ σ in (-R)..c, g ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
        (∫ σ in (-R)..c, ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹) := by
      have hc_g : Continuous (fun σ : ℝ => g ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) :=
        hg_cont.comp (by fun_prop)
      have hc_inv : Continuous (fun σ : ℝ => ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹) :=
        Continuous.inv₀ (by fun_prop) fun σ h => by
          have him := congrArg Complex.im h; simp at him; linarith
      rw [← intervalIntegral.integral_add (hc_g.intervalIntegrable _ _)
        (hc_inv.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun σ _ => hf_eq _ fun h => ?_
      have him := congrArg Complex.im h; simp at him; linarith
    have hedge_top : ∫ σ in (-R)..c, f ((σ : ℂ) + (T : ℂ) * I) =
        (∫ σ in (-R)..c, g ((σ : ℂ) + (T : ℂ) * I)) +
        (∫ σ in (-R)..c, ((σ : ℂ) + (T : ℂ) * I)⁻¹) := by
      have hc_g : Continuous (fun σ : ℝ => g ((σ : ℂ) + (T : ℂ) * I)) :=
        hg_cont.comp (by fun_prop)
      have hc_inv : Continuous (fun σ : ℝ => ((σ : ℂ) + (T : ℂ) * I)⁻¹) :=
        Continuous.inv₀ (by fun_prop) fun σ h => by
          have him := congrArg Complex.im h; simp at him; linarith
      rw [← intervalIntegral.integral_add (hc_g.intervalIntegrable _ _)
        (hc_inv.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun σ _ => hf_eq _ fun h => ?_
      have him := congrArg Complex.im h; simp at him; linarith
    have hedge_right : ∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) =
        (∫ t in (-T)..T, g ((c : ℂ) + (t : ℂ) * I)) +
        (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I)⁻¹) := by
      have hc_g : Continuous (fun t : ℝ => g ((c : ℂ) + (t : ℂ) * I)) :=
        hg_cont.comp (by fun_prop)
      have hc_inv : Continuous (fun t : ℝ => ((c : ℂ) + (t : ℂ) * I)⁻¹) :=
        Continuous.inv₀ (by fun_prop) fun t h => by
          have hre := congrArg Complex.re h; simp at hre; linarith
      rw [← intervalIntegral.integral_add (hc_g.intervalIntegrable _ _)
        (hc_inv.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun t _ => hf_eq _ fun h => ?_
      have hre := congrArg Complex.re h; simp at hre; linarith
    have hedge_left : ∫ t in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I) =
        (∫ t in (-T)..T, g (((-R : ℝ) : ℂ) + (t : ℂ) * I)) +
        (∫ t in (-T)..T, (((-R : ℝ) : ℂ) + (t : ℂ) * I)⁻¹) := by
      have hc_g : Continuous (fun t : ℝ => g (((-R : ℝ) : ℂ) + (t : ℂ) * I)) :=
        hg_cont.comp (by fun_prop)
      have hc_inv : Continuous (fun t : ℝ => (((-R : ℝ) : ℂ) + (t : ℂ) * I)⁻¹) :=
        Continuous.inv₀ (by fun_prop) fun t h => by
          have hre := congrArg Complex.re h; simp at hre; linarith
      rw [← intervalIntegral.integral_add (hc_g.intervalIntegrable _ _)
        (hc_inv.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun t _ => hf_eq _ fun h => ?_
      have hre := congrArg Complex.re h; simp at hre; linarith
    have hf_rect :
        (∫ σ in (-R)..c, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          (∫ σ in (-R)..c, f ((σ : ℂ) + (T : ℂ) * I)) +
          I * (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) -
          I * (∫ t in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I)) =
          2 * (Real.pi : ℂ) * I := by
      rw [hedge_bot, hedge_top, hedge_right, hedge_left]
      simp only [smul_eq_mul] at hg_rect hinv_rect
      linear_combination hg_rect + hinv_rect
    have hrearr :
        I * ((∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) - 2 * (Real.pi : ℂ)) =
          (∫ σ in (-R)..c, f ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ in (-R)..c, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
          I * (∫ t in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I)) := by
      linear_combination hf_rect
    have hnorm_eq : ‖(∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) - 2 * (Real.pi : ℂ)‖ =
        ‖I * ((∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) - 2 * (Real.pi : ℂ))‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    rw [hnorm_eq, hrearr]
    have hRc : -R ≤ c := by linarith
    have htop := horiz_rpow_integral_gt_one hu1 hRc hT T (abs_of_pos hT)
    have hbot := horiz_rpow_integral_gt_one hu1 hRc hT (-T) (by rw [abs_neg, abs_of_pos hT])
    have hleft : ‖I * (∫ t in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
        (2 * T) * (u ^ (-R) / R) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hconst : ∀ t ∈ Set.uIoc (-T) T, ‖f (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ u ^ (-R) / R := by
        intro t _
        simp only [f]
        rw [norm_cpow_div_le hu0]
        have hRle : R ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * I‖ := by
          have h1 := Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (t : ℂ) * I)
          simpa [abs_neg, abs_of_pos hR] using h1
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu0.le (-R)) hR hRle
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hconst
      rw [show |T - (-T)| = 2 * T by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hle
      linarith
    have htri1 := norm_add_le
      ((∫ σ in (-R)..c, f ((σ : ℂ) + (T : ℂ) * I)) -
        (∫ σ in (-R)..c, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)))
      (I * (∫ t in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I)))
    have htri2 := norm_sub_le
      (∫ σ in (-R)..c, f ((σ : ℂ) + (T : ℂ) * I))
      (∫ σ in (-R)..c, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I))
    linarith
  have htend : Tendsto (fun R : ℝ => 2 * (u ^ c / (T * |Real.log u|)) + (2 * T) * (u ^ (-R) / R))
      atTop (𝓝 (2 * (u ^ c / (T * |Real.log u|)))) := by
    have huR_zero : Tendsto (fun R : ℝ => u ^ (-R)) atTop (𝓝 0) := by
      have h1 : (fun R : ℝ => u ^ (-R)) = fun R : ℝ => Real.exp ((-Real.log u) * R) := by
        ext R; rw [Real.rpow_def_of_pos hu0]; ring_nf
      rw [h1]
      have hlog_neg : -Real.log u < 0 := by linarith [Real.log_pos hu1]
      have hmul : Tendsto (fun R : ℝ => (-Real.log u) * R) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg hlog_neg tendsto_id
      exact Real.tendsto_exp_atBot.comp hmul
    have hinv_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hdiv_zero : Tendsto (fun R : ℝ => u ^ (-R) / R) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using huR_zero.mul hinv_zero
    have hmul_zero : Tendsto (fun R : ℝ => (2 * T) * (u ^ (-R) / R)) atTop (𝓝 0) := by
      simpa using hdiv_zero.const_mul (2 * T)
    simpa using tendsto_const_nhds.add hmul_zero
  have hmain : ‖(∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) - 2 * (Real.pi : ℂ)‖ ≤
      2 * (u ^ c / (T * |Real.log u|)) := by
    refine ge_of_tendsto htend ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    exact hbound_R R hR
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_c : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hlog_pos : 0 < |Real.log u| := abs_pos.mpr (Real.log_pos hu1).ne'
  have hfactor :
      (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) - 1 =
        (1 / (2 * (Real.pi : ℂ))) *
          ((∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) - 2 * (Real.pi : ℂ)) := by
    rw [mul_sub]
    congr 1
    field_simp [hpi_c]
  rw [hfactor, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hpi.le]
  calc (1 / (2 * Real.pi)) * ‖(∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) - 2 * (Real.pi : ℂ)‖
      ≤ (1 / (2 * Real.pi)) * (2 * (u ^ c / (T * |Real.log u|))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = u ^ c / (Real.pi * T * |Real.log u|) := by field_simp [hpi.ne', hT.ne', hlog_pos.ne']

end SingleTermPerron

section SeriesBounds

private lemma log_two_bounds : (1 : ℝ) / 2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [one_div, Real.log_inv] at h
    linarith
  · have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith

private lemma sum_Ico_pow_two {f : ℕ → ℝ} (K : ℕ) :
    ∑ m ∈ Finset.Ico 1 (2 ^ K), f m =
      ∑ k ∈ Finset.range K, ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by omega)
    have h2 : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact (Finset.sum_Ico_consecutive f h1 h2).symm

private lemma dyadic_vonMangoldt_tsum_le {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 2) :
    ∑' m : ℕ, (if m = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ c) ≤
      48 / (c - 1) := by
  set f : ℕ → ℝ := fun m => if m = 0 then 0 else ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ c
  have hf_nn : ∀ m : ℕ, 0 ≤ f m := by
    intro m
    by_cases hm : m = 0
    · simp [f, hm]
    · simp only [f, if_neg hm]
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) c)
  have hf_summable : Summable f := by
    have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ))
      (by simpa using hc1)).norm
    refine hL.congr fun m => ?_
    by_cases hm : m = 0
    · simp [f, hm, LSeries.term_zero]
    · simp only [f, if_neg hm, LSeries.term_of_ne_zero hm, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm), Complex.ofReal_re]
  have hr_pos : 0 < (2 : ℝ) ^ (1 - c) := Real.rpow_pos_of_pos (by norm_num) (1 - c)
  have hr_lt1 : (2 : ℝ) ^ (1 - c) < 1 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hneg : Real.log 2 * (1 - c) < 0 := by
      have := log_two_bounds.1
      nlinarith
    exact Real.exp_lt_one_iff.mpr hneg
  have hblock : ∀ k : ℕ, ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m ≤
      12 * ((2 : ℝ) ^ (1 - c)) ^ k := by
    intro k
    have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) ^ c := by positivity
    have hle1 : ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m ≤
        (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ArithmeticFunction.vonMangoldt m) /
          ((2 ^ k : ℕ) : ℝ) ^ c := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [Finset.mem_Ico] at hm
      have hm_ne : m ≠ 0 := by
        have := Nat.one_le_pow k 2 (by omega); omega
      simp only [f, if_neg hm_ne]
      have hmc : ((2 ^ k : ℕ) : ℝ) ^ c ≤ (m : ℝ) ^ c :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm.1) (by linarith)
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hpow_pos hmc
    have hpsi : ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ArithmeticFunction.vonMangoldt m ≤
        12 * (2 : ℝ) ^ k := by
      have hsub : Finset.Ico (2 ^ k) (2 ^ (k + 1)) ⊆ Finset.Ioc 0 (2 ^ (k + 1)) := by
        intro m hm
        simp only [Finset.mem_Ico, Finset.mem_Ioc] at hm ⊢
        have := Nat.one_le_pow k 2 (by omega)
        omega
      have h1 : ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ArithmeticFunction.vonMangoldt m ≤
          ∑ m ∈ Finset.Ioc 0 (2 ^ (k + 1)), ArithmeticFunction.vonMangoldt m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have h2 : ∑ m ∈ Finset.Ioc 0 (2 ^ (k + 1)), ArithmeticFunction.vonMangoldt m =
          Chebyshev.psi ((2 ^ (k + 1) : ℕ) : ℝ) := by
        unfold Chebyshev.psi
        rw [Nat.floor_natCast]
      have h3 := Chebyshev.psi_le_const_mul_self (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by positivity)
      have hlog4 : Real.log 4 + 4 ≤ 6 := by
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
          rw [this, Real.log_pow]; norm_num
        linarith [log_two_bounds.2]
      have h4 : (Real.log 4 + 4) * ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 12 * (2 : ℝ) ^ k := by
        push_cast
        rw [pow_succ]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
      linarith
    have hpow_eq : (2 : ℝ) ^ k / ((2 ^ k : ℕ) : ℝ) ^ c = ((2 : ℝ) ^ (1 - c)) ^ k := by
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_sub (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (1 - c)) k,
        ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    calc ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m
        ≤ (12 * (2 : ℝ) ^ k) / ((2 ^ k : ℕ) : ℝ) ^ c :=
          le_trans hle1 (div_le_div_of_nonneg_right hpsi hpow_pos.le)
      _ = 12 * ((2 : ℝ) ^ k / ((2 ^ k : ℕ) : ℝ) ^ c) := by ring
      _ = 12 * ((2 : ℝ) ^ (1 - c)) ^ k := by rw [hpow_eq]
  have h1sub : (c - 1) / 4 ≤ 1 - (2 : ℝ) ^ (1 - c) := by
    set t : ℝ := (c - 1) * Real.log 2
    have ht_pos : 0 < t := by have := log_two_bounds.1; nlinarith
    have ht_le1 : t ≤ 1 := by have := log_two_bounds.2; nlinarith
    have hexp : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h2eq : (2 : ℝ) ^ (1 - c) = (Real.exp t)⁻¹ := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg]
      congr 1
      simp only [t]; ring
    rw [h2eq]
    have hinv : (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ :=
      inv_anti₀ (by linarith) hexp
    have hfrac : t / 2 ≤ 1 - (1 + t)⁻¹ := by
      have h1t : 0 < 1 + t := by linarith
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
      have heq : 1 - t / 2 - (1 + t)⁻¹ = (t * (1 - t)) / (2 * (1 + t)) := by
        field_simp [h1t.ne']; ring
      have hnn : 0 ≤ (t * (1 - t)) / (2 * (1 + t)) := div_nonneg (by nlinarith) (by linarith)
      linarith
    have ht_ge : (c - 1) / 2 ≤ t := by
      have := log_two_bounds.1; nlinarith
    linarith
  have hpartial : ∀ M : ℕ, ∑ m ∈ Finset.range M, f m ≤ 48 / (c - 1) := by
    intro M
    have hMlt : M < 2 ^ (M + 1) := lt_trans (Nat.lt_succ_self M) (Nat.lt_two_pow_self)
    have hsub : (Finset.range M).filter (fun m => m ≠ 0) ⊆ Finset.Ico 1 (2 ^ (M + 1)) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hm ⊢
      omega
    have hdrop0 : ∑ m ∈ Finset.range M, f m =
        ∑ m ∈ (Finset.range M).filter (fun m => m ≠ 0), f m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m = 0
      · simp [f, hm]
      · simp [hm]
    rw [hdrop0]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hf_nn m
    rw [sum_Ico_pow_two] at h1
    have h2 : ∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m ≤
        ∑ k ∈ Finset.range (M + 1), 12 * ((2 : ℝ) ^ (1 - c)) ^ k :=
      Finset.sum_le_sum fun k _ => hblock k
    rw [← Finset.mul_sum] at h2
    have hgeom : ∑ k ∈ Finset.range (M + 1), ((2 : ℝ) ^ (1 - c)) ^ k ≤
        1 / (1 - (2 : ℝ) ^ (1 - c)) := by
      have hts := (summable_geometric_of_lt_one hr_pos.le hr_lt1).sum_le_tsum
        (Finset.range (M + 1)) (fun k _ => pow_nonneg hr_pos.le k)
      rw [tsum_geometric_of_lt_one hr_pos.le hr_lt1, ← one_div] at hts
      exact hts
    have h12 : 12 * (1 / (1 - (2 : ℝ) ^ (1 - c))) ≤ 48 / (c - 1) := by
      have hden_pos : 0 < (c - 1) / 4 := by linarith
      have hinv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 12 by norm_num) hden_pos h1sub
      have heq : 12 / ((c - 1) / 4) = 48 / (c - 1) := by field_simp [(sub_pos.mpr hc1).ne']; ring
      rw [mul_one_div]
      linarith
    calc ∑ m ∈ (Finset.range M).filter (fun m => m ≠ 0), f m
        ≤ 12 * ∑ k ∈ Finset.range (M + 1), ((2 : ℝ) ^ (1 - c)) ^ k := le_trans h1 h2
      _ ≤ 12 * (1 / (1 - (2 : ℝ) ^ (1 - c))) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
      _ ≤ 48 / (c - 1) := h12
  exact hf_summable.tsum_le_of_sum_range_le hpartial

private lemma harmonic_sum_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK0 : K = 0
    · subst hK0; simp
    · have hK1 : 1 ≤ K := by omega
      have hih := ih hK1
      have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
      have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hK_pos hK1_pos)
      rw [Real.log_div hK_pos.ne' hK1_pos.ne'] at hlog
      have hstep : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤
          Real.log ((K + 1 : ℕ) : ℝ) - Real.log (K : ℝ) := by
        push_cast
        have heq : 1 - (K : ℝ) / ((K : ℝ) + 1) = 1 / ((K : ℝ) + 1) := by
          field_simp [hK1_pos.ne']; ring
        linarith
      linarith

private lemma log_div_abs_lower {y m : ℝ} (hy : 0 < y) (hm : 0 < m) (hmy : m ≤ 2 * y) :
    |y - m| / (2 * y) ≤ |Real.log (y / m)| := by
  by_cases hle : m ≤ y
  · have hge1 : 1 ≤ y / m := (one_le_div hm).mpr hle
    have hlog_nn : 0 ≤ Real.log (y / m) := Real.log_nonneg hge1
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg (by linarith)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hm hy)
    rw [Real.log_div hm.ne' hy.ne'] at h1
    rw [Real.log_div hy.ne' hm.ne']
    have heq : 1 - m / y = (y - m) / y := by field_simp [hy.ne']
    have h2 : (y - m) / (2 * y) ≤ (y - m) / y := by
      have : (y - m) / (2 * y) = ((y - m) / y) / 2 := by ring
      have hnn : 0 ≤ (y - m) / y := div_nonneg (by linarith) hy.le
      linarith
    linarith
  · push Not at hle
    have hlt1 : y / m < 1 := (div_lt_one hm).mpr hle
    have hlog_neg : Real.log (y / m) < 0 := Real.log_neg (div_pos hy hm) hlt1
    rw [abs_of_neg hlog_neg, abs_of_neg (by linarith)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy hm)
    have heq : 1 - y / m = (m - y) / m := by field_simp [hm.ne']
    have h2 : (m - y) / (2 * y) ≤ (m - y) / m :=
      div_le_div_of_nonneg_left (by linarith) hm hmy
    have hneg_eq : -(y - m) / (2 * y) = (m - y) / (2 * y) := by ring
    linarith

private lemma sum_inv_abs_half_sub_le (x : ℕ) (hx : 1 ≤ x) :
    ∑ m ∈ Finset.Icc 1 (2 * x + 1), (1 : ℝ) / |((x : ℝ) + 1 / 2) - (m : ℝ)| ≤
      4 * (1 + Real.log ((x + 1 : ℕ) : ℝ)) := by
  have hsplit : Finset.Icc 1 (2 * x + 1) =
      Finset.Icc 1 x ∪ Finset.Icc (x + 1) (2 * x + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 x) (Finset.Icc (x + 1) (2 * x + 1)) := by
    rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∑ m ∈ Finset.Icc 1 x, (1 : ℝ) / |((x : ℝ) + 1 / 2) - (m : ℝ)| ≤
      2 * (1 + Real.log ((x + 1 : ℕ) : ℝ)) := by
    have hbij : ∑ m ∈ Finset.Icc 1 x, (1 : ℝ) / |((x : ℝ) + 1 / 2) - (m : ℝ)| ≤
        ∑ m ∈ Finset.Icc 1 x, 2 * ((1 : ℝ) / ((x + 1 - m : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [Finset.mem_Icc] at hm
      have hpos : (0 : ℝ) < ((x + 1 - m : ℕ) : ℝ) := by
        have : 1 ≤ x + 1 - m := by omega
        exact_mod_cast this
      have hval : |((x : ℝ) + 1 / 2) - (m : ℝ)| = ((x + 1 - m : ℕ) : ℝ) - 1 / 2 := by
        have hcast : ((x + 1 - m : ℕ) : ℝ) = (x : ℝ) + 1 - (m : ℝ) := by
          have : m ≤ x + 1 := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        have hnn : 0 ≤ ((x : ℝ) + 1 / 2) - (m : ℝ) := by
          have : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast hm.2
          linarith
        rw [abs_of_nonneg hnn, hcast]; ring
      rw [hval]
      have hhalf : ((x + 1 - m : ℕ) : ℝ) / 2 ≤ ((x + 1 - m : ℕ) : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ ((x + 1 - m : ℕ) : ℝ) := by
          have : 1 ≤ x + 1 - m := by omega
          exact_mod_cast this
        linarith
      have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) (by positivity) hhalf
      have heq : (1 : ℝ) / (((x + 1 - m : ℕ) : ℝ) / 2) = 2 * (1 / ((x + 1 - m : ℕ) : ℝ)) := by
        field_simp [hpos.ne']
      linarith
    have hreidx : ∑ m ∈ Finset.Icc 1 x, ((1 : ℝ) / ((x + 1 - m : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 x, (1 : ℝ) / (k : ℝ) := by
      refine Finset.sum_bij (fun m _ => x + 1 - m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro k hk; refine ⟨x + 1 - k, ?_, ?_⟩
        · simp only [Finset.mem_Icc] at hk ⊢; omega
        · simp only [Finset.mem_Icc] at hk; omega
      · intro _ _; rfl
    rw [← Finset.mul_sum, hreidx] at hbij
    have hharm := harmonic_sum_le hx
    have hlog_le : Real.log (x : ℝ) ≤ Real.log ((x + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast (by omega : x ≤ x + 1))
    linarith
  have hright : ∑ m ∈ Finset.Icc (x + 1) (2 * x + 1), (1 : ℝ) / |((x : ℝ) + 1 / 2) - (m : ℝ)| ≤
      2 * (1 + Real.log ((x + 1 : ℕ) : ℝ)) := by
    have hbij : ∑ m ∈ Finset.Icc (x + 1) (2 * x + 1), (1 : ℝ) / |((x : ℝ) + 1 / 2) - (m : ℝ)| ≤
        ∑ m ∈ Finset.Icc (x + 1) (2 * x + 1), 2 * ((1 : ℝ) / ((m - x : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [Finset.mem_Icc] at hm
      have hpos : (0 : ℝ) < ((m - x : ℕ) : ℝ) := by
        have : 1 ≤ m - x := by omega
        exact_mod_cast this
      have hval : |((x : ℝ) + 1 / 2) - (m : ℝ)| = ((m - x : ℕ) : ℝ) - 1 / 2 := by
        have hcast : ((m - x : ℕ) : ℝ) = (m : ℝ) - (x : ℝ) := by
          rw [Nat.cast_sub (by omega : x ≤ m)]
        have hneg : ((x : ℝ) + 1 / 2) - (m : ℝ) < 0 := by
          have : (x : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm.1
          linarith
        rw [abs_of_neg hneg, hcast]; ring
      rw [hval]
      have hhalf : ((m - x : ℕ) : ℝ) / 2 ≤ ((m - x : ℕ) : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ ((m - x : ℕ) : ℝ) := by
          have : 1 ≤ m - x := by omega
          exact_mod_cast this
        linarith
      have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) (by positivity) hhalf
      have heq : (1 : ℝ) / (((m - x : ℕ) : ℝ) / 2) = 2 * (1 / ((m - x : ℕ) : ℝ)) := by
        field_simp [hpos.ne']
      linarith
    have hreidx : ∑ m ∈ Finset.Icc (x + 1) (2 * x + 1), ((1 : ℝ) / ((m - x : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 (x + 1), (1 : ℝ) / (k : ℝ) := by
      refine Finset.sum_bij (fun m _ => m - x) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro k hk; refine ⟨k + x, ?_, ?_⟩
        · simp only [Finset.mem_Icc] at hk ⊢; omega
        · omega
      · intro _ _; rfl
    rw [← Finset.mul_sum, hreidx] at hbij
    have hharm := harmonic_sum_le (show 1 ≤ x + 1 by omega)
    linarith
  linarith

private lemma log_add_two_le_rpow {N : ℕ} (hN : 2 ≤ N) :
    Real.log ((N : ℝ) + 2) ≤ 128 * (N : ℝ) ^ ((1 : ℝ) / 64) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hle2N : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog1 : Real.log ((N : ℝ) + 2) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log (by positivity) hle2N
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hrpos : (0 : ℝ) < (2 * (N : ℝ)) ^ ((1 : ℝ) / 64) := Real.rpow_pos_of_pos h2Npos _
  have hlog2 := Real.log_le_sub_one_of_pos hrpos
  rw [Real.log_rpow h2Npos] at hlog2
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 64) ≤ 2 := by
    have h1 : (2 : ℝ) ^ ((1 : ℝ) / 64) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa using h1
  have hmul : (2 * (N : ℝ)) ^ ((1 : ℝ) / 64) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 64) := by
    rw [Real.mul_rpow (by norm_num) hNpos.le]
    exact mul_le_mul_of_nonneg_right h2pow (by positivity)
  linarith

end SeriesBounds

section PerronSwap

private lemma cpow_div_natCast {y : ℝ} (hy : 0 < y) {m : ℕ} (hm : 0 < m) (s : ℂ) :
    ((y / (m : ℝ) : ℝ) : ℂ) ^ s = (y : ℂ) ^ s / (m : ℂ) ^ s := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [cpow_ofReal_eq_exp (div_pos hy hm_r), cpow_ofReal_eq_exp hy,
    show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, cpow_ofReal_eq_exp hm_r,
    ← Complex.exp_sub, Real.log_div hy.ne' hm_r.ne']
  push_cast
  congr 1
  ring

private lemma perron_integral_eq_tsum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {y c T : ℝ} (hy : 0 < y) (hc1 : 1 < c) (hT : 0 < T) :
    ∫ t in (-T)..T,
      (-deriv (DirichletCharacter.LFunction χ) ((c : ℂ) + (t : ℂ) * I) /
        DirichletCharacter.LFunction χ ((c : ℂ) + (t : ℂ) * I)) *
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) =
      ∑' m : ℕ, if m = 0 then (0 : ℂ) else
        (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d) *
          ∫ t in (-T)..T,
            ((y / (m : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) := by
  set F : ℕ → ℝ → ℂ := fun m t =>
    if m = 0 then 0 else
      (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d) *
        (((y / (m : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))
  have hc_pos : 0 < c := by linarith
  have hs_ne : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro t h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hs_re : ∀ t : ℝ, 1 < ((c : ℂ) + (t : ℂ) * I).re := by
    intro t; simpa using hc1
  have hpointwise : ∀ t : ℝ,
      (-deriv (DirichletCharacter.LFunction χ) ((c : ℂ) + (t : ℂ) * I) /
        DirichletCharacter.LFunction χ ((c : ℂ) + (t : ℂ) * I)) *
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) =
      ∑' m : ℕ, F m t := by
    intro t
    set s : ℂ := (c : ℂ) + (t : ℂ) * I
    have hs1 : 1 < s.re := hs_re t
    have hL : -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
        LSeries ((fun n : ℕ => (χ (n : ZMod d) : ℂ)) *
          (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s := by
      rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs1,
        DirichletCharacter.LFunction_eq_LSeries χ hs1]
      exact (DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1).symm
    rw [hL]
    unfold LSeries
    rw [← tsum_mul_right, ← tsum_div_const]
    refine tsum_congr fun m => ?_
    by_cases hm : m = 0
    · simp [F, hm, LSeries.term_zero]
    · simp only [F, if_neg hm, LSeries.term_of_ne_zero hm]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      rw [cpow_div_natCast hy hm_pos s]
      simp only [Pi.mul_apply]
      ring
  simp_rw [hpointwise]
  have hleT : -T ≤ T := by linarith
  rw [intervalIntegral.integral_of_le hleT]
  have hF_cont : ∀ m : ℕ, Continuous (F m) := by
    intro m
    by_cases hm : m = 0
    · simp only [F, if_pos hm]; exact continuous_const
    · simp only [F, if_neg hm]
      have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hpow : Continuous (fun t : ℝ => ((y / (m : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) := by
        have heq : (fun t : ℝ => ((y / (m : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) =
            fun t : ℝ => Complex.exp (((c : ℂ) + (t : ℂ) * I) * (Real.log (y / (m : ℝ)) : ℂ)) := by
          ext t; exact cpow_ofReal_eq_exp (div_pos hy hm_r) _
        rw [heq]; fun_prop
      exact continuous_const.mul (hpow.div (by fun_prop) hs_ne)
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Set.Ioc (-T) T)) := by
    intro m
    exact (hF_cont m).integrableOn_Ioc
  have hF_norm_le : ∀ m : ℕ, ∀ t : ℝ, ‖F m t‖ ≤
      (y ^ c / c) * (if m = 0 then 0 else ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ c) := by
    intro m t
    by_cases hm : m = 0
    · simp [F, hm]
    · simp only [F, if_neg hm, norm_mul, norm_div]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hchi : ‖χ (m : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one χ (m : ZMod d)
      have hlam_nn : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
      have hpow : ‖((y / (m : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ = y ^ c / (m : ℝ) ^ c := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hy hm_r)]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]
        exact Real.div_rpow hy.le hm_r.le c
      have hcle : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have h1 := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
        simpa [abs_of_pos hc_pos] using h1
      rw [Complex.norm_real, Real.norm_of_nonneg hlam_nn, hpow]
      have h1 : ArithmeticFunction.vonMangoldt m * ‖χ (m : ZMod d)‖ ≤
          ArithmeticFunction.vonMangoldt m := by nlinarith
      have h2 : (y ^ c / (m : ℝ) ^ c) / ‖(c : ℂ) + (t : ℂ) * I‖ ≤
          (y ^ c / (m : ℝ) ^ c) / c :=
        div_le_div_of_nonneg_left (by positivity) hc_pos hcle
      have h3 : (ArithmeticFunction.vonMangoldt m * ‖χ (m : ZMod d)‖) *
          ((y ^ c / (m : ℝ) ^ c) / ‖(c : ℂ) + (t : ℂ) * I‖) ≤
          ArithmeticFunction.vonMangoldt m * ((y ^ c / (m : ℝ) ^ c) / c) :=
        mul_le_mul h1 h2 (by positivity) hlam_nn
      calc ArithmeticFunction.vonMangoldt m * ‖χ (m : ZMod d)‖ *
            (y ^ c / (m : ℝ) ^ c / ‖(c : ℂ) + (t : ℂ) * I‖)
          ≤ ArithmeticFunction.vonMangoldt m * (y ^ c / (m : ℝ) ^ c / c) := h3
        _ = y ^ c / c * (ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ c) := by ring
  have hsum_lam : Summable (fun m : ℕ =>
      if m = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ c) := by
    have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ))
      (by simpa using hc1)).norm
    refine hL.congr fun m => ?_
    by_cases hm : m = 0
    · simp [hm, LSeries.term_zero]
    · simp only [if_neg hm, LSeries.term_of_ne_zero hm, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm), Complex.ofReal_re]
  have hF_sum : Summable (fun m : ℕ => ∫ t in Set.Ioc (-T) T, ‖F m t‖) := by
    have hmaj : Summable (fun m : ℕ =>
        (2 * T) * ((y ^ c / c) *
          (if m = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ c))) :=
      (hsum_lam.mul_left (y ^ c / c)).mul_left (2 * T)
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_) hmaj
    have hvol : (volume (Set.Ioc (-T) T)).toReal = 2 * T := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hconst_int : IntegrableOn (fun _ : ℝ =>
        (y ^ c / c) * (if m = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ c))
        (Set.Ioc (-T) T) volume := integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hle := MeasureTheory.setIntegral_mono_on (hF_int m).norm hconst_int
      measurableSet_Ioc fun t _ => hF_norm_le m t
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, hvol] at hle
    exact hle
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun m => ?_
  by_cases hm : m = 0
  · simp [F, hm]
  · simp only [F, if_neg hm]
    rw [← intervalIntegral.integral_of_le hleT, intervalIntegral.integral_const_mul]

end PerronSwap

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  open OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1 in
  refine ⟨60000000, fun N hN d _ χ x hx => ?_⟩
  simp only [Finset.mem_Icc] at hx
  set y : ℝ := (x : ℝ) + 1 / 2
  set c : ℝ := 1 + 1 / Real.log ((N : ℝ) + 2)
  set T : ℝ := (N : ℝ) ^ ((1 : ℝ) / 2)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hy_pos : 0 < y := by positivity
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hNpos _
  have hlogN2_ge1 : 1 ≤ Real.log ((N : ℝ) + 2) := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) + 2 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hlog4 : Real.log 4 ≤ Real.log ((N : ℝ) + 2) := Real.log_le_log (by norm_num) h4
    have h4eq : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith [log_two_bounds.1]
  have hlogN2_pos : 0 < Real.log ((N : ℝ) + 2) := by linarith
  have hc1 : 1 < c := by
    have : 0 < 1 / Real.log ((N : ℝ) + 2) := div_pos one_pos hlogN2_pos
    linarith
  have hc2 : c ≤ 2 := by
    have : 1 / Real.log ((N : ℝ) + 2) ≤ 1 := (div_le_one hlogN2_pos).mpr hlogN2_ge1
    linarith
  have hc_pos : 0 < c := by linarith
  -- Rewrite the Perron integral as a tsum
  have hswap := perron_integral_eq_tsum χ hy_pos hc1 hT_pos
  have hperron_tsum :
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-T)..T,
          (-deriv (DirichletCharacter.LFunction χ) ((c : ℂ) + (t : ℂ) * Complex.I) /
            DirichletCharacter.LFunction χ ((c : ℂ) + (t : ℂ) * Complex.I)) *
            (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I) =
      ∑' m : ℕ, if m = 0 then (0 : ℂ) else
        (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d) *
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ t in (-T)..T,
              ((y / (m : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
                ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [hswap, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    by_cases hm : m = 0
    · simp [hm]
    · simp only [if_neg hm]; ring
  -- Write the finite sum as a tsum
  have hfin_tsum :
      (∑ m ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d)) =
        ∑' m : ℕ, if m ∈ Finset.Icc 1 x then
          (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d) else 0 := by
    rw [tsum_eq_sum (s := Finset.Icc 1 x) fun m hm => by simp [hm]]
    refine Finset.sum_congr rfl fun m hm => by simp [hm]
  -- Define termwise difference and error majorant
  set errTerm : ℕ → ℝ := fun m =>
    if m = 0 then 0 else
      ArithmeticFunction.vonMangoldt m *
        ((y / (m : ℝ)) ^ c / (Real.pi * T * |Real.log (y / (m : ℝ))|))
  have herr_nn : ∀ m : ℕ, 0 ≤ errTerm m := by
    intro m
    by_cases hm : m = 0
    · simp [errTerm, hm]
    · simp only [errTerm, if_neg hm]
      have hlam_nn := ArithmeticFunction.vonMangoldt_nonneg (n := m)
      have hpi := Real.pi_pos
      positivity
  have hterm_bound : ∀ m : ℕ,
      ‖(if m ∈ Finset.Icc 1 x then (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d) else 0) -
        (if m = 0 then (0 : ℂ) else
          (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d) *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ t in (-T)..T,
                ((y / (m : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
                  ((c : ℂ) + (t : ℂ) * Complex.I)))‖ ≤ errTerm m := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0; simp [errTerm]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hlam_nn : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
      have hchi : ‖χ (m : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one χ (m : ZMod d)
      simp only [errTerm, if_neg hm0]
      by_cases hmx : m ≤ x
      · have hmem : m ∈ Finset.Icc 1 x := Finset.mem_Icc.mpr ⟨by omega, hmx⟩
        simp only [if_pos hmem]
        have hu1 : 1 < y / (m : ℝ) := by
          rw [one_lt_div hm_r]
          have : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast hmx
          simp only [y]; linarith
        have hfac :
            (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d) -
              (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d) *
                ((1 / (2 * (Real.pi : ℂ))) *
                  ∫ t in (-T)..T,
                    ((y / (m : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
                      ((c : ℂ) + (t : ℂ) * Complex.I)) =
            -((ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d)) *
              ((1 / (2 * (Real.pi : ℂ))) *
                (∫ t in (-T)..T,
                  ((y / (m : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
                    ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) := by ring
        rw [hfac, norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_nn]
        have h1 : ArithmeticFunction.vonMangoldt m * ‖χ (m : ZMod d)‖ ≤
            ArithmeticFunction.vonMangoldt m := by nlinarith
        have h2 := single_term_perron_gt_one hu1 hc_pos hT_pos
        exact mul_le_mul h1 h2 (norm_nonneg _) hlam_nn
      · have hnotmem : m ∉ Finset.Icc 1 x := by
          simp only [Finset.mem_Icc]; omega
        simp only [if_neg hnotmem, zero_sub, norm_neg]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_nn]
        have hu0 : 0 < y / (m : ℝ) := div_pos hy_pos hm_r
        have hu1 : y / (m : ℝ) < 1 := by
          rw [div_lt_one hm_r]
          have : (x : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : x + 1 ≤ m)
          simp only [y]; linarith
        have h1 : ArithmeticFunction.vonMangoldt m * ‖χ (m : ZMod d)‖ ≤
            ArithmeticFunction.vonMangoldt m := by nlinarith
        have h2 := single_term_perron_lt_one hu0 hu1 hc_pos hT_pos
        exact mul_le_mul h1 h2 (norm_nonneg _) hlam_nn
  -- Summability of errTerm (and bound on its tsum)
  set farMaj : ℕ → ℝ := fun m =>
    if m = 0 then 0 else
      (y ^ c / (Real.pi * T * Real.log 2)) * (ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ c)
  have hsum_lam : Summable (fun m : ℕ =>
      if m = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ c) := by
    have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ))
      (by simpa using hc1)).norm
    refine hL.congr fun m => ?_
    by_cases hm : m = 0
    · simp [hm, LSeries.term_zero]
    · simp only [if_neg hm, LSeries.term_of_ne_zero hm, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm), Complex.ofReal_re]
  have hfar_summable : Summable farMaj := by
    have h1 := hsum_lam.mul_left (y ^ c / (Real.pi * T * Real.log 2))
    refine h1.congr fun m => ?_
    by_cases hm : m = 0 <;> simp [farMaj, hm]
  have hfar_le : ∀ m : ℕ, m ∉ Finset.Icc 1 (2 * x + 1) → errTerm m ≤ farMaj m := by
    intro m hm_out
    by_cases hm0 : m = 0
    · simp [errTerm, farMaj, hm0]
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hm_out
      have hm_gt : 2 * x + 1 < m := by omega
      have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h2y_le : 2 * y ≤ (m : ℝ) := by
        have : (2 * x + 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * x + 2 ≤ m)
        simp only [y]; linarith
      have hlog_ge : Real.log 2 ≤ |Real.log (y / (m : ℝ))| := by
        have hlt1 : y / (m : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hm_r (by norm_num)]; linarith
        have hlog_neg : Real.log (y / (m : ℝ)) ≤ -Real.log 2 := by
          have h1 := Real.log_le_log (div_pos hy_pos hm_r) hlt1
          rw [one_div, Real.log_inv] at h1
          exact h1
        have hneg : Real.log (y / (m : ℝ)) < 0 := by linarith [log_two_bounds.1]
        rw [abs_of_neg hneg]; linarith
      simp only [errTerm, farMaj, if_neg hm0]
      rw [Real.div_rpow hy_pos.le hm_r.le c]
      have hlog2_pos : 0 < Real.log 2 := by linarith [log_two_bounds.1]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hdiv_le : (y ^ c / (m : ℝ) ^ c) / (Real.pi * T * |Real.log (y / (m : ℝ))|) ≤
          (y ^ c / (m : ℝ) ^ c) / (Real.pi * T * Real.log 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hdiv_le (ArithmeticFunction.vonMangoldt_nonneg (n := m))
      have heq : ArithmeticFunction.vonMangoldt m *
          ((y ^ c / (m : ℝ) ^ c) / (Real.pi * T * Real.log 2)) =
          (y ^ c / (Real.pi * T * Real.log 2)) *
            (ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ c) := by ring
      linarith
  have herr_summable : Summable errTerm := by
    have hmaj : Summable (fun m : ℕ =>
        (if m ∈ Finset.Icc 1 (2 * x + 1) then errTerm m else 0) + farMaj m) :=
      (summable_of_ne_finset_zero (s := Finset.Icc 1 (2 * x + 1)) fun m hm => by simp [hm]).add
        hfar_summable
    refine Summable.of_nonneg_of_le herr_nn (fun m => ?_) hmaj
    by_cases hm : m ∈ Finset.Icc 1 (2 * x + 1)
    · simp only [if_pos hm]
      have hfar_nn : 0 ≤ farMaj m := by
        by_cases hm0 : m = 0
        · simp [farMaj, hm0]
        · simp only [farMaj, if_neg hm0]
          have hlam := ArithmeticFunction.vonMangoldt_nonneg (n := m)
          have hpi := Real.pi_pos
          have hlog2 := log_two_bounds.1
          positivity
      linarith
    · simp only [if_neg hm, zero_add]
      exact hfar_le m hm
  -- Apply tsum_sub and norm_tsum_le_tsum_norm
  have hsum_fin : Summable (fun m : ℕ =>
      if m ∈ Finset.Icc 1 x then (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d) else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 x) fun m hm => by simp [hm]
  have hsum_diff : Summable (fun m : ℕ =>
      (if m ∈ Finset.Icc 1 x then (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d) else 0) -
      (if m = 0 then (0 : ℂ) else
        (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d) *
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ t in (-T)..T,
              ((y / (m : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
                ((c : ℂ) + (t : ℂ) * Complex.I)))) :=
    Summable.of_norm_bounded herr_summable hterm_bound
  have hsum_perr : Summable (fun m : ℕ =>
      if m = 0 then (0 : ℂ) else
        (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d) *
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ t in (-T)..T,
              ((y / (m : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
                ((c : ℂ) + (t : ℂ) * Complex.I))) := by
    have hsub := hsum_fin.sub hsum_diff
    refine hsub.congr fun m => by ring
  have hnorm_le_err :
      ‖(∑ m ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod d)) -
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-T)..T,
            (-deriv (DirichletCharacter.LFunction χ) ((c : ℂ) + (t : ℂ) * Complex.I) /
              DirichletCharacter.LFunction χ ((c : ℂ) + (t : ℂ) * Complex.I)) *
              (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) / ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ∑' m : ℕ, errTerm m := by
    rw [hfin_tsum, hperron_tsum, ← hsum_fin.tsum_sub hsum_perr]
    refine le_trans (norm_tsum_le_tsum_norm hsum_diff.norm) ?_
    exact hsum_diff.norm.tsum_le_tsum hterm_bound herr_summable
  -- Split tsum errTerm into near [1, 2x+1] and far
  have htsum_split : ∑' m : ℕ, errTerm m ≤
      (∑ m ∈ Finset.Icc 1 (2 * x + 1), errTerm m) + ∑' m : ℕ, farMaj m := by
    have hpt : ∀ m : ℕ, errTerm m ≤
        (if m ∈ Finset.Icc 1 (2 * x + 1) then errTerm m else 0) + farMaj m := by
      intro m
      by_cases hm : m ∈ Finset.Icc 1 (2 * x + 1)
      · simp only [if_pos hm]
        have hfar_nn : 0 ≤ farMaj m := by
          by_cases hm0 : m = 0
          · simp [farMaj, hm0]
          · simp only [farMaj, if_neg hm0]
            have hlam := ArithmeticFunction.vonMangoldt_nonneg (n := m)
            have hpi := Real.pi_pos
            have hlog2 := log_two_bounds.1
            positivity
        linarith
      · simp only [if_neg hm, zero_add]
        exact hfar_le m hm
    have hs1 : Summable (fun m : ℕ => if m ∈ Finset.Icc 1 (2 * x + 1) then errTerm m else 0) :=
      summable_of_ne_finset_zero (s := Finset.Icc 1 (2 * x + 1)) fun m hm => by simp [hm]
    have hle := herr_summable.tsum_le_tsum hpt (hs1.add hfar_summable)
    have hts1 : (∑' m : ℕ, if m ∈ Finset.Icc 1 (2 * x + 1) then errTerm m else 0) =
        ∑ m ∈ Finset.Icc 1 (2 * x + 1), errTerm m := by
      rw [tsum_eq_sum (s := Finset.Icc 1 (2 * x + 1)) fun m hm => by simp [hm]]
      refine Finset.sum_congr rfl fun m hm => by simp [hm]
    rw [hs1.tsum_add hfar_summable, hts1] at hle
    exact hle
  -- Bound y^c <= 6 * N
  have hy_le : y ≤ 2 * (N : ℝ) := by
    have hxN : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hx.2
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    simp only [y]; linarith
  have hyc_le : y ^ c ≤ 6 * (N : ℝ) := by
    have hy_lt : y ≤ (N : ℝ) + 2 := by
      have hxN : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hx.2
      simp only [y]; linarith
    have hexp_split : y ^ c = y * y ^ (1 / Real.log ((N : ℝ) + 2)) := by
      simp only [c]
      rw [Real.rpow_add hy_pos, Real.rpow_one]
    have hpow_le_e : y ^ (1 / Real.log ((N : ℝ) + 2)) ≤ 3 := by
      have h1 : y ^ (1 / Real.log ((N : ℝ) + 2)) ≤
          ((N : ℝ) + 2) ^ (1 / Real.log ((N : ℝ) + 2)) :=
        Real.rpow_le_rpow hy_pos.le hy_lt (by positivity)
      have h2 : ((N : ℝ) + 2) ^ (1 / Real.log ((N : ℝ) + 2)) = Real.exp 1 := by
        rw [Real.rpow_def_of_pos (by positivity)]
        field_simp [hlogN2_pos.ne']
      have h3 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
      linarith
    rw [hexp_split]
    have hmul : y * y ^ (1 / Real.log ((N : ℝ) + 2)) ≤ (2 * (N : ℝ)) * 3 :=
      mul_le_mul hy_le hpow_le_e (by positivity) (by positivity)
    linarith
  -- Bound far sum <= 600 * T * log(N + 2)
  have hfar_bound : ∑' m : ℕ, farMaj m ≤ 600 * T * Real.log ((N : ℝ) + 2) := by
    have hfac : ∑' m : ℕ, farMaj m =
        (y ^ c / (Real.pi * T * Real.log 2)) *
          ∑' m : ℕ, (if m = 0 then (0 : ℝ) else ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ c) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      by_cases hm : m = 0 <;> simp [farMaj, hm]
    rw [hfac]
    have hdyad := dyadic_vonMangoldt_tsum_le hc1 hc2
    have hc_sub : 48 / (c - 1) = 48 * Real.log ((N : ℝ) + 2) := by
      have : c - 1 = 1 / Real.log ((N : ℝ) + 2) := by simp only [c]; ring
      rw [this]
      field_simp [hlogN2_pos.ne']
    rw [hc_sub] at hdyad
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hlog2 := log_two_bounds.1
    have hden_ge : T ≤ Real.pi * T * Real.log 2 := by
      have h1 : (3 : ℝ) * (1 / 2) ≤ Real.pi * Real.log 2 :=
        mul_le_mul hpi.le hlog2 (by norm_num) (by linarith only [hpi])
      have h2 : (1 : ℝ) ≤ Real.pi * Real.log 2 := by linarith only [h1]
      calc T = T * 1 := (mul_one T).symm
        _ ≤ T * (Real.pi * Real.log 2) := mul_le_mul_of_nonneg_left h2 hT_pos.le
        _ = Real.pi * T * Real.log 2 := by ring
    have hpre : y ^ c / (Real.pi * T * Real.log 2) ≤ 6 * T := by
      have hTsq : (N : ℝ) / T = T := by
        simp only [T]
        have h1 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
        field_simp [hT_pos.ne']
        linarith only [h1]
      calc y ^ c / (Real.pi * T * Real.log 2)
          ≤ (6 * (N : ℝ)) / T := div_le_div₀ (by positivity) hyc_le hT_pos hden_ge
        _ = 6 * ((N : ℝ) / T) := by ring
        _ = 6 * T := by rw [hTsq]
    have hmul := mul_le_mul hpre hdyad
      (tsum_nonneg fun m => by by_cases hm : m = 0 <;> simp [hm]; exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (by positivity)
    have h288 : 6 * T * (48 * Real.log ((N : ℝ) + 2)) = 288 * (T * Real.log ((N : ℝ) + 2)) := by ring
    have h600 : 600 * T * Real.log ((N : ℝ) + 2) = 600 * (T * Real.log ((N : ℝ) + 2)) := by ring
    have hTlog_nn : 0 ≤ T * Real.log ((N : ℝ) + 2) := mul_nonneg hT_pos.le hlogN2_pos.le
    linarith only [hmul, h288, h600, hTlog_nn]
  -- Bound near sum on Finset.Icc 1 (2 * x + 1)
  -- Split further: m with 2 * m <= x (far left, |log(y/m)| >= log 2) vs m with 2 * m > x (true near, y/m < 3)
  have hnear_bound : ∑ m ∈ Finset.Icc 1 (2 * x + 1), errTerm m ≤
      1200 * T * Real.log ((N : ℝ) + 2) * (1 + Real.log ((N : ℝ) + 2)) := by
    have hsplit : ∑ m ∈ Finset.Icc 1 (2 * x + 1), errTerm m =
        (∑ m ∈ (Finset.Icc 1 (2 * x + 1)).filter (fun m => 2 * m ≤ x), errTerm m) +
        (∑ m ∈ (Finset.Icc 1 (2 * x + 1)).filter (fun m => ¬ (2 * m ≤ x)), errTerm m) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hleft_far : ∑ m ∈ (Finset.Icc 1 (2 * x + 1)).filter (fun m => 2 * m ≤ x), errTerm m ≤
        600 * T * Real.log ((N : ℝ) + 2) := by
      have hle_far : ∀ m ∈ (Finset.Icc 1 (2 * x + 1)).filter (fun m => 2 * m ≤ x),
          errTerm m ≤ farMaj m := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        have hm0 : m ≠ 0 := by omega
        have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hge2 : 2 ≤ y / (m : ℝ) := by
          rw [le_div_iff₀ hm_r]
          have h2mx : 2 * (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast hm.2
          simp only [y]; linarith only [h2mx]
        have hlog_ge : Real.log 2 ≤ |Real.log (y / (m : ℝ))| := by
          have h1 := Real.log_le_log (by norm_num) hge2
          have hpos : 0 < Real.log (y / (m : ℝ)) := by linarith only [h1, log_two_bounds.1]
          rw [abs_of_pos hpos]; exact h1
        simp only [errTerm, farMaj, if_neg hm0]
        rw [Real.div_rpow hy_pos.le hm_r.le c]
        have hlog2_pos : 0 < Real.log 2 := by linarith only [log_two_bounds.1]
        have hpi : 0 < Real.pi := Real.pi_pos
        have hdiv_le : (y ^ c / (m : ℝ) ^ c) / (Real.pi * T * |Real.log (y / (m : ℝ))|) ≤
            (y ^ c / (m : ℝ) ^ c) / (Real.pi * T * Real.log 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
        have hmul := mul_le_mul_of_nonneg_left hdiv_le (ArithmeticFunction.vonMangoldt_nonneg (n := m))
        have heq : ArithmeticFunction.vonMangoldt m *
            ((y ^ c / (m : ℝ) ^ c) / (Real.pi * T * Real.log 2)) =
            (y ^ c / (Real.pi * T * Real.log 2)) *
              (ArithmeticFunction.vonMangoldt m / (m : ℝ) ^ c) := by ring
        linarith only [hmul, heq]
      have h1 := Finset.sum_le_sum hle_far
      have hfar_nn : ∀ m : ℕ, 0 ≤ farMaj m := by
        intro m
        by_cases hm0 : m = 0
        · simp [farMaj, hm0]
        · simp only [farMaj, if_neg hm0]
          have hlam := ArithmeticFunction.vonMangoldt_nonneg (n := m)
          have hpi := Real.pi_pos
          have hlog2 := log_two_bounds.1
          positivity
      have h2 := hfar_summable.sum_le_tsum
        ((Finset.Icc 1 (2 * x + 1)).filter (fun m => 2 * m ≤ x)) (fun m _ => hfar_nn m)
      exact le_trans h1 (le_trans h2 hfar_bound)
    have hmid_near : ∑ m ∈ (Finset.Icc 1 (2 * x + 1)).filter (fun m => ¬ (2 * m ≤ x)), errTerm m ≤
        600 * T * Real.log ((N : ℝ) + 2) * (1 + Real.log ((N : ℝ) + 2)) := by
      have hterm_near : ∀ m ∈ (Finset.Icc 1 (2 * x + 1)).filter (fun m => ¬ (2 * m ≤ x)),
          errTerm m ≤ (40 * T * Real.log ((N : ℝ) + 2)) * ((1 : ℝ) / |y - (m : ℝ)|) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        have hm0 : m ≠ 0 := by omega
        have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hmy : (m : ℝ) ≤ 2 * y := by
          have hmle : (m : ℝ) ≤ 2 * (x : ℝ) + 1 := by exact_mod_cast hm.1.2
          simp only [y]; linarith only [hmle]
        have hym_le3 : y / (m : ℝ) ≤ 3 := by
          rw [div_le_iff₀ hm_r]
          have hxm : (x : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : x + 1 ≤ 2 * m)
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1.1
          simp only [y]; linarith only [hxm, hm1]
        have hymc_le9 : (y / (m : ℝ)) ^ c ≤ 9 := by
          have h1 : (y / (m : ℝ)) ^ c ≤ (3 : ℝ) ^ c :=
            Real.rpow_le_rpow (by positivity) hym_le3 hc_pos.le
          have h2 : (3 : ℝ) ^ c ≤ (3 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
          have h3 : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
          linarith only [h1, h2, h3]
        have hlam_le : ArithmeticFunction.vonMangoldt m ≤ 2 * Real.log ((N : ℝ) + 2) := by
          have h1 := ArithmeticFunction.vonMangoldt_le_log (n := m)
          have hm_le : (m : ℝ) ≤ ((N : ℝ) + 2) ^ (2 : ℕ) := by
            have hm2N : (m : ℝ) ≤ 2 * (N : ℝ) + 1 := by
              have : m ≤ 2 * N + 1 := by omega
              exact_mod_cast this
            have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            nlinarith only [hm2N, hN0]
          have h2 : Real.log (m : ℝ) ≤ Real.log (((N : ℝ) + 2) ^ (2 : ℕ)) :=
            Real.log_le_log hm_r hm_le
          rw [Real.log_pow] at h2
          norm_num at h2
          linarith only [h1, h2]
        have hlog_lb := log_div_abs_lower hy_pos hm_r hmy
        have habs_pos : 0 < |y - (m : ℝ)| := by
          rw [abs_pos, sub_ne_zero]
          intro heq
          have : 2 * (m : ℝ) = 2 * (x : ℝ) + 1 := by simp only [y] at heq; linarith only [heq]
          have hnat : 2 * m = 2 * x + 1 := by exact_mod_cast this
          omega
        simp only [errTerm, if_neg hm0]
        have hpi : 3 < Real.pi := Real.pi_gt_three
        have hden_lb : (3 * T * |y - (m : ℝ)|) / (2 * y) ≤
            Real.pi * T * |Real.log (y / (m : ℝ))| := by
          have h3T : 3 * T ≤ Real.pi * T := mul_le_mul_of_nonneg_right hpi.le hT_pos.le
          have h1 : 3 * T * (|y - (m : ℝ)| / (2 * y)) ≤
              Real.pi * T * |Real.log (y / (m : ℝ))| :=
            mul_le_mul h3T hlog_lb (by positivity) (by positivity)
          simpa [mul_div_assoc] using h1
        have hfrac_le : (y / (m : ℝ)) ^ c / (Real.pi * T * |Real.log (y / (m : ℝ))|) ≤
            9 / ((3 * T * |y - (m : ℝ)|) / (2 * y)) :=
          div_le_div₀ (by positivity) hymc_le9 (by positivity) hden_lb
        have hsimp : 9 / ((3 * T * |y - (m : ℝ)|) / (2 * y)) =
            (6 * y / T) * (1 / |y - (m : ℝ)|) := by
          field_simp [hT_pos.ne', habs_pos.ne', hy_pos.ne']; ring
        have hyT : y / T ≤ 2 * T := by
          have hTsq : (N : ℝ) / T = T := by
            simp only [T]
            have h1 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
              rw [← Real.rpow_add hNpos]; norm_num
            field_simp [hT_pos.ne']
            linarith only [h1]
          calc y / T ≤ (2 * (N : ℝ)) / T := div_le_div_of_nonneg_right hy_le hT_pos.le
            _ = 2 * ((N : ℝ) / T) := by ring
            _ = 2 * T := by rw [hTsq]
        have h6yT : 6 * y / T ≤ 12 * T := by
          have h6eq : 6 * y / T = 6 * (y / T) := by ring
          linarith only [h6eq, hyT]
        have hprod := mul_le_mul hlam_le (le_trans hfrac_le (by rw [hsimp]))
          (by positivity) (by positivity)
        have hprod2 : (2 * Real.log ((N : ℝ) + 2)) * ((6 * y / T) * (1 / |y - (m : ℝ)|)) ≤
            (40 * T * Real.log ((N : ℝ) + 2)) * (1 / |y - (m : ℝ)|) := by
          have h1a : (2 * Real.log ((N : ℝ) + 2)) * (6 * y / T) ≤
              (2 * Real.log ((N : ℝ) + 2)) * (12 * T) :=
            mul_le_mul_of_nonneg_left h6yT (by positivity)
          have h1b : (2 * Real.log ((N : ℝ) + 2)) * (12 * T) =
              24 * (T * Real.log ((N : ℝ) + 2)) := by ring
          have h1c : 40 * T * Real.log ((N : ℝ) + 2) =
              40 * (T * Real.log ((N : ℝ) + 2)) := by ring
          have hTlog_nn : 0 ≤ T * Real.log ((N : ℝ) + 2) := mul_nonneg hT_pos.le hlogN2_pos.le
          have h1 : (2 * Real.log ((N : ℝ) + 2)) * (6 * y / T) ≤ 40 * T * Real.log ((N : ℝ) + 2) := by
            linarith only [h1a, h1b, h1c, hTlog_nn]
          calc (2 * Real.log ((N : ℝ) + 2)) * ((6 * y / T) * (1 / |y - (m : ℝ)|))
              = ((2 * Real.log ((N : ℝ) + 2)) * (6 * y / T)) * (1 / |y - (m : ℝ)|) := by ring
            _ ≤ (40 * T * Real.log ((N : ℝ) + 2)) * (1 / |y - (m : ℝ)|) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
        exact le_trans hprod hprod2
      have h1 := Finset.sum_le_sum hterm_near
      rw [← Finset.mul_sum] at h1
      have hsub_sum :
          ∑ m ∈ (Finset.Icc 1 (2 * x + 1)).filter (fun m => ¬ (2 * m ≤ x)),
            (1 : ℝ) / |y - (m : ℝ)| ≤
          ∑ m ∈ Finset.Icc 1 (2 * x + 1), (1 : ℝ) / |y - (m : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have hharm := sum_inv_abs_half_sub_le x hx.1
      have hlogx : Real.log ((x + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) + 2) := by
        refine Real.log_le_log (by positivity) ?_
        have hxN : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hx.2
        push_cast; linarith only [hxN]
      have hsum4 : ∑ m ∈ Finset.Icc 1 (2 * x + 1), (1 : ℝ) / |y - (m : ℝ)| ≤
          4 * (1 + Real.log ((N : ℝ) + 2)) := by
        simp only [y]; linarith only [hharm, hlogx]
      have hcomb := mul_le_mul_of_nonneg_left (le_trans hsub_sum hsum4)
        (show 0 ≤ 40 * T * Real.log ((N : ℝ) + 2) by positivity)
      have h160 : (40 * T * Real.log ((N : ℝ) + 2)) * (4 * (1 + Real.log ((N : ℝ) + 2))) =
          160 * (T * Real.log ((N : ℝ) + 2) * (1 + Real.log ((N : ℝ) + 2))) := by ring
      have h600eq : 600 * T * Real.log ((N : ℝ) + 2) * (1 + Real.log ((N : ℝ) + 2)) =
          600 * (T * Real.log ((N : ℝ) + 2) * (1 + Real.log ((N : ℝ) + 2))) := by ring
      have hnn : 0 ≤ T * Real.log ((N : ℝ) + 2) * (1 + Real.log ((N : ℝ) + 2)) := by positivity
      linarith only [h1, hcomb, h160, h600eq, hnn]
    have hlog_ge : 1 ≤ 1 + Real.log ((N : ℝ) + 2) := by linarith only [hlogN2_pos]
    have h600 : 600 * T * Real.log ((N : ℝ) + 2) ≤
        600 * T * Real.log ((N : ℝ) + 2) * (1 + Real.log ((N : ℝ) + 2)) := by
      have hnn : 0 ≤ 600 * T * Real.log ((N : ℝ) + 2) := by positivity
      simpa [mul_one] using mul_le_mul_of_nonneg_left hlog_ge hnn
    linarith only [hleft_far, hmid_near, h600]
  -- Final combination: 3600 * T * log(N+2)^2 <= 60000000 * N^(17/32)
  have htotal_log : ∑' m : ℕ, errTerm m ≤
      3600 * T * (Real.log ((N : ℝ) + 2)) ^ 2 := by
    have h1 : 1 + Real.log ((N : ℝ) + 2) ≤ 2 * Real.log ((N : ℝ) + 2) := by
      linarith only [hlogN2_ge1]
    have h2 : 1200 * T * Real.log ((N : ℝ) + 2) * (1 + Real.log ((N : ℝ) + 2)) ≤
        2400 * T * (Real.log ((N : ℝ) + 2)) ^ 2 := by
      have h2a := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1200 * T * Real.log ((N : ℝ) + 2) by positivity)
      have h2b : 1200 * T * Real.log ((N : ℝ) + 2) * (2 * Real.log ((N : ℝ) + 2)) =
          2400 * T * (Real.log ((N : ℝ) + 2)) ^ 2 := by ring
      linarith only [h2a, h2b]
    have h3 : 600 * T * Real.log ((N : ℝ) + 2) ≤
        600 * T * (Real.log ((N : ℝ) + 2)) ^ 2 := by
      have h3a := mul_le_mul_of_nonneg_left hlogN2_ge1 (show 0 ≤ 600 * T * Real.log ((N : ℝ) + 2) by positivity)
      have h3b : 600 * T * Real.log ((N : ℝ) + 2) * Real.log ((N : ℝ) + 2) =
          600 * T * (Real.log ((N : ℝ) + 2)) ^ 2 := by ring
      linarith only [h3a, h3b]
    have hnn : 0 ≤ T * (Real.log ((N : ℝ) + 2)) ^ 2 := by positivity
    linarith only [htsum_split, hnear_bound, hfar_bound, h2, h3, hnn]
  have hlog_rpow := log_add_two_le_rpow hN
  have hlog_sq : (Real.log ((N : ℝ) + 2)) ^ 2 ≤ 16384 * (N : ℝ) ^ ((1 : ℝ) / 32) := by
    have h1 : (Real.log ((N : ℝ) + 2)) ^ 2 ≤ (128 * (N : ℝ) ^ ((1 : ℝ) / 64)) ^ 2 :=
      pow_le_pow_left₀ hlogN2_pos.le hlog_rpow 2
    have h2 : ((N : ℝ) ^ ((1 : ℝ) / 64)) ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 32) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have h3 : (128 * (N : ℝ) ^ ((1 : ℝ) / 64)) ^ 2 = 16384 * (N : ℝ) ^ ((1 : ℝ) / 32) := by
      rw [mul_pow, h2]; norm_num
    linarith only [h1, h3]
  have hT_rpow : T * (N : ℝ) ^ ((1 : ℝ) / 32) = (N : ℝ) ^ ((17 : ℝ) / 32) := by
    simp only [T]
    rw [← Real.rpow_add hNpos]
    norm_num
  have hfinal : 3600 * T * (Real.log ((N : ℝ) + 2)) ^ 2 ≤ 60000000 * (N : ℝ) ^ ((17 : ℝ) / 32) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_sq (show 0 ≤ 3600 * T by positivity)
    have h2 : 3600 * T * (16384 * (N : ℝ) ^ ((1 : ℝ) / 32)) =
        58982400 * (N : ℝ) ^ ((17 : ℝ) / 32) := by
      calc 3600 * T * (16384 * (N : ℝ) ^ ((1 : ℝ) / 32))
          = 58982400 * (T * (N : ℝ) ^ ((1 : ℝ) / 32)) := by ring
        _ = 58982400 * (N : ℝ) ^ ((17 : ℝ) / 32) := by rw [hT_rpow]
    have h3 : (0 : ℝ) ≤ (N : ℝ) ^ ((17 : ℝ) / 32) := by positivity
    linarith only [h1, h2, h3]
  exact le_trans hnorm_le_err (le_trans htotal_log hfinal)

