import OMAReductions.R_mo_365621_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of OMA.R_mo_365621_R1_H2_R1.H1:
For n >= 2^15 and N = 2 * n, Q = floor(N^(1/16)), W = Q / N,
  norm (integral_{-W}^W v(N, beta)^2 e(-N * beta) d beta - N) <= N / Q + 1.

Proof outline:
1. By orthogonality on [-1/2, 1/2], the full integral equals N - 1.
2. For 0 < |beta| <= 1/2, summing the geometric series and applying Jordan's inequality
   2 * |beta| <= |sin(pi * beta)| yields norm (v(N, beta)^2 e(-N * beta)) <= 1 / (4 * beta^2).
3. Integrating 1 / (4 * beta^2) over [-1/2, -W] and [W, 1/2] via FTC gives total tail
   at most 1 / (2 * W) = N / (2 * Q) <= N / Q, hence total error <= N / Q + 1.
-/

namespace OMA.P_mo_365621_R1_H2_R1_H1

open MeasureTheory
open scoped BigOperators

private def arcCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))

private noncomputable def arcWidth (N : ℕ) : ℝ :=
  (arcCutoff N : ℝ) / (N : ℝ)

private noncomputable def geomSum (N : ℕ) (β : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N,
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))

private noncomputable def modelIntegrand (N : ℕ) (β : ℝ) : ℂ :=
  geomSum N β ^ 2 * Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (β : ℂ)))

private lemma intervalIntegral_exp_int (c : ℝ) (k : ℤ) :
    ∫ β in c..(c + 1), Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (β : ℂ)) =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    set a : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have ha : a ≠ 0 := by
      simp only [a, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hderiv : ∀ x ∈ Set.uIcc c (c + 1),
        HasDerivAt (fun β : ℝ => Complex.exp (a * (β : ℂ)) / a)
          (Complex.exp (a * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun β : ℝ => a * (β : ℂ)) a x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a
      have h2 : HasDerivAt (fun β : ℝ => Complex.exp (a * (β : ℂ)))
          (Complex.exp (a * (x : ℂ)) * a) x :=
        (Complex.hasDerivAt_exp (a * (x : ℂ))).comp x h1
      simpa [mul_div_cancel_right₀ _ ha] using h2.div_const a
    have hint : IntervalIntegrable (fun β : ℝ => Complex.exp (a * (β : ℂ))) volume c (c + 1) :=
      Continuous.intervalIntegrable (by fun_prop) c (c + 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (a * ((c + 1 : ℝ) : ℂ)) = Complex.exp (a * (c : ℂ)) := by
      have hmul : a * ((c + 1 : ℝ) : ℂ) = a * (c : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [a, Complex.ofReal_add, Complex.ofReal_one]; ring
      rw [hmul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, sub_self]

private lemma full_integral_eq (N : ℕ) (hN : 2 ≤ N) :
    ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), modelIntegrand N β = ((N - 1 : ℕ) : ℂ) := by
  have hexpand : ∀ β : ℝ, modelIntegrand N β =
      ∑ m₁ ∈ Finset.Icc 1 N, ∑ m₂ ∈ Finset.Icc 1 N,
        Complex.exp (2 * Real.pi * Complex.I * (((m₁ : ℤ) + (m₂ : ℤ) - (N : ℤ) : ℤ) : ℂ) * (β : ℂ)) := by
    intro β
    unfold modelIntegrand geomSum
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hlim : ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), modelIntegrand N β =
      ∫ β in (-(1 / 2 : ℝ))..(-(1 / 2 : ℝ) + 1), modelIntegrand N β := by
    congr 1; norm_num
  rw [hlim]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · have hinner : ∀ m₁ : ℕ,
        ∫ β in (-(1 / 2 : ℝ))..(-(1 / 2 : ℝ) + 1),
          ∑ m₂ ∈ Finset.Icc 1 N,
            Complex.exp (2 * Real.pi * Complex.I * (((m₁ : ℤ) + (m₂ : ℤ) - (N : ℤ) : ℤ) : ℂ) * (β : ℂ)) =
        ∑ m₂ ∈ Finset.Icc 1 N,
          ∫ β in (-(1 / 2 : ℝ))..(-(1 / 2 : ℝ) + 1),
            Complex.exp (2 * Real.pi * Complex.I * (((m₁ : ℤ) + (m₂ : ℤ) - (N : ℤ) : ℤ) : ℂ) * (β : ℂ)) :=
      fun m₁ => intervalIntegral.integral_finsetSum fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _
    simp_rw [hinner, intervalIntegral_exp_int]
    have hsplit : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hNzero : ∑ m₂ ∈ Finset.Icc 1 N,
        (if (N : ℤ) + (m₂ : ℤ) - (N : ℤ) = 0 then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
      simp only [Finset.mem_Icc] at hm₂
      rw [if_neg (by omega)]
    have houter :
        ∑ m₁ ∈ Finset.Icc 1 N, ∑ m₂ ∈ Finset.Icc 1 N,
          (if (m₁ : ℤ) + (m₂ : ℤ) - (N : ℤ) = 0 then (1 : ℂ) else 0) =
        ∑ m₁ ∈ Finset.Icc 1 (N - 1), ∑ m₂ ∈ Finset.Icc 1 N,
          (if (m₁ : ℤ) + (m₂ : ℤ) - (N : ℤ) = 0 then (1 : ℂ) else 0) := by
      conv_lhs => arg 1; rw [hsplit]
      rw [Finset.sum_insert (by simp; omega), hNzero, zero_add]
    rw [houter]
    have hones : ∑ m₁ ∈ Finset.Icc 1 (N - 1), ∑ m₂ ∈ Finset.Icc 1 N,
        (if (m₁ : ℤ) + (m₂ : ℤ) - (N : ℤ) = 0 then (1 : ℂ) else 0) =
        ∑ _m₁ ∈ Finset.Icc 1 (N - 1), (1 : ℂ) := by
      refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
      simp only [Finset.mem_Icc] at hm₁
      have hmem : N - m₁ ∈ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single (N - m₁)]
      · rw [if_pos (by omega)]
      · intro m₂ _ hne; rw [if_neg (by omega)]
      · intro hnot; exact absurd hmem hnot
    rw [hones, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hsub : N - 1 + 1 - 1 = N - 1 := by omega
    rw [hsub]
  · intro _ _; exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma norm_exp_two_pi_sub_one (β : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * β)| := by
  have hfac : Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1 =
      Complex.exp (Real.pi * Complex.I * (β : ℂ)) *
        (2 * Complex.I * (Real.sin (Real.pi * β) : ℂ)) := by
    have hsin : (Real.sin (Real.pi * β) : ℂ) =
        (Complex.exp (Real.pi * Complex.I * (β : ℂ)) -
          Complex.exp (-(Real.pi * Complex.I * (β : ℂ)))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : -(((Real.pi * β : ℝ) : ℂ)) * Complex.I = -(Real.pi * Complex.I * (β : ℂ)) := by
        push_cast; ring
      have h2 : (((Real.pi * β : ℝ) : ℂ)) * Complex.I = Real.pi * Complex.I * (β : ℂ) := by
        push_cast; ring
      rw [h1, h2]
      have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp
      field_simp [hne]
      rw [Complex.I_sq]
      ring
    rw [hsin]
    have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp
    field_simp [hne]
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : Real.pi * Complex.I * (β : ℂ) + Real.pi * Complex.I * (β : ℂ) =
        2 * Real.pi * Complex.I * (β : ℂ) := by ring
    have h2 : Real.pi * Complex.I * (β : ℂ) + -(Real.pi * Complex.I * (β : ℂ)) = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
  rw [hfac, norm_mul, norm_mul, norm_mul]
  have hnorm_exp : ‖Complex.exp (Real.pi * Complex.I * (β : ℂ))‖ = 1 := by
    have harg : Real.pi * Complex.I * (β : ℂ) = ((Real.pi * β : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm_exp, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private lemma norm_modelIntegrand_le (N : ℕ) {β : ℝ} (hβ0 : β ≠ 0) (hβ_le : |β| ≤ 1 / 2) :
    ‖modelIntegrand N β‖ ≤ 1 / (4 * β ^ 2) := by
  have hsin_ge : 2 * |β| ≤ |Real.sin (Real.pi * β)| := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h0 : 0 ≤ Real.pi * |β| := by positivity
    have hle : Real.pi * |β| ≤ Real.pi / 2 := by nlinarith
    have hj := Real.mul_le_sin h0 hle
    have hsimp : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by field_simp [hpi.ne']
    rw [hsimp] at hj
    have habs_sin : Real.sin (Real.pi * |β|) = |Real.sin (Real.pi * β)| := by
      by_cases hsign : 0 ≤ β
      · have habs : |β| = β := abs_of_nonneg hsign
        rw [habs, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))]
      · have hneg : β < 0 := lt_of_not_ge hsign
        have habs : |β| = -β := abs_of_neg hneg
        rw [habs, mul_neg, Real.sin_neg]
        have hpos : 0 ≤ -(Real.pi * β) := by nlinarith
        have hle_pi : -(Real.pi * β) ≤ Real.pi := by nlinarith
        have hnn : 0 ≤ Real.sin (-(Real.pi * β)) := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle_pi
        rw [Real.sin_neg] at hnn
        exact (abs_of_nonpos (by linarith)).symm
    linarith
  have hdenom_ge : 4 * |β| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1‖ := by
    rw [norm_exp_two_pi_sub_one]
    linarith
  have habs_pos : 0 < |β| := abs_pos.mpr hβ0
  have hdenom_pos : 0 < ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1‖ := by linarith
  have hzeta_ne : Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hdenom_pos
    exact lt_irrefl 0 hdenom_pos
  have hgeom : geomSum N β =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
        ((Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) ^ N - 1) /
          (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1)) := by
    unfold geomSum
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))
    have hbij : ∑ m ∈ Finset.Icc 1 N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) =
        ∑ k ∈ Finset.range N, ζ * ζ ^ k := by
      refine Finset.sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
      · intro a ha b hb hab
        dsimp only at hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨k + 1, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]; omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        rw [← pow_succ', Nat.sub_add_cancel hm.1, ← Complex.exp_nat_mul]
        congr 1; ring
    rw [hbij, ← Finset.mul_sum, geom_sum_eq hzeta_ne]
  have hnorm_v : ‖geomSum N β‖ ≤ 1 / (2 * |β|) := by
    rw [hgeom, norm_mul, norm_div]
    have hnorm_z : ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))‖ = 1 := by
      have harg : 2 * Real.pi * Complex.I * (β : ℂ) = ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hnorm_num : ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) ^ N - 1‖ ≤ 2 := by
      calc ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) ^ N - 1‖
          ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, hnorm_z, one_pow, norm_one]
        _ = 2 := by norm_num
    rw [hnorm_z, one_mul]
    calc ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) ^ N - 1‖ /
            ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1‖
        ≤ 2 / (4 * |β|) := div_le_div₀ (by norm_num) hnorm_num (by positivity) hdenom_ge
      _ = 1 / (2 * |β|) := by ring
  unfold modelIntegrand
  rw [norm_mul, norm_pow]
  have hnorm_e : ‖Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (β : ℂ)))‖ = 1 := by
    have harg : -(2 * Real.pi * Complex.I * (N : ℂ) * (β : ℂ)) =
        ((-(2 * Real.pi * (N : ℝ) * β) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm_e, mul_one]
  calc ‖geomSum N β‖ ^ 2
      ≤ (1 / (2 * |β|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_v 2
    _ = 1 / (4 * β ^ 2) := by
        rw [div_pow, one_pow, mul_pow, sq_abs]
        ring

private lemma integral_inv_four_sq_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ β in a..b, (1 : ℝ) / (4 * β ^ 2) = 1 / (4 * a) - 1 / (4 * b) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun β : ℝ => -(1 / (4 * β))) (1 / (4 * x ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    have h1 : HasDerivAt (fun β : ℝ => β⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
    have h2 : HasDerivAt (fun β : ℝ => -(1 / 4 : ℝ) * β⁻¹) (-(1 / 4 : ℝ) * -(x ^ 2)⁻¹) x :=
      h1.const_mul (-(1 / 4 : ℝ))
    have hf : (fun β : ℝ => -(1 / (4 * β))) = (fun β : ℝ => -(1 / 4 : ℝ) * β⁻¹) := by
      ext β; ring
    have hd : (1 : ℝ) / (4 * x ^ 2) = -(1 / 4 : ℝ) * -(x ^ 2)⁻¹ := by ring
    rw [hf, hd]
    exact h2
  have hint : IntervalIntegrable (fun β : ℝ => (1 : ℝ) / (4 * β ^ 2)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_inv_four_sq_neg {a b : ℝ} (hb : b < 0) (hab : a ≤ b) :
    ∫ β in a..b, (1 : ℝ) / (4 * β ^ 2) = -(1 / (4 * b)) + 1 / (4 * a) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun β : ℝ => -(1 / (4 * β))) (1 / (4 * x ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := ne_of_lt (lt_of_le_of_lt hx.2 hb)
    have h1 : HasDerivAt (fun β : ℝ => β⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
    have h2 : HasDerivAt (fun β : ℝ => -(1 / 4 : ℝ) * β⁻¹) (-(1 / 4 : ℝ) * -(x ^ 2)⁻¹) x :=
      h1.const_mul (-(1 / 4 : ℝ))
    have hf : (fun β : ℝ => -(1 / (4 * β))) = (fun β : ℝ => -(1 / 4 : ℝ) * β⁻¹) := by
      ext β; ring
    have hd : (1 : ℝ) / (4 * x ^ 2) = -(1 / 4 : ℝ) * -(x ^ 2)⁻¹ := by ring
    rw [hf, hd]
    exact h2
  have hint : IntervalIntegrable (fun β : ℝ => (1 : ℝ) / (4 * β ^ 2)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_
    have hx0 : x ≠ 0 := ne_of_lt (lt_of_le_of_lt hx.2 hb)
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

end OMA.P_mo_365621_R1_H2_R1_H1

open OMA.P_mo_365621_R1_H2_R1_H1 MeasureTheory

theorem OMA.solution : OMA.R_mo_365621_R1_H2_R1.H1 := by
  intro n hn
  change ‖(∫ β in Set.Icc (-arcWidth (2 * n)) (arcWidth (2 * n)), modelIntegrand (2 * n) β) -
      (((2 * n : ℕ) : ℝ) : ℂ)‖ ≤
    ((2 * n : ℕ) : ℝ) / (arcCutoff (2 * n) : ℝ) + 1
  set N := 2 * n
  set Q := arcCutoff N
  set W := arcWidth N
  have hN_ge : 2 ^ 16 ≤ N := by omega
  have hQ_ge2 : 2 ≤ Q := by
    unfold Q arcCutoff
    have h1 : 2 ^ 8 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    have h2 : 2 ^ 4 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by omega)
    have h3 : 2 ^ 2 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hW_pos : 0 < W := div_pos hQ_pos hN_pos
  have h2Q_le_N : 2 * Q ≤ N := by
    have hsq : Q ^ 2 ≤ Nat.sqrt N := by
      unfold Q arcCutoff
      have h1 : (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))) ^ 2 ≤
          Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := by
        simpa [sq] using Nat.sqrt_le (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))
      have h2 : Nat.sqrt (Nat.sqrt (Nat.sqrt N)) ≤ Nat.sqrt (Nat.sqrt N) := Nat.sqrt_le_self _
      have h3 : Nat.sqrt (Nat.sqrt N) ≤ Nat.sqrt N := Nat.sqrt_le_self _
      omega
    have hsqrt_le : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    have hQ_le_sq : Q ≤ Q ^ 2 := by simpa [sq] using Nat.le_mul_self Q
    nlinarith
  have hW_le : W ≤ 1 / 2 := by
    unfold W arcWidth
    rw [div_le_div_iff₀ hN_pos (by norm_num)]
    have : (2 : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2Q_le_N
    linarith
  have hcont : Continuous (modelIntegrand N) := by
    unfold modelIntegrand geomSum; fun_prop
  have hint_set : ∫ β in Set.Icc (-W) W, modelIntegrand N β = ∫ β in (-W)..W, modelIntegrand N β := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -W ≤ W)]
  rw [hint_set]
  have hsplit1 : (∫ β in (-(1 / 2 : ℝ))..(-W), modelIntegrand N β) +
      (∫ β in (-W)..W, modelIntegrand N β) =
      ∫ β in (-(1 / 2 : ℝ))..W, modelIntegrand N β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hsplit2 : (∫ β in (-(1 / 2 : ℝ))..W, modelIntegrand N β) +
      (∫ β in W..(1 / 2 : ℝ), modelIntegrand N β) =
      ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), modelIntegrand N β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hfull := full_integral_eq N (by omega)
  have hN1 : ((N - 1 : ℕ) : ℂ) = ((N : ℝ) : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    push_cast
    rfl
  have hdiff_eq : (∫ β in (-W)..W, modelIntegrand N β) - ((N : ℝ) : ℂ) =
      -1 - (∫ β in (-(1 / 2 : ℝ))..(-W), modelIntegrand N β) -
        (∫ β in W..(1 / 2 : ℝ), modelIntegrand N β) := by
    have htot : (∫ β in (-(1 / 2 : ℝ))..(-W), modelIntegrand N β) +
        (∫ β in (-W)..W, modelIntegrand N β) +
        (∫ β in W..(1 / 2 : ℝ), modelIntegrand N β) = ((N : ℝ) : ℂ) - 1 := by
      rw [hsplit1, hsplit2, hfull, hN1]
    linear_combination htot
  rw [hdiff_eq]
  have hright : ‖∫ β in W..(1 / 2 : ℝ), modelIntegrand N β‖ ≤ 1 / (4 * W) := by
    have h1 : ‖∫ β in W..(1 / 2 : ℝ), modelIntegrand N β‖ ≤
        ∫ β in W..(1 / 2 : ℝ), (1 : ℝ) / (4 * β ^ 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hW_le ?_ ?_
      · filter_upwards with β hβ
        rw [Set.mem_Ioc] at hβ
        have hβ_pos : 0 < β := lt_trans hW_pos hβ.1
        exact norm_modelIntegrand_le N (ne_of_gt hβ_pos) (by rw [abs_of_pos hβ_pos]; exact hβ.2)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hW_le]
        refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_
        have hx0 : 0 < x := lt_of_lt_of_le hW_pos hx.1
        positivity
    rw [integral_inv_four_sq_pos hW_pos hW_le] at h1
    linarith
  have hleft : ‖∫ β in (-(1 / 2 : ℝ))..(-W), modelIntegrand N β‖ ≤ 1 / (4 * W) := by
    have h1 : ‖∫ β in (-(1 / 2 : ℝ))..(-W), modelIntegrand N β‖ ≤
        ∫ β in (-(1 / 2 : ℝ))..(-W), (1 : ℝ) / (4 * β ^ 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
      · filter_upwards with β hβ
        rw [Set.mem_Ioc] at hβ
        have hβ_neg : β < 0 := lt_of_le_of_lt hβ.2 (by linarith)
        exact norm_modelIntegrand_le N (ne_of_lt hβ_neg) (by rw [abs_of_neg hβ_neg]; linarith [hβ.1])
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith : -(1 / 2 : ℝ) ≤ -W)]
        refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_
        have hx0 : x < 0 := lt_of_le_of_lt hx.2 (by linarith)
        have hxne : x ≠ 0 := ne_of_lt hx0
        positivity
    rw [integral_inv_four_sq_neg (by linarith) (by linarith)] at h1
    have hneg_simp : -(1 / (4 * -W)) + 1 / (4 * -(1 / 2 : ℝ)) = 1 / (4 * W) - 1 / 2 := by
      field_simp [hW_pos.ne']; ring
    linarith
  have htri : ‖(-1 : ℂ) - (∫ β in (-(1 / 2 : ℝ))..(-W), modelIntegrand N β) -
        (∫ β in W..(1 / 2 : ℝ), modelIntegrand N β)‖ ≤
      1 + 1 / (4 * W) + 1 / (4 * W) := by
    have h1 := norm_sub_le ((-1 : ℂ) - ∫ β in (-(1 / 2 : ℝ))..(-W), modelIntegrand N β)
      (∫ β in W..(1 / 2 : ℝ), modelIntegrand N β)
    have h2 := norm_sub_le (-1 : ℂ) (∫ β in (-(1 / 2 : ℝ))..(-W), modelIntegrand N β)
    rw [norm_neg, norm_one] at h2
    linarith
  have hinv_W : 1 / (4 * W) + 1 / (4 * W) = (N : ℝ) / (2 * (Q : ℝ)) := by
    have hW_eq : W = (Q : ℝ) / (N : ℝ) := rfl
    rw [hW_eq]
    field_simp [hQ_pos.ne', hN_pos.ne']
    ring
  have hhalf_le : (N : ℝ) / (2 * (Q : ℝ)) ≤ (N : ℝ) / (Q : ℝ) := by
    exact div_le_div_of_nonneg_left (le_of_lt hN_pos) hQ_pos (by linarith)
  linarith
