import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_454107_R1_H3_R1_H3_R1_H1

open MeasureTheory Real

private lemma norm_exp_two_pi_I_mul_real (s : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (s : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre, Real.exp_zero]

private lemma norm_exp_neg_two_pi_I_mul_nat (k : ℕ) (s : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))).re = 0 := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre, Real.exp_zero]

private lemma integral_exp_two_pi_I_int (m : ℤ) :
    (∫ s in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ))) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [if_neg hm]
    let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hm'
    have hrew : (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ))) =
        fun s : ℝ => Complex.exp (c * (s : ℂ)) := by
      ext s
      dsimp only [c]
    rw [hrew, integral_exp_mul_complex hc]
    have hexp1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      dsimp only [c]
      have harg : 2 * Real.pi * Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ) =
          (m : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hexp0 : Complex.exp (c * (0 : ℝ)) = 1 := by simp
    rw [hexp1, hexp0, sub_self, zero_div]

private lemma integral_fourier_mode (k m : ℕ) (r : ℝ) :
    (∫ s in (0 : ℝ)..1,
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) *
        ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))) ^ m) =
      if m = k then (r : ℂ) ^ k else 0 := by
  have hrew : (fun s : ℝ =>
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) *
        ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))) ^ m) =
      fun s : ℝ =>
        ((r : ℂ) ^ m) * Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * (s : ℂ)) := by
    ext s
    rw [mul_pow, ← Complex.exp_nat_mul]
    rw [← mul_assoc, mul_comm (Complex.exp _) ((r : ℂ) ^ m), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int ((m : ℤ) - (k : ℤ))]
  by_cases hmk : m = k
  · subst hmk
    simp
  · have hne : ((m : ℤ) - (k : ℤ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmk)
    simp [hmk, hne]

private lemma integral_zeta_pow_div (k j : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∫ s in (0 : ℝ)..1,
      let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) *
        (ζ ^ j / (1 - ζ) ^ (j + 1))) =
      if j ≤ k then ((Nat.choose k j : ℝ) : ℂ) * (r : ℂ) ^ k else 0 := by
  let F : ℕ → ℝ → ℂ := fun n s =>
    let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
    ((Nat.choose (n + j) j : ℝ) : ℂ) *
      (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) * ζ ^ (n + j))
  let M : ℕ → ℝ := fun n => (Nat.choose (n + j) j : ℝ) * r ^ (n + j)
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hM_sum : Summable M := by
    have hbase := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) j hr_norm).summable
    have hmul := hbase.mul_right (r ^ j)
    refine hmul.congr fun n => ?_
    dsimp only [M]
    rw [pow_add]
    ring
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioc (0 : ℝ) 1) volume := by
    intro n
    have hcont : Continuous (F n) := by
      dsimp only [F]
      fun_prop
    exact hcont.integrableOn_Ioc
  have hF_norm : ∀ n : ℕ, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖F n s‖ ≤ M n := by
    intro n s _
    dsimp only [F, M]
    rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hr0.le,
      norm_exp_neg_two_pi_I_mul_nat, norm_exp_two_pi_I_mul_real, one_mul, mul_one]
  have hF_int_sum : Summable (fun n : ℕ => ∫ s in Set.Ioc (0 : ℝ) 1, ‖F n s‖) := by
    refine Summable.of_nonneg_of_le (fun n => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
      (fun n => ?_) hM_sum
    calc
      (∫ s in Set.Ioc (0 : ℝ) 1, ‖F n s‖)
          ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, M n :=
            setIntegral_mono_on (hF_int n).norm (by simp) measurableSet_Ioc (hF_norm n)
      _ = M n := by simp [Measure.real_def, Real.volume_Ioc]
  have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) hF_int hF_int_sum
  have hpt_sum : ∀ s : ℝ,
      (∑' n : ℕ, F n s) =
        let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) *
          (ζ ^ j / (1 - ζ) ^ (j + 1)) := by
    intro s
    set ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
    have hζ_norm : ‖ζ‖ < 1 := by
      dsimp only [ζ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_exp_two_pi_I_mul_real, mul_one]
      exact hr1
    have hgen := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℂ) j hζ_norm).mul_left
      (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) * ζ ^ j)
    have hfun : (fun n : ℕ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) * ζ ^ j *
          (↑((n + j).choose j) * ζ ^ n)) = fun n : ℕ => F n s := by
      ext n
      dsimp only [F]
      push_cast
      rw [pow_add]
      ring
    rw [hfun] at hgen
    have hrhs : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) * ζ ^ j *
        (1 / (1 - ζ) ^ (j + 1)) =
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) *
          (ζ ^ j / (1 - ζ) ^ (j + 1)) := by ring
    rw [hrhs] at hgen
    exact hgen.tsum_eq
  have hlhs_eq : (∫ s in (0 : ℝ)..1,
      let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) *
        (ζ ^ j / (1 - ζ) ^ (j + 1))) =
      ∑' n : ℕ, ∫ s in (0 : ℝ)..1, F n s := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hcongr : (∫ s in Set.Ioc (0 : ℝ) 1,
        let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) *
          (ζ ^ j / (1 - ζ) ^ (j + 1))) =
        ∫ s in Set.Ioc (0 : ℝ) 1, ∑' n : ℕ, F n s := by
      congr 1 with s
      exact (hpt_sum s).symm
    rw [hcongr]
    exact hhas.tsum_eq.symm
  rw [hlhs_eq]
  have hterm : ∀ n : ℕ, (∫ s in (0 : ℝ)..1, F n s) =
      if n + j = k then ((Nat.choose k j : ℝ) : ℂ) * (r : ℂ) ^ k else 0 := by
    intro n
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_fourier_mode k (n + j) r]
    split_ifs with h
    · rw [h]
    · simp
  simp_rw [hterm]
  by_cases hjk : j ≤ k
  · rw [if_pos hjk, tsum_eq_single (k - j)]
    · have hk : k - j + j = k := Nat.sub_add_cancel hjk
      rw [if_pos hk]
    · intro n hn
      have hne : n + j ≠ k := by omega
      rw [if_neg hne]
  · rw [if_neg hjk, tsum_eq_sum (s := ∅)]
    · simp
    · intro n _
      exact if_neg (by omega)

end OMA.P_mo_454107_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1_H3_R1.H1 := by
  open MeasureTheory Real OMA.P_mo_454107_R1_H3_R1_H3_R1_H1 in
  intro k r u hr0 hr1 hu
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  let G : ℕ → ℝ → ℂ := fun j s =>
    let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
    (((-u) ^ j / (Nat.factorial j : ℝ) : ℝ) : ℂ) *
      (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) * (ζ ^ j / (1 - ζ) ^ (j + 1)))
  let M : ℕ → ℝ := fun j => (1 / (1 - r)) * ((u * r / (1 - r)) ^ j / (Nat.factorial j : ℝ))
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hM_sum : Summable M :=
    (Real.summable_pow_div_factorial (u * r / (1 - r))).mul_left (1 / (1 - r))
  have hG_int : ∀ j : ℕ, IntegrableOn (G j) (Set.Ioc (0 : ℝ) 1) volume := by
    intro j
    have hcont : Continuous (G j) := by
      dsimp only [G]
      refine continuous_const.mul ((Complex.continuous_exp.comp (by fun_prop)).mul ?_)
      have hζ_cont : Continuous (fun s : ℝ => (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))) := by
        fun_prop
      refine Continuous.div (hζ_cont.pow j) ((continuous_const.sub hζ_cont).pow (j + 1)) fun s => ?_
      refine pow_ne_zero (j + 1) ?_
      intro h0
      have h1 : (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) = 1 :=
        (sub_eq_zero.mp h0).symm
      have hn := congrArg norm h1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_exp_two_pi_I_mul_real,
        mul_one, norm_one] at hn
      linarith
    exact hcont.integrableOn_Ioc
  have hG_norm : ∀ j : ℕ, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖G j s‖ ≤ M j := by
    intro j s _
    dsimp only [G, M]
    set ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
    have hζ_norm : ‖ζ‖ = r := by
      dsimp only [ζ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_exp_two_pi_I_mul_real, mul_one]
    have h1m_ge : 1 - r ≤ ‖1 - ζ‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ζ
      rw [norm_one, hζ_norm] at htri
      exact htri
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_exp_neg_two_pi_I_mul_nat, one_mul, hζ_norm, abs_div, abs_pow, abs_neg,
      abs_of_nonneg hu, abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))]
    have hpow_ge : (1 - r) ^ (j + 1) ≤ ‖1 - ζ‖ ^ (j + 1) :=
      pow_le_pow_left₀ h1mr_pos.le h1m_ge (j + 1)
    have hdiv_le : r ^ j / ‖1 - ζ‖ ^ (j + 1) ≤ r ^ j / (1 - r) ^ (j + 1) :=
      div_le_div_of_nonneg_left (pow_nonneg hr0.le j) (pow_pos h1mr_pos (j + 1)) hpow_ge
    calc
      u ^ j / (Nat.factorial j : ℝ) * (r ^ j / ‖1 - ζ‖ ^ (j + 1))
          ≤ u ^ j / (Nat.factorial j : ℝ) * (r ^ j / (1 - r) ^ (j + 1)) := by gcongr
      _ = 1 / (1 - r) * ((u * r / (1 - r)) ^ j / (Nat.factorial j : ℝ)) := by
          rw [pow_succ, div_pow, mul_pow]
          field_simp [h1mr_pos.ne']
  have hG_int_sum : Summable (fun j : ℕ => ∫ s in Set.Ioc (0 : ℝ) 1, ‖G j s‖) := by
    refine Summable.of_nonneg_of_le (fun j => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
      (fun j => ?_) hM_sum
    calc
      (∫ s in Set.Ioc (0 : ℝ) 1, ‖G j s‖)
          ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, M j :=
            setIntegral_mono_on (hG_int j).norm (by simp) measurableSet_Ioc (hG_norm j)
      _ = M j := by simp [Measure.real_def, Real.volume_Ioc]
  have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) hG_int hG_int_sum
  have hpt_sum : ∀ s : ℝ,
      (∑' j : ℕ, G j s) =
        let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
        (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ)) *
          Complex.exp (-(ζ * (u : ℂ) / (1 - ζ))) := by
    intro s
    set ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
    have h1m_ne : 1 - ζ ≠ 0 := by
      intro h0
      have h1 : ζ = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm h1
      dsimp only [ζ] at hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_exp_two_pi_I_mul_real,
        mul_one, norm_one] at hn
      linarith
    have hexp_has : HasSum (fun j : ℕ => (-(ζ * (u : ℂ) / (1 - ζ))) ^ j / (Nat.factorial j : ℂ))
        (Complex.exp (-(ζ * (u : ℂ) / (1 - ζ)))) := by
      simpa [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div] using
        (NormedSpace.expSeries_div_hasSum_exp (-(ζ * (u : ℂ) / (1 - ζ))))
    have hmul := hexp_has.mul_left (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ))
    have hfun : (fun j : ℕ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ) *
          ((-(ζ * (u : ℂ) / (1 - ζ))) ^ j / (Nat.factorial j : ℂ))) = fun j : ℕ => G j s := by
      ext j
      dsimp only [G]
      have hneg : -(ζ * (u : ℂ) / (1 - ζ)) = (-(u : ℂ)) * (ζ / (1 - ζ)) := by ring
      rw [hneg, mul_pow, div_pow, pow_succ]
      push_cast
      dsimp only [ζ] at h1m_ne ⊢
      field_simp [h1m_ne]
    rw [hfun] at hmul
    exact hmul.tsum_eq
  have hfactor : ∀ s : ℝ,
      (let ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
       let z : ℂ := (1 + ζ) / (1 - ζ)
       (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (s : ℂ))) / (1 - ζ)) *
         Complex.exp (-(z * (u : ℂ) / 2))) =
      ((Real.exp (-(u / 2)) : ℝ) : ℂ) * (∑' j : ℕ, G j s) := by
    intro s
    rw [hpt_sum s]
    dsimp only
    set ζ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))
    have h1m_ne : 1 - ζ ≠ 0 := by
      intro h0
      have h1 : ζ = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm h1
      dsimp only [ζ] at hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_exp_two_pi_I_mul_real,
        mul_one, norm_one] at hn
      linarith
    have harg : -(((1 + ζ) / (1 - ζ)) * (u : ℂ) / 2) =
        ((-(u / 2) : ℝ) : ℂ) + (-(ζ * (u : ℂ) / (1 - ζ))) := by
      push_cast
      field_simp [h1m_ne]
      ring
    rw [harg, Complex.exp_add, Complex.ofReal_exp]
    ring
  simp_rw [hfactor]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one, ← hhas.tsum_eq]
  have hterm : ∀ j : ℕ, (∫ s in Set.Ioc (0 : ℝ) 1, G j s) =
      if j ≤ k then
        ((((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)) * r ^ k : ℝ) : ℂ)
      else 0 := by
    intro j
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [G]
    rw [intervalIntegral.integral_const_mul, integral_zeta_pow_div k j hr0 hr1]
    split_ifs with hjk
    · push_cast
      have hneg : (-u : ℂ) ^ j = (-1 : ℂ) ^ j * (u : ℂ) ^ j := by
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [hneg]
      ring
    · simp
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (k + 1))]
  · have hsum_eq : (∑ j ∈ Finset.range (k + 1),
        if j ≤ k then
          ((((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)) * r ^ k : ℝ) : ℂ)
        else 0) =
        (((r ^ k * L k u : ℝ) : ℂ)) := by
      have hcongr : ∀ j ∈ Finset.range (k + 1),
          (if j ≤ k then
            ((((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)) * r ^ k : ℝ) : ℂ)
          else 0) =
          ((((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)) * r ^ k : ℝ) : ℂ) := by
        intro j hj
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [Finset.sum_congr rfl hcongr, ← Complex.ofReal_sum]
      congr 1
      dsimp only [L]
      rw [Finset.mul_sum]
      congr 1 with j
      ring
    rw [hsum_eq, ← Complex.ofReal_mul]
    congr 1
    ring
  · intro j hj
    have hgt : ¬ (j ≤ k) := by
      simp only [Finset.mem_range] at hj
      omega
    rw [if_neg hgt]
