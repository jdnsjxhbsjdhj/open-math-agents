import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1.H3`:
for all `u ≥ 3 * 10^12`, the total multiplicity of nontrivial zeros of `riemannZeta`
with `|Im ρ| ≤ u` is finite (summable) and at most `u * Real.log u`.

We apply Jensen's formula (`AnalyticOnNhd.circleAverage_log_norm`) to the entire function
`ξ(s) = s * (s - 1) * completedRiemannZeta₀ s + 1` on the disk centered at `2` of radius
`R = e * (u + 1)` with inner radius `r = u + 1`. Positivity of the Jacobi theta kernel gives
`‖completedRiemannZeta₀ s‖ ≤ (completedRiemannZeta₀ s.re).re`, yielding the circle-average
bound `(R / π) * log (R + 2) + 3 * log (R + 3) + 2 ≤ u * log u`.
-/

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H3

open Real Complex MeasureTheory Set Filter Metric
open scoped Topology

private noncomputable def xi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

private lemma xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

private lemma xi_analyticOnNhd (S : Set ℂ) : AnalyticOnNhd ℂ xi S :=
  fun z _ => xi_differentiable.analyticAt z

private lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

private lemma xi_eq_mul_zeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hre : 0 < s.re) :
    xi s = s * (s - 1) * Complex.Gammaℝ s * riemannZeta s := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hcrz : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0]
    exact (div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hre)).symm
  have h0 : completedRiemannZeta₀ s = completedRiemannZeta s + 1 / s + 1 / (1 - s) := by
    have := completedRiemannZeta_eq s
    linear_combination -this
  unfold xi
  rw [h0, hcrz]
  field_simp [hs0, h1s]
  ring

private lemma xi_two : xi 2 = (Real.pi : ℂ) / 3 := by
  have h := xi_eq_mul_zeta (s := (2 : ℂ)) (by norm_num) (by norm_num) (by norm_num)
  rw [h, riemannZeta_two, Complex.Gammaℝ_def]
  have hdiv : (-(2 : ℂ) / 2) = (-1 : ℂ) := by ring
  have hdiv2 : ((2 : ℂ) / 2) = (1 : ℂ) := by ring
  rw [hdiv, hdiv2, Complex.Gamma_one, mul_one, Complex.cpow_neg_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma xi_two_ne_zero : xi 2 ≠ 0 := by
  rw [xi_two]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)

private lemma log_norm_xi_two_nonneg : 0 ≤ Real.log ‖xi 2‖ := by
  rw [xi_two, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  apply Real.log_nonneg
  rw [one_le_div (by norm_num)]
  exact Real.pi_gt_three.le

private lemma f_modif_nonneg_real {x : ℝ} (hx : 0 < x) :
    let P := HurwitzZeta.hurwitzEvenFEPair 0
    (P.f_modif x).im = 0 ∧ 0 ≤ (P.f_modif x).re := by
  intro P
  have hgt1 : ∀ y : ℝ, 1 < y → (P.f_modif y).im = 0 ∧ 0 ≤ (P.f_modif y).re := by
    intro y hy
    have hnot : y ∉ Set.Ioo (0 : ℝ) 1 := Set.notMem_Ioo_of_ge hy.le
    have hmem : y ∈ Set.Ioi (1 : ℝ) := hy
    have hval : P.f_modif y = ((HurwitzZeta.evenKernel 0 y - 1 : ℝ) : ℂ) := by
      simp [P, WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, hmem, hnot]
    rw [hval, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have hsum := HurwitzZeta.hasSum_int_evenKernel₀ (0 : ℝ) (by linarith : 0 < y)
    have hzero : ((0 : ℝ) : UnitAddCircle) = 0 := rfl
    simp only [hzero, ↓reduceIte] at hsum
    exact hsum.nonneg fun n => by split_ifs <;> positivity
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have hinv_gt1 : 1 < 1 / x := (one_lt_div hx).mpr hx1
    have hfe := P.hf_modif_FE (1 / x) (by positivity)
    rw [one_div_one_div] at hfe
    have hsym : P.g_modif (1 / x) = P.f_modif (1 / x) := by
      change P.symm.f_modif (1 / x) = P.f_modif (1 / x)
      rw [show P.symm = P from HurwitzZeta.hurwitzEvenFEPair_zero_symm]
    rw [hsym] at hfe
    have hk : P.k = 1 / 2 := rfl
    have heps : P.ε = 1 := rfl
    rw [hk, heps, one_mul, smul_eq_mul] at hfe
    obtain ⟨him, hre⟩ := hgt1 (1 / x) hinv_gt1
    rw [hfe, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, him]
    exact ⟨by ring, by nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 / x) (1 / 2 : ℝ)]⟩
  · have h1 : P.f_modif 1 = 0 := by
      simp [WeakFEPair.f_modif]
    simp [h1]
  · exact hgt1 x hx1

private lemma norm_completedRiemannZeta₀_le_re (s : ℂ) :
    ‖completedRiemannZeta₀ s‖ ≤ (completedRiemannZeta₀ (s.re : ℂ)).re := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have hdef : ∀ z : ℂ, completedRiemannZeta₀ z = (mellin P.f_modif (z / 2)) / 2 := fun _ => rfl
  rw [hdef s, hdef (s.re : ℂ)]
  have hdiv : ((mellin P.f_modif ((s.re : ℂ) / 2)) / 2).re =
      (mellin P.f_modif ((s.re : ℂ) / 2)).re / 2 := by
    simp
  rw [norm_div, Complex.norm_ofNat, hdiv]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hint_re : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (((s.re : ℂ) / 2) - 1) • P.f_modif x)
      (Set.Ioi 0) volume := (P.isStrongFEPair_toStrongFEPair.hasMellin _).1
  have hle1 : ‖mellin P.f_modif (s / 2)‖ ≤
      ∫ x in Set.Ioi (0 : ℝ), ‖(x : ℂ) ^ (s / 2 - 1) • P.f_modif x‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have heq : (∫ x in Set.Ioi (0 : ℝ), ‖(x : ℂ) ^ (s / 2 - 1) • P.f_modif x‖) =
      (mellin P.f_modif ((s.re : ℂ) / 2)).re := by
    rw [mellin, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_re]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    obtain ⟨him, hre⟩ := f_modif_nonneg_real hx
    have hcpow_norm : ‖(x : ℂ) ^ (s / 2 - 1)‖ = x ^ (s.re / 2 - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp
    have hf_norm : ‖P.f_modif x‖ = (P.f_modif x).re := by
      have him' : (P.f_modif x).im = 0 := him
      have hre' : 0 ≤ (P.f_modif x).re := hre
      have hreal : P.f_modif x = ((P.f_modif x).re : ℂ) := by
        apply Complex.ext
        · simp
        · simpa using him'
      conv_lhs => rw [hreal]
      rw [Complex.norm_real, Real.norm_of_nonneg hre']
    have hcpow_real : ((x : ℂ) ^ (((s.re : ℂ) / 2) - 1)) = ((x ^ (s.re / 2 - 1) : ℝ) : ℂ) := by
      rw [show ((s.re : ℂ) / 2 - 1) = ((s.re / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hx.le]
    rw [norm_smul, hcpow_norm, hf_norm, Complex.reCLM_apply, smul_eq_mul, hcpow_real,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact hle1.trans_eq heq

private lemma completedRiemannZeta₀_two_re_le :
    (completedRiemannZeta₀ (2 : ℂ)).re ≤ 1 := by
  have hcrz : completedRiemannZeta 2 = (Real.pi : ℂ) / 6 := by
    have h2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
    have hg : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
      rw [Complex.Gammaℝ_def, show (-(2 : ℂ) / 2) = -1 by ring,
        show ((2 : ℂ) / 2) = 1 by ring, Complex.Gamma_one, mul_one, Complex.cpow_neg_one]
    have hne : Complex.Gammaℝ 2 ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
    have hmul : completedRiemannZeta 2 = riemannZeta 2 * Complex.Gammaℝ 2 := by
      rw [riemannZeta_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
      exact (div_mul_cancel₀ _ hne).symm
    rw [hmul, h2, hg]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  have h0 : completedRiemannZeta₀ 2 = completedRiemannZeta 2 + 1 / 2 + 1 / (1 - 2) := by
    have := completedRiemannZeta_eq (2 : ℂ)
    linear_combination -this
  rw [h0, hcrz]
  norm_num
  linarith [Real.pi_lt_four]

private lemma completedRiemannZeta₀_re_le_two_of_mem {σ : ℝ} (hlo : -1 ≤ σ) (hhi : σ ≤ 2) :
    (completedRiemannZeta₀ (σ : ℂ)).re ≤ 2 := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have hint : ∀ r : ℝ, IntegrableOn (fun x : ℝ => x ^ (r / 2 - 1) * (P.f_modif x).re)
      (Set.Ioi 0) volume := by
    intro r
    have h1 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (((r : ℂ) / 2) - 1) • P.f_modif x)
        (Set.Ioi 0) volume := (P.isStrongFEPair_toStrongFEPair.hasMellin _).1
    have h2 : IntegrableOn (fun x : ℝ => Complex.reCLM ((x : ℂ) ^ (((r : ℂ) / 2) - 1) • P.f_modif x))
        (Set.Ioi 0) volume := Complex.reCLM.integrable_comp h1
    refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx_pos : 0 < x := hx
    have hcpow : ((x : ℂ) ^ (((r : ℂ) / 2) - 1)) = ((x ^ (r / 2 - 1) : ℝ) : ℂ) := by
      rw [show ((r : ℂ) / 2 - 1) = ((r / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hx_pos.le]
    simp [Complex.reCLM_apply, smul_eq_mul, hcpow]
  have hre_eq : ∀ r : ℝ, (completedRiemannZeta₀ (r : ℂ)).re =
      (∫ x in Set.Ioi (0 : ℝ), x ^ (r / 2 - 1) * (P.f_modif x).re) / 2 := by
    intro r
    have h1 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (((r : ℂ) / 2) - 1) • P.f_modif x)
        (Set.Ioi 0) volume := (P.isStrongFEPair_toStrongFEPair.hasMellin _).1
    change ((mellin P.f_modif ((r : ℂ) / 2)) / 2).re = _
    rw [show ((mellin P.f_modif ((r : ℂ) / 2)) / 2).re =
        (mellin P.f_modif ((r : ℂ) / 2)).re / 2 by simp]
    congr 1
    rw [mellin, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx_pos : 0 < x := hx
    have hcpow : ((x : ℂ) ^ (((r : ℂ) / 2) - 1)) = ((x ^ (r / 2 - 1) : ℝ) : ℂ) := by
      rw [show ((r : ℂ) / 2 - 1) = ((r / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hx_pos.le]
    simp [Complex.reCLM_apply, smul_eq_mul, hcpow]
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      x ^ (σ / 2 - 1) * (P.f_modif x).re ≤
        x ^ ((2 : ℝ) / 2 - 1) * (P.f_modif x).re + x ^ ((-1 : ℝ) / 2 - 1) * (P.f_modif x).re := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hf_nn : 0 ≤ (P.f_modif x).re := (f_modif_nonneg_real hx_pos).2
    have hpow : x ^ (σ / 2 - 1) ≤ x ^ ((2 : ℝ) / 2 - 1) + x ^ ((-1 : ℝ) / 2 - 1) := by
      by_cases hx1 : x ≤ 1
      · have h1 := Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 (by linarith : (-1 : ℝ) / 2 - 1 ≤ σ / 2 - 1)
        have h0 : 0 ≤ x ^ ((2 : ℝ) / 2 - 1) := Real.rpow_nonneg hx_pos.le _
        exact le_add_of_nonneg_of_le h0 h1
      · push Not at hx1
        have h1 := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : σ / 2 - 1 ≤ (2 : ℝ) / 2 - 1)
        have h0 : 0 ≤ x ^ ((-1 : ℝ) / 2 - 1) := Real.rpow_nonneg hx_pos.le _
        exact le_add_of_le_of_nonneg h1 h0
    nlinarith
  have hint_le :
      (∫ x in Set.Ioi (0 : ℝ), x ^ (σ / 2 - 1) * (P.f_modif x).re) ≤
        (∫ x in Set.Ioi (0 : ℝ), x ^ ((2 : ℝ) / 2 - 1) * (P.f_modif x).re) +
        (∫ x in Set.Ioi (0 : ℝ), x ^ ((-1 : ℝ) / 2 - 1) * (P.f_modif x).re) := by
    rw [← MeasureTheory.integral_add (hint 2) (hint (-1))]
    exact MeasureTheory.setIntegral_mono_on (hint σ) ((hint 2).add (hint (-1)))
      measurableSet_Ioi hpt
  have hsym : completedRiemannZeta₀ ((-1 : ℝ) : ℂ) = completedRiemannZeta₀ ((2 : ℝ) : ℂ) := by
    have := completedRiemannZeta₀_one_sub (2 : ℂ)
    norm_num at this ⊢
    exact this
  have hle_sum : (completedRiemannZeta₀ (σ : ℂ)).re ≤
      (completedRiemannZeta₀ ((2 : ℝ) : ℂ)).re + (completedRiemannZeta₀ ((-1 : ℝ) : ℂ)).re := by
    rw [hre_eq σ, hre_eq 2, hre_eq (-1)]
    linarith
  rw [hsym] at hle_sum
  have h2le : (completedRiemannZeta₀ ((2 : ℝ) : ℂ)).re ≤ 1 := by
    simpa using completedRiemannZeta₀_two_re_le
  linarith

private lemma real_gamma_le_two_mul_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.Gamma x ≤ 2 * x ^ x := by
  let n : ℕ := ⌈x⌉₊
  have hn_pos : 1 ≤ n := by
    have : 0 < n := Nat.ceil_pos.mpr (by linarith)
    omega
  have hx_le_n : x ≤ (n : ℝ) := Nat.le_ceil x
  have hn_sub_lt : ((n - 1 : ℕ) : ℝ) < x := by
    by_contra h
    push Not at h
    have hle : n ≤ n - 1 := Nat.ceil_le.mpr h
    omega
  rw [Real.Gamma_eq_integral (by linarith)]
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hint_x : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent (by linarith)
  have hint_n : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((n : ℝ) - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent hn_rpos
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) volume := by
    simpa using Real.GammaIntegral_convergent (show (0 : ℝ) < 1 by norm_num)
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      Real.exp (-t) * t ^ (x - 1) ≤ Real.exp (-t) + Real.exp (-t) * t ^ ((n : ℝ) - 1) := by
    intro t ht
    have ht_pos : 0 < t := ht
    by_cases ht1 : t ≤ 1
    · have h1 : t ^ (x - 1) ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by linarith)
      have h2 : 0 ≤ Real.exp (-t) * t ^ ((n : ℝ) - 1) :=
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht_pos.le _)
      nlinarith [Real.exp_pos (-t)]
    · push Not at ht1
      have h1 : t ^ (x - 1) ≤ t ^ ((n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      nlinarith [Real.exp_pos (-t)]
  have hint_bd :
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1)) ≤
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t)) +
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((n : ℝ) - 1)) := by
    rw [← MeasureTheory.integral_add hint_exp hint_n]
    exact MeasureTheory.setIntegral_mono_on hint_x (hint_exp.add hint_n) measurableSet_Ioi hpt
  have hI1 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t)) = 1 := by
    have := Real.Gamma_eq_integral (show (0 : ℝ) < 1 by norm_num)
    simp only [Real.Gamma_one, sub_self, Real.rpow_zero, mul_one] at this
    exact this.symm
  have hIn : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((n : ℝ) - 1)) = ((n - 1).factorial : ℝ) := by
    have := Real.Gamma_eq_integral hn_rpos
    rw [← this]
    have hns : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hn_pos]
      norm_num
    rw [hns, Real.Gamma_nat_eq_factorial]
  have hfac_le : ((n - 1).factorial : ℝ) ≤ x ^ x := by
    have hnat : (n - 1).factorial ≤ (n - 1) ^ (n - 1) := by
      have : ∀ m : ℕ, m.factorial ≤ m ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Nat.factorial_succ, pow_succ']
          exact Nat.mul_le_mul_left (k + 1)
            (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))
      exact this (n - 1)
    have hreal : ((n - 1).factorial : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast hnat
    rcases Nat.eq_zero_or_pos (n - 1) with h0 | hpos
    · rw [h0] at hreal ⊢
      simp only [Nat.factorial_zero, Nat.cast_one]
      exact Real.one_le_rpow hx (by linarith)
    · have hbase_ge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hpos
      have h1 : ((n - 1 : ℕ) : ℝ) ^ (n - 1) = ((n - 1 : ℕ) : ℝ) ^ (((n - 1 : ℕ) : ℝ)) :=
        (Real.rpow_natCast _ _).symm
      rw [h1] at hreal
      have h2 : ((n - 1 : ℕ) : ℝ) ^ (((n - 1 : ℕ) : ℝ)) ≤ x ^ (((n - 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hn_sub_lt.le (by positivity)
      have h3 : x ^ (((n - 1 : ℕ) : ℝ)) ≤ x ^ x :=
        Real.rpow_le_rpow_of_exponent_le hx hn_sub_lt.le
      exact hreal.trans (h2.trans h3)
  have hxx : 1 ≤ x ^ x := Real.one_le_rpow hx (by linarith)
  linarith

private lemma norm_riemannZeta_le_two {σ : ℝ} (hσ : 2 ≤ σ) :
    ‖riemannZeta (σ : ℂ)‖ ≤ 2 := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simp; linarith)]
  have hsum2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
  have hle_term : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ (σ : ℂ)‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      simp [Complex.zero_cpow hσ0]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [norm_div, norm_one, show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.ofReal_re]
      have hpow : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le hn_ge1 hσ
      rw [Real.rpow_two] at hpow
      exact one_div_le_one_div_of_le (by positivity) hpow
  have hsum_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ (σ : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term hsum2
  calc
    ‖∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (σ : ℂ)‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ (σ : ℂ)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := hsum_norm.tsum_le_tsum hle_term hsum2
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    _ ≤ 2 := by
      have hpi : Real.pi < 3.2 := Real.pi_lt_d2.trans (by norm_num)
      nlinarith [Real.pi_pos]

private lemma completedRiemannZeta₀_re_le_of_ge_two {σ : ℝ} (hσ : 2 ≤ σ) :
    (completedRiemannZeta₀ (σ : ℂ)).re ≤ 4 * (σ / 2) ^ (σ / 2) := by
  have h0 : completedRiemannZeta₀ (σ : ℂ) =
      completedRiemannZeta (σ : ℂ) + 1 / (σ : ℂ) + 1 / (1 - (σ : ℂ)) := by
    have := completedRiemannZeta_eq (σ : ℂ)
    linear_combination -this
  have hneg : (1 / (σ : ℂ) + 1 / (1 - (σ : ℂ))).re ≤ 0 := by
    have h1 : (1 / (σ : ℂ)).re = 1 / σ := by
      rw [show (1 / (σ : ℂ)) = ((1 / σ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    have h2 : (1 / (1 - (σ : ℂ))).re = 1 / (1 - σ) := by
      rw [show (1 / (1 - (σ : ℂ))) = ((1 / (1 - σ) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [Complex.add_re, h1, h2]
    have hsum : 1 / σ + 1 / (1 - σ) = 1 / (σ * (1 - σ)) := by
      field_simp [show σ ≠ 0 by linarith, show (1 : ℝ) - σ ≠ 0 by linarith]
      ring
    rw [hsum]
    exact div_nonpos_of_nonneg_of_nonpos (by norm_num) (by nlinarith)
  have hre_le : (completedRiemannZeta₀ (σ : ℂ)).re ≤ ‖completedRiemannZeta (σ : ℂ)‖ := by
    rw [h0, add_assoc, Complex.add_re]
    linarith [Complex.re_le_norm (completedRiemannZeta (σ : ℂ))]
  have hcrz : completedRiemannZeta (σ : ℂ) = riemannZeta (σ : ℂ) * Complex.Gammaℝ (σ : ℂ) := by
    rw [riemannZeta_def_of_ne_zero (by exact_mod_cast (show σ ≠ 0 by linarith))]
    exact (div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))).symm
  have hnorm_crz : ‖completedRiemannZeta (σ : ℂ)‖ ≤ 4 * (σ / 2) ^ (σ / 2) := by
    rw [hcrz, norm_mul, Complex.Gammaℝ_def, norm_mul]
    have hpi_le : ‖(Real.pi : ℂ) ^ (-(σ : ℂ) / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre : (-(σ : ℂ) / 2).re = -σ / 2 := by simp
      rw [hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
    have hgam_eq : ‖Complex.Gamma ((σ : ℂ) / 2)‖ = Real.Gamma (σ / 2) := by
      rw [show ((σ : ℂ) / 2) = ((σ / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
        Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le]
    have hgam_le : Real.Gamma (σ / 2) ≤ 2 * (σ / 2) ^ (σ / 2) :=
      real_gamma_le_two_mul_rpow (by linarith)
    have hzeta_le : ‖riemannZeta (σ : ℂ)‖ ≤ 2 := norm_riemannZeta_le_two hσ
    rw [hgam_eq]
    have hprod1 : ‖(Real.pi : ℂ) ^ (-(σ : ℂ) / 2)‖ * Real.Gamma (σ / 2) ≤ 2 * (σ / 2) ^ (σ / 2) := by
      calc
        ‖(Real.pi : ℂ) ^ (-(σ : ℂ) / 2)‖ * Real.Gamma (σ / 2)
          ≤ 1 * Real.Gamma (σ / 2) := mul_le_mul_of_nonneg_right hpi_le (Real.Gamma_pos_of_pos (by linarith)).le
        _ = Real.Gamma (σ / 2) := one_mul _
        _ ≤ 2 * (σ / 2) ^ (σ / 2) := hgam_le
    calc
      ‖riemannZeta (σ : ℂ)‖ * (‖(Real.pi : ℂ) ^ (-(σ : ℂ) / 2)‖ * Real.Gamma (σ / 2))
        ≤ 2 * (2 * (σ / 2) ^ (σ / 2)) :=
          mul_le_mul hzeta_le hprod1 (by positivity) (by norm_num)
      _ = 4 * (σ / 2) ^ (σ / 2) := by ring
  exact hre_le.trans hnorm_crz

private lemma log_norm_xi_circle_le {R : ℝ} (hR : 10 ≤ R) (z : ℂ) (hz : z ∈ Metric.sphere (2 : ℂ) R) :
    Real.log ‖xi z‖ ≤
      ((|(z - 2).re| + 2) / 2) * Real.log (R + 2) + 2 * Real.log (R + 3) + 2 := by
  have hdist : ‖z - 2‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  let w : ℂ := if (1 / 2 : ℝ) ≤ z.re then z else 1 - z
  have hxi_eq : xi z = xi w := by
    dsimp [w]
    split_ifs
    · rfl
    · exact (xi_one_sub z).symm
  have hw_re_ge : (1 / 2 : ℝ) ≤ w.re := by
    dsimp [w]
    split_ifs with h
    · exact h
    · simp; linarith
  have hw_re_le : w.re ≤ |(z - 2).re| + 2 := by
    have hre2 : (z - 2).re = z.re - 2 := by simp
    rw [hre2]
    have habs1 : z.re - 2 ≤ |z.re - 2| := le_abs_self _
    have habs2 : -(z.re - 2) ≤ |z.re - 2| := neg_le_abs _
    dsimp [w]
    split_ifs
    · linarith
    · simp; linarith
  have hw_norm : ‖w‖ ≤ R + 3 := by
    have hz_n : ‖z‖ ≤ R + 2 := by
      have := norm_add_le (z - 2) 2
      rw [sub_add_cancel, hdist, Complex.norm_ofNat] at this
      exact this
    have hz1_n : ‖1 - z‖ ≤ R + 1 := by
      have : 1 - z = -(z - 2) - 1 := by ring
      rw [this]
      calc
        ‖-(z - 2) - 1‖ ≤ ‖-(z - 2)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = R + 1 := by rw [norm_neg, hdist, norm_one]
    dsimp [w]
    split_ifs <;> linarith
  have hw1_norm : ‖w - 1‖ ≤ R + 3 := by
    have h1 : ‖w - 1‖ ≤ ‖w‖ + 1 := by
      calc
        ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖w‖ + 1 := by rw [norm_one]
    -- Actually tighter: ‖z - 1‖ ≤ R + 1 and ‖(1 - z) - 1‖ = ‖z‖ ≤ R + 2
    have hz_n : ‖z‖ ≤ R + 2 := by
      have := norm_add_le (z - 2) 2
      rw [sub_add_cancel, hdist, Complex.norm_ofNat] at this
      exact this
    have hz1_n : ‖z - 1‖ ≤ R + 1 := by
      have : z - 1 = (z - 2) + 1 := by ring
      rw [this]
      calc
        ‖(z - 2) + 1‖ ≤ ‖z - 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = R + 1 := by rw [hdist, norm_one]
    dsimp [w]
    split_ifs
    · linarith
    · simp only [sub_sub_cancel_left, norm_neg]; linarith
  have hcrz_bd : ‖completedRiemannZeta₀ w‖ ≤ 4 * (R + 2) ^ ((|(z - 2).re| + 2) / 2) := by
    have h1 := norm_completedRiemannZeta₀_le_re w
    by_cases h2 : w.re ≤ 2
    · have hle2 : (completedRiemannZeta₀ (w.re : ℂ)).re ≤ 2 :=
        completedRiemannZeta₀_re_le_two_of_mem (by linarith) h2
      have hrp : 1 ≤ (R + 2) ^ ((|(z - 2).re| + 2) / 2) :=
        Real.one_le_rpow (by linarith) (by positivity)
      linarith
    · push Not at h2
      have hle4 := completedRiemannZeta₀_re_le_of_ge_two h2.le
      have hre_pos : 0 ≤ w.re / 2 := by linarith
      have hre_le_R2 : w.re / 2 ≤ R + 2 := by
        have hre_le_R : |(z - 2).re| ≤ R := by
          calc
            |(z - 2).re| ≤ ‖z - 2‖ := Complex.abs_re_le_norm _
            _ = R := hdist
        linarith
      have hpow1 : (w.re / 2) ^ (w.re / 2) ≤ (R + 2) ^ (w.re / 2) :=
        Real.rpow_le_rpow hre_pos hre_le_R2 hre_pos
      have hpow2 : (R + 2) ^ (w.re / 2) ≤ (R + 2) ^ ((|(z - 2).re| + 2) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
  have hxi_norm : ‖xi z‖ ≤ 5 * (R + 3) ^ 2 * (R + 2) ^ ((|(z - 2).re| + 2) / 2) := by
    rw [hxi_eq, xi]
    have htri : ‖w * (w - 1) * completedRiemannZeta₀ w + 1‖ ≤
        ‖w‖ * ‖w - 1‖ * ‖completedRiemannZeta₀ w‖ + 1 := by
      calc
        ‖w * (w - 1) * completedRiemannZeta₀ w + 1‖
          ≤ ‖w * (w - 1) * completedRiemannZeta₀ w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖w‖ * ‖w - 1‖ * ‖completedRiemannZeta₀ w‖ + 1 := by rw [norm_mul, norm_mul, norm_one]
    have hprod1 : ‖w‖ * ‖w - 1‖ ≤ (R + 3) ^ 2 := by
      rw [sq]
      exact mul_le_mul hw_norm hw1_norm (norm_nonneg _) (by linarith)
    have hprod2 : ‖w‖ * ‖w - 1‖ * ‖completedRiemannZeta₀ w‖ ≤
        (R + 3) ^ 2 * (4 * (R + 2) ^ ((|(z - 2).re| + 2) / 2)) :=
      mul_le_mul hprod1 hcrz_bd (norm_nonneg _) (by positivity)
    have hge1 : 1 ≤ (R + 3) ^ 2 * (R + 2) ^ ((|(z - 2).re| + 2) / 2) := by
      have h1 : 1 ≤ (R + 3) ^ 2 := by nlinarith
      have h2 : 1 ≤ (R + 2) ^ ((|(z - 2).re| + 2) / 2) :=
        Real.one_le_rpow (by linarith) (by positivity)
      nlinarith
    linarith
  by_cases h0 : xi z = 0
  · rw [h0, norm_zero, Real.log_zero]
    have hlog1 : 0 ≤ Real.log (R + 2) := Real.log_nonneg (by linarith)
    have hlog2 : 0 ≤ Real.log (R + 3) := Real.log_nonneg (by linarith)
    positivity
  · have hpos : 0 < ‖xi z‖ := norm_pos_iff.mpr h0
    have hlog := Real.log_le_log hpos hxi_norm
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_rpow (by linarith)] at hlog
    have hlog5 : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 :=
        le_of_lt ((by norm_num : (5 / 2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
      have he2 : (5 / 2 : ℝ) ^ 2 ≤ Real.exp 2 := by
        rw [show Real.exp 2 = (Real.exp 1) ^ 2 by simp [← Real.exp_nat_mul]]
        exact pow_le_pow_left₀ (by norm_num) he1 2
      linarith [show (5 : ℝ) ≤ (5 / 2 : ℝ) ^ 2 by norm_num]
    push_cast at hlog
    linarith

private lemma integral_abs_cos_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ|) = 4 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ => |Real.cos θ|) volume a b :=
    fun a b => (Real.continuous_cos.abs).intervalIntegrable a b
  have h1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) = 1 := by
    have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have h2 : (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ|) = 2 := by
    have hcongr : (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ|) =
        ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), -Real.cos θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos_le : Real.cos θ ≤ 0 := by
        have hshift : Real.cos θ = -Real.cos (θ - Real.pi) := by
          rw [Real.cos_sub_pi]; ring
        rw [hshift]
        have hnn := Real.cos_nonneg_of_mem_Icc (x := θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        linarith
      exact abs_of_nonpos hcos_le
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin3, Real.sin_pi_div_two]
    norm_num
  have h3 : (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) = 1 := by
    have hcongr : (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) =
        ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos_ge : 0 ≤ Real.cos θ := by
        have hshift : Real.cos θ = Real.cos (θ - 2 * Real.pi) := by
          rw [Real.cos_sub_two_pi]
        rw [hshift]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
      exact abs_of_nonneg hcos_ge
    rw [hcongr, integral_cos, Real.sin_two_pi]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin3]
    norm_num
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2))
    (hint (Real.pi / 2) (3 * Real.pi / 2))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (3 * Real.pi / 2))
    (hint (3 * Real.pi / 2) (2 * Real.pi))
  linarith

private lemma circleAverage_log_norm_xi_le {R : ℝ} (hR : 10 ≤ R) :
    circleAverage (fun z => Real.log ‖xi z‖) (2 : ℂ) R ≤
      (R / Real.pi) * Real.log (R + 2) + 3 * Real.log (R + 3) + 2 := by
  let g : ℂ → ℝ := fun z =>
    ((|(z - 2).re| + 2) / 2) * Real.log (R + 2) + 2 * Real.log (R + 3) + 2
  have hf_int : CircleIntegrable (fun z => Real.log ‖xi z‖) (2 : ℂ) R :=
    ((xi_analyticOnNhd _).mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have hg_int : CircleIntegrable g (2 : ℂ) R :=
    (hg_cont.comp (continuous_circleMap (2 : ℂ) R)).intervalIntegrable 0 (2 * Real.pi)
  have hmono : circleAverage (fun z => Real.log ‖xi z‖) (2 : ℂ) R ≤ circleAverage g (2 : ℂ) R := by
    apply circleAverage_mono hf_int hg_int
    intro z hz
    rw [abs_of_pos (by linarith)] at hz
    exact log_norm_xi_circle_le hR z hz
  have hg_val : circleAverage g (2 : ℂ) R =
      (R / Real.pi) * Real.log (R + 2) + Real.log (R + 2) + 2 * Real.log (R + 3) + 2 := by
    rw [circleAverage]
    have hre : ∀ θ : ℝ, |(circleMap (2 : ℂ) R θ).re - 2| = R * |Real.cos θ| := by
      intro θ
      have h1 : (circleMap (2 : ℂ) R θ).re - 2 = R * Real.cos θ := by
        simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re]
      rw [h1, abs_mul, abs_of_pos (by linarith : 0 < R)]
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap (2 : ℂ) R θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((R / 2) * Real.log (R + 2)) * |Real.cos θ| +
            (Real.log (R + 2) + 2 * Real.log (R + 3) + 2)) := by
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp [g]
      rw [hre θ]
      ring
    rw [smul_eq_mul, hcongr, intervalIntegral.integral_add
      (((Real.continuous_cos.abs).const_mul _).intervalIntegrable _ _)
      intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_abs_cos_two_pi,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have hlog_le : Real.log (R + 2) ≤ Real.log (R + 3) :=
    Real.log_le_log (by linarith) (by linarith)
  linarith

private lemma analyticOrderAt_xi_eq_zeta {ρ : ℂ} (hre : 0 < ρ.re) (hre1 : ρ.re < 1) :
    analyticOrderAt xi ρ = analyticOrderAt riemannZeta ρ := by
  have hρ0 : ρ ≠ 0 := fun h => by simp [h] at hre
  have hρ1 : ρ ≠ 1 := fun h => by simp [h] at hre1
  let h : ℂ → ℂ := fun s => s * (s - 1) * Complex.Gammaℝ s
  have heq : xi =ᶠ[𝓝 ρ] fun s => h s * riemannZeta s := by
    have hopen : IsOpen {s : ℂ | s ≠ 0 ∧ s ≠ 1 ∧ 0 < s.re} := by
      refine (isOpen_ne.inter (isOpen_ne.inter ?_))
      exact isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds ⟨hρ0, hρ1, hre⟩] with s ⟨hs0, hs1, hsre⟩
    exact xi_eq_mul_zeta hs0 hs1 hsre
  have hh_ana : AnalyticAt ℂ h ρ := by
    have hgam : DifferentiableOn ℂ Complex.Gammaℝ {s : ℂ | 0 < s.re} := by
      intro s hs
      have h1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s := by
        apply DifferentiableAt.const_cpow
        · exact (differentiableAt_id.neg.div_const 2)
        · exact Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s := by
        refine (Complex.differentiableAt_Gamma _ ?_).comp s (differentiableAt_id.div_const 2)
        intro m hbad
        have hre_s : (s / 2).re = -(m : ℝ) := by rw [hbad]; simp
        have hs_pos : 0 < s.re := hs
        have hre_pos : 0 < (s / 2).re := by simp; linarith
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (h1.mul h2).differentiableWithinAt
    have hgam_at : DifferentiableAt ℂ Complex.Gammaℝ ρ :=
      hgam.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)
    have hdiff : DifferentiableAt ℂ h ρ :=
      ((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).mul hgam_at)
    have hopen_h : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hdiffOn : DifferentiableOn ℂ h {s : ℂ | 0 < s.re} := by
      intro s hs
      exact ((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).differentiableWithinAt).mul
        (hgam s hs)
    exact hdiffOn.analyticAt (hopen_h.mem_nhds hre)
  have hzeta_ana : AnalyticAt ℂ riemannZeta ρ := by
    have hdiffOn : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} :=
      fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
    exact hdiffOn.analyticAt (isOpen_ne.mem_nhds hρ1)
  have hh_ne : h ρ ≠ 0 := by
    dsimp [h]
    exact mul_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1))
      (Complex.Gammaℝ_ne_zero_of_re_pos hre)
  rw [analyticOrderAt_congr heq]
  change analyticOrderAt (h * riemannZeta) ρ = analyticOrderAt riemannZeta ρ
  rw [analyticOrderAt_mul hh_ana hzeta_ana,
    hh_ana.analyticOrderAt_eq_zero.mpr hh_ne, zero_add]

private lemma toNat_eq_divisor {ρ : ℂ} {S : Set ℂ} (hρS : ρ ∈ S)
    (hre : 0 < ρ.re) (hre1 : ρ.re < 1) :
    ((analyticOrderAt riemannZeta ρ).toNat : ℝ) = (MeromorphicOn.divisor xi S ρ : ℝ) := by
  have hana := xi_analyticOnNhd S
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hana hρS, analyticOrderAt_xi_eq_zeta hre hre1]
  cases analyticOrderAt riemannZeta ρ with
  | top => simp
  | coe n => simp

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H3

theorem OMA.solution :
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1.H3 := by
  open OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H3 in
  intro u hu
  let r : ℝ := u + 1
  let R : ℝ := Real.exp 1 * r
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hR_ge10 : 10 ≤ R := by
    dsimp [R, r]
    have he1 : (2 : ℝ) ≤ Real.exp 1 :=
      le_of_lt ((by norm_num : (2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
    nlinarith
  have hR_pos : 0 < R := by linarith
  have hR_ne : R ≠ 0 := hR_pos.ne'
  let f : ℂ → ℝ := fun ρ =>
    if |ρ.im| ≤ u then
      if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
      else 0
    else 0
  let D := MeromorphicOn.divisor xi (Metric.closedBall (2 : ℂ) |R|)
  have hana : AnalyticOnNhd ℂ xi (Metric.closedBall (2 : ℂ) |R|) := xi_analyticOnNhd _
  have hfin_D : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hmem_ball : ∀ ρ : ℂ, |ρ.im| ≤ u → 0 < ρ.re → ρ.re < 1 →
      ‖(2 : ℂ) - ρ‖ ≤ r ∧ ρ ∈ Metric.closedBall (2 : ℂ) |R| := by
    intro ρ him hre0 hre1
    have hnorm_le : ‖(2 : ℂ) - ρ‖ ≤ r := by
      have hsq : ‖(2 : ℂ) - ρ‖ ^ 2 ≤ r ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_sub : ((2 : ℂ) - ρ).re = 2 - ρ.re := by simp
        have him_sub : ((2 : ℂ) - ρ).im = -ρ.im := by simp
        rw [hre_sub, him_sub]
        have him2 : ρ.im ^ 2 ≤ u ^ 2 := by nlinarith [abs_le.mp him]
        dsimp [r]
        nlinarith
      nlinarith [norm_nonneg ((2 : ℂ) - ρ)]
    refine ⟨hnorm_le, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, abs_of_pos hR_pos]
    have hrR : r ≤ R := by
      dsimp [R]
      have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      nlinarith
    exact hnorm_le.trans hrR
  have hsupp_sub : Function.support f ⊆ Function.support D := by
    intro ρ hρ
    rw [Function.mem_support] at hρ ⊢
    by_cases hcond : |ρ.im| ≤ u ∧ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1
    · have hmem := (hmem_ball ρ hcond.1 hcond.2.2.1 hcond.2.2.2).2
      have heq := toNat_eq_divisor hmem hcond.2.2.1 hcond.2.2.2
      have hfval : f ρ = ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
        dsimp [f]; rw [if_pos hcond.1, if_pos hcond.2]
      rw [hfval, heq] at hρ
      exact Int.cast_ne_zero.mp hρ
    · exfalso
      apply hρ
      dsimp [f]
      by_cases h1 : |ρ.im| ≤ u
      · rw [if_pos h1, if_neg (fun h2 => hcond ⟨h1, h2⟩)]
      · rw [if_neg h1]
  have hfin_f : (Function.support f).Finite := hfin_D.subset hsupp_sub
  have hsum_f : Summable f := summable_of_ne_finset_zero (s := hfin_f.toFinset) fun ρ hρ => by
    by_contra hne
    exact hρ (hfin_f.mem_toFinset.mpr hne)
  refine ⟨hsum_f, ?_⟩
  have hjensen := hana.circleAverage_log_norm hR_ne xi_two_ne_zero
  have hterm_le : ∀ ρ : ℂ, f ρ ≤ (D ρ : ℝ) * Real.log (R * ‖(2 : ℂ) - ρ‖⁻¹) := by
    intro ρ
    by_cases hcond : |ρ.im| ≤ u ∧ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1
    · obtain ⟨hdist, hmem⟩ := hmem_ball ρ hcond.1 hcond.2.2.1 hcond.2.2.2
      have hne2 : (2 : ℂ) - ρ ≠ 0 := by
        intro h
        have hre2 : ρ.re = 2 := by
          have := congrArg Complex.re h
          simp at this
          linarith
        linarith [hcond.2.2.2]
      have hdist_pos : 0 < ‖(2 : ℂ) - ρ‖ := norm_pos_iff.mpr hne2
      have hlog_ge1 : 1 ≤ Real.log (R * ‖(2 : ℂ) - ρ‖⁻¹) := by
        have hratio : Real.exp 1 ≤ R * ‖(2 : ℂ) - ρ‖⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hdist_pos]
          dsimp [R]
          exact mul_le_mul_of_nonneg_left hdist (Real.exp_pos 1).le
        exact (Real.le_log_iff_exp_le (by positivity)).2 hratio
      have heq := toNat_eq_divisor hmem hcond.2.2.1 hcond.2.2.2
      have hfval : f ρ = (D ρ : ℝ) := by
        dsimp [f, D]
        rw [if_pos hcond.1, if_pos hcond.2, heq]
      have hD_nn : (0 : ℝ) ≤ (D ρ : ℝ) := by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hana ρ
      rw [hfval]
      nlinarith
    · have hf0 : f ρ = 0 := by
        dsimp [f]
        by_cases h1 : |ρ.im| ≤ u
        · rw [if_pos h1, if_neg (fun h2 => hcond ⟨h1, h2⟩)]
        · rw [if_neg h1]
      rw [hf0]
      by_cases hmem : ρ ∈ Metric.closedBall (2 : ℂ) |R|
      · by_cases h2 : ρ = 2
        · subst h2
          have hD0 : D 2 = 0 := by
            dsimp [D]
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hana (Metric.mem_closedBall_self (abs_nonneg R)),
              (hana 2 (Metric.mem_closedBall_self (abs_nonneg R))).analyticOrderAt_eq_zero.mpr xi_two_ne_zero]
            simp
          simp [hD0]
        · have hD_nn : (0 : ℝ) ≤ (D ρ : ℝ) := by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hana ρ
          have hdist_le : ‖(2 : ℂ) - ρ‖ ≤ R := by
            rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, abs_of_pos hR_pos] at hmem
            exact hmem
          have hdist_pos : 0 < ‖(2 : ℂ) - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h2))
          have hlog_nn : 0 ≤ Real.log (R * ‖(2 : ℂ) - ρ‖⁻¹) := by
            apply Real.log_nonneg
            rw [← div_eq_mul_inv, one_le_div hdist_pos]
            exact hdist_le
          exact mul_nonneg hD_nn hlog_nn
      · have hD0 : D ρ = 0 := by
          by_contra hne
          exact hmem (D.supportWithinDomain hne)
        simp [hD0]
  let g : ℂ → ℝ := fun ρ => (D ρ : ℝ) * Real.log (R * ‖(2 : ℂ) - ρ‖⁻¹)
  have hfin_g : (Function.support g).Finite := by
    refine hfin_D.subset fun ρ hρ => ?_
    rw [Function.mem_support] at hρ ⊢
    intro h0
    apply hρ
    simp [g, h0]
  have htsum_le_finsum : (∑' ρ : ℂ, f ρ) ≤ ∑ᶠ ρ : ℂ, g ρ := by
    rw [tsum_eq_sum (s := hfin_g.toFinset) (fun ρ hρ => by
      by_contra hne
      have hDne : ρ ∈ Function.support D := hsupp_sub hne
      have hge := hterm_le ρ
      have hfpos : 0 < f ρ := by
        have hfnn : 0 ≤ f ρ := by dsimp [f]; split_ifs <;> positivity
        exact lt_of_le_of_ne hfnn (Ne.symm hne)
      have hgne : g ρ ≠ 0 := by dsimp [g]; linarith
      exact hρ (hfin_g.mem_toFinset.mpr hgne))]
    rw [finsum_eq_sum_of_support_subset g (by intro ρ hρ; exact hfin_g.mem_toFinset.mpr hρ)]
    exact Finset.sum_le_sum fun ρ _ => hterm_le ρ
  have havg_le : (∑ᶠ ρ : ℂ, g ρ) ≤ (R / Real.pi) * Real.log (R + 2) + 3 * Real.log (R + 3) + 2 := by
    have hca := circleAverage_log_norm_xi_le hR_ge10
    have hlog2 := log_norm_xi_two_nonneg
    change Real.circleAverage (Real.log ‖xi ·‖) 2 R = (∑ᶠ ρ : ℂ, g ρ) + Real.log ‖xi 2‖ at hjensen
    linarith
  have hfinal : (R / Real.pi) * Real.log (R + 2) + 3 * Real.log (R + 3) + 2 ≤ u * Real.log u := by
    have he1_le : Real.exp 1 ≤ (272 / 100 : ℝ) :=
      le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have hpi_ge : (314 / 100 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
    have hR_le : R ≤ (272 / 100 : ℝ) * (u + 1) := by
      dsimp [R, r]
      exact mul_le_mul_of_nonneg_right he1_le (by linarith)
    have hR3_le : R + 3 ≤ 3 * u := by linarith
    have hR2_le : R + 2 ≤ 3 * u := by linarith
    have hlog3_le : Real.log 3 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : (2 : ℝ) ≤ Real.exp 1 :=
        le_of_lt ((by norm_num : (2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
      have he2 : (2 : ℝ) ^ 2 ≤ Real.exp 2 := by
        rw [show Real.exp 2 = (Real.exp 1) ^ 2 by simp [← Real.exp_nat_mul]]
        exact pow_le_pow_left₀ (by norm_num) he1 2
      linarith [show (3 : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num]
    have hlog_u_ge : (20 : ℝ) ≤ Real.log u := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he1 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
      have he20 : Real.exp 20 ≤ (3 : ℝ) ^ 20 := by
        rw [show Real.exp 20 = (Real.exp 1) ^ 20 by simp [← Real.exp_nat_mul]]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 20
      exact he20.trans (by norm_num; linarith)
    have hlog_R3 : Real.log (R + 3) ≤ (11 / 10 : ℝ) * Real.log u := by
      have h1 : Real.log (R + 3) ≤ Real.log (3 * u) :=
        Real.log_le_log (by linarith) hR3_le
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      linarith
    have hlog_R2 : Real.log (R + 2) ≤ (11 / 10 : ℝ) * Real.log u :=
      (Real.log_le_log (by linarith) (by linarith)).trans hlog_R3
    have hR_div_pi : R / Real.pi ≤ (87 / 100 : ℝ) * u := by
      rw [div_le_iff₀ Real.pi_pos]
      have h1 : R ≤ (272 / 100 : ℝ) * u + 3 := by linarith
      have h2 : (87 / 100 : ℝ) * u * (314 / 100 : ℝ) ≤ (87 / 100 : ℝ) * u * Real.pi :=
        mul_le_mul_of_nonneg_left hpi_ge (by positivity)
      linarith
    have hprod : (R / Real.pi) * Real.log (R + 2) ≤ (957 / 1000 : ℝ) * (u * Real.log u) := by
      have h1 := mul_le_mul hR_div_pi hlog_R2 (Real.log_nonneg (by linarith)) (by positivity)
      linarith
    nlinarith
  exact (htsum_le_finsum.trans havg_le).trans hfinal
