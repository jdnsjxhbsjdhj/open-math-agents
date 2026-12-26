import OMAReductions.R_mo_365621_R1_H3_R1
import Mathlib

namespace OMA.P_mo_365621_R1_H3_R1_H1

open MeasureTheory Filter Asymptotics
open scoped BigOperators

private noncomputable def e (k : ℕ) (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ))

private lemma norm_e (k : ℕ) (α : ℝ) : ‖e k α‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) =
      (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_neg_e (k : ℕ) (α : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)))‖ = 1 := by
  have h : -(2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) =
      (((-(2 * Real.pi * (k : ℝ) * α) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma e_mul_conj_re (m k : ℕ) (α : ℝ) :
    (e m α * starRingEnd ℂ (e k α)).re = Real.cos (2 * Real.pi * ((m : ℝ) - (k : ℝ)) * α) := by
  unfold e
  rw [← Complex.exp_conj]
  have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) =
      -(2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) := by
    simp [Complex.conj_ofReal, map_ofNat]
  rw [hconj, ← Complex.exp_add]
  have harg : (2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) +
      -(2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) =
      (((2 * Real.pi * ((m : ℝ) - (k : ℝ)) * α : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma norm_sq_trig_sum (N : ℕ) (c : ℕ → ℝ) (α : ℝ) :
    ‖∑ m ∈ Finset.Icc 1 N, (c m : ℂ) * e m α‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        c m * c k * Real.cos (2 * Real.pi * ((m : ℝ) - (k : ℝ)) * α) := by
  have h1 : ‖∑ m ∈ Finset.Icc 1 N, (c m : ℂ) * e m α‖ ^ 2 =
      ((∑ m ∈ Finset.Icc 1 N, (c m : ℂ) * e m α) *
        starRingEnd ℂ (∑ k ∈ Finset.Icc 1 N, (c k : ℂ) * e k α)).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1, map_sum, Finset.sum_mul]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  have hmul : ((c m : ℂ) * e m α) * ((c k : ℂ) * starRingEnd ℂ (e k α)) =
      ((c m * c k : ℝ) : ℂ) * (e m α * starRingEnd ℂ (e k α)) := by
    push_cast; ring
  rw [hmul, Complex.re_ofReal_mul, e_mul_conj_re]

private lemma intervalIntegral_cos_unit (W : ℝ) (m k : ℕ) :
    ∫ α in (-W)..(1 - W), Real.cos (2 * Real.pi * ((m : ℝ) - (k : ℝ)) * α) =
      if m = k then 1 else 0 := by
  split_ifs with hmk
  · subst hmk
    simp only [sub_self, mul_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    ring
  · set d : ℤ := (m : ℤ) - (k : ℤ)
    have hd0 : (d : ℝ) ≠ 0 := by
      have : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmk)
      exact_mod_cast this
    have hcoeff : 2 * Real.pi * (d : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hd0
    have hd_eq : ((m : ℝ) - (k : ℝ)) = (d : ℝ) := by simp [d]
    rw [hd_eq]
    have hderiv : ∀ x ∈ Set.uIcc (-W) (1 - W),
        HasDerivAt (fun α => Real.sin (2 * Real.pi * (d : ℝ) * α) / (2 * Real.pi * (d : ℝ)))
          (Real.cos (2 * Real.pi * (d : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun α => 2 * Real.pi * (d : ℝ) * α) (2 * Real.pi * (d : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (d : ℝ))
      have h2 := h1.sin.div_const (2 * Real.pi * (d : ℝ))
      simpa [mul_div_cancel_right₀ _ hcoeff] using h2
    have hint : IntervalIntegrable (fun α => Real.cos (2 * Real.pi * (d : ℝ) * α)) volume (-W) (1 - W) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin : Real.sin (2 * Real.pi * (d : ℝ) * (1 - W)) =
        Real.sin (2 * Real.pi * (d : ℝ) * (-W)) := by
      have harg : 2 * Real.pi * (d : ℝ) * (1 - W) =
          2 * Real.pi * (d : ℝ) * (-W) + (d : ℤ) * (2 * Real.pi) := by ring
      rw [harg, Real.sin_add_int_mul_two_pi]
    rw [hsin, sub_self]

private lemma parseval_Icc (W : ℝ) (N : ℕ) (c : ℕ → ℝ) :
    ∫ α in Set.Icc (-W) (1 - W), ‖∑ m ∈ Finset.Icc 1 N, (c m : ℂ) * e m α‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 N, (c m) ^ 2 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -W ≤ 1 - W)]
  simp_rw [norm_sq_trig_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, intervalIntegral_cos_unit]
      simp [hm, sq]
    · intro k _
      exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · intro m _
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

private lemma card_proper_prime_pows (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)).card ≤
      Nat.sqrt N * Nat.log 2 N := by
  let S := (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N + 1)).image
    (fun pk : ℕ × ℕ => pk.1 ^ pk.2)
  have hsub : (Finset.Icc 1 N).filter (fun m => ¬ m.Prime ∧ IsPrimePow m) ⊆ S := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hmN⟩, hnotp, hpp⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hkpos, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hnotp
      exact hnotp hp
    have hp_sq : p * p ≤ N := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ N := hmN
    have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp_sq
    have h2k : 2 ^ k ≤ N := by
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ ≤ N := hmN
    have hk_le : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h2k
    refine Finset.mem_image.mpr ⟨(p, k), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hp.pos, hp_le⟩, ⟨hk2, Nat.le_succ_of_le hk_le⟩⟩
  calc ((Finset.Icc 1 N).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N + 1)).card := Finset.card_image_le
    _ = (Finset.Icc 1 (Nat.sqrt N)).card * (Finset.Icc 2 (Nat.log 2 N + 1)).card := Finset.card_product _ _
    _ = Nat.sqrt N * Nat.log 2 N := by simp

private lemma log_le_sixteen_rpow (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ 16 * x ^ ((1 : ℝ) / 16) := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ ((1 : ℝ) / 16)) = ((1 : ℝ) / 16) * Real.log x :=
    Real.log_rpow hx0 _
  have h2 : Real.log (x ^ ((1 : ℝ) / 16)) ≤ x ^ ((1 : ℝ) / 16) := by
    have hpos : 0 < x ^ ((1 : ℝ) / 16) := Real.rpow_pos_of_pos hx0 _
    linarith [Real.log_le_sub_one_of_pos hpos]
  linarith

private lemma nat_log2_le_two_log (N : ℕ) (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hnonneg : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma am_gm_weighted {t a b : ℝ} (ht : 0 < t) :
    a * b ≤ (t * a ^ 2 + t⁻¹ * b ^ 2) / 2 := by
  have hsq : 0 ≤ (t * a - b) ^ 2 := sq_nonneg _
  have h1 : 2 * t * (a * b) ≤ t ^ 2 * a ^ 2 + b ^ 2 := by nlinarith
  have h2 : (2 * t)⁻¹ * (2 * t * (a * b)) ≤ (2 * t)⁻¹ * (t ^ 2 * a ^ 2 + b ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have htne : t ≠ 0 := ne_of_gt ht
  have hl : (2 * t)⁻¹ * (2 * t * (a * b)) = a * b := by field_simp
  have hr : (2 * t)⁻¹ * (t ^ 2 * a ^ 2 + b ^ 2) = (t * a ^ 2 + t⁻¹ * b ^ 2) / 2 := by field_simp
  linarith

private lemma l2_diff_bound (N : ℕ) (hN : 2 ≤ N) :
    let c_diff : ℕ → ℝ := fun m =>
      if 3 ≤ m ∧ m.Prime then 0 else ArithmeticFunction.vonMangoldt m
    ∑ m ∈ Finset.Icc 1 N, (c_diff m) ^ 2 ≤
      (1 + (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by
  intro c_diff
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let bad := ({2} : Finset ℕ) ∪ (Finset.Icc 1 N).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)
  have hsum_le : ∑ m ∈ Finset.Icc 1 N, (c_diff m) ^ 2 ≤
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m ∈ bad), (Real.log (N : ℝ)) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun m hm => ?_
    simp only [Finset.mem_Icc] at hm
    by_cases hmb : m ∈ bad
    · rw [if_pos hmb]
      have hc0 : 0 ≤ c_diff m := by
        dsimp only [c_diff]
        split_ifs
        · exact le_rfl
        · exact ArithmeticFunction.vonMangoldt_nonneg
      have hcle : c_diff m ≤ Real.log (N : ℝ) := by
        dsimp only [c_diff]
        split_ifs
        · exact hlogN_nonneg
        · exact (ArithmeticFunction.vonMangoldt_le_log).trans
            (Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm.2))
      nlinarith
    · rw [if_neg hmb]
      have hcz : c_diff m = 0 := by
        dsimp only [c_diff]
        split_ifs with h3p
        · rfl
        · by_cases hpp : IsPrimePow m
          · by_cases hp : m.Prime
            · have hm2 : m = 2 := by
                have h2 := hp.two_le
                have hnot3 : ¬ 3 ≤ m := fun h3 => h3p ⟨h3, hp⟩
                omega
              exfalso; apply hmb
              simp [bad, hm2]
            · exfalso; apply hmb
              simp [bad, Finset.mem_Icc, hm.1, hm.2, hp, hpp]
          · exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
      rw [hcz]; simp
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hcard : ((Finset.Icc 1 N).filter (fun m => m ∈ bad)).card ≤
      1 + Nat.sqrt N * Nat.log 2 N := by
    calc ((Finset.Icc 1 N).filter (fun m => m ∈ bad)).card
        ≤ bad.card := Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
      _ ≤ ({2} : Finset ℕ).card +
          ((Finset.Icc 1 N).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)).card :=
            Finset.card_union_le _ _
      _ ≤ 1 + Nat.sqrt N * Nat.log 2 N := by
            simpa using Nat.add_le_add_left (card_proper_prime_pows N) 1
  have hcard_r : (((Finset.Icc 1 N).filter (fun m => m ∈ bad)).card : ℝ) ≤
      1 + (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by
    exact_mod_cast hcard
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard_r (sq_nonneg _))

private lemma l2_sum_bound (N : ℕ) (hN : 2 ≤ N) :
    let c_sum : ℕ → ℝ := fun m =>
      if 3 ≤ m ∧ m.Prime then ArithmeticFunction.vonMangoldt m + Real.log (m : ℝ)
      else ArithmeticFunction.vonMangoldt m
    ∑ m ∈ Finset.Icc 1 N, (c_sum m) ^ 2 ≤ 4 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  intro c_sum
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h1 : ∑ m ∈ Finset.Icc 1 N, (c_sum m) ^ 2 ≤
      ∑ _m ∈ Finset.Icc 1 N, (2 * Real.log (N : ℝ)) ^ 2 := by
    refine Finset.sum_le_sum fun m hm => ?_
    simp only [Finset.mem_Icc] at hm
    have hvm0 : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
    have hvmle : ArithmeticFunction.vonMangoldt m ≤ Real.log (N : ℝ) :=
      (ArithmeticFunction.vonMangoldt_le_log).trans
        (Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm.2))
    have hlm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm.1)
    have hlmle : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)
    have hc0 : 0 ≤ c_sum m := by
      dsimp only [c_sum]; split_ifs <;> linarith
    have hcle : c_sum m ≤ 2 * Real.log (N : ℝ) := by
      dsimp only [c_sum]; split_ifs <;> linarith
    nlinarith
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by simp
  rw [hcard] at h1
  linarith

private lemma odd_prime_sum_eq (N : ℕ) (α : ℝ) :
    ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * e p α =
      ∑ m ∈ Finset.Icc 1 N,
        ((if 3 ≤ m ∧ m.Prime then Real.log (m : ℝ) else 0 : ℝ) : ℂ) * e m α := by
  have hsub : (Finset.Icc 3 N).filter Nat.Prime =
      (Finset.Icc 1 N).filter (fun m => 3 ≤ m ∧ m.Prime) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, h1, hp⟩
    · rintro ⟨⟨_, h2⟩, h1, hp⟩; exact ⟨⟨h1, h2⟩, hp⟩
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

private lemma S_sub_P_eq (N : ℕ) (α : ℝ) :
    (∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt m : ℂ) * e m α) -
      (∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * e p α) =
      ∑ m ∈ Finset.Icc 1 N,
        ((if 3 ≤ m ∧ m.Prime then 0 else ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * e m α := by
  rw [odd_prime_sum_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rw [ArithmeticFunction.vonMangoldt_apply_prime h.2]
    simp
  · simp

private lemma S_add_P_eq (N : ℕ) (α : ℝ) :
    (∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt m : ℂ) * e m α) +
      (∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * e p α) =
      ∑ m ∈ Finset.Icc 1 N,
        ((if 3 ≤ m ∧ m.Prime then ArithmeticFunction.vonMangoldt m + Real.log (m : ℝ)
          else ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * e m α := by
  rw [odd_prime_sum_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · push_cast; ring
  · simp

end OMA.P_mo_365621_R1_H3_R1_H1

open OMA.P_mo_365621_R1_H3_R1_H1 MeasureTheory Filter Asymptotics in
open scoped BigOperators in
theorem OMA.solution : OMA.R_mo_365621_R1_H3_R1.H1 := by
  unfold OMA.R_mo_365621_R1_H3_R1.H1
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  -- Explicit constant C = 250000 suffices for N^(15/16) bound
  let C : ℝ := 250000
  have hC : 0 < C := by norm_num [C]
  refine Filter.eventually_atTop.mpr ⟨max 8 (Nat.ceil ((C / ε) ^ 16) + 1), fun n hn => ?_⟩
  have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hn
  set N : ℕ := 2 * n
  have hN16 : 16 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  set W : ℝ := (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N))) : ℝ) / (N : ℝ)
  set E : Set ℝ := Set.Icc (-W) (1 - W) \
    (⋃ q ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))),
      ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        Set.Icc ((a : ℝ) / (q : ℝ) - W) ((a : ℝ) / (q : ℝ) + W))
  let S : ℝ → ℂ := fun α => ∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt m : ℂ) * e m α
  let P : ℝ → ℂ := fun α => ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * e p α
  have hE_sub : E ⊆ Set.Icc (-W) (1 - W) := Set.sdiff_subset
  have hcont_S : Continuous S :=
    continuous_finsetSum _ fun m _ =>
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hcont_P : Continuous P :=
    continuous_finsetSum _ fun p _ =>
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hcont_prod : Continuous (fun α => ‖S α - P α‖ * ‖S α + P α‖) :=
    (hcont_S.sub hcont_P).norm.mul (hcont_S.add hcont_P).norm
  have h1 : ‖∫ α in E, ((S α) ^ 2 - (P α) ^ 2) *
      Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (α : ℂ)))‖ ≤
      ∫ α in Set.Icc (-W) (1 - W), ‖S α - P α‖ * ‖S α + P α‖ := by
    calc ‖∫ α in E, ((S α) ^ 2 - (P α) ^ 2) *
            Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (α : ℂ)))‖
        ≤ ∫ α in E, ‖((S α) ^ 2 - (P α) ^ 2) *
            Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (α : ℂ)))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ α in E, ‖S α - P α‖ * ‖S α + P α‖ := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
          dsimp only
          rw [norm_mul, norm_neg_e, mul_one]
          have hsq : (S α) ^ 2 - (P α) ^ 2 = (S α - P α) * (S α + P α) := by ring
          rw [hsq, norm_mul]
      _ ≤ ∫ α in Set.Icc (-W) (1 - W), ‖S α - P α‖ * ‖S α + P α‖ := by
          refine MeasureTheory.setIntegral_mono_set
            (hcont_prod.integrableOn_Icc)
            (Filter.Eventually.of_forall fun α => mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (Filter.Eventually.of_forall hE_sub)
  set t : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have ht : 0 < t := Real.rpow_pos_of_pos hNpos _
  have hint_diff : IntegrableOn (fun α => ‖S α - P α‖ ^ 2) (Set.Icc (-W) (1 - W)) :=
    ((hcont_S.sub hcont_P).norm.pow 2).integrableOn_Icc
  have hint_sum : IntegrableOn (fun α => ‖S α + P α‖ ^ 2) (Set.Icc (-W) (1 - W)) :=
    ((hcont_S.add hcont_P).norm.pow 2).integrableOn_Icc
  have h2 : ∫ α in Set.Icc (-W) (1 - W), ‖S α - P α‖ * ‖S α + P α‖ ≤
      (t * (∫ α in Set.Icc (-W) (1 - W), ‖S α - P α‖ ^ 2) +
        t⁻¹ * (∫ α in Set.Icc (-W) (1 - W), ‖S α + P α‖ ^ 2)) / 2 := by
    have hle : ∫ α in Set.Icc (-W) (1 - W), ‖S α - P α‖ * ‖S α + P α‖ ≤
        ∫ α in Set.Icc (-W) (1 - W), (t * ‖S α - P α‖ ^ 2 + t⁻¹ * ‖S α + P α‖ ^ 2) / 2 := by
      refine MeasureTheory.integral_mono hcont_prod.integrableOn_Icc
        (((hint_diff.const_mul t).add (hint_sum.const_mul t⁻¹)).div_const 2) fun α =>
        am_gm_weighted ht
    rw [MeasureTheory.integral_div, MeasureTheory.integral_add (hint_diff.const_mul t)
      (hint_sum.const_mul t⁻¹), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at hle
    exact hle
  have hparseval_diff : ∫ α in Set.Icc (-W) (1 - W), ‖S α - P α‖ ^ 2 ≤
      (1 + (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by
    have heq : (fun α => ‖S α - P α‖ ^ 2) =
        fun α => ‖∑ m ∈ Finset.Icc 1 N,
          ((if 3 ≤ m ∧ m.Prime then 0 else ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * e m α‖ ^ 2 := by
      ext α; rw [S_sub_P_eq]
    rw [heq, parseval_Icc]
    exact l2_diff_bound N hN2
  have hparseval_sum : ∫ α in Set.Icc (-W) (1 - W), ‖S α + P α‖ ^ 2 ≤
      4 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have heq : (fun α => ‖S α + P α‖ ^ 2) =
        fun α => ‖∑ m ∈ Finset.Icc 1 N,
          ((if 3 ≤ m ∧ m.Prime then ArithmeticFunction.vonMangoldt m + Real.log (m : ℝ)
            else ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * e m α‖ ^ 2 := by
      ext α; rw [S_add_P_eq]
    rw [heq, parseval_Icc]
    exact l2_sum_bound N hN2
  -- Bound the RHS by C * N^(15/16)
  have hsqrt : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : ((Nat.sqrt N : ℝ)) ^ 2 ≤ (N : ℝ) := by
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le N)
    calc (Nat.sqrt N : ℝ) = Real.sqrt (((Nat.sqrt N : ℝ)) ^ 2) :=
          (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hsq
      _ = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hlog : Real.log (N : ℝ) ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 16) := log_le_sixteen_rpow _ hN1
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hnatlog : (Nat.log 2 N : ℝ) ≤ 32 * (N : ℝ) ^ ((1 : ℝ) / 16) := by
    linarith [nat_log2_le_two_log N (by omega)]
  have h1le : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 16) := by
    have ha : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN1 (by norm_num)
    have hb : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := Real.one_le_rpow hN1 (by norm_num)
    nlinarith
  have hdiff_rpow : (1 + (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤
      33 * 256 * (N : ℝ) ^ ((11 : ℝ) / 16) := by
    have hfac1 : 1 + (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) ≤
        33 * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 16)) := by
      have hm : (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) ≤
          (N : ℝ) ^ ((1 : ℝ) / 2) * (32 * (N : ℝ) ^ ((1 : ℝ) / 16)) :=
        mul_le_mul hsqrt hnatlog (Nat.cast_nonneg _) (Real.rpow_nonneg hNpos.le _)
      linarith
    have hfac2 : (Real.log (N : ℝ)) ^ 2 ≤ 256 * ((N : ℝ) ^ ((1 : ℝ) / 16)) ^ 2 := by
      have : (Real.log (N : ℝ)) ^ 2 ≤ (16 * (N : ℝ) ^ ((1 : ℝ) / 16)) ^ 2 :=
        pow_le_pow_left₀ hlog0 hlog 2
      linarith
    have hpow_eq : ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 16)) *
        ((N : ℝ) ^ ((1 : ℝ) / 16)) ^ 2 = (N : ℝ) ^ ((11 : ℝ) / 16) := by
      rw [sq, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1; norm_num
    have hmul := mul_le_mul hfac1 hfac2 (sq_nonneg _) (by positivity)
    linarith [hpow_eq]
  have hterm1 : t * (∫ α in Set.Icc (-W) (1 - W), ‖S α - P α‖ ^ 2) ≤
      33 * 256 * (N : ℝ) ^ ((15 : ℝ) / 16) := by
    have hmul := mul_le_mul_of_nonneg_left (hparseval_diff.trans hdiff_rpow) ht.le
    have hpow_eq : t * (N : ℝ) ^ ((11 : ℝ) / 16) = (N : ℝ) ^ ((15 : ℝ) / 16) := by
      dsimp only [t]
      rw [← Real.rpow_add hNpos]
      congr 1; norm_num
    linarith
  have hterm2 : t⁻¹ * (∫ α in Set.Icc (-W) (1 - W), ‖S α + P α‖ ^ 2) ≤
      4 * 256 * (N : ℝ) ^ ((15 : ℝ) / 16) := by
    have hfac2 : (Real.log (N : ℝ)) ^ 2 ≤ 256 * ((N : ℝ) ^ ((1 : ℝ) / 16)) ^ 2 := by
      have : (Real.log (N : ℝ)) ^ 2 ≤ (16 * (N : ℝ) ^ ((1 : ℝ) / 16)) ^ 2 :=
        pow_le_pow_left₀ hlog0 hlog 2
      linarith
    have hsum2 : 4 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
        4 * 256 * ((N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 16)) ^ 2) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left (hparseval_sum.trans hsum2) (inv_nonneg.mpr ht.le)
    have hpow_eq : t⁻¹ * ((N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 16)) ^ 2) =
        (N : ℝ) ^ ((14 : ℝ) / 16) := by
      dsimp only [t]
      rw [← Real.rpow_neg hNpos.le, sq, ← Real.rpow_add hNpos, ← mul_assoc]
      have h1 : (N : ℝ) ^ (-((1 : ℝ) / 4)) * (N : ℝ) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
        calc (N : ℝ) ^ (-((1 : ℝ) / 4)) * (N : ℝ)
            = (N : ℝ) ^ (-((1 : ℝ) / 4)) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (-((1 : ℝ) / 4) + 1) := (Real.rpow_add hNpos _ _).symm
          _ = (N : ℝ) ^ ((3 : ℝ) / 4) := by congr 1; norm_num
      rw [h1, ← Real.rpow_add hNpos]
      congr 1; norm_num
    have hle15 : (N : ℝ) ^ ((14 : ℝ) / 16) ≤ (N : ℝ) ^ ((15 : ℝ) / 16) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    linarith
  have hbound : ‖∫ α in E, ((S α) ^ 2 - (P α) ^ 2) *
      Complex.exp (-(2 * Real.pi * Complex.I * (N : ℂ) * (α : ℂ)))‖ ≤
      C * (N : ℝ) ^ ((15 : ℝ) / 16) := by
    have : (33 * 256 + 4 * 256) / 2 ≤ C := by norm_num [C]
    have hrpow_nn : 0 ≤ (N : ℝ) ^ ((15 : ℝ) / 16) := Real.rpow_nonneg hNpos.le _
    linarith
  -- Finally show C * N^(15/16) ≤ ε * N
  have hN_big : (C / ε) ^ 16 ≤ (N : ℝ) := by
    have h1 : Nat.ceil ((C / ε) ^ 16) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : (C / ε) ^ 16 ≤ (Nat.ceil ((C / ε) ^ 16) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((C / ε) ^ 16) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((C / ε) ^ 16) ≤ N)
    linarith
  have hC_le : C / ε ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := by
    have h0 : 0 ≤ C / ε := div_nonneg hC.le hε.le
    have hpow := Real.rpow_le_rpow (by positivity) hN_big (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 16)
    have hl : ((C / ε) ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) = C / ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
      norm_num
    rwa [hl] at hpow
  have hmul_eps : C ≤ ε * (N : ℝ) ^ ((1 : ℝ) / 16) := by
    have := mul_le_mul_of_nonneg_left hC_le hε.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at this
  have hfinal : C * (N : ℝ) ^ ((15 : ℝ) / 16) ≤ ε * (N : ℝ) := by
    have hrpow_nn : 0 ≤ (N : ℝ) ^ ((15 : ℝ) / 16) := Real.rpow_nonneg hNpos.le _
    have h1 := mul_le_mul_of_nonneg_right hmul_eps hrpow_nn
    have heq : ε * (N : ℝ) ^ ((1 : ℝ) / 16) * (N : ℝ) ^ ((15 : ℝ) / 16) = ε * (N : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hNpos]
      norm_num
    linarith
  have hnormN : ‖((2 * n : ℕ) : ℂ)‖ = (N : ℝ) := by
    simp [N]
  rw [hnormN]
  exact hbound.trans hfinal
