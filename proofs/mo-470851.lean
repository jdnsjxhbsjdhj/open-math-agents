import OMAStatements.S_mo_470851
import Mathlib

open Real OMA.S_mo_470851 in
theorem OMA.solution : type_of% @OMA.S_mo_470851.main := by
  have e2 : ∀ p : ℝ, p ^ (-2 : ℤ) = p⁻¹ ^ 2 := by simp
  refine ⟨?a, ?b,
    have hnn : ∀ n, 0 ≤ sawinAtNat n := fun n => by
      rw [sawinAtNat]; split_ifs with h
      exacts [(?b n h.two_le).1.le, le_rfl]
    have hs : Summable sawinAtNat :=
      ((summable_nat_pow_inv.2 one_lt_two).mul_left 3).of_nonneg_of_le hnn fun n => by
        rw [sawinAtNat]; split_ifs with h
        exacts [(?b n h.two_le).2, by positivity]
    ⟨hs, hs.tsum_pos hnn 2 (by rw [sawinAtNat, if_pos Nat.prime_two]; exact (?b 2 le_rfl).1)⟩,
    ⟨(?a 2 one_lt_two).2.2.trans (by norm_num), (?a 3 (by norm_num)).2.2.trans (by norm_num)⟩,
    fun x hx c => isOpenEmbedding_exp.tendsto_nhds_iff.trans (Filter.tendsto_congr fun k => by
      rw [Function.comp_apply, rpow_def_of_pos (Finset.prod_pos fun i _ => hx k i),
        log_prod fun i _ => (hx k i).ne', mul_comm]),
    fun p α β _ hab hq => ?_⟩
  · intro p hp
    have h1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    have h0 : 0 < p⁻¹ := by positivity
    have h2 : p⁻¹ ^ 2 < 1 := by nlinarith
    have hf : HasSum (sawinInner p) (sawinPrimeTerm p) := by
      convert (hasSum_pow_div_log_of_abs_lt_one (x := p⁻¹) (by rwa [abs_of_pos h0])).add
        ((hasSum_pow_div_log_of_abs_lt_one (x := p⁻¹ ^ 2) (by rwa [abs_sq])).mul_left (1 - p)) using 1
      · ext m
        simp only [sawinInner, zpow_neg, zpow_sub₀ (by positivity : p ≠ 0), zpow_one, ← Nat.cast_add_one,
          zpow_natCast]
        ring
      · rw [sawinPrimeTerm, e2]
        ring
    refine ⟨hf.summable, hf.tsum_eq, ?_⟩
    rw [sawinPrimeTerm, e2, log_div (rpow_pos_of_pos (sub_pos.2 h2) _).ne' (sub_pos.2 h1).ne',
      log_rpow (sub_pos.2 h2)]
    ring
  · intro p hp
    have hP : (2:ℝ) ≤ p := by exact_mod_cast hp
    set P : ℝ := (p:ℝ)
    have h0 : 0 < P⁻¹ := by positivity
    have h1 : P⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hP
    have hb : 0 < 1 - P⁻¹ ^ 2 := by nlinarith
    have hc : 0 < 1 - P⁻¹ := by linarith
    have hn : ((p - 1 : ℕ) : ℝ) = P - 1 := Nat.cast_pred (by omega)
    have hq : P * P⁻¹ ^ 2 = P⁻¹ := by field_simp
    rw [sawinPrimeTerm, e2]
    constructor
    · have B := one_add_mul_le_pow (a := -P⁻¹ ^ 2) (by linarith) (p - 1)
      rw [hn, ← sub_eq_add_neg] at B
      have h3 : 1 - P⁻¹ < (1 - P⁻¹ ^ 2) ^ (p - 1) := by linarith [pow_pos h0 2]
      rw [← hn, ← log_pow]
      linarith [log_lt_log hc h3]
    · have l3 : (1 - P⁻¹)⁻¹ ≤ 1 + P⁻¹ + 2 * P⁻¹ ^ 2 :=
        (inv_le_iff_one_le_mul₀ hc).2 (by nlinarith)
      nlinarith [one_sub_inv_le_log_of_pos hc, show 3 / P ^ 2 = 3 * P⁻¹ ^ 2 by ring,
        log_le_sub_one_of_pos hb]
  · rw [mul_right_comm, ← mul_div_mul_right (1 + p⁻¹) _ hq]
    congr 1
    · ring
    · linear_combination (1 - p⁻¹) * p⁻¹ ^ 2 * (α * β + 1) * hab
