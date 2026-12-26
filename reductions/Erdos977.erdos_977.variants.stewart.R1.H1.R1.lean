import OMAReductions.R_Erdos977_erdos_977_variants_stewart_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Stewart's Lemma 8 to the multiplicative order

Write `d = ord_p 2`. If `p` divides `2^n - 1`, then `n = d * m`, and the lifting the
exponent lemma gives `v_p (2^n - 1) = v_p (2^d - 1) + v_p m`.

* `H1` (deep, Stewart's Lemma 8 at the exponent `n = d`, from Yu's p-adic linear forms in
  logarithms): `v_p (2^d - 1) < X(p) * log d` for all large primes `p`, where
  `X(p) = p * exp (-log p / (51.9 log log p)) * log 2`.
* `H2` (elementary, lifting the exponent lemma): the decomposition above.

`main` adds `v_p m ≤ log m / log p` and `X(p) * log p ≥ 1` to get the bound for every `n`,
because `log n = log d + log m`.
-/

namespace OMA.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1

open Real

/-- Stewart's bound at the exponent `n = ord_p 2`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ p : ℕ, p.Prime → C < p →
    (padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) : ℝ) <
      p * exp (-log p / (51.9 * log (log p))) * log 2 * log (orderOf (2 : ZMod p))

/-- Lifting the exponent for `2^n - 1` at an odd prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ n : ℕ, 0 < n → p ∣ 2 ^ n - 1 →
    ∃ m : ℕ, n = orderOf (2 : ZMod p) * m ∧
      padicValNat p (2 ^ n - 1) = padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) + padicValNat p m

theorem main : H1 → H2 → OMA.R_Erdos977_erdos_977_variants_stewart_R1.H1 := by
  rintro ⟨C, hC⟩ h2
  refine ⟨max C 16, ?_⟩
  intro p hp hpC n hn
  have hp16 : 16 < p := lt_of_le_of_lt (le_max_right _ _) hpC
  have hCp : C < p := lt_of_le_of_lt (le_max_left _ _) hpC
  have hpR : (16 : ℝ) < p := by exact_mod_cast hp16
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hlogn : 0 < log (n : ℝ) := log_pos hnR
  have hlogp : 0 < log (p : ℝ) := log_pos (by linarith)
  have h16 : exp 1 ≤ log (16 : ℝ) := by
    have h : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [h, log_pow]
    have h1 := Real.log_two_gt_d9
    have h2 := Real.exp_one_lt_d9
    push_cast
    linarith
  have hlog16 : log (16 : ℝ) ≤ log (p : ℝ) := log_le_log (by norm_num) hpR.le
  have hLL : 1 ≤ log (log (p : ℝ)) := by
    have hlx : exp 1 ≤ log (p : ℝ) := h16.trans hlog16
    have := log_le_log (exp_pos 1) hlx
    rwa [log_exp] at this
  have hE : 1 ≤ (p : ℝ) * exp (-log p / (51.9 * log (log p))) := by
    have h1 : -log (p : ℝ) ≤ -log p / (51.9 * log (log p)) := by
      rw [neg_div]
      apply neg_le_neg
      exact div_le_self hlogp.le (by linarith)
    have h2' : exp (-log (p : ℝ)) ≤ exp (-log p / (51.9 * log (log p))) := exp_le_exp.mpr h1
    rw [exp_neg, exp_log hp0] at h2'
    calc (1 : ℝ) = (p : ℝ) * (p : ℝ)⁻¹ := (mul_inv_cancel₀ hp0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h2' hp0.le
  have hXlog : 1 ≤ (p : ℝ) * exp (-log p / (51.9 * log (log p))) * log 2 * log p := by
    have h1 := Real.log_two_gt_d9
    have h16' : log (16 : ℝ) = 4 * log 2 := by
      have h : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [h, log_pow]
      push_cast
      ring
    have hlp : 4 * log (2 : ℝ) ≤ log p := h16' ▸ hlog16
    have hA : log (2 : ℝ) ≤ (p : ℝ) * exp (-log p / (51.9 * log (log p))) * log 2 := by
      nlinarith
    have hB : 0 ≤ log (2 : ℝ) := hlog2.le
    nlinarith
  by_cases hdvd : p ∣ 2 ^ n - 1
  · obtain ⟨m, hnm, hv⟩ := h2 p hp (by omega) n (by omega) hdvd
    have hw := hC p hp hCp
    have hd : 0 < orderOf (2 : ZMod p) := by
      rcases Nat.eq_zero_or_pos (orderOf (2 : ZMod p)) with h | h
      · rw [h, zero_mul] at hnm
        omega
      · exact h
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hnm
        omega
      · exact h
    have hk : (padicValNat p m : ℝ) * log p ≤ log m := by
      have hpk : p ^ padicValNat p m ≤ m := Nat.le_of_dvd hm pow_padicValNat_dvd
      have h3 : ((p ^ padicValNat p m : ℕ) : ℝ) ≤ m := by exact_mod_cast hpk
      have h4 := log_le_log (by positivity) h3
      rwa [Nat.cast_pow, log_pow] at h4
    have hlogn' : log (n : ℝ) = log (orderOf (2 : ZMod p) : ℝ) + log m := by
      rw [hnm]
      push_cast
      exact log_mul (by positivity) (by positivity)
    rw [hv, hlogn', Nat.cast_add]
    set X := (p : ℝ) * exp (-log p / (51.9 * log (log p))) * log 2 with hX
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have hk0 : (0 : ℝ) ≤ padicValNat p m := Nat.cast_nonneg _
    have hkX : (padicValNat p m : ℝ) ≤ padicValNat p m * (X * log p) := by
      nlinarith
    have hXm : X * ((padicValNat p m : ℝ) * log p) ≤ X * log m :=
      mul_le_mul_of_nonneg_left hk hX0
    calc (padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) : ℝ) + padicValNat p m
        < X * log (orderOf (2 : ZMod p) : ℝ) + padicValNat p m := by linarith
      _ ≤ X * log (orderOf (2 : ZMod p) : ℝ) + padicValNat p m * (X * log p) := by linarith
      _ = X * log (orderOf (2 : ZMod p) : ℝ) + X * ((padicValNat p m : ℝ) * log p) := by ring
      _ ≤ X * log (orderOf (2 : ZMod p) : ℝ) + X * log m := by linarith
      _ = X * (log (orderOf (2 : ZMod p) : ℝ) + log m) := by ring
  · rw [padicValNat.eq_zero_of_not_dvd hdvd, Nat.cast_zero]
    exact mul_pos (mul_pos (mul_pos hp0 (exp_pos _)) hlog2) hlogn

end OMA.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1
