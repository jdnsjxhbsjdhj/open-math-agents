import OMAStatements.S_mo_470537
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_470537.main := by
  have h341_10 : 2 ^ 10 % 341 = 1 := by norm_num
  have h341_340 : 2 ^ 340 % 341 = 1 := by
    have : 2 ^ 340 = (2 ^ 10) ^ 34 := by rw [← pow_mul]
    rw [this, Nat.pow_mod, h341_10, one_pow]
    norm_num
  have h341_85 : 2 ^ 85 % 341 = 32 := by
    have : 2 ^ 85 = (2 ^ 10) ^ 8 * 2 ^ 5 := by rw [← pow_mul, ← pow_add]
    rw [this, Nat.mul_mod, Nat.pow_mod, h341_10, one_pow]
    norm_num
  have h2047_11 : 2 ^ 11 % 2047 = 1 := by norm_num
  have h2047_1023 : 2 ^ 1023 % 2047 = 1 := by
    have : 2 ^ 1023 = (2 ^ 11) ^ 93 := by rw [← pow_mul]
    rw [this, Nat.pow_mod, h2047_11, one_pow]
    norm_num
  refine ⟨⟨by norm_num, ?_, h341_340, h341_85⟩, ⟨by norm_num, ?_, by norm_num, ⟨511, by norm_num⟩, h2047_1023⟩⟩
  · intro hp
    have hd : 11 ∣ 341 := ⟨31, by norm_num⟩
    rcases hp.eq_one_or_self_of_dvd 11 hd with h | h <;> omega
  · intro hp
    have hd : 23 ∣ 2047 := ⟨89, by norm_num⟩
    rcases hp.eq_one_or_self_of_dvd 23 hd with h | h <;> omega
