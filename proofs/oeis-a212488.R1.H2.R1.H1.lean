import OMAReductions.R_oeis_a212488_R1_H2_R1
import Mathlib

private lemma five_pow_mod_six (n : ℕ) : 5 ^ n % 6 = 1 ∨ 5 ^ n % 6 = 5 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide

theorem OMA.solution : OMA.R_oeis_a212488_R1_H2_R1.H1 := by
  intro n k hn6 hk0 hp1 hp2
  have hlt : k < 5 ^ n := by
    by_contra hge
    have hsub : 5 ^ n - k = 0 := by omega
    rw [hsub, zero_mul] at hp1
    norm_num at hp1
  refine ⟨hlt, ?_⟩
  have h5gt : 6 < 5 ^ n := by
    have : 5 ^ 2 ≤ 5 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set d := 5 ^ n - k
  have hd_pos : 1 ≤ d := by omega
  have hM_gt : 6 < d * 5 ^ n := by
    have := Nat.mul_le_mul_right (5 ^ n) hd_pos
    omega
  have hm2 : (d * 5 ^ n - 1) % 2 ≠ 0 := by
    intro h0
    rcases hp1.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hm3 : (d * 5 ^ n - 1) % 3 ≠ 0 := by
    intro h0
    rcases hp1.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hp_3 : (d * 5 ^ n + 1) % 3 ≠ 0 := by
    intro h0
    rcases hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hprod6 : (d * 5 ^ n) % 6 = 0 := by
    generalize d * 5 ^ n = M at hM_gt hm2 hm3 hp_3 ⊢
    set q := M / 6
    have hMeq : M = 6 * q + M % 6 := by omega
    rcases (by omega : M % 6 = 0 ∨ M % 6 = 1 ∨ M % 6 = 2 ∨ M % 6 = 3 ∨ M % 6 = 4 ∨ M % 6 = 5) with
      h | h | h | h | h | h
    · exact h
    all_goals rw [h] at hMeq; rw [hMeq] at hm2 hm3 hp_3; omega
  have h5mod : 5 ^ n % 6 = 1 ∨ 5 ^ n % 6 = 5 := five_pow_mod_six n
  have hd6 : d % 6 = 0 := by
    have hmul6 : (d * 5 ^ n) % 6 = (d % 6 * (5 ^ n % 6)) % 6 := Nat.mul_mod d (5 ^ n) 6
    rw [hprod6] at hmul6
    have hr_lt : d % 6 < 6 := Nat.mod_lt d (by decide)
    generalize d % 6 = r at hmul6 hr_lt
    interval_cases r <;> rcases h5mod with h5 | h5 <;> rw [h5] at hmul6 <;> omega
  exact Nat.dvd_of_mod_eq_zero hd6
