import OMAReductions.R_oeis_a082770_R1_H2_R1
import Mathlib

open OMA.S_oeis_a082770

private lemma digits_len_le_iff : ∀ (t n : ℕ), (Nat.digits 10 n).length ≤ t ↔ n < 10 ^ t
  | 0, n => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · rw [Nat.digits_def' (by decide) hpos]
      simp
      omega
  | t + 1, n => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · rw [Nat.digits_def' (by decide) hpos, List.length_cons, Nat.add_le_add_iff_right,
          digits_len_le_iff t (n / 10), pow_succ]
      have hdiv := Nat.div_add_mod n 10
      have hmod := Nat.mod_lt n (by decide : 0 < 10)
      omega

theorem OMA.solution : OMA.R_oeis_a082770_R1_H2_R1.H1 := by
  intro d hd k r p hr hpow
  unfold digitCount
  have hd9 : d ≤ 9 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  have hlt : d * 10 ^ k + r < 10 ^ (k + 1) := by
    rw [pow_succ]
    nlinarith
  have hle_m : (Nat.digits 10 (d * 10 ^ k + r)).length ≤ k + 1 :=
    (digits_len_le_iff (k + 1) _).mpr hlt
  have hgt_p : 2 * k + 2 < (Nat.digits 10 p).length := by
    by_contra hnot
    have hlt_p : p < 10 ^ (2 * k + 2) := (digits_len_le_iff (2 * k + 2) p).mp (by omega)
    omega
  omega
