import OMAStatements.S_mo_459269
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_459269.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
      norm_num
    · norm_num
  · refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  · intro n hn
    have hcop2 : ¬ (2 : ℤ) ∣ n := by
      intro h2
      have hd : 2 ∣ Int.gcd n 6 := Int.dvd_gcd h2 (by decide : (2 : ℤ) ∣ 6)
      rw [hn] at hd
      omega
    have hcop3 : ¬ (3 : ℤ) ∣ n := by
      intro h3
      have hd : 3 ∣ Int.gcd n 6 := Int.dvd_gcd h3 (by decide : (3 : ℤ) ∣ 6)
      rw [hn] at hd
      omega
    have h24 : (24 : ℤ) ∣ (n ^ 2 - 1) := by
      have hdecomp : n = 24 * (n / 24) + n % 24 := by omega
      set q := n / 24
      set r := n % 24
      have hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 := by omega
      have hexp : n ^ 2 - 1 = 24 * (24 * q ^ 2 + 2 * q * r) + (r ^ 2 - 1) := by
        rw [hdecomp]; ring
      rw [hexp]
      refine dvd_add (dvd_mul_right 24 _) ?_
      rcases hr with h | h | h | h | h | h | h | h <;> (rw [h]; decide)
    refine ⟨h24, dvd_trans h24 ⟨n ^ 2 + 1, by ring⟩⟩
  · refine ⟨⟨(ZMod.chineseRemainder (by decide : Nat.Coprime 8 3)).toAddEquiv⟩, ?_, ?_⟩
    · rw [addOrderOf_eq_iff (by decide : 0 < 2)]
      constructor
      · decide
      · intro m hm hpos
        interval_cases m
        decide
    · rw [addOrderOf_eq_iff (by decide : 0 < 3)]
      constructor
      · decide
      · intro m hm hpos
        interval_cases m <;> decide
