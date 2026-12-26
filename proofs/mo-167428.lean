import OMAStatements.S_mo_167428
import Mathlib

namespace OMA.P_mo_167428

open OMA.S_mo_167428

lemma adams_2 (k : ℕ) : adamsOrder 2 k = 2 ^ (3 + padicValNat 2 k) := by
  simp [adamsOrder]

lemma adams_odd (p k : ℕ) (hp : p ≠ 2) :
    adamsOrder p k = if (p - 1) ∣ (2 * k) then p ^ (1 + padicValNat p (2 * k)) else 1 := by
  simp [adamsOrder, hp]

end OMA.P_mo_167428

open OMA.P_mo_167428 OMA.S_mo_167428 in
theorem OMA.solution : type_of% @OMA.S_mo_167428.main := by
  intro n p k
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h2_1 : adamsOrder 2 1 = 8 := by rw [adams_2]; simp [padicValNat.one]
  have h2_2 : adamsOrder 2 2 = 16 := by rw [adams_2, padicValNat.self (by decide)]; norm_num
  have h2_3 : adamsOrder 2 3 = 8 := by
    rw [adams_2, padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  have h2_4 : adamsOrder 2 4 = 32 := by
    rw [adams_2, show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]; norm_num
  have h2_5 : adamsOrder 2 5 = 8 := by
    rw [adams_2, padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  have h2_6 : adamsOrder 2 6 = 16 := by
    rw [adams_2, show (6 : ℕ) = 2 * 3 by norm_num,
      padicValNat.mul (by norm_num) (by norm_num), padicValNat.self (by decide),
      padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  have h3_1 : adamsOrder 3 1 = 3 := by
    rw [adams_odd 3 1 (by decide), if_pos (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  have h3_2 : adamsOrder 3 2 = 3 := by
    rw [adams_odd 3 2 (by decide), if_pos (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  have h3_3 : adamsOrder 3 3 = 9 := by
    rw [adams_odd 3 3 (by decide), if_pos (by decide),
      show (2 * 3 : ℕ) = 3 * 2 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.self (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  have h3_4 : adamsOrder 3 4 = 3 := by
    rw [adams_odd 3 4 (by decide), if_pos (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  have h3_5 : adamsOrder 3 5 = 3 := by
    rw [adams_odd 3 5 (by decide), if_pos (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  have h3_6 : adamsOrder 3 6 = 9 := by
    rw [adams_odd 3 6 (by decide), if_pos (by decide),
      show (2 * 6 : ℕ) = 3 * 4 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.self (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  have h5_2 : adamsOrder 5 2 = 5 := by
    rw [adams_odd 5 2 (by decide), if_pos (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  have h5_4 : adamsOrder 5 4 = 5 := by
    rw [adams_odd 5 4 (by decide), if_pos (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  have h5_6 : adamsOrder 5 6 = 5 := by
    rw [adams_odd 5 6 (by decide), if_pos (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  have h7_3 : adamsOrder 7 3 = 7 := by
    rw [adams_odd 7 3 (by decide), if_pos (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  have h7_6 : adamsOrder 7 6 = 7 := by
    rw [adams_odd 7 6 (by decide), if_pos (by decide), padicValNat.eq_zero_of_not_dvd (by decide)]; norm_num
  refine ⟨?_, by decide, by decide, ?_,
    ⟨h2_1, h2_2, h2_3, h2_4, h2_5, h2_6⟩,
    ⟨h3_1, h3_2, h3_3, h3_4, h3_5, h3_6⟩,
    ⟨h5_2, h5_4, h5_6, h7_3, h7_6⟩,
    ⟨by rw [h2_1, h3_1], by rw [h2_2, h3_2, h5_2], by rw [h2_3, h3_3, h7_3],
      by rw [h2_4, h3_4, h5_4]⟩,
    ?_⟩
  · intro hn
    refine ⟨?_, ?_, ?_⟩
    · unfold dimSU; have : 1 ≤ n ^ 2 := by nlinarith
      omega
    · unfold dimSO
      have hev : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by simp; ring⟩
      omega
    · unfold dimSO dimSp
      have hev : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by simp; ring⟩
      have h1 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' hev
      have h2 : 2 * (n * (n - 1) / 2 + n * (2 * n + 1)) = n * (5 * n + 1) := by
        zify [hn] at h1 ⊢; linarith
      omega
  · intro hp hp2; unfold v1Period
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · exact h
    omega
  · intro hp hk hcond
    haveI : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      rw [adams_2, adams_2, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by decide)]
      rw [show 3 + (1 + padicValNat 2 k) = (3 + padicValNat 2 k) + 1 by omega, pow_succ, mul_comm]
    · have hd : (p - 1) ∣ (2 * k) := hcond.resolve_left hp2
      rw [adams_odd p (p * k) hp2, adams_odd p k hp2]
      have hd' : (p - 1) ∣ 2 * (p * k) := by
        rw [show 2 * (p * k) = p * (2 * k) by ring]; exact dvd_mul_of_dvd_right hd p
      rw [if_pos hd', if_pos hd, show 2 * (p * k) = p * (2 * k) by ring,
        padicValNat.mul hp.ne_zero (by omega), padicValNat.self hp.one_lt,
        show 1 + (1 + padicValNat p (2 * k)) = (1 + padicValNat p (2 * k)) + 1 by omega,
        pow_succ, mul_comm]
