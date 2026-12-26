import OMAReductions.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
  Threshold split for H2 of EuclidNumbers.infinite_prime_euclid_numbers.R2.H2.R1.H1.R1.H2.R1 at t = 8.
  For every 7 < t ≤ 8, N = 9 contains eight good indices: 0..6 and 8.
  Euclid 8 = 9699691 = 347 * 27953 has minFac 347, and 9699691 < 347 ^ 3.
  The leftover is every t > 8.
-/

namespace OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1_H2_R1
open Finset EuclidNumbers

private lemma euclid_0 : Euclid 0 = 2 := by
  simp [Euclid]

private lemma euclid_1 : Euclid 1 = 3 := by
  simp [Euclid, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two]

private lemma euclid_2 : Euclid 2 = 7 := by
  simp [Euclid, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]

private lemma euclid_3 : Euclid 3 = 31 := by
  simp [Euclid, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five]

private lemma euclid_4 : Euclid 4 = 211 := by
  simp [Euclid, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]

private lemma euclid_5 : Euclid 5 = 2311 := by
  simp [Euclid, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]

private lemma nth_prime_five : Nat.nth Nat.Prime 5 = 13 := by
  rw [show (5 : ℕ) = Nat.count Nat.Prime 13 by decide]
  exact Nat.nth_count (by norm_num : Nat.Prime 13)

private lemma euclid_6 : Euclid 6 = 30031 := by
  simp only [Euclid, Finset.prod_range_succ, Finset.prod_range_zero, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven, nth_prime_five]
  norm_num

private lemma minFac_30031 : (30031 : ℕ).minFac = 59 := by
  have hdvd : (59 : ℕ) ∣ 30031 := by norm_num
  have hle : (30031 : ℕ).minFac ≤ 59 := Nat.minFac_le_of_dvd (by norm_num) hdvd
  have hp : Nat.Prime (30031 : ℕ).minFac := Nat.minFac_prime (by norm_num)
  have hmd : (30031 : ℕ).minFac ∣ 30031 := Nat.minFac_dvd 30031
  have hge : 59 ≤ (30031 : ℕ).minFac := by
    by_contra hlt
    have hlt' : (30031 : ℕ).minFac < 59 := by omega
    have h2 : 2 ≤ (30031 : ℕ).minFac := hp.two_le
    let m := (30031 : ℕ).minFac
    have hm : m = (30031 : ℕ).minFac := rfl
    have hmlo : 2 ≤ m := h2
    have hmhi : m < 59 := hlt'
    have hmlo : 2 ≤ m := h2
    have hmhi : m < 59 := hlt'
    have hmod : 30031 % m = 0 := Nat.dvd_iff_mod_eq_zero.mp (hm ▸ hmd)
    interval_cases m <;> omega
  omega


private lemma nth_prime_six : Nat.nth Nat.Prime 6 = 17 := by
  rw [show (6 : ℕ) = Nat.count Nat.Prime 17 by decide]
  exact Nat.nth_count (by norm_num : Nat.Prime 17)

private lemma nth_prime_seven : Nat.nth Nat.Prime 7 = 19 := by
  rw [show (7 : ℕ) = Nat.count Nat.Prime 19 by decide]
  exact Nat.nth_count (by norm_num : Nat.Prime 19)

private lemma euclid_8 : Euclid 8 = 9699691 := by
  simp only [Euclid, Finset.prod_range_succ, Finset.prod_range_zero, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven, nth_prime_five, nth_prime_six, nth_prime_seven]
  norm_num

private lemma minFac_9699691 : (9699691 : ℕ).minFac = 347 := by
  have hdvd : (347 : ℕ) ∣ 9699691 := by norm_num
  have hle : (9699691 : ℕ).minFac ≤ 347 := Nat.minFac_le_of_dvd (by norm_num) hdvd
  have hp : Nat.Prime (9699691 : ℕ).minFac := Nat.minFac_prime (by norm_num)
  have hmd : (9699691 : ℕ).minFac ∣ 9699691 := Nat.minFac_dvd 9699691
  have hge : 347 ≤ (9699691 : ℕ).minFac := by
    by_contra hlt
    have hlt' : (9699691 : ℕ).minFac < 347 := by omega
    have h2 : 2 ≤ (9699691 : ℕ).minFac := hp.two_le
    let m := (9699691 : ℕ).minFac
    have hm : m = (9699691 : ℕ).minFac := rfl
    have hmlo : 2 ≤ m := h2
    have hmhi : m < 347 := hlt'
    have hmod : 9699691 % m = 0 := Nat.dvd_iff_mod_eq_zero.mp (hm ▸ hmd)
    interval_cases m <;> omega
  omega

def H1 : Prop :=
  ∀ t : ℕ, 7 < t → t ≤ 8 → ∃ N : ℕ, t ≤
    ((range N).filter fun n => Euclid n < (Euclid n).minFac ^ 3).card

def H2 : Prop :=
  ∀ t : ℕ, 8 < t → ∃ N : ℕ, t ≤
    ((range N).filter fun n => Euclid n < (Euclid n).minFac ^ 3).card

theorem H1_holds : H1 := by
  intro t hlo hhi
  refine ⟨9, ?_⟩
  let S : Finset ℕ := {0, 1, 2, 3, 4, 5, 6, 8}
  have hcard : S.card = 8 := by decide
  have hsub : S ⊆ (range 9).filter fun n => Euclid n < (Euclid n).minFac ^ 3 := by
    intro n hn
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
    rw [Finset.mem_filter]
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Finset.mem_range.mpr (by omega), by rw [euclid_0, Nat.prime_two.minFac_eq]; norm_num⟩
    · exact ⟨Finset.mem_range.mpr (by omega), by rw [euclid_1, Nat.prime_three.minFac_eq]; norm_num⟩
    · exact ⟨Finset.mem_range.mpr (by omega), by rw [euclid_2, (by norm_num : (7 : ℕ).Prime).minFac_eq]; norm_num⟩
    · exact ⟨Finset.mem_range.mpr (by omega), by rw [euclid_3, (by norm_num : (31 : ℕ).Prime).minFac_eq]; norm_num⟩
    · exact ⟨Finset.mem_range.mpr (by omega), by rw [euclid_4, (by norm_num : (211 : ℕ).Prime).minFac_eq]; norm_num⟩
    · exact ⟨Finset.mem_range.mpr (by omega), by rw [euclid_5, (by norm_num : (2311 : ℕ).Prime).minFac_eq]; norm_num⟩
    · exact ⟨Finset.mem_range.mpr (by omega), by rw [euclid_6, minFac_30031]; norm_num⟩
    · exact ⟨Finset.mem_range.mpr (by omega), by rw [euclid_8, minFac_9699691]; norm_num⟩
  have := Finset.card_le_card hsub
  omega

theorem main : H1 → H2 → OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 t hlo
  by_cases hle : t ≤ 8
  · exact h1 t hlo hle
  · exact h2 t (by omega)

end OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1_H2_R1
