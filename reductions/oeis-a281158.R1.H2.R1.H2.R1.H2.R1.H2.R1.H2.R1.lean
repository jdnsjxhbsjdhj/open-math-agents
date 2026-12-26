import OMAReductions.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281158.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281158

private theorem exists_801 (h3 : 3 < 801) : ∃ p : ℕ, IsLeastPrimeSumSq 801 p ∧ p < 801 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (801 ^ 2 + Int.natAbs ((801 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 801 ^ 2 + Int.natAbs ((801 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 640001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (801 ^ 2 + Int.natAbs ((801 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 801 ^ 2 + Int.natAbs ((801 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 426135 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (801 ^ 2 + Int.natAbs ((801 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 801 ^ 2 + Int.natAbs ((801 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 43973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (801 ^ 2 + Int.natAbs ((801 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 801 ^ 2 + Int.natAbs ((801 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 97849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (801 ^ 2 + Int.natAbs ((801 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 801 ^ 2 + Int.natAbs ((801 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 74453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (801 ^ 2 + Int.natAbs ((801 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 801 ^ 2 + Int.natAbs ((801 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 252509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (801 ^ 2 + Int.natAbs ((801 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 801 ^ 2 + Int.natAbs ((801 : ℤ) - (17 : ℤ)) ^ 2 = 73 * 17209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (801 ^ 2 + Int.natAbs ((801 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 801 ^ 2 + Int.natAbs ((801 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 250625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (801 ^ 2 + Int.natAbs ((801 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 801 ^ 2 + Int.natAbs ((801 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 249377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (801 ^ 2 + Int.natAbs ((801 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 801 ^ 2 + Int.natAbs ((801 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 247517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (801 ^ 2 + Int.natAbs ((801 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 801 ^ 2 + Int.natAbs ((801 : ℤ) - (31 : ℤ)) ^ 2 = 29 * 42569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_802 (h3 : 3 < 802) : ∃ p : ℕ, IsLeastPrimeSumSq 802 p ∧ p < 802 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (802 ^ 2 + Int.natAbs ((802 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 802 ^ 2 + Int.natAbs ((802 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 641602 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (802 ^ 2 + Int.natAbs ((802 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 802 ^ 2 + Int.natAbs ((802 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 256321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (802 ^ 2 + Int.natAbs ((802 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 802 ^ 2 + Int.natAbs ((802 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 24121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (802 ^ 2 + Int.natAbs ((802 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 802 ^ 2 + Int.natAbs ((802 : ℤ) - (7 : ℤ)) ^ 2 = 1021 * 1249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (802 ^ 2 + Int.natAbs ((802 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 802 ^ 2 + Int.natAbs ((802 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 253777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (802 ^ 2 + Int.natAbs ((802 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 802 ^ 2 + Int.natAbs ((802 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 253145 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_803 (h3 : 3 < 803) : ∃ p : ℕ, IsLeastPrimeSumSq 803 p ∧ p < 803 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (803 ^ 2 + Int.natAbs ((803 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 803 ^ 2 + Int.natAbs ((803 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 643205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (803 ^ 2 + Int.natAbs ((803 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 803 ^ 2 + Int.natAbs ((803 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 75577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (803 ^ 2 + Int.natAbs ((803 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 803 ^ 2 + Int.natAbs ((803 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 75389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (803 ^ 2 + Int.natAbs ((803 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 803 ^ 2 + Int.natAbs ((803 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 255685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (803 ^ 2 + Int.natAbs ((803 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 803 ^ 2 + Int.natAbs ((803 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 115643 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (803 ^ 2 + Int.natAbs ((803 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 803 ^ 2 + Int.natAbs ((803 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 30949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (803 ^ 2 + Int.natAbs ((803 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 803 ^ 2 + Int.natAbs ((803 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 252521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (803 ^ 2 + Int.natAbs ((803 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 803 ^ 2 + Int.natAbs ((803 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 251893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (803 ^ 2 + Int.natAbs ((803 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 803 ^ 2 + Int.natAbs ((803 : ℤ) - (23 : ℤ)) ^ 2 = 89 * 14081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (803 ^ 2 + Int.natAbs ((803 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 803 ^ 2 + Int.natAbs ((803 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 248777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_804 (h3 : 3 < 804) : ∃ p : ℕ, IsLeastPrimeSumSq 804 p ∧ p < 804 := by
  refine ⟨89, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 644810 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 429339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 31337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 256325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 255053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 34381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 253157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 74273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (23 : ℤ)) ^ 2 = 809 * 1553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (29 : ℤ)) ^ 2 = 409 * 3049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 248789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 246941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 245717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (43 : ℤ)) ^ 2 = 197 * 6221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 243893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (53 : ℤ)) ^ 2 = 13 * 93109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (59 : ℤ)) ^ 2 = 17 * 70673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (61 : ℤ)) ^ 2 = 5 * 239693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (67 : ℤ)) ^ 2 = 5 * 237917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (71 : ℤ)) ^ 2 = 5 * 236741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (73 : ℤ)) ^ 2 = 13 * 90829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (79 : ℤ)) ^ 2 = 13 * 90157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (804 ^ 2 + Int.natAbs ((804 : ℤ) - (83 : ℤ)) ^ 2) := by
      rw [show 804 ^ 2 + Int.natAbs ((804 : ℤ) - (83 : ℤ)) ^ 2 = 1033 * 1129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_805 (h3 : 3 < 805) : ∃ p : ℕ, IsLeastPrimeSumSq 805 p ∧ p < 805 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (805 ^ 2 + Int.natAbs ((805 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 805 ^ 2 + Int.natAbs ((805 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 646417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_806 (h3 : 3 < 806) : ∃ p : ℕ, IsLeastPrimeSumSq 806 p ∧ p < 806 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (806 ^ 2 + Int.natAbs ((806 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 806 ^ 2 + Int.natAbs ((806 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 648026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (806 ^ 2 + Int.natAbs ((806 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 806 ^ 2 + Int.natAbs ((806 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 258889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (806 ^ 2 + Int.natAbs ((806 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 806 ^ 2 + Int.natAbs ((806 : ℤ) - (5 : ℤ)) ^ 2 = 1061 * 1217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_807 (h3 : 3 < 807) : ∃ p : ℕ, IsLeastPrimeSumSq 807 p ∧ p < 807 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (807 ^ 2 + Int.natAbs ((807 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 807 ^ 2 + Int.natAbs ((807 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 649637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (807 ^ 2 + Int.natAbs ((807 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 807 ^ 2 + Int.natAbs ((807 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 432555 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_808 (h3 : 3 < 808) : ∃ p : ℕ, IsLeastPrimeSumSq 808 p ∧ p < 808 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (808 ^ 2 + Int.natAbs ((808 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 808 ^ 2 + Int.natAbs ((808 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 651250 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (808 ^ 2 + Int.natAbs ((808 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 808 ^ 2 + Int.natAbs ((808 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 31729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (808 ^ 2 + Int.natAbs ((808 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 808 ^ 2 + Int.natAbs ((808 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 99821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (808 ^ 2 + Int.natAbs ((808 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 808 ^ 2 + Int.natAbs ((808 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 258893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (808 ^ 2 + Int.natAbs ((808 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 808 ^ 2 + Int.natAbs ((808 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 75769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_809 (h3 : 3 < 809) : ∃ p : ℕ, IsLeastPrimeSumSq 809 p ∧ p < 809 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (809 ^ 2 + Int.natAbs ((809 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 809 ^ 2 + Int.natAbs ((809 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 652865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (809 ^ 2 + Int.natAbs ((809 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 809 ^ 2 + Int.natAbs ((809 : ℤ) - (3 : ℤ)) ^ 2 = 89 * 14653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (809 ^ 2 + Int.natAbs ((809 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 809 ^ 2 + Int.natAbs ((809 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 100069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (809 ^ 2 + Int.natAbs ((809 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 809 ^ 2 + Int.natAbs ((809 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 259537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (809 ^ 2 + Int.natAbs ((809 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 809 ^ 2 + Int.natAbs ((809 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 258257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (809 ^ 2 + Int.natAbs ((809 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 809 ^ 2 + Int.natAbs ((809 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 31417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (809 ^ 2 + Int.natAbs ((809 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 809 ^ 2 + Int.natAbs ((809 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 256349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (809 ^ 2 + Int.natAbs ((809 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 809 ^ 2 + Int.natAbs ((809 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 44089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (809 ^ 2 + Int.natAbs ((809 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 809 ^ 2 + Int.natAbs ((809 : ℤ) - (23 : ℤ)) ^ 2 = 61 * 20857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_810 (h3 : 3 < 810) : ∃ p : ℕ, IsLeastPrimeSumSq 810 p ∧ p < 810 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (810 ^ 2 + Int.natAbs ((810 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 810 ^ 2 + Int.natAbs ((810 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 654482 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (810 ^ 2 + Int.natAbs ((810 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 810 ^ 2 + Int.natAbs ((810 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 435783 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (810 ^ 2 + Int.natAbs ((810 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 810 ^ 2 + Int.natAbs ((810 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 260825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (810 ^ 2 + Int.natAbs ((810 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 810 ^ 2 + Int.natAbs ((810 : ℤ) - (7 : ℤ)) ^ 2 = 673 * 1933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (810 ^ 2 + Int.natAbs ((810 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 810 ^ 2 + Int.natAbs ((810 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 99577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (810 ^ 2 + Int.natAbs ((810 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 810 ^ 2 + Int.natAbs ((810 : ℤ) - (13 : ℤ)) ^ 2 = 61 * 21169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (810 ^ 2 + Int.natAbs ((810 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 810 ^ 2 + Int.natAbs ((810 : ℤ) - (17 : ℤ)) ^ 2 = 733 * 1753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_811 (h3 : 3 < 811) : ∃ p : ℕ, IsLeastPrimeSumSq 811 p ∧ p < 811 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (811 ^ 2 + Int.natAbs ((811 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 811 ^ 2 + Int.natAbs ((811 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 656101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (811 ^ 2 + Int.natAbs ((811 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 811 ^ 2 + Int.natAbs ((811 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 262117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (811 ^ 2 + Int.natAbs ((811 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 811 ^ 2 + Int.natAbs ((811 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 17909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_812 (h3 : 3 < 812) : ∃ p : ℕ, IsLeastPrimeSumSq 812 p ∧ p < 812 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (812 ^ 2 + Int.natAbs ((812 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 812 ^ 2 + Int.natAbs ((812 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 657722 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (812 ^ 2 + Int.natAbs ((812 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 812 ^ 2 + Int.natAbs ((812 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 262765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (812 ^ 2 + Int.natAbs ((812 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 812 ^ 2 + Int.natAbs ((812 : ℤ) - (5 : ℤ)) ^ 2 = 337 * 3889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (812 ^ 2 + Int.natAbs ((812 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 812 ^ 2 + Int.natAbs ((812 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 186767 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (812 ^ 2 + Int.natAbs ((812 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 812 ^ 2 + Int.natAbs ((812 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 260189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (812 ^ 2 + Int.natAbs ((812 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 812 ^ 2 + Int.natAbs ((812 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 259549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_813 (h3 : 3 < 813) : ∃ p : ℕ, IsLeastPrimeSumSq 813 p ∧ p < 813 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (813 ^ 2 + Int.natAbs ((813 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 813 ^ 2 + Int.natAbs ((813 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 659345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (813 ^ 2 + Int.natAbs ((813 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 813 ^ 2 + Int.natAbs ((813 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 439023 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (813 ^ 2 + Int.natAbs ((813 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 813 ^ 2 + Int.natAbs ((813 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 35509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (813 ^ 2 + Int.natAbs ((813 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 813 ^ 2 + Int.natAbs ((813 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 262121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (813 ^ 2 + Int.natAbs ((813 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 813 ^ 2 + Int.natAbs ((813 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 100321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (813 ^ 2 + Int.natAbs ((813 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 813 ^ 2 + Int.natAbs ((813 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 44861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (813 ^ 2 + Int.natAbs ((813 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 813 ^ 2 + Int.natAbs ((813 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 258917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (813 ^ 2 + Int.natAbs ((813 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 813 ^ 2 + Int.natAbs ((813 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 258281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_814 (h3 : 3 < 814) : ∃ p : ℕ, IsLeastPrimeSumSq 814 p ∧ p < 814 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (814 ^ 2 + Int.natAbs ((814 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 814 ^ 2 + Int.natAbs ((814 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 660970 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (814 ^ 2 + Int.natAbs ((814 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 814 ^ 2 + Int.natAbs ((814 : ℤ) - (3 : ℤ)) ^ 2 = 109 * 12113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (814 ^ 2 + Int.natAbs ((814 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 814 ^ 2 + Int.natAbs ((814 : ℤ) - (5 : ℤ)) ^ 2 = 461 * 2857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (814 ^ 2 + Int.natAbs ((814 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 814 ^ 2 + Int.natAbs ((814 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 262769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (814 ^ 2 + Int.natAbs ((814 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 814 ^ 2 + Int.natAbs ((814 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 261481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (814 ^ 2 + Int.natAbs ((814 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 814 ^ 2 + Int.natAbs ((814 : ℤ) - (13 : ℤ)) ^ 2 = 149 * 8753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (814 ^ 2 + Int.natAbs ((814 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 814 ^ 2 + Int.natAbs ((814 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 259561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_815 (h3 : 3 < 815) : ∃ p : ℕ, IsLeastPrimeSumSq 815 p ∧ p < 815 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (815 ^ 2 + Int.natAbs ((815 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 815 ^ 2 + Int.natAbs ((815 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 662597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (815 ^ 2 + Int.natAbs ((815 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 815 ^ 2 + Int.natAbs ((815 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 101813 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (815 ^ 2 + Int.natAbs ((815 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 815 ^ 2 + Int.natAbs ((815 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 264065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (815 ^ 2 + Int.natAbs ((815 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 815 ^ 2 + Int.natAbs ((815 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 35597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (815 ^ 2 + Int.natAbs ((815 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 815 ^ 2 + Int.natAbs ((815 : ℤ) - (11 : ℤ)) ^ 2 = 197 * 6653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (815 ^ 2 + Int.natAbs ((815 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 815 ^ 2 + Int.natAbs ((815 : ℤ) - (13 : ℤ)) ^ 2 = 389 * 3361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (815 ^ 2 + Int.natAbs ((815 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 815 ^ 2 + Int.natAbs ((815 : ℤ) - (17 : ℤ)) ^ 2 = 409 * 3181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_816 (h3 : 3 < 816) : ∃ p : ℕ, IsLeastPrimeSumSq 816 p ∧ p < 816 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (816 ^ 2 + Int.natAbs ((816 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 816 ^ 2 + Int.natAbs ((816 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 664226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (816 ^ 2 + Int.natAbs ((816 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 816 ^ 2 + Int.natAbs ((816 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 442275 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_817 (h3 : 3 < 817) : ∃ p : ℕ, IsLeastPrimeSumSq 817 p ∧ p < 817 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (817 ^ 2 + Int.natAbs ((817 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 817 ^ 2 + Int.natAbs ((817 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 665857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (817 ^ 2 + Int.natAbs ((817 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 817 ^ 2 + Int.natAbs ((817 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 266017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (817 ^ 2 + Int.natAbs ((817 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 817 ^ 2 + Int.natAbs ((817 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 78049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (817 ^ 2 + Int.natAbs ((817 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 817 ^ 2 + Int.natAbs ((817 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 45641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (817 ^ 2 + Int.natAbs ((817 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 817 ^ 2 + Int.natAbs ((817 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 263425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (817 ^ 2 + Int.natAbs ((817 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 817 ^ 2 + Int.natAbs ((817 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 262781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (817 ^ 2 + Int.natAbs ((817 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 817 ^ 2 + Int.natAbs ((817 : ℤ) - (17 : ℤ)) ^ 2 = 197 * 6637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (817 ^ 2 + Int.natAbs ((817 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 817 ^ 2 + Int.natAbs ((817 : ℤ) - (19 : ℤ)) ^ 2 = 19 * 68647 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (817 ^ 2 + Int.natAbs ((817 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 817 ^ 2 + Int.natAbs ((817 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 259585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (817 ^ 2 + Int.natAbs ((817 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 817 ^ 2 + Int.natAbs ((817 : ℤ) - (29 : ℤ)) ^ 2 = 521 * 2473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (817 ^ 2 + Int.natAbs ((817 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 817 ^ 2 + Int.natAbs ((817 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 257057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_818 (h3 : 3 < 818) : ∃ p : ℕ, IsLeastPrimeSumSq 818 p ∧ p < 818 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (818 ^ 2 + Int.natAbs ((818 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 818 ^ 2 + Int.natAbs ((818 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 667490 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (818 ^ 2 + Int.natAbs ((818 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 818 ^ 2 + Int.natAbs ((818 : ℤ) - (3 : ℤ)) ^ 2 = 1129 * 1181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_819 (h3 : 3 < 819) : ∃ p : ℕ, IsLeastPrimeSumSq 819 p ∧ p < 819 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (819 ^ 2 + Int.natAbs ((819 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 819 ^ 2 + Int.natAbs ((819 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 669125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (819 ^ 2 + Int.natAbs ((819 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 819 ^ 2 + Int.natAbs ((819 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 445539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_820 (h3 : 3 < 820) : ∃ p : ℕ, IsLeastPrimeSumSq 820 p ∧ p < 820 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (820 ^ 2 + Int.natAbs ((820 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 820 ^ 2 + Int.natAbs ((820 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 670762 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (820 ^ 2 + Int.natAbs ((820 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 820 ^ 2 + Int.natAbs ((820 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 78817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (820 ^ 2 + Int.natAbs ((820 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 820 ^ 2 + Int.natAbs ((820 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 267325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (820 ^ 2 + Int.natAbs ((820 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 820 ^ 2 + Int.natAbs ((820 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 36037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_821 (h3 : 3 < 821) : ∃ p : ℕ, IsLeastPrimeSumSq 821 p ∧ p < 821 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (821 ^ 2 + Int.natAbs ((821 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 821 ^ 2 + Int.natAbs ((821 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 672401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (821 ^ 2 + Int.natAbs ((821 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 821 ^ 2 + Int.natAbs ((821 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 268633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (821 ^ 2 + Int.natAbs ((821 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 821 ^ 2 + Int.natAbs ((821 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 103069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_822 (h3 : 3 < 822) : ∃ p : ℕ, IsLeastPrimeSumSq 822 p ∧ p < 822 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (822 ^ 2 + Int.natAbs ((822 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 822 ^ 2 + Int.natAbs ((822 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 674042 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (822 ^ 2 + Int.natAbs ((822 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 822 ^ 2 + Int.natAbs ((822 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 448815 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (822 ^ 2 + Int.natAbs ((822 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 822 ^ 2 + Int.natAbs ((822 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 103321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_823 (h3 : 3 < 823) : ∃ p : ℕ, IsLeastPrimeSumSq 823 p ∧ p < 823 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (823 ^ 2 + Int.natAbs ((823 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 823 ^ 2 + Int.natAbs ((823 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 675685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (823 ^ 2 + Int.natAbs ((823 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 823 ^ 2 + Int.natAbs ((823 : ℤ) - (3 : ℤ)) ^ 2 = 157 * 8597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (823 ^ 2 + Int.natAbs ((823 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 823 ^ 2 + Int.natAbs ((823 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 22073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (823 ^ 2 + Int.natAbs ((823 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 823 ^ 2 + Int.natAbs ((823 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 268637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (823 ^ 2 + Int.natAbs ((823 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 823 ^ 2 + Int.natAbs ((823 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 102821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (823 ^ 2 + Int.natAbs ((823 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 823 ^ 2 + Int.natAbs ((823 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 78437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (823 ^ 2 + Int.natAbs ((823 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 823 ^ 2 + Int.natAbs ((823 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 265393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (823 ^ 2 + Int.natAbs ((823 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 823 ^ 2 + Int.natAbs ((823 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 264749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (823 ^ 2 + Int.natAbs ((823 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 823 ^ 2 + Int.natAbs ((823 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 101333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (823 ^ 2 + Int.natAbs ((823 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 823 ^ 2 + Int.natAbs ((823 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 261553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (823 ^ 2 + Int.natAbs ((823 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 823 ^ 2 + Int.natAbs ((823 : ℤ) - (31 : ℤ)) ^ 2 = 173 * 7541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (823 ^ 2 + Int.natAbs ((823 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 823 ^ 2 + Int.natAbs ((823 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 259025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_824 (h3 : 3 < 824) : ∃ p : ℕ, IsLeastPrimeSumSq 824 p ∧ p < 824 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (824 ^ 2 + Int.natAbs ((824 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 824 ^ 2 + Int.natAbs ((824 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 677330 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (824 ^ 2 + Int.natAbs ((824 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 824 ^ 2 + Int.natAbs ((824 : ℤ) - (3 : ℤ)) ^ 2 = 109 * 12413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_825 (h3 : 3 < 825) : ∃ p : ℕ, IsLeastPrimeSumSq 825 p ∧ p < 825 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (825 ^ 2 + Int.natAbs ((825 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 825 ^ 2 + Int.natAbs ((825 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 678977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (825 ^ 2 + Int.natAbs ((825 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 825 ^ 2 + Int.natAbs ((825 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 452103 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (825 ^ 2 + Int.natAbs ((825 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 825 ^ 2 + Int.natAbs ((825 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 270605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (825 ^ 2 + Int.natAbs ((825 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 825 ^ 2 + Int.natAbs ((825 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 79397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (825 ^ 2 + Int.natAbs ((825 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 825 ^ 2 + Int.natAbs ((825 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 122111 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_826 (h3 : 3 < 826) : ∃ p : ℕ, IsLeastPrimeSumSq 826 p ∧ p < 826 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (826 ^ 2 + Int.natAbs ((826 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 826 ^ 2 + Int.natAbs ((826 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 680626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (826 ^ 2 + Int.natAbs ((826 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 826 ^ 2 + Int.natAbs ((826 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 271921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (826 ^ 2 + Int.natAbs ((826 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 826 ^ 2 + Int.natAbs ((826 : ℤ) - (5 : ℤ)) ^ 2 = 709 * 1913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (826 ^ 2 + Int.natAbs ((826 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 826 ^ 2 + Int.natAbs ((826 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 193291 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (826 ^ 2 + Int.natAbs ((826 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 826 ^ 2 + Int.natAbs ((826 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 103577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (826 ^ 2 + Int.natAbs ((826 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 826 ^ 2 + Int.natAbs ((826 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 268649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (826 ^ 2 + Int.natAbs ((826 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 826 ^ 2 + Int.natAbs ((826 : ℤ) - (17 : ℤ)) ^ 2 = 97 * 13781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (826 ^ 2 + Int.natAbs ((826 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 826 ^ 2 + Int.natAbs ((826 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 266705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (826 ^ 2 + Int.natAbs ((826 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 826 ^ 2 + Int.natAbs ((826 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 265417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (826 ^ 2 + Int.natAbs ((826 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 826 ^ 2 + Int.natAbs ((826 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 263497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_827 (h3 : 3 < 827) : ∃ p : ℕ, IsLeastPrimeSumSq 827 p ∧ p < 827 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (827 ^ 2 + Int.natAbs ((827 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 827 ^ 2 + Int.natAbs ((827 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 682277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (827 ^ 2 + Int.natAbs ((827 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 827 ^ 2 + Int.natAbs ((827 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 272581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (827 ^ 2 + Int.natAbs ((827 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 827 ^ 2 + Int.natAbs ((827 : ℤ) - (5 : ℤ)) ^ 2 = 317 * 4289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (827 ^ 2 + Int.natAbs ((827 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 827 ^ 2 + Int.natAbs ((827 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 104333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (827 ^ 2 + Int.natAbs ((827 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 827 ^ 2 + Int.natAbs ((827 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 269957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (827 ^ 2 + Int.natAbs ((827 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 827 ^ 2 + Int.natAbs ((827 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 269305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (827 ^ 2 + Int.natAbs ((827 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 827 ^ 2 + Int.natAbs ((827 : ℤ) - (17 : ℤ)) ^ 2 = 37 * 36217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_828 (h3 : 3 < 828) : ∃ p : ℕ, IsLeastPrimeSumSq 828 p ∧ p < 828 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (828 ^ 2 + Int.natAbs ((828 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 828 ^ 2 + Int.natAbs ((828 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 683930 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (828 ^ 2 + Int.natAbs ((828 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 828 ^ 2 + Int.natAbs ((828 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 455403 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (828 ^ 2 + Int.natAbs ((828 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 828 ^ 2 + Int.natAbs ((828 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 46997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (828 ^ 2 + Int.natAbs ((828 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 828 ^ 2 + Int.natAbs ((828 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 271925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (828 ^ 2 + Int.natAbs ((828 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 828 ^ 2 + Int.natAbs ((828 : ℤ) - (11 : ℤ)) ^ 2 = 349 * 3877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_829 (h3 : 3 < 829) : ∃ p : ℕ, IsLeastPrimeSumSq 829 p ∧ p < 829 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (829 ^ 2 + Int.natAbs ((829 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 829 ^ 2 + Int.natAbs ((829 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 685585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_830 (h3 : 3 < 830) : ∃ p : ℕ, IsLeastPrimeSumSq 830 p ∧ p < 830 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (830 ^ 2 + Int.natAbs ((830 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 830 ^ 2 + Int.natAbs ((830 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 687242 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_831 (h3 : 3 < 831) : ∃ p : ℕ, IsLeastPrimeSumSq 831 p ∧ p < 831 := by
  refine ⟨97, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 688901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 458715 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (5 : ℤ)) ^ 2 = 113 * 12149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 105349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (11 : ℤ)) ^ 2 = 1109 * 1229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 271937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 104089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 269981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 268685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 266753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (31 : ℤ)) ^ 2 = 241 * 5521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (37 : ℤ)) ^ 2 = 617 * 2141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (41 : ℤ)) ^ 2 = 17 * 77333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 262301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (47 : ℤ)) ^ 2 = 61 * 21397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 259169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 257309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (61 : ℤ)) ^ 2 = 769 * 1669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (67 : ℤ)) ^ 2 = 293 * 4349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (71 : ℤ)) ^ 2 = 89 * 14249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (73 : ℤ)) ^ 2 = 5 * 253025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (79 : ℤ)) ^ 2 = 5 * 251213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (83 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (83 : ℤ)) ^ 2 = 5 * 250013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (831 ^ 2 + Int.natAbs ((831 : ℤ) - (89 : ℤ)) ^ 2) := by
      rw [show 831 ^ 2 + Int.natAbs ((831 : ℤ) - (89 : ℤ)) ^ 2 = 5 * 248225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_832 (h3 : 3 < 832) : ∃ p : ℕ, IsLeastPrimeSumSq 832 p ∧ p < 832 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (832 ^ 2 + Int.natAbs ((832 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 832 ^ 2 + Int.natAbs ((832 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 690562 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (832 ^ 2 + Int.natAbs ((832 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 832 ^ 2 + Int.natAbs ((832 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 275893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_833 (h3 : 3 < 833) : ∃ p : ℕ, IsLeastPrimeSumSq 833 p ∧ p < 833 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (833 ^ 2 + Int.natAbs ((833 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 833 ^ 2 + Int.natAbs ((833 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 692225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (833 ^ 2 + Int.natAbs ((833 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 833 ^ 2 + Int.natAbs ((833 : ℤ) - (3 : ℤ)) ^ 2 = 173 * 7993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_834 (h3 : 3 < 834) : ∃ p : ℕ, IsLeastPrimeSumSq 834 p ∧ p < 834 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (834 ^ 2 + Int.natAbs ((834 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 834 ^ 2 + Int.natAbs ((834 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 693890 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (834 ^ 2 + Int.natAbs ((834 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 834 ^ 2 + Int.natAbs ((834 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 462039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (834 ^ 2 + Int.natAbs ((834 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 834 ^ 2 + Int.natAbs ((834 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 106369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (834 ^ 2 + Int.natAbs ((834 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 834 ^ 2 + Int.natAbs ((834 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 275897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (834 ^ 2 + Int.natAbs ((834 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 834 ^ 2 + Int.natAbs ((834 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 274577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_835 (h3 : 3 < 835) : ∃ p : ℕ, IsLeastPrimeSumSq 835 p ∧ p < 835 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (835 ^ 2 + Int.natAbs ((835 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 835 ^ 2 + Int.natAbs ((835 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 695557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (835 ^ 2 + Int.natAbs ((835 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 835 ^ 2 + Int.natAbs ((835 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 33889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (835 ^ 2 + Int.natAbs ((835 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 835 ^ 2 + Int.natAbs ((835 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 277225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (835 ^ 2 + Int.natAbs ((835 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 835 ^ 2 + Int.natAbs ((835 : ℤ) - (7 : ℤ)) ^ 2 = 61 * 22669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (835 ^ 2 + Int.natAbs ((835 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 835 ^ 2 + Int.natAbs ((835 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 80953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (835 ^ 2 + Int.natAbs ((835 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 835 ^ 2 + Int.natAbs ((835 : ℤ) - (13 : ℤ)) ^ 2 = 733 * 1873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_836 (h3 : 3 < 836) : ∃ p : ℕ, IsLeastPrimeSumSq 836 p ∧ p < 836 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (836 ^ 2 + Int.natAbs ((836 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 836 ^ 2 + Int.natAbs ((836 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 697226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (836 ^ 2 + Int.natAbs ((836 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 836 ^ 2 + Int.natAbs ((836 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 278557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (836 ^ 2 + Int.natAbs ((836 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 836 ^ 2 + Int.natAbs ((836 : ℤ) - (5 : ℤ)) ^ 2 = 101 * 13757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (836 ^ 2 + Int.natAbs ((836 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 836 ^ 2 + Int.natAbs ((836 : ℤ) - (7 : ℤ)) ^ 2 = 229 * 6053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (836 ^ 2 + Int.natAbs ((836 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 836 ^ 2 + Int.natAbs ((836 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 125411 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (836 ^ 2 + Int.natAbs ((836 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 836 ^ 2 + Int.natAbs ((836 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 275245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_837 (h3 : 3 < 837) : ∃ p : ℕ, IsLeastPrimeSumSq 837 p ∧ p < 837 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (837 ^ 2 + Int.natAbs ((837 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 837 ^ 2 + Int.natAbs ((837 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 698897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (837 ^ 2 + Int.natAbs ((837 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 837 ^ 2 + Int.natAbs ((837 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 465375 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (837 ^ 2 + Int.natAbs ((837 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 837 ^ 2 + Int.natAbs ((837 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 81929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_838 (h3 : 3 < 838) : ∃ p : ℕ, IsLeastPrimeSumSq 838 p ∧ p < 838 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (838 ^ 2 + Int.natAbs ((838 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 838 ^ 2 + Int.natAbs ((838 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 700570 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_839 (h3 : 3 < 839) : ∃ p : ℕ, IsLeastPrimeSumSq 839 p ∧ p < 839 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (839 ^ 2 + Int.natAbs ((839 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 839 ^ 2 + Int.natAbs ((839 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 702245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (839 ^ 2 + Int.natAbs ((839 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 839 ^ 2 + Int.natAbs ((839 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 107909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_840 (h3 : 3 < 840) : ∃ p : ℕ, IsLeastPrimeSumSq 840 p ∧ p < 840 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (840 ^ 2 + Int.natAbs ((840 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 840 ^ 2 + Int.natAbs ((840 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 703922 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (840 ^ 2 + Int.natAbs ((840 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 840 ^ 2 + Int.natAbs ((840 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 468723 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (840 ^ 2 + Int.natAbs ((840 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 840 ^ 2 + Int.natAbs ((840 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 280565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (840 ^ 2 + Int.natAbs ((840 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 840 ^ 2 + Int.natAbs ((840 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 199927 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (840 ^ 2 + Int.natAbs ((840 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 840 ^ 2 + Int.natAbs ((840 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 48029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (840 ^ 2 + Int.natAbs ((840 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 840 ^ 2 + Int.natAbs ((840 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 81737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (840 ^ 2 + Int.natAbs ((840 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 840 ^ 2 + Int.natAbs ((840 : ℤ) - (17 : ℤ)) ^ 2 = 53 * 26093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_841 (h3 : 3 < 841) : ∃ p : ℕ, IsLeastPrimeSumSq 841 p ∧ p < 841 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (841 ^ 2 + Int.natAbs ((841 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 841 ^ 2 + Int.natAbs ((841 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 705601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (841 ^ 2 + Int.natAbs ((841 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 841 ^ 2 + Int.natAbs ((841 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 281905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (841 ^ 2 + Int.natAbs ((841 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 841 ^ 2 + Int.natAbs ((841 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 34297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (841 ^ 2 + Int.natAbs ((841 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 841 ^ 2 + Int.natAbs ((841 : ℤ) - (7 : ℤ)) ^ 2 = 197 * 7121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (841 ^ 2 + Int.natAbs ((841 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 841 ^ 2 + Int.natAbs ((841 : ℤ) - (11 : ℤ)) ^ 2 = 109 * 12809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (841 ^ 2 + Int.natAbs ((841 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 841 ^ 2 + Int.natAbs ((841 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 278573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (841 ^ 2 + Int.natAbs ((841 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 841 ^ 2 + Int.natAbs ((841 : ℤ) - (17 : ℤ)) ^ 2 = 401 * 3457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (841 ^ 2 + Int.natAbs ((841 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 841 ^ 2 + Int.natAbs ((841 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 276593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (841 ^ 2 + Int.natAbs ((841 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 841 ^ 2 + Int.natAbs ((841 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 275281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (841 ^ 2 + Int.natAbs ((841 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 841 ^ 2 + Int.natAbs ((841 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 273325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_842 (h3 : 3 < 842) : ∃ p : ℕ, IsLeastPrimeSumSq 842 p ∧ p < 842 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (842 ^ 2 + Int.natAbs ((842 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 842 ^ 2 + Int.natAbs ((842 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 707282 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (842 ^ 2 + Int.natAbs ((842 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 842 ^ 2 + Int.natAbs ((842 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 282577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_843 (h3 : 3 < 843) : ∃ p : ℕ, IsLeastPrimeSumSq 843 p ∧ p < 843 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (843 ^ 2 + Int.natAbs ((843 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 843 ^ 2 + Int.natAbs ((843 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 708965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (843 ^ 2 + Int.natAbs ((843 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 843 ^ 2 + Int.natAbs ((843 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 472083 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_844 (h3 : 3 < 844) : ∃ p : ℕ, IsLeastPrimeSumSq 844 p ∧ p < 844 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (844 ^ 2 + Int.natAbs ((844 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 844 ^ 2 + Int.natAbs ((844 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 710650 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_845 (h3 : 3 < 845) : ∃ p : ℕ, IsLeastPrimeSumSq 845 p ∧ p < 845 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (845 ^ 2 + Int.natAbs ((845 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 845 ^ 2 + Int.natAbs ((845 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 712337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (845 ^ 2 + Int.natAbs ((845 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 845 ^ 2 + Int.natAbs ((845 : ℤ) - (3 : ℤ)) ^ 2 = 73 * 19493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (845 ^ 2 + Int.natAbs ((845 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 845 ^ 2 + Int.natAbs ((845 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 283925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (845 ^ 2 + Int.natAbs ((845 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 845 ^ 2 + Int.natAbs ((845 : ℤ) - (7 : ℤ)) ^ 2 = 797 * 1777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_846 (h3 : 3 < 846) : ∃ p : ℕ, IsLeastPrimeSumSq 846 p ∧ p < 846 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (846 ^ 2 + Int.natAbs ((846 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 846 ^ 2 + Int.natAbs ((846 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 714026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (846 ^ 2 + Int.natAbs ((846 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 846 ^ 2 + Int.natAbs ((846 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 475455 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (846 ^ 2 + Int.natAbs ((846 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 846 ^ 2 + Int.natAbs ((846 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 26849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (846 ^ 2 + Int.natAbs ((846 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 846 ^ 2 + Int.natAbs ((846 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 48953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (846 ^ 2 + Int.natAbs ((846 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 846 ^ 2 + Int.natAbs ((846 : ℤ) - (11 : ℤ)) ^ 2 = 821 * 1721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (846 ^ 2 + Int.natAbs ((846 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 846 ^ 2 + Int.natAbs ((846 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 281921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_847 (h3 : 3 < 847) : ∃ p : ℕ, IsLeastPrimeSumSq 847 p ∧ p < 847 := by
  refine ⟨149, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 715717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 285949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 109721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 203287 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 283261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 282593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (17 : ℤ)) ^ 2 = 313 * 4493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 82529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 279277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (29 : ℤ)) ^ 2 = 53 * 26161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 276653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (37 : ℤ)) ^ 2 = 109 * 12601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 273409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 272765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (47 : ℤ)) ^ 2 = 557 * 2437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 269569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (59 : ℤ)) ^ 2 = 137 * 9769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (61 : ℤ)) ^ 2 = 5 * 267041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (67 : ℤ)) ^ 2 = 1093 * 1213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (71 : ℤ)) ^ 2 = 5 * 263917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (73 : ℤ)) ^ 2 = 5 * 263297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (79 : ℤ)) ^ 2 = 29 * 45077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (83 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (83 : ℤ)) ^ 2 = 5 * 260221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (89 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (89 : ℤ)) ^ 2 = 809 * 1597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (97 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (97 : ℤ)) ^ 2 = 73 * 17533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (101 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (101 : ℤ)) ^ 2 = 5 * 254785 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (103 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (103 : ℤ)) ^ 2 = 5 * 254189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (107 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (107 : ℤ)) ^ 2 = 29 * 43621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (109 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (109 : ℤ)) ^ 2 = 13 * 97081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (113 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (113 : ℤ)) ^ 2 = 5 * 251233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (127 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (127 : ℤ)) ^ 2 = 349 * 3541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (131 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (131 : ℤ)) ^ 2 = 5 * 246013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (137 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (137 : ℤ)) ^ 2 = 29 * 42121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (847 ^ 2 + Int.natAbs ((847 : ℤ) - (139 : ℤ)) ^ 2) := by
      rw [show 847 ^ 2 + Int.natAbs ((847 : ℤ) - (139 : ℤ)) ^ 2 = 181 * 6733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_848 (h3 : 3 < 848) : ∃ p : ℕ, IsLeastPrimeSumSq 848 p ∧ p < 848 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (848 ^ 2 + Int.natAbs ((848 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 848 ^ 2 + Int.natAbs ((848 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 717410 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_849 (h3 : 3 < 849) : ∃ p : ℕ, IsLeastPrimeSumSq 849 p ∧ p < 849 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (849 ^ 2 + Int.natAbs ((849 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 849 ^ 2 + Int.natAbs ((849 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 719105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (849 ^ 2 + Int.natAbs ((849 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 849 ^ 2 + Int.natAbs ((849 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 478839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_850 (h3 : 3 < 850) : ∃ p : ℕ, IsLeastPrimeSumSq 850 p ∧ p < 850 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (850 ^ 2 + Int.natAbs ((850 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 850 ^ 2 + Int.natAbs ((850 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 720802 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_851 (h3 : 3 < 851) : ∃ p : ℕ, IsLeastPrimeSumSq 851 p ∧ p < 851 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (851 ^ 2 + Int.natAbs ((851 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 851 ^ 2 + Int.natAbs ((851 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 722501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (851 ^ 2 + Int.natAbs ((851 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 851 ^ 2 + Int.natAbs ((851 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 288661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (851 ^ 2 + Int.natAbs ((851 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 851 ^ 2 + Int.natAbs ((851 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 84701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_852 (h3 : 3 < 852) : ∃ p : ℕ, IsLeastPrimeSumSq 852 p ∧ p < 852 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (852 ^ 2 + Int.natAbs ((852 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 852 ^ 2 + Int.natAbs ((852 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 724202 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (852 ^ 2 + Int.natAbs ((852 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 852 ^ 2 + Int.natAbs ((852 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 482235 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (852 ^ 2 + Int.natAbs ((852 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 852 ^ 2 + Int.natAbs ((852 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 16217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (852 ^ 2 + Int.natAbs ((852 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 852 ^ 2 + Int.natAbs ((852 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 38917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (852 ^ 2 + Int.natAbs ((852 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 852 ^ 2 + Int.natAbs ((852 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 286637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (852 ^ 2 + Int.natAbs ((852 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 852 ^ 2 + Int.natAbs ((852 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 285965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_853 (h3 : 3 < 853) : ∃ p : ℕ, IsLeastPrimeSumSq 853 p ∧ p < 853 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (853 ^ 2 + Int.natAbs ((853 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 853 ^ 2 + Int.natAbs ((853 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 725905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_854 (h3 : 3 < 854) : ∃ p : ℕ, IsLeastPrimeSumSq 854 p ∧ p < 854 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (854 ^ 2 + Int.natAbs ((854 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 854 ^ 2 + Int.natAbs ((854 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 727610 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (854 ^ 2 + Int.natAbs ((854 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 854 ^ 2 + Int.natAbs ((854 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 111809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (854 ^ 2 + Int.natAbs ((854 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 854 ^ 2 + Int.natAbs ((854 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 85301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (854 ^ 2 + Int.natAbs ((854 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 854 ^ 2 + Int.natAbs ((854 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 289345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (854 ^ 2 + Int.natAbs ((854 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 854 ^ 2 + Int.natAbs ((854 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 287993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (854 ^ 2 + Int.natAbs ((854 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 854 ^ 2 + Int.natAbs ((854 : ℤ) - (13 : ℤ)) ^ 2 = 181 * 7937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (854 ^ 2 + Int.natAbs ((854 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 854 ^ 2 + Int.natAbs ((854 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 285977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_855 (h3 : 3 < 855) : ∃ p : ℕ, IsLeastPrimeSumSq 855 p ∧ p < 855 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (855 ^ 2 + Int.natAbs ((855 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 855 ^ 2 + Int.natAbs ((855 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 729317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (855 ^ 2 + Int.natAbs ((855 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 855 ^ 2 + Int.natAbs ((855 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 485643 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (855 ^ 2 + Int.natAbs ((855 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 855 ^ 2 + Int.natAbs ((855 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 290705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (855 ^ 2 + Int.natAbs ((855 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 855 ^ 2 + Int.natAbs ((855 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 35369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (855 ^ 2 + Int.natAbs ((855 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 855 ^ 2 + Int.natAbs ((855 : ℤ) - (11 : ℤ)) ^ 2 = 409 * 3529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_856 (h3 : 3 < 856) : ∃ p : ℕ, IsLeastPrimeSumSq 856 p ∧ p < 856 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (856 ^ 2 + Int.natAbs ((856 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 856 ^ 2 + Int.natAbs ((856 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 731026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (856 ^ 2 + Int.natAbs ((856 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 856 ^ 2 + Int.natAbs ((856 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 292069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_857 (h3 : 3 < 857) : ∃ p : ℕ, IsLeastPrimeSumSq 857 p ∧ p < 857 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (857 ^ 2 + Int.natAbs ((857 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 857 ^ 2 + Int.natAbs ((857 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 732737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (857 ^ 2 + Int.natAbs ((857 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 857 ^ 2 + Int.natAbs ((857 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 292753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (857 ^ 2 + Int.natAbs ((857 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 857 ^ 2 + Int.natAbs ((857 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 50357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (857 ^ 2 + Int.natAbs ((857 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 857 ^ 2 + Int.natAbs ((857 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 112073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (857 ^ 2 + Int.natAbs ((857 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 857 ^ 2 + Int.natAbs ((857 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 290033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (857 ^ 2 + Int.natAbs ((857 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 857 ^ 2 + Int.natAbs ((857 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 289357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (857 ^ 2 + Int.natAbs ((857 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 857 ^ 2 + Int.natAbs ((857 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 110773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_858 (h3 : 3 < 858) : ∃ p : ℕ, IsLeastPrimeSumSq 858 p ∧ p < 858 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (858 ^ 2 + Int.natAbs ((858 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 858 ^ 2 + Int.natAbs ((858 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 734450 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (858 ^ 2 + Int.natAbs ((858 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 858 ^ 2 + Int.natAbs ((858 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 489063 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_859 (h3 : 3 < 859) : ∃ p : ℕ, IsLeastPrimeSumSq 859 p ∧ p < 859 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (859 ^ 2 + Int.natAbs ((859 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 859 ^ 2 + Int.natAbs ((859 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 736165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (859 ^ 2 + Int.natAbs ((859 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 859 ^ 2 + Int.natAbs ((859 : ℤ) - (3 : ℤ)) ^ 2 = 97 * 15161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (859 ^ 2 + Int.natAbs ((859 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 859 ^ 2 + Int.natAbs ((859 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 50593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (859 ^ 2 + Int.natAbs ((859 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 859 ^ 2 + Int.natAbs ((859 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 292757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (859 ^ 2 + Int.natAbs ((859 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 859 ^ 2 + Int.natAbs ((859 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 291397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_860 (h3 : 3 < 860) : ∃ p : ℕ, IsLeastPrimeSumSq 860 p ∧ p < 860 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (860 ^ 2 + Int.natAbs ((860 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 860 ^ 2 + Int.natAbs ((860 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 737882 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_861 (h3 : 3 < 861) : ∃ p : ℕ, IsLeastPrimeSumSq 861 p ∧ p < 861 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (861 ^ 2 + Int.natAbs ((861 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 861 ^ 2 + Int.natAbs ((861 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 739601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (861 ^ 2 + Int.natAbs ((861 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 861 ^ 2 + Int.natAbs ((861 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 492495 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (861 ^ 2 + Int.natAbs ((861 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 861 ^ 2 + Int.natAbs ((861 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 113389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (861 ^ 2 + Int.natAbs ((861 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 861 ^ 2 + Int.natAbs ((861 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 210091 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_862 (h3 : 3 < 862) : ∃ p : ℕ, IsLeastPrimeSumSq 862 p ∧ p < 862 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (862 ^ 2 + Int.natAbs ((862 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 862 ^ 2 + Int.natAbs ((862 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 741322 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (862 ^ 2 + Int.natAbs ((862 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 862 ^ 2 + Int.natAbs ((862 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 296185 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (862 ^ 2 + Int.natAbs ((862 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 862 ^ 2 + Int.natAbs ((862 : ℤ) - (5 : ℤ)) ^ 2 = 257 * 5749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_863 (h3 : 3 < 863) : ∃ p : ℕ, IsLeastPrimeSumSq 863 p ∧ p < 863 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (863 ^ 2 + Int.natAbs ((863 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 863 ^ 2 + Int.natAbs ((863 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 743045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_864 (h3 : 3 < 864) : ∃ p : ℕ, IsLeastPrimeSumSq 864 p ∧ p < 864 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (864 ^ 2 + Int.natAbs ((864 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 864 ^ 2 + Int.natAbs ((864 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 744770 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (864 ^ 2 + Int.natAbs ((864 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 864 ^ 2 + Int.natAbs ((864 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 495939 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_865 (h3 : 3 < 865) : ∃ p : ℕ, IsLeastPrimeSumSq 865 p ∧ p < 865 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (865 ^ 2 + Int.natAbs ((865 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 865 ^ 2 + Int.natAbs ((865 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 746497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (865 ^ 2 + Int.natAbs ((865 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 865 ^ 2 + Int.natAbs ((865 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 114713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (865 ^ 2 + Int.natAbs ((865 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 865 ^ 2 + Int.natAbs ((865 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 297565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (865 ^ 2 + Int.natAbs ((865 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 865 ^ 2 + Int.natAbs ((865 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 87317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (865 ^ 2 + Int.natAbs ((865 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 865 ^ 2 + Int.natAbs ((865 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 113657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_866 (h3 : 3 < 866) : ∃ p : ℕ, IsLeastPrimeSumSq 866 p ∧ p < 866 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (866 ^ 2 + Int.natAbs ((866 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 866 ^ 2 + Int.natAbs ((866 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 748226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (866 ^ 2 + Int.natAbs ((866 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 866 ^ 2 + Int.natAbs ((866 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 298945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (866 ^ 2 + Int.natAbs ((866 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 866 ^ 2 + Int.natAbs ((866 : ℤ) - (5 : ℤ)) ^ 2 = 349 * 4273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (866 ^ 2 + Int.natAbs ((866 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 866 ^ 2 + Int.natAbs ((866 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 114449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (866 ^ 2 + Int.natAbs ((866 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 866 ^ 2 + Int.natAbs ((866 : ℤ) - (11 : ℤ)) ^ 2 = 157 * 9433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (866 ^ 2 + Int.natAbs ((866 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 866 ^ 2 + Int.natAbs ((866 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 295513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_867 (h3 : 3 < 867) : ∃ p : ℕ, IsLeastPrimeSumSq 867 p ∧ p < 867 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (867 ^ 2 + Int.natAbs ((867 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 867 ^ 2 + Int.natAbs ((867 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 749957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (867 ^ 2 + Int.natAbs ((867 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 867 ^ 2 + Int.natAbs ((867 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 499395 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (867 ^ 2 + Int.natAbs ((867 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 867 ^ 2 + Int.natAbs ((867 : ℤ) - (5 : ℤ)) ^ 2 = 673 * 2221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (867 ^ 2 + Int.natAbs ((867 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 867 ^ 2 + Int.natAbs ((867 : ℤ) - (7 : ℤ)) ^ 2 = 617 * 2417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (867 ^ 2 + Int.natAbs ((867 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 867 ^ 2 + Int.natAbs ((867 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 296885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (867 ^ 2 + Int.natAbs ((867 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 867 ^ 2 + Int.natAbs ((867 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 296201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (867 ^ 2 + Int.natAbs ((867 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 867 ^ 2 + Int.natAbs ((867 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 86717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (867 ^ 2 + Int.natAbs ((867 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 867 ^ 2 + Int.natAbs ((867 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 50717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (867 ^ 2 + Int.natAbs ((867 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 867 ^ 2 + Int.natAbs ((867 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 292805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (867 ^ 2 + Int.natAbs ((867 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 867 ^ 2 + Int.natAbs ((867 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 111841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (867 ^ 2 + Int.natAbs ((867 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 867 ^ 2 + Int.natAbs ((867 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 290117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_868 (h3 : 3 < 868) : ∃ p : ℕ, IsLeastPrimeSumSq 868 p ∧ p < 868 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (868 ^ 2 + Int.natAbs ((868 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 868 ^ 2 + Int.natAbs ((868 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 751690 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (868 ^ 2 + Int.natAbs ((868 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 868 ^ 2 + Int.natAbs ((868 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 51781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (868 ^ 2 + Int.natAbs ((868 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 868 ^ 2 + Int.natAbs ((868 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 88129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (868 ^ 2 + Int.natAbs ((868 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 868 ^ 2 + Int.natAbs ((868 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 298949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_869 (h3 : 3 < 869) : ∃ p : ℕ, IsLeastPrimeSumSq 869 p ∧ p < 869 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (869 ^ 2 + Int.natAbs ((869 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 869 ^ 2 + Int.natAbs ((869 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 753425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_870 (h3 : 3 < 870) : ∃ p : ℕ, IsLeastPrimeSumSq 870 p ∧ p < 870 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (870 ^ 2 + Int.natAbs ((870 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 870 ^ 2 + Int.natAbs ((870 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 755162 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (870 ^ 2 + Int.natAbs ((870 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 870 ^ 2 + Int.natAbs ((870 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 502863 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (870 ^ 2 + Int.natAbs ((870 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 870 ^ 2 + Int.natAbs ((870 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 301025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (870 ^ 2 + Int.natAbs ((870 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 870 ^ 2 + Int.natAbs ((870 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 115513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_871 (h3 : 3 < 871) : ∃ p : ℕ, IsLeastPrimeSumSq 871 p ∧ p < 871 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (871 ^ 2 + Int.natAbs ((871 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 871 ^ 2 + Int.natAbs ((871 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 756901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (871 ^ 2 + Int.natAbs ((871 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 871 ^ 2 + Int.natAbs ((871 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 302413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (871 ^ 2 + Int.natAbs ((871 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 871 ^ 2 + Int.natAbs ((871 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 88741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_872 (h3 : 3 < 872) : ∃ p : ℕ, IsLeastPrimeSumSq 872 p ∧ p < 872 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (872 ^ 2 + Int.natAbs ((872 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 872 ^ 2 + Int.natAbs ((872 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 758642 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (872 ^ 2 + Int.natAbs ((872 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 872 ^ 2 + Int.natAbs ((872 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 303109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (872 ^ 2 + Int.natAbs ((872 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 872 ^ 2 + Int.natAbs ((872 : ℤ) - (5 : ℤ)) ^ 2 = 409 * 3697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (872 ^ 2 + Int.natAbs ((872 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 872 ^ 2 + Int.natAbs ((872 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 52021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (872 ^ 2 + Int.natAbs ((872 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 872 ^ 2 + Int.natAbs ((872 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 300341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (872 ^ 2 + Int.natAbs ((872 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 872 ^ 2 + Int.natAbs ((872 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 299653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (872 ^ 2 + Int.natAbs ((872 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 872 ^ 2 + Int.natAbs ((872 : ℤ) - (17 : ℤ)) ^ 2 = 1129 * 1321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (872 ^ 2 + Int.natAbs ((872 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 872 ^ 2 + Int.natAbs ((872 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 114461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (872 ^ 2 + Int.natAbs ((872 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 872 ^ 2 + Int.natAbs ((872 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 296237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_873 (h3 : 3 < 873) : ∃ p : ℕ, IsLeastPrimeSumSq 873 p ∧ p < 873 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (873 ^ 2 + Int.natAbs ((873 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 873 ^ 2 + Int.natAbs ((873 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 760385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (873 ^ 2 + Int.natAbs ((873 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 873 ^ 2 + Int.natAbs ((873 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 506343 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (873 ^ 2 + Int.natAbs ((873 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 873 ^ 2 + Int.natAbs ((873 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 116581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (873 ^ 2 + Int.natAbs ((873 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 873 ^ 2 + Int.natAbs ((873 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 302417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_874 (h3 : 3 < 874) : ∃ p : ℕ, IsLeastPrimeSumSq 874 p ∧ p < 874 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (874 ^ 2 + Int.natAbs ((874 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 874 ^ 2 + Int.natAbs ((874 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 762130 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_875 (h3 : 3 < 875) : ∃ p : ℕ, IsLeastPrimeSumSq 875 p ∧ p < 875 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (875 ^ 2 + Int.natAbs ((875 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 875 ^ 2 + Int.natAbs ((875 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 763877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (875 ^ 2 + Int.natAbs ((875 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 875 ^ 2 + Int.natAbs ((875 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 52621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (875 ^ 2 + Int.natAbs ((875 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 875 ^ 2 + Int.natAbs ((875 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 304505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (875 ^ 2 + Int.natAbs ((875 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 875 ^ 2 + Int.natAbs ((875 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 217007 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (875 ^ 2 + Int.natAbs ((875 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 875 ^ 2 + Int.natAbs ((875 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 116317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (875 ^ 2 + Int.natAbs ((875 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 875 ^ 2 + Int.natAbs ((875 : ℤ) - (13 : ℤ)) ^ 2 = 109 * 13841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (875 ^ 2 + Int.natAbs ((875 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 875 ^ 2 + Int.natAbs ((875 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 36629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_876 (h3 : 3 < 876) : ∃ p : ℕ, IsLeastPrimeSumSq 876 p ∧ p < 876 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (876 ^ 2 + Int.natAbs ((876 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 876 ^ 2 + Int.natAbs ((876 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 765626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (876 ^ 2 + Int.natAbs ((876 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 876 ^ 2 + Int.natAbs ((876 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 509835 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (876 ^ 2 + Int.natAbs ((876 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 876 ^ 2 + Int.natAbs ((876 : ℤ) - (5 : ℤ)) ^ 2 = 853 * 1789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (876 ^ 2 + Int.natAbs ((876 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 876 ^ 2 + Int.natAbs ((876 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 89561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (876 ^ 2 + Int.natAbs ((876 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 876 ^ 2 + Int.natAbs ((876 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 89153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (876 ^ 2 + Int.natAbs ((876 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 876 ^ 2 + Int.natAbs ((876 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 302429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (876 ^ 2 + Int.natAbs ((876 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 876 ^ 2 + Int.natAbs ((876 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 115789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (876 ^ 2 + Int.natAbs ((876 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 876 ^ 2 + Int.natAbs ((876 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 300365 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (876 ^ 2 + Int.natAbs ((876 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 876 ^ 2 + Int.natAbs ((876 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 298997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (876 ^ 2 + Int.natAbs ((876 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 876 ^ 2 + Int.natAbs ((876 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 296957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (876 ^ 2 + Int.natAbs ((876 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 876 ^ 2 + Int.natAbs ((876 : ℤ) - (31 : ℤ)) ^ 2 = 229 * 6469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_877 (h3 : 3 < 877) : ∃ p : ℕ, IsLeastPrimeSumSq 877 p ∧ p < 877 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (877 ^ 2 + Int.natAbs ((877 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 877 ^ 2 + Int.natAbs ((877 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 767377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (877 ^ 2 + Int.natAbs ((877 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 877 ^ 2 + Int.natAbs ((877 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 306601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_878 (h3 : 3 < 878) : ∃ p : ℕ, IsLeastPrimeSumSq 878 p ∧ p < 878 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (878 ^ 2 + Int.natAbs ((878 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 878 ^ 2 + Int.natAbs ((878 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 769130 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (878 ^ 2 + Int.natAbs ((878 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 878 ^ 2 + Int.natAbs ((878 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 118193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (878 ^ 2 + Int.natAbs ((878 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 878 ^ 2 + Int.natAbs ((878 : ℤ) - (5 : ℤ)) ^ 2 = 337 * 4549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (878 ^ 2 + Int.natAbs ((878 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 878 ^ 2 + Int.natAbs ((878 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 305905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (878 ^ 2 + Int.natAbs ((878 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 878 ^ 2 + Int.natAbs ((878 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 117121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (878 ^ 2 + Int.natAbs ((878 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 878 ^ 2 + Int.natAbs ((878 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 41057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (878 ^ 2 + Int.natAbs ((878 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 878 ^ 2 + Int.natAbs ((878 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 302441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (878 ^ 2 + Int.natAbs ((878 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 878 ^ 2 + Int.natAbs ((878 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 301753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_879 (h3 : 3 < 879) : ∃ p : ℕ, IsLeastPrimeSumSq 879 p ∧ p < 879 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (879 ^ 2 + Int.natAbs ((879 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 879 ^ 2 + Int.natAbs ((879 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 770885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (879 ^ 2 + Int.natAbs ((879 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 879 ^ 2 + Int.natAbs ((879 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 513339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (879 ^ 2 + Int.natAbs ((879 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 879 ^ 2 + Int.natAbs ((879 : ℤ) - (5 : ℤ)) ^ 2 = 313 * 4909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (879 ^ 2 + Int.natAbs ((879 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 879 ^ 2 + Int.natAbs ((879 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 306605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (879 ^ 2 + Int.natAbs ((879 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 879 ^ 2 + Int.natAbs ((879 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 305213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (879 ^ 2 + Int.natAbs ((879 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 879 ^ 2 + Int.natAbs ((879 : ℤ) - (13 : ℤ)) ^ 2 = 401 * 3797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (879 ^ 2 + Int.natAbs ((879 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 879 ^ 2 + Int.natAbs ((879 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 303137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_880 (h3 : 3 < 880) : ∃ p : ℕ, IsLeastPrimeSumSq 880 p ∧ p < 880 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (880 ^ 2 + Int.natAbs ((880 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 880 ^ 2 + Int.natAbs ((880 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 772642 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (880 ^ 2 + Int.natAbs ((880 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 880 ^ 2 + Int.natAbs ((880 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 118733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (880 ^ 2 + Int.natAbs ((880 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 880 ^ 2 + Int.natAbs ((880 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 308005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (880 ^ 2 + Int.natAbs ((880 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 880 ^ 2 + Int.natAbs ((880 : ℤ) - (7 : ℤ)) ^ 2 = 61 * 25189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (880 ^ 2 + Int.natAbs ((880 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 880 ^ 2 + Int.natAbs ((880 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 139051 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_881 (h3 : 3 < 881) : ∃ p : ℕ, IsLeastPrimeSumSq 881 p ∧ p < 881 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (881 ^ 2 + Int.natAbs ((881 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 881 ^ 2 + Int.natAbs ((881 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 774401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (881 ^ 2 + Int.natAbs ((881 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 881 ^ 2 + Int.natAbs ((881 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 309409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_882 (h3 : 3 < 882) : ∃ p : ℕ, IsLeastPrimeSumSq 882 p ∧ p < 882 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (882 ^ 2 + Int.natAbs ((882 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 882 ^ 2 + Int.natAbs ((882 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 776162 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (882 ^ 2 + Int.natAbs ((882 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 882 ^ 2 + Int.natAbs ((882 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 516855 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (882 ^ 2 + Int.natAbs ((882 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 882 ^ 2 + Int.natAbs ((882 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 37733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (882 ^ 2 + Int.natAbs ((882 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 882 ^ 2 + Int.natAbs ((882 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 220507 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (882 ^ 2 + Int.natAbs ((882 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 882 ^ 2 + Int.natAbs ((882 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 307313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (882 ^ 2 + Int.natAbs ((882 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 882 ^ 2 + Int.natAbs ((882 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 306617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_883 (h3 : 3 < 883) : ∃ p : ℕ, IsLeastPrimeSumSq 883 p ∧ p < 883 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (883 ^ 2 + Int.natAbs ((883 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 883 ^ 2 + Int.natAbs ((883 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 777925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (883 ^ 2 + Int.natAbs ((883 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 883 ^ 2 + Int.natAbs ((883 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 91417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (883 ^ 2 + Int.natAbs ((883 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 883 ^ 2 + Int.natAbs ((883 : ℤ) - (5 : ℤ)) ^ 2 = 433 * 3581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (883 ^ 2 + Int.natAbs ((883 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 883 ^ 2 + Int.natAbs ((883 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 309413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_884 (h3 : 3 < 884) : ∃ p : ℕ, IsLeastPrimeSumSq 884 p ∧ p < 884 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (884 ^ 2 + Int.natAbs ((884 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 884 ^ 2 + Int.natAbs ((884 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 779690 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (884 ^ 2 + Int.natAbs ((884 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 884 ^ 2 + Int.natAbs ((884 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 29389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (884 ^ 2 + Int.natAbs ((884 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 884 ^ 2 + Int.natAbs ((884 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 25477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (884 ^ 2 + Int.natAbs ((884 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 884 ^ 2 + Int.natAbs ((884 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 310117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (884 ^ 2 + Int.natAbs ((884 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 884 ^ 2 + Int.natAbs ((884 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 308717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (884 ^ 2 + Int.natAbs ((884 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 884 ^ 2 + Int.natAbs ((884 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 118469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (884 ^ 2 + Int.natAbs ((884 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 884 ^ 2 + Int.natAbs ((884 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 306629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (884 ^ 2 + Int.natAbs ((884 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 884 ^ 2 + Int.natAbs ((884 : ℤ) - (19 : ℤ)) ^ 2 = 113 * 13537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (884 ^ 2 + Int.natAbs ((884 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 884 ^ 2 + Int.natAbs ((884 : ℤ) - (23 : ℤ)) ^ 2 = 101 * 15077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_885 (h3 : 3 < 885) : ∃ p : ℕ, IsLeastPrimeSumSq 885 p ∧ p < 885 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (885 ^ 2 + Int.natAbs ((885 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 885 ^ 2 + Int.natAbs ((885 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 781457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (885 ^ 2 + Int.natAbs ((885 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 885 ^ 2 + Int.natAbs ((885 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 520383 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (885 ^ 2 + Int.natAbs ((885 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 885 ^ 2 + Int.natAbs ((885 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 311525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (885 ^ 2 + Int.natAbs ((885 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 885 ^ 2 + Int.natAbs ((885 : ℤ) - (7 : ℤ)) ^ 2 = 1217 * 1277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_886 (h3 : 3 < 886) : ∃ p : ℕ, IsLeastPrimeSumSq 886 p ∧ p < 886 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (886 ^ 2 + Int.natAbs ((886 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 886 ^ 2 + Int.natAbs ((886 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 783226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (886 ^ 2 + Int.natAbs ((886 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 886 ^ 2 + Int.natAbs ((886 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 312937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (886 ^ 2 + Int.natAbs ((886 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 886 ^ 2 + Int.natAbs ((886 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 120089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_887 (h3 : 3 < 887) : ∃ p : ℕ, IsLeastPrimeSumSq 887 p ∧ p < 887 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (887 ^ 2 + Int.natAbs ((887 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 887 ^ 2 + Int.natAbs ((887 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 784997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (887 ^ 2 + Int.natAbs ((887 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 887 ^ 2 + Int.natAbs ((887 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 313645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (887 ^ 2 + Int.natAbs ((887 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 887 ^ 2 + Int.natAbs ((887 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 120361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_888 (h3 : 3 < 888) : ∃ p : ℕ, IsLeastPrimeSumSq 888 p ∧ p < 888 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (888 ^ 2 + Int.natAbs ((888 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 888 ^ 2 + Int.natAbs ((888 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 786770 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (888 ^ 2 + Int.natAbs ((888 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 888 ^ 2 + Int.natAbs ((888 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 523923 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (888 ^ 2 + Int.natAbs ((888 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 888 ^ 2 + Int.natAbs ((888 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 92249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (888 ^ 2 + Int.natAbs ((888 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 888 ^ 2 + Int.natAbs ((888 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 312941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (888 ^ 2 + Int.natAbs ((888 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 888 ^ 2 + Int.natAbs ((888 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 119821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_889 (h3 : 3 < 889) : ∃ p : ℕ, IsLeastPrimeSumSq 889 p ∧ p < 889 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (889 ^ 2 + Int.natAbs ((889 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 889 ^ 2 + Int.natAbs ((889 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 788545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (889 ^ 2 + Int.natAbs ((889 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 889 ^ 2 + Int.natAbs ((889 : ℤ) - (3 : ℤ)) ^ 2 = 757 * 2081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_890 (h3 : 3 < 890) : ∃ p : ℕ, IsLeastPrimeSumSq 890 p ∧ p < 890 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (890 ^ 2 + Int.natAbs ((890 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 890 ^ 2 + Int.natAbs ((890 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 790322 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (890 ^ 2 + Int.natAbs ((890 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 890 ^ 2 + Int.natAbs ((890 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 38509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (890 ^ 2 + Int.natAbs ((890 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 890 ^ 2 + Int.natAbs ((890 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 315065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_891 (h3 : 3 < 891) : ∃ p : ℕ, IsLeastPrimeSumSq 891 p ∧ p < 891 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (891 ^ 2 + Int.natAbs ((891 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 891 ^ 2 + Int.natAbs ((891 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 792101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (891 ^ 2 + Int.natAbs ((891 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 891 ^ 2 + Int.natAbs ((891 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 527475 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_892 (h3 : 3 < 892) : ∃ p : ℕ, IsLeastPrimeSumSq 892 p ∧ p < 892 := by
  refine ⟨79, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 793882 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 317197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (5 : ℤ)) ^ 2 = 601 * 2633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 121453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 314365 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 313661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (17 : ℤ)) ^ 2 = 37 * 42197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 53717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 310165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (29 : ℤ)) ^ 2 = 61 * 25253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 307397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (37 : ℤ)) ^ 2 = 373 * 4093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 303973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 303293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (47 : ℤ)) ^ 2 = 61 * 24749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 299917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (59 : ℤ)) ^ 2 = 13 * 114581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (61 : ℤ)) ^ 2 = 5 * 297245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (67 : ℤ)) ^ 2 = 1069 * 1381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (71 : ℤ)) ^ 2 = 5 * 293941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (892 ^ 2 + Int.natAbs ((892 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 892 ^ 2 + Int.natAbs ((892 : ℤ) - (73 : ℤ)) ^ 2 = 5 * 293285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_893 (h3 : 3 < 893) : ∃ p : ℕ, IsLeastPrimeSumSq 893 p ∧ p < 893 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (893 ^ 2 + Int.natAbs ((893 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 893 ^ 2 + Int.natAbs ((893 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 795665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (893 ^ 2 + Int.natAbs ((893 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 893 ^ 2 + Int.natAbs ((893 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 122273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_894 (h3 : 3 < 894) : ∃ p : ℕ, IsLeastPrimeSumSq 894 p ∧ p < 894 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (894 ^ 2 + Int.natAbs ((894 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 894 ^ 2 + Int.natAbs ((894 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 797450 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (894 ^ 2 + Int.natAbs ((894 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 894 ^ 2 + Int.natAbs ((894 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 531039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (894 ^ 2 + Int.natAbs ((894 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 894 ^ 2 + Int.natAbs ((894 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 42961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (894 ^ 2 + Int.natAbs ((894 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 894 ^ 2 + Int.natAbs ((894 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 317201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (894 ^ 2 + Int.natAbs ((894 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 894 ^ 2 + Int.natAbs ((894 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 315785 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_895 (h3 : 3 < 895) : ∃ p : ℕ, IsLeastPrimeSumSq 895 p ∧ p < 895 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (895 ^ 2 + Int.natAbs ((895 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 895 ^ 2 + Int.natAbs ((895 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 799237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (895 ^ 2 + Int.natAbs ((895 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 895 ^ 2 + Int.natAbs ((895 : ℤ) - (3 : ℤ)) ^ 2 = 193 * 8273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (895 ^ 2 + Int.natAbs ((895 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 895 ^ 2 + Int.natAbs ((895 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 318625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_896 (h3 : 3 < 896) : ∃ p : ℕ, IsLeastPrimeSumSq 896 p ∧ p < 896 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (896 ^ 2 + Int.natAbs ((896 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 896 ^ 2 + Int.natAbs ((896 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 801026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (896 ^ 2 + Int.natAbs ((896 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 896 ^ 2 + Int.natAbs ((896 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 320053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_897 (h3 : 3 < 897) : ∃ p : ℕ, IsLeastPrimeSumSq 897 p ∧ p < 897 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (897 ^ 2 + Int.natAbs ((897 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 897 ^ 2 + Int.natAbs ((897 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 802817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (897 ^ 2 + Int.natAbs ((897 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 897 ^ 2 + Int.natAbs ((897 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 534615 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_898 (h3 : 3 < 898) : ∃ p : ℕ, IsLeastPrimeSumSq 898 p ∧ p < 898 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (898 ^ 2 + Int.natAbs ((898 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 898 ^ 2 + Int.natAbs ((898 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 804610 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (898 ^ 2 + Int.natAbs ((898 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 898 ^ 2 + Int.natAbs ((898 : ℤ) - (3 : ℤ)) ^ 2 = 89 * 18061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_899 (h3 : 3 < 899) : ∃ p : ℕ, IsLeastPrimeSumSq 899 p ∧ p < 899 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (899 ^ 2 + Int.natAbs ((899 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 899 ^ 2 + Int.natAbs ((899 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 806405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (899 ^ 2 + Int.natAbs ((899 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 899 ^ 2 + Int.natAbs ((899 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 43541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (899 ^ 2 + Int.natAbs ((899 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 899 ^ 2 + Int.natAbs ((899 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 123649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (899 ^ 2 + Int.natAbs ((899 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 899 ^ 2 + Int.natAbs ((899 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 320773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (899 ^ 2 + Int.natAbs ((899 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 899 ^ 2 + Int.natAbs ((899 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 319349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_900 (h3 : 3 < 900) : ∃ p : ℕ, IsLeastPrimeSumSq 900 p ∧ p < 900 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (900 ^ 2 + Int.natAbs ((900 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 900 ^ 2 + Int.natAbs ((900 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 808202 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (900 ^ 2 + Int.natAbs ((900 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 900 ^ 2 + Int.natAbs ((900 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 538203 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (900 ^ 2 + Int.natAbs ((900 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 900 ^ 2 + Int.natAbs ((900 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 322205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_901 (h3 : 3 < 901) : ∃ p : ℕ, IsLeastPrimeSumSq 901 p ∧ p < 901 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 810001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 323641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (5 : ℤ)) ^ 2 = 109 * 14813 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 55553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 123377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 320069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 93721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 317945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 316537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 314437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (31 : ℤ)) ^ 2 = 41 * 38261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (37 : ℤ)) ^ 2 = 13 * 119869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (41 : ℤ)) ^ 2 = 281 * 5521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (901 ^ 2 + Int.natAbs ((901 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 901 ^ 2 + Int.natAbs ((901 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 309593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_902 (h3 : 3 < 902) : ∃ p : ℕ, IsLeastPrimeSumSq 902 p ∧ p < 902 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (902 ^ 2 + Int.natAbs ((902 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 902 ^ 2 + Int.natAbs ((902 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 811802 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (902 ^ 2 + Int.natAbs ((902 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 902 ^ 2 + Int.natAbs ((902 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 324361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (902 ^ 2 + Int.natAbs ((902 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 902 ^ 2 + Int.natAbs ((902 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 95189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_903 (h3 : 3 < 903) : ∃ p : ℕ, IsLeastPrimeSumSq 903 p ∧ p < 903 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (903 ^ 2 + Int.natAbs ((903 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 903 ^ 2 + Int.natAbs ((903 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 813605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (903 ^ 2 + Int.natAbs ((903 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 903 ^ 2 + Int.natAbs ((903 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 541803 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (903 ^ 2 + Int.natAbs ((903 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 903 ^ 2 + Int.natAbs ((903 : ℤ) - (5 : ℤ)) ^ 2 = 1013 * 1601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (903 ^ 2 + Int.natAbs ((903 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 903 ^ 2 + Int.natAbs ((903 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 323645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (903 ^ 2 + Int.natAbs ((903 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 903 ^ 2 + Int.natAbs ((903 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 94769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_904 (h3 : 3 < 904) : ∃ p : ℕ, IsLeastPrimeSumSq 904 p ∧ p < 904 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (904 ^ 2 + Int.natAbs ((904 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 904 ^ 2 + Int.natAbs ((904 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 815410 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (904 ^ 2 + Int.natAbs ((904 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 904 ^ 2 + Int.natAbs ((904 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 125309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_905 (h3 : 3 < 905) : ∃ p : ℕ, IsLeastPrimeSumSq 905 p ∧ p < 905 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (905 ^ 2 + Int.natAbs ((905 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 905 ^ 2 + Int.natAbs ((905 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 817217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (905 ^ 2 + Int.natAbs ((905 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 905 ^ 2 + Int.natAbs ((905 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 96037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (905 ^ 2 + Int.natAbs ((905 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 905 ^ 2 + Int.natAbs ((905 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 325805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (905 ^ 2 + Int.natAbs ((905 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 905 ^ 2 + Int.natAbs ((905 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 125033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_906 (h3 : 3 < 906) : ∃ p : ℕ, IsLeastPrimeSumSq 906 p ∧ p < 906 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (906 ^ 2 + Int.natAbs ((906 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 906 ^ 2 + Int.natAbs ((906 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 819026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (906 ^ 2 + Int.natAbs ((906 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 906 ^ 2 + Int.natAbs ((906 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 545415 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_907 (h3 : 3 < 907) : ∃ p : ℕ, IsLeastPrimeSumSq 907 p ∧ p < 907 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (907 ^ 2 + Int.natAbs ((907 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 907 ^ 2 + Int.natAbs ((907 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 820837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (907 ^ 2 + Int.natAbs ((907 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 907 ^ 2 + Int.natAbs ((907 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 327973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (907 ^ 2 + Int.natAbs ((907 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 907 ^ 2 + Int.natAbs ((907 : ℤ) - (5 : ℤ)) ^ 2 = 821 * 1993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_908 (h3 : 3 < 908) : ∃ p : ℕ, IsLeastPrimeSumSq 908 p ∧ p < 908 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (908 ^ 2 + Int.natAbs ((908 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 908 ^ 2 + Int.natAbs ((908 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 822650 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (908 ^ 2 + Int.natAbs ((908 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 908 ^ 2 + Int.natAbs ((908 : ℤ) - (3 : ℤ)) ^ 2 = 1061 * 1549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (908 ^ 2 + Int.natAbs ((908 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 908 ^ 2 + Int.natAbs ((908 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 30941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (908 ^ 2 + Int.natAbs ((908 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 908 ^ 2 + Int.natAbs ((908 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 327253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (908 ^ 2 + Int.natAbs ((908 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 908 ^ 2 + Int.natAbs ((908 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 44029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (908 ^ 2 + Int.natAbs ((908 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 908 ^ 2 + Int.natAbs ((908 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 95617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (908 ^ 2 + Int.natAbs ((908 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 908 ^ 2 + Int.natAbs ((908 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 323669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (908 ^ 2 + Int.natAbs ((908 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 908 ^ 2 + Int.natAbs ((908 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 322957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (908 ^ 2 + Int.natAbs ((908 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 908 ^ 2 + Int.natAbs ((908 : ℤ) - (23 : ℤ)) ^ 2 = 173 * 9293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (908 ^ 2 + Int.natAbs ((908 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 908 ^ 2 + Int.natAbs ((908 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 319421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_909 (h3 : 3 < 909) : ∃ p : ℕ, IsLeastPrimeSumSq 909 p ∧ p < 909 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (909 ^ 2 + Int.natAbs ((909 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 909 ^ 2 + Int.natAbs ((909 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 824465 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (909 ^ 2 + Int.natAbs ((909 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 909 ^ 2 + Int.natAbs ((909 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 549039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_910 (h3 : 3 < 910) : ∃ p : ℕ, IsLeastPrimeSumSq 910 p ∧ p < 910 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (910 ^ 2 + Int.natAbs ((910 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 910 ^ 2 + Int.natAbs ((910 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 826282 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (910 ^ 2 + Int.natAbs ((910 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 910 ^ 2 + Int.natAbs ((910 : ℤ) - (3 : ℤ)) ^ 2 = 73 * 22613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (910 ^ 2 + Int.natAbs ((910 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 910 ^ 2 + Int.natAbs ((910 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 329425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (910 ^ 2 + Int.natAbs ((910 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 910 ^ 2 + Int.natAbs ((910 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 234787 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (910 ^ 2 + Int.natAbs ((910 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 910 ^ 2 + Int.natAbs ((910 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 96253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (910 ^ 2 + Int.natAbs ((910 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 910 ^ 2 + Int.natAbs ((910 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 125593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (910 ^ 2 + Int.natAbs ((910 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 910 ^ 2 + Int.natAbs ((910 : ℤ) - (17 : ℤ)) ^ 2 = 457 * 3557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (910 ^ 2 + Int.natAbs ((910 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 910 ^ 2 + Int.natAbs ((910 : ℤ) - (19 : ℤ)) ^ 2 = 337 * 4813 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (910 ^ 2 + Int.natAbs ((910 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 910 ^ 2 + Int.natAbs ((910 : ℤ) - (23 : ℤ)) ^ 2 = 653 * 2473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (910 ^ 2 + Int.natAbs ((910 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 910 ^ 2 + Int.natAbs ((910 : ℤ) - (29 : ℤ)) ^ 2 = 113 * 14197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_911 (h3 : 3 < 911) : ∃ p : ℕ, IsLeastPrimeSumSq 911 p ∧ p < 911 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (911 ^ 2 + Int.natAbs ((911 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 911 ^ 2 + Int.natAbs ((911 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 828101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (911 ^ 2 + Int.natAbs ((911 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 911 ^ 2 + Int.natAbs ((911 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 330877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_912 (h3 : 3 < 912) : ∃ p : ℕ, IsLeastPrimeSumSq 912 p ∧ p < 912 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (912 ^ 2 + Int.natAbs ((912 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 912 ^ 2 + Int.natAbs ((912 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 829922 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (912 ^ 2 + Int.natAbs ((912 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 912 ^ 2 + Int.natAbs ((912 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 552675 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (912 ^ 2 + Int.natAbs ((912 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 912 ^ 2 + Int.natAbs ((912 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 127261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_913 (h3 : 3 < 913) : ∃ p : ℕ, IsLeastPrimeSumSq 913 p ∧ p < 913 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (913 ^ 2 + Int.natAbs ((913 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 913 ^ 2 + Int.natAbs ((913 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 831745 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_914 (h3 : 3 < 914) : ∃ p : ℕ, IsLeastPrimeSumSq 914 p ∧ p < 914 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (914 ^ 2 + Int.natAbs ((914 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 914 ^ 2 + Int.natAbs ((914 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 833570 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_915 (h3 : 3 < 915) : ∃ p : ℕ, IsLeastPrimeSumSq 915 p ∧ p < 915 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (915 ^ 2 + Int.natAbs ((915 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 915 ^ 2 + Int.natAbs ((915 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 835397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (915 ^ 2 + Int.natAbs ((915 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 915 ^ 2 + Int.natAbs ((915 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 556323 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (915 ^ 2 + Int.natAbs ((915 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 915 ^ 2 + Int.natAbs ((915 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 333065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (915 ^ 2 + Int.natAbs ((915 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 915 ^ 2 + Int.natAbs ((915 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 40529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_916 (h3 : 3 < 916) : ∃ p : ℕ, IsLeastPrimeSumSq 916 p ∧ p < 916 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (916 ^ 2 + Int.natAbs ((916 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 916 ^ 2 + Int.natAbs ((916 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 837226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (916 ^ 2 + Int.natAbs ((916 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 916 ^ 2 + Int.natAbs ((916 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 334525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (916 ^ 2 + Int.natAbs ((916 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 916 ^ 2 + Int.natAbs ((916 : ℤ) - (5 : ℤ)) ^ 2 = 601 * 2777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (916 ^ 2 + Int.natAbs ((916 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 916 ^ 2 + Int.natAbs ((916 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 97961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (916 ^ 2 + Int.natAbs ((916 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 916 ^ 2 + Int.natAbs ((916 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 44813 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (916 ^ 2 + Int.natAbs ((916 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 916 ^ 2 + Int.natAbs ((916 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 330893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (916 ^ 2 + Int.natAbs ((916 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 916 ^ 2 + Int.natAbs ((916 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 40177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (916 ^ 2 + Int.natAbs ((916 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 916 ^ 2 + Int.natAbs ((916 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 328733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (916 ^ 2 + Int.natAbs ((916 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 916 ^ 2 + Int.natAbs ((916 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 327301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (916 ^ 2 + Int.natAbs ((916 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 916 ^ 2 + Int.natAbs ((916 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 325165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (916 ^ 2 + Int.natAbs ((916 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 916 ^ 2 + Int.natAbs ((916 : ℤ) - (31 : ℤ)) ^ 2 = 157 * 10333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_917 (h3 : 3 < 917) : ∃ p : ℕ, IsLeastPrimeSumSq 917 p ∧ p < 917 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (917 ^ 2 + Int.natAbs ((917 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 917 ^ 2 + Int.natAbs ((917 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 839057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (917 ^ 2 + Int.natAbs ((917 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 917 ^ 2 + Int.natAbs ((917 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 335257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (917 ^ 2 + Int.natAbs ((917 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 917 ^ 2 + Int.natAbs ((917 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 57677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (917 ^ 2 + Int.natAbs ((917 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 917 ^ 2 + Int.natAbs ((917 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 238427 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (917 ^ 2 + Int.natAbs ((917 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 917 ^ 2 + Int.natAbs ((917 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 332345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (917 ^ 2 + Int.natAbs ((917 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 917 ^ 2 + Int.natAbs ((917 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 331621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_918 (h3 : 3 < 918) : ∃ p : ℕ, IsLeastPrimeSumSq 918 p ∧ p < 918 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (918 ^ 2 + Int.natAbs ((918 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 918 ^ 2 + Int.natAbs ((918 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 840890 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (918 ^ 2 + Int.natAbs ((918 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 918 ^ 2 + Int.natAbs ((918 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 559983 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (918 ^ 2 + Int.natAbs ((918 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 918 ^ 2 + Int.natAbs ((918 : ℤ) - (5 : ℤ)) ^ 2 = 937 * 1789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (918 ^ 2 + Int.natAbs ((918 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 918 ^ 2 + Int.natAbs ((918 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 334529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (918 ^ 2 + Int.natAbs ((918 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 918 ^ 2 + Int.natAbs ((918 : ℤ) - (11 : ℤ)) ^ 2 = 149 * 11177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (918 ^ 2 + Int.natAbs ((918 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 918 ^ 2 + Int.natAbs ((918 : ℤ) - (13 : ℤ)) ^ 2 = 449 * 3701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (918 ^ 2 + Int.natAbs ((918 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 918 ^ 2 + Int.natAbs ((918 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 330905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (918 ^ 2 + Int.natAbs ((918 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 918 ^ 2 + Int.natAbs ((918 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 330185 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (918 ^ 2 + Int.natAbs ((918 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 918 ^ 2 + Int.natAbs ((918 : ℤ) - (23 : ℤ)) ^ 2 = 29 * 56681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (918 ^ 2 + Int.natAbs ((918 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 918 ^ 2 + Int.natAbs ((918 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 326609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (918 ^ 2 + Int.natAbs ((918 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 918 ^ 2 + Int.natAbs ((918 : ℤ) - (31 : ℤ)) ^ 2 = 61 * 26713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (918 ^ 2 + Int.natAbs ((918 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 918 ^ 2 + Int.natAbs ((918 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 323777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_919 (h3 : 3 < 919) : ∃ p : ℕ, IsLeastPrimeSumSq 919 p ∧ p < 919 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (919 ^ 2 + Int.natAbs ((919 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 919 ^ 2 + Int.natAbs ((919 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 842725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (919 ^ 2 + Int.natAbs ((919 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 919 ^ 2 + Int.natAbs ((919 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 129509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (919 ^ 2 + Int.natAbs ((919 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 919 ^ 2 + Int.natAbs ((919 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 98821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (919 ^ 2 + Int.natAbs ((919 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 919 ^ 2 + Int.natAbs ((919 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 335261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (919 ^ 2 + Int.natAbs ((919 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 919 ^ 2 + Int.natAbs ((919 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 333805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (919 ^ 2 + Int.natAbs ((919 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 919 ^ 2 + Int.natAbs ((919 : ℤ) - (13 : ℤ)) ^ 2 = 193 * 8629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (919 ^ 2 + Int.natAbs ((919 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 919 ^ 2 + Int.natAbs ((919 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 331633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_920 (h3 : 3 < 920) : ∃ p : ℕ, IsLeastPrimeSumSq 920 p ∧ p < 920 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (920 ^ 2 + Int.natAbs ((920 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 920 ^ 2 + Int.natAbs ((920 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 844562 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_921 (h3 : 3 < 921) : ∃ p : ℕ, IsLeastPrimeSumSq 921 p ∧ p < 921 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (921 ^ 2 + Int.natAbs ((921 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 921 ^ 2 + Int.natAbs ((921 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 846401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (921 ^ 2 + Int.natAbs ((921 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 921 ^ 2 + Int.natAbs ((921 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 563655 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_922 (h3 : 3 < 922) : ∃ p : ℕ, IsLeastPrimeSumSq 922 p ∧ p < 922 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (922 ^ 2 + Int.natAbs ((922 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 922 ^ 2 + Int.natAbs ((922 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 848242 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (922 ^ 2 + Int.natAbs ((922 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 922 ^ 2 + Int.natAbs ((922 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 338929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (922 ^ 2 + Int.natAbs ((922 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 922 ^ 2 + Int.natAbs ((922 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 99469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (922 ^ 2 + Int.natAbs ((922 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 922 ^ 2 + Int.natAbs ((922 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 129793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (922 ^ 2 + Int.natAbs ((922 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 922 ^ 2 + Int.natAbs ((922 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 336001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (922 ^ 2 + Int.natAbs ((922 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 922 ^ 2 + Int.natAbs ((922 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 335273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (922 ^ 2 + Int.natAbs ((922 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 922 ^ 2 + Int.natAbs ((922 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 128393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_923 (h3 : 3 < 923) : ∃ p : ℕ, IsLeastPrimeSumSq 923 p ∧ p < 923 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (923 ^ 2 + Int.natAbs ((923 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 923 ^ 2 + Int.natAbs ((923 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 850085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (923 ^ 2 + Int.natAbs ((923 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 923 ^ 2 + Int.natAbs ((923 : ℤ) - (3 : ℤ)) ^ 2 = 109 * 15581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (923 ^ 2 + Int.natAbs ((923 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 923 ^ 2 + Int.natAbs ((923 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 41333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (923 ^ 2 + Int.natAbs ((923 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 923 ^ 2 + Int.natAbs ((923 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 338197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_924 (h3 : 3 < 924) : ∃ p : ℕ, IsLeastPrimeSumSq 924 p ∧ p < 924 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (924 ^ 2 + Int.natAbs ((924 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 924 ^ 2 + Int.natAbs ((924 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 851930 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (924 ^ 2 + Int.natAbs ((924 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 924 ^ 2 + Int.natAbs ((924 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 567339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (924 ^ 2 + Int.natAbs ((924 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 924 ^ 2 + Int.natAbs ((924 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 45901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (924 ^ 2 + Int.natAbs ((924 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 924 ^ 2 + Int.natAbs ((924 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 338933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (924 ^ 2 + Int.natAbs ((924 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 924 ^ 2 + Int.natAbs ((924 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 337469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (924 ^ 2 + Int.natAbs ((924 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 924 ^ 2 + Int.natAbs ((924 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 99041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (924 ^ 2 + Int.natAbs ((924 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 924 ^ 2 + Int.natAbs ((924 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 335285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (924 ^ 2 + Int.natAbs ((924 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 924 ^ 2 + Int.natAbs ((924 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 128677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_925 (h3 : 3 < 925) : ∃ p : ℕ, IsLeastPrimeSumSq 925 p ∧ p < 925 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (925 ^ 2 + Int.natAbs ((925 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 925 ^ 2 + Int.natAbs ((925 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 853777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (925 ^ 2 + Int.natAbs ((925 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 925 ^ 2 + Int.natAbs ((925 : ℤ) - (3 : ℤ)) ^ 2 = 257 * 6637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (925 ^ 2 + Int.natAbs ((925 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 925 ^ 2 + Int.natAbs ((925 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 340405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_926 (h3 : 3 < 926) : ∃ p : ℕ, IsLeastPrimeSumSq 926 p ∧ p < 926 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (926 ^ 2 + Int.natAbs ((926 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 926 ^ 2 + Int.natAbs ((926 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 855626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (926 ^ 2 + Int.natAbs ((926 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 926 ^ 2 + Int.natAbs ((926 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 341881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (926 ^ 2 + Int.natAbs ((926 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 926 ^ 2 + Int.natAbs ((926 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 131209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (926 ^ 2 + Int.natAbs ((926 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 926 ^ 2 + Int.natAbs ((926 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 46001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_927 (h3 : 3 < 927) : ∃ p : ℕ, IsLeastPrimeSumSq 927 p ∧ p < 927 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 857477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 571035 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 41693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 100337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 339677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 338945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (17 : ℤ)) ^ 2 = 109 * 15481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (19 : ℤ)) ^ 2 = 617 * 2729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 335309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (29 : ℤ)) ^ 2 = 113 * 14741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 332429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (37 : ℤ)) ^ 2 = 13 * 127033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 328865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (927 ^ 2 + Int.natAbs ((927 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 927 ^ 2 + Int.natAbs ((927 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 328157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_928 (h3 : 3 < 928) : ∃ p : ℕ, IsLeastPrimeSumSq 928 p ∧ p < 928 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (928 ^ 2 + Int.natAbs ((928 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 928 ^ 2 + Int.natAbs ((928 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 859330 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (928 ^ 2 + Int.natAbs ((928 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 928 ^ 2 + Int.natAbs ((928 : ℤ) - (3 : ℤ)) ^ 2 = 113 * 15193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (928 ^ 2 + Int.natAbs ((928 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 928 ^ 2 + Int.natAbs ((928 : ℤ) - (5 : ℤ)) ^ 2 = 577 * 2969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (928 ^ 2 + Int.natAbs ((928 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 928 ^ 2 + Int.natAbs ((928 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 341885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (928 ^ 2 + Int.natAbs ((928 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 928 ^ 2 + Int.natAbs ((928 : ℤ) - (11 : ℤ)) ^ 2 = 349 * 4877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_929 (h3 : 3 < 929) : ∃ p : ℕ, IsLeastPrimeSumSq 929 p ∧ p < 929 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (929 ^ 2 + Int.natAbs ((929 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 929 ^ 2 + Int.natAbs ((929 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 861185 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_930 (h3 : 3 < 930) : ∃ p : ℕ, IsLeastPrimeSumSq 930 p ∧ p < 930 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (930 ^ 2 + Int.natAbs ((930 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 930 ^ 2 + Int.natAbs ((930 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 863042 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (930 ^ 2 + Int.natAbs ((930 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 930 ^ 2 + Int.natAbs ((930 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 574743 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (930 ^ 2 + Int.natAbs ((930 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 930 ^ 2 + Int.natAbs ((930 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 344105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (930 ^ 2 + Int.natAbs ((930 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 930 ^ 2 + Int.natAbs ((930 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 59201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (930 ^ 2 + Int.natAbs ((930 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 930 ^ 2 + Int.natAbs ((930 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 131497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (930 ^ 2 + Int.natAbs ((930 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 930 ^ 2 + Int.natAbs ((930 : ℤ) - (13 : ℤ)) ^ 2 = 101 * 16889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_931 (h3 : 3 < 931) : ∃ p : ℕ, IsLeastPrimeSumSq 931 p ∧ p < 931 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (931 ^ 2 + Int.natAbs ((931 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 931 ^ 2 + Int.natAbs ((931 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 864901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (931 ^ 2 + Int.natAbs ((931 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 931 ^ 2 + Int.natAbs ((931 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 345589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (931 ^ 2 + Int.natAbs ((931 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 931 ^ 2 + Int.natAbs ((931 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 46601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (931 ^ 2 + Int.natAbs ((931 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 931 ^ 2 + Int.natAbs ((931 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 245791 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (931 ^ 2 + Int.natAbs ((931 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 931 ^ 2 + Int.natAbs ((931 : ℤ) - (11 : ℤ)) ^ 2 = 89 * 19249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (931 ^ 2 + Int.natAbs ((931 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 931 ^ 2 + Int.natAbs ((931 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 341897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (931 ^ 2 + Int.natAbs ((931 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 931 ^ 2 + Int.natAbs ((931 : ℤ) - (17 : ℤ)) ^ 2 = 229 * 7433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (931 ^ 2 + Int.natAbs ((931 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 931 ^ 2 + Int.natAbs ((931 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 339701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (931 ^ 2 + Int.natAbs ((931 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 931 ^ 2 + Int.natAbs ((931 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 338245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (931 ^ 2 + Int.natAbs ((931 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 931 ^ 2 + Int.natAbs ((931 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 336073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (931 ^ 2 + Int.natAbs ((931 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 931 ^ 2 + Int.natAbs ((931 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 98633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_932 (h3 : 3 < 932) : ∃ p : ℕ, IsLeastPrimeSumSq 932 p ∧ p < 932 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (932 ^ 2 + Int.natAbs ((932 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 932 ^ 2 + Int.natAbs ((932 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 866762 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (932 ^ 2 + Int.natAbs ((932 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 932 ^ 2 + Int.natAbs ((932 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 346333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (932 ^ 2 + Int.natAbs ((932 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 932 ^ 2 + Int.natAbs ((932 : ℤ) - (5 : ℤ)) ^ 2 = 149 * 11597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (932 ^ 2 + Int.natAbs ((932 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 932 ^ 2 + Int.natAbs ((932 : ℤ) - (7 : ℤ)) ^ 2 = 53 * 32533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (932 ^ 2 + Int.natAbs ((932 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 932 ^ 2 + Int.natAbs ((932 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 343373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (932 ^ 2 + Int.natAbs ((932 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 932 ^ 2 + Int.natAbs ((932 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 342637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_933 (h3 : 3 < 933) : ∃ p : ℕ, IsLeastPrimeSumSq 933 p ∧ p < 933 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (933 ^ 2 + Int.natAbs ((933 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 933 ^ 2 + Int.natAbs ((933 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 868625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (933 ^ 2 + Int.natAbs ((933 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 933 ^ 2 + Int.natAbs ((933 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 578463 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (933 ^ 2 + Int.natAbs ((933 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 933 ^ 2 + Int.natAbs ((933 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 19457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (933 ^ 2 + Int.natAbs ((933 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 933 ^ 2 + Int.natAbs ((933 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 345593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (933 ^ 2 + Int.natAbs ((933 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 933 ^ 2 + Int.natAbs ((933 : ℤ) - (11 : ℤ)) ^ 2 = 557 * 3089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_934 (h3 : 3 < 934) : ∃ p : ℕ, IsLeastPrimeSumSq 934 p ∧ p < 934 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (934 ^ 2 + Int.natAbs ((934 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 934 ^ 2 + Int.natAbs ((934 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 870490 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (934 ^ 2 + Int.natAbs ((934 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 934 ^ 2 + Int.natAbs ((934 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 102301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_935 (h3 : 3 < 935) : ∃ p : ℕ, IsLeastPrimeSumSq 935 p ∧ p < 935 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (935 ^ 2 + Int.natAbs ((935 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 935 ^ 2 + Int.natAbs ((935 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 872357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (935 ^ 2 + Int.natAbs ((935 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 935 ^ 2 + Int.natAbs ((935 : ℤ) - (3 : ℤ)) ^ 2 = 181 * 9629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (935 ^ 2 + Int.natAbs ((935 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 935 ^ 2 + Int.natAbs ((935 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 347825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (935 ^ 2 + Int.natAbs ((935 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 935 ^ 2 + Int.natAbs ((935 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 133493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (935 ^ 2 + Int.natAbs ((935 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 935 ^ 2 + Int.natAbs ((935 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 157091 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_936 (h3 : 3 < 936) : ∃ p : ℕ, IsLeastPrimeSumSq 936 p ∧ p < 936 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (936 ^ 2 + Int.natAbs ((936 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 936 ^ 2 + Int.natAbs ((936 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 874226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (936 ^ 2 + Int.natAbs ((936 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 936 ^ 2 + Int.natAbs ((936 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 582195 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (936 ^ 2 + Int.natAbs ((936 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 936 ^ 2 + Int.natAbs ((936 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 102521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (936 ^ 2 + Int.natAbs ((936 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 936 ^ 2 + Int.natAbs ((936 : ℤ) - (7 : ℤ)) ^ 2 = 401 * 4337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_937 (h3 : 3 < 937) : ∃ p : ℕ, IsLeastPrimeSumSq 937 p ∧ p < 937 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (937 ^ 2 + Int.natAbs ((937 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 937 ^ 2 + Int.natAbs ((937 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 876097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (937 ^ 2 + Int.natAbs ((937 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 937 ^ 2 + Int.natAbs ((937 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 350065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (937 ^ 2 + Int.natAbs ((937 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 937 ^ 2 + Int.natAbs ((937 : ℤ) - (5 : ℤ)) ^ 2 = 101 * 17293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (937 ^ 2 + Int.natAbs ((937 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 937 ^ 2 + Int.natAbs ((937 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 42509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (937 ^ 2 + Int.natAbs ((937 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 937 ^ 2 + Int.natAbs ((937 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 347089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (937 ^ 2 + Int.natAbs ((937 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 937 ^ 2 + Int.natAbs ((937 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 346349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (937 ^ 2 + Int.natAbs ((937 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 937 ^ 2 + Int.natAbs ((937 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 59461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (937 ^ 2 + Int.natAbs ((937 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 937 ^ 2 + Int.natAbs ((937 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 132361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (937 ^ 2 + Int.natAbs ((937 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 937 ^ 2 + Int.natAbs ((937 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 342673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (937 ^ 2 + Int.natAbs ((937 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 937 ^ 2 + Int.natAbs ((937 : ℤ) - (29 : ℤ)) ^ 2 = 73 * 23321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (937 ^ 2 + Int.natAbs ((937 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 937 ^ 2 + Int.natAbs ((937 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 339761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_938 (h3 : 3 < 938) : ∃ p : ℕ, IsLeastPrimeSumSq 938 p ∧ p < 938 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (938 ^ 2 + Int.natAbs ((938 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 938 ^ 2 + Int.natAbs ((938 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 877970 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (938 ^ 2 + Int.natAbs ((938 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 938 ^ 2 + Int.natAbs ((938 : ℤ) - (3 : ℤ)) ^ 2 = 733 * 2393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (938 ^ 2 + Int.natAbs ((938 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 938 ^ 2 + Int.natAbs ((938 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 134641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (938 ^ 2 + Int.natAbs ((938 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 938 ^ 2 + Int.natAbs ((938 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 349321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_939 (h3 : 3 < 939) : ∃ p : ℕ, IsLeastPrimeSumSq 939 p ∧ p < 939 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (939 ^ 2 + Int.natAbs ((939 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 939 ^ 2 + Int.natAbs ((939 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 879845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (939 ^ 2 + Int.natAbs ((939 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 939 ^ 2 + Int.natAbs ((939 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 585939 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (939 ^ 2 + Int.natAbs ((939 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 939 ^ 2 + Int.natAbs ((939 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 134929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (939 ^ 2 + Int.natAbs ((939 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 939 ^ 2 + Int.natAbs ((939 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 350069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (939 ^ 2 + Int.natAbs ((939 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 939 ^ 2 + Int.natAbs ((939 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 348581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_940 (h3 : 3 < 940) : ∃ p : ℕ, IsLeastPrimeSumSq 940 p ∧ p < 940 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (940 ^ 2 + Int.natAbs ((940 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 940 ^ 2 + Int.natAbs ((940 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 881722 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (940 ^ 2 + Int.natAbs ((940 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 940 ^ 2 + Int.natAbs ((940 : ℤ) - (3 : ℤ)) ^ 2 = 317 * 5557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (940 ^ 2 + Int.natAbs ((940 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 940 ^ 2 + Int.natAbs ((940 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 351565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (940 ^ 2 + Int.natAbs ((940 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 940 ^ 2 + Int.natAbs ((940 : ℤ) - (7 : ℤ)) ^ 2 = 769 * 2281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (940 ^ 2 + Int.natAbs ((940 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 940 ^ 2 + Int.natAbs ((940 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 134357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (940 ^ 2 + Int.natAbs ((940 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 940 ^ 2 + Int.natAbs ((940 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 60101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_941 (h3 : 3 < 941) : ∃ p : ℕ, IsLeastPrimeSumSq 941 p ∧ p < 941 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (941 ^ 2 + Int.natAbs ((941 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 941 ^ 2 + Int.natAbs ((941 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 883601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (941 ^ 2 + Int.natAbs ((941 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 941 ^ 2 + Int.natAbs ((941 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 353065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (941 ^ 2 + Int.natAbs ((941 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 941 ^ 2 + Int.natAbs ((941 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 19793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (941 ^ 2 + Int.natAbs ((941 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 941 ^ 2 + Int.natAbs ((941 : ℤ) - (7 : ℤ)) ^ 2 = 61 * 28817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_942 (h3 : 3 < 942) : ∃ p : ℕ, IsLeastPrimeSumSq 942 p ∧ p < 942 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (942 ^ 2 + Int.natAbs ((942 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 942 ^ 2 + Int.natAbs ((942 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 885482 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (942 ^ 2 + Int.natAbs ((942 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 942 ^ 2 + Int.natAbs ((942 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 589695 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (942 ^ 2 + Int.natAbs ((942 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 942 ^ 2 + Int.natAbs ((942 : ℤ) - (5 : ℤ)) ^ 2 = 257 * 6869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (942 ^ 2 + Int.natAbs ((942 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 942 ^ 2 + Int.natAbs ((942 : ℤ) - (7 : ℤ)) ^ 2 = 281 * 6269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (942 ^ 2 + Int.natAbs ((942 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 942 ^ 2 + Int.natAbs ((942 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 350825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (942 ^ 2 + Int.natAbs ((942 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 942 ^ 2 + Int.natAbs ((942 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 350081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_943 (h3 : 3 < 943) : ∃ p : ℕ, IsLeastPrimeSumSq 943 p ∧ p < 943 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (943 ^ 2 + Int.natAbs ((943 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 943 ^ 2 + Int.natAbs ((943 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 887365 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (943 ^ 2 + Int.natAbs ((943 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 943 ^ 2 + Int.natAbs ((943 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 136373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_944 (h3 : 3 < 944) : ∃ p : ℕ, IsLeastPrimeSumSq 944 p ∧ p < 944 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (944 ^ 2 + Int.natAbs ((944 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 944 ^ 2 + Int.natAbs ((944 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 889250 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_945 (h3 : 3 < 945) : ∃ p : ℕ, IsLeastPrimeSumSq 945 p ∧ p < 945 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (945 ^ 2 + Int.natAbs ((945 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 945 ^ 2 + Int.natAbs ((945 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 891137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (945 ^ 2 + Int.natAbs ((945 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 945 ^ 2 + Int.natAbs ((945 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 593463 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (945 ^ 2 + Int.natAbs ((945 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 945 ^ 2 + Int.natAbs ((945 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 355325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (945 ^ 2 + Int.natAbs ((945 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 945 ^ 2 + Int.natAbs ((945 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 253267 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (945 ^ 2 + Int.natAbs ((945 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 945 ^ 2 + Int.natAbs ((945 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 47713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (945 ^ 2 + Int.natAbs ((945 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 945 ^ 2 + Int.natAbs ((945 : ℤ) - (13 : ℤ)) ^ 2 = 509 * 3461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_946 (h3 : 3 < 946) : ∃ p : ℕ, IsLeastPrimeSumSq 946 p ∧ p < 946 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (946 ^ 2 + Int.natAbs ((946 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 946 ^ 2 + Int.natAbs ((946 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 893026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (946 ^ 2 + Int.natAbs ((946 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 946 ^ 2 + Int.natAbs ((946 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 356833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (946 ^ 2 + Int.natAbs ((946 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 946 ^ 2 + Int.natAbs ((946 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 61393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_947 (h3 : 3 < 947) : ∃ p : ℕ, IsLeastPrimeSumSq 947 p ∧ p < 947 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (947 ^ 2 + Int.natAbs ((947 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 947 ^ 2 + Int.natAbs ((947 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 894917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (947 ^ 2 + Int.natAbs ((947 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 947 ^ 2 + Int.natAbs ((947 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 357589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_948 (h3 : 3 < 948) : ∃ p : ℕ, IsLeastPrimeSumSq 948 p ∧ p < 948 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (948 ^ 2 + Int.natAbs ((948 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 948 ^ 2 + Int.natAbs ((948 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 896810 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (948 ^ 2 + Int.natAbs ((948 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 948 ^ 2 + Int.natAbs ((948 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 597243 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_949 (h3 : 3 < 949) : ∃ p : ℕ, IsLeastPrimeSumSq 949 p ∧ p < 949 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (949 ^ 2 + Int.natAbs ((949 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 949 ^ 2 + Int.natAbs ((949 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 898705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_950 (h3 : 3 < 950) : ∃ p : ℕ, IsLeastPrimeSumSq 950 p ∧ p < 950 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (950 ^ 2 + Int.natAbs ((950 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 950 ^ 2 + Int.natAbs ((950 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 900602 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs

private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
  · exact exists_804 h0
  · exact exists_805 h0
  · exact exists_806 h0
  · exact exists_807 h0
  · exact exists_808 h0
  · exact exists_809 h0
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
  · exact exists_813 h0
  · exact exists_814 h0
  · exact exists_815 h0
  · exact exists_816 h0
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0
  · exact exists_831 h0
  · exact exists_832 h0
  · exact exists_833 h0
  · exact exists_834 h0
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
  · exact exists_838 h0
  · exact exists_839 h0
  · exact exists_840 h0
  · exact exists_841 h0
  · exact exists_842 h0
  · exact exists_843 h0
  · exact exists_844 h0
  · exact exists_845 h0
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
  · exact exists_854 h0
  · exact exists_855 h0
  · exact exists_856 h0
  · exact exists_857 h0
  · exact exists_858 h0
  · exact exists_859 h0
  · exact exists_860 h0
  · exact exists_861 h0
  · exact exists_862 h0
  · exact exists_863 h0
  · exact exists_864 h0
  · exact exists_865 h0
  · exact exists_866 h0
  · exact exists_867 h0
  · exact exists_868 h0
  · exact exists_869 h0
  · exact exists_870 h0
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
  · exact exists_884 h0
  · exact exists_885 h0
  · exact exists_886 h0
  · exact exists_887 h0
  · exact exists_888 h0
  · exact exists_889 h0
  · exact exists_890 h0
  · exact exists_891 h0
  · exact exists_892 h0
  · exact exists_893 h0
  · exact exists_894 h0
  · exact exists_895 h0
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0

private theorem of_range (n : ℕ) (hlo : 801 ≤ n) (hN : n ≤ 950) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n hlo (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0
  exact block_926_950 n h926 hN h0

def H1 : Prop := ∀ n : ℕ, 800 < n → n ≤ 950 → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

def H2 : Prop := ∀ n : ℕ, 950 < n → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 801 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 950
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
