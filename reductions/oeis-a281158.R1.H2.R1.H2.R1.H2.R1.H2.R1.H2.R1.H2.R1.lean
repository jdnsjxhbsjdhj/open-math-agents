import OMAReductions.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281158.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1100 (cases in [951, 1100]). -/

namespace OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281158

private theorem exists_951 (h3 : 3 < 951) : ∃ p : ℕ, IsLeastPrimeSumSq 951 p ∧ p < 951 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (951 ^ 2 + Int.natAbs ((951 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 951 ^ 2 + Int.natAbs ((951 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 902501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (951 ^ 2 + Int.natAbs ((951 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 951 ^ 2 + Int.natAbs ((951 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 601035 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (951 ^ 2 + Int.natAbs ((951 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 951 ^ 2 + Int.natAbs ((951 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 138409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_952 (h3 : 3 < 952) : ∃ p : ℕ, IsLeastPrimeSumSq 952 p ∧ p < 952 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (952 ^ 2 + Int.natAbs ((952 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 952 ^ 2 + Int.natAbs ((952 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 904402 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (952 ^ 2 + Int.natAbs ((952 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 952 ^ 2 + Int.natAbs ((952 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 361381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (952 ^ 2 + Int.natAbs ((952 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 952 ^ 2 + Int.natAbs ((952 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 138701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (952 ^ 2 + Int.natAbs ((952 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 952 ^ 2 + Int.natAbs ((952 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 257047 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (952 ^ 2 + Int.natAbs ((952 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 952 ^ 2 + Int.natAbs ((952 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 358357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (952 ^ 2 + Int.natAbs ((952 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 952 ^ 2 + Int.natAbs ((952 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 357605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (952 ^ 2 + Int.natAbs ((952 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 952 ^ 2 + Int.natAbs ((952 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 104737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_953 (h3 : 3 < 953) : ∃ p : ℕ, IsLeastPrimeSumSq 953 p ∧ p < 953 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (953 ^ 2 + Int.natAbs ((953 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 953 ^ 2 + Int.natAbs ((953 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 906305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_954 (h3 : 3 < 954) : ∃ p : ℕ, IsLeastPrimeSumSq 954 p ∧ p < 954 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (954 ^ 2 + Int.natAbs ((954 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 954 ^ 2 + Int.natAbs ((954 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 908210 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (954 ^ 2 + Int.natAbs ((954 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 954 ^ 2 + Int.natAbs ((954 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 604839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (954 ^ 2 + Int.natAbs ((954 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 954 ^ 2 + Int.natAbs ((954 : ℤ) - (5 : ℤ)) ^ 2 = 397 * 4561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (954 ^ 2 + Int.natAbs ((954 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 954 ^ 2 + Int.natAbs ((954 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 361385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (954 ^ 2 + Int.natAbs ((954 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 954 ^ 2 + Int.natAbs ((954 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 359873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (954 ^ 2 + Int.natAbs ((954 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 954 ^ 2 + Int.natAbs ((954 : ℤ) - (13 : ℤ)) ^ 2 = 997 * 1801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (954 ^ 2 + Int.natAbs ((954 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 954 ^ 2 + Int.natAbs ((954 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 357617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (954 ^ 2 + Int.natAbs ((954 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 954 ^ 2 + Int.natAbs ((954 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 137257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (954 ^ 2 + Int.natAbs ((954 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 954 ^ 2 + Int.natAbs ((954 : ℤ) - (23 : ℤ)) ^ 2 = 181 * 9817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_955 (h3 : 3 < 955) : ∃ p : ℕ, IsLeastPrimeSumSq 955 p ∧ p < 955 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (955 ^ 2 + Int.natAbs ((955 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 955 ^ 2 + Int.natAbs ((955 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 910117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (955 ^ 2 + Int.natAbs ((955 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 955 ^ 2 + Int.natAbs ((955 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 62701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (955 ^ 2 + Int.natAbs ((955 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 955 ^ 2 + Int.natAbs ((955 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 362905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (955 ^ 2 + Int.natAbs ((955 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 955 ^ 2 + Int.natAbs ((955 : ℤ) - (7 : ℤ)) ^ 2 = 137 * 13217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (955 ^ 2 + Int.natAbs ((955 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 955 ^ 2 + Int.natAbs ((955 : ℤ) - (11 : ℤ)) ^ 2 = 569 * 3169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (955 ^ 2 + Int.natAbs ((955 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 955 ^ 2 + Int.natAbs ((955 : ℤ) - (13 : ℤ)) ^ 2 = 757 * 2377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (955 ^ 2 + Int.natAbs ((955 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 955 ^ 2 + Int.natAbs ((955 : ℤ) - (17 : ℤ)) ^ 2 = 557 * 3217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (955 ^ 2 + Int.natAbs ((955 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 955 ^ 2 + Int.natAbs ((955 : ℤ) - (19 : ℤ)) ^ 2 = 613 * 2917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (955 ^ 2 + Int.natAbs ((955 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 955 ^ 2 + Int.natAbs ((955 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 136973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_956 (h3 : 3 < 956) : ∃ p : ℕ, IsLeastPrimeSumSq 956 p ∧ p < 956 := by
  refine ⟨137, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 912026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 364429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 106961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 44257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 138997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 360637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (17 : ℤ)) ^ 2 = 61 * 29437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 358381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 356885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 354653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (31 : ℤ)) ^ 2 = 389 * 4549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (37 : ℤ)) ^ 2 = 13 * 135269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (41 : ℤ)) ^ 2 = 113 * 15497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 349501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (47 : ℤ)) ^ 2 = 89 * 19553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 345869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 343709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (61 : ℤ)) ^ 2 = 257 * 6673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (67 : ℤ)) ^ 2 = 37 * 46061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (71 : ℤ)) ^ 2 = 17 * 99833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (73 : ℤ)) ^ 2 = 5 * 338725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (79 : ℤ)) ^ 2 = 5 * 336613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (83 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (83 : ℤ)) ^ 2 = 5 * 335213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (89 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (89 : ℤ)) ^ 2 = 5 * 333125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (97 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (97 : ℤ)) ^ 2 = 349 * 4733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (101 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (101 : ℤ)) ^ 2 = 41 * 40121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (103 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (103 : ℤ)) ^ 2 = 5 * 328309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (107 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (107 : ℤ)) ^ 2 = 13 * 125749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (109 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (109 : ℤ)) ^ 2 = 5 * 326269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (113 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (113 : ℤ)) ^ 2 = 5 * 324917 by decide]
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
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (127 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (127 : ℤ)) ^ 2 = 29 * 55213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (956 ^ 2 + Int.natAbs ((956 : ℤ) - (131 : ℤ)) ^ 2) := by
      rw [show 956 ^ 2 + Int.natAbs ((956 : ℤ) - (131 : ℤ)) ^ 2 = 109 * 14629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_957 (h3 : 3 < 957) : ∃ p : ℕ, IsLeastPrimeSumSq 957 p ∧ p < 957 := by
  refine ⟨97, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 913937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 608655 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 24961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 139873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 362153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 361397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 43889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 105629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 357641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (29 : ℤ)) ^ 2 = 29 * 61277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 354665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (37 : ℤ)) ^ 2 = 257 * 6857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 350981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 350249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (47 : ℤ)) ^ 2 = 401 * 4349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 346613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (59 : ℤ)) ^ 2 = 13 * 132481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (61 : ℤ)) ^ 2 = 5 * 343733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (67 : ℤ)) ^ 2 = 769 * 2221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (71 : ℤ)) ^ 2 = 5 * 340169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (73 : ℤ)) ^ 2 = 5 * 339461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (79 : ℤ)) ^ 2 = 97 * 17389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (83 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (83 : ℤ)) ^ 2 = 5 * 335945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (957 ^ 2 + Int.natAbs ((957 : ℤ) - (89 : ℤ)) ^ 2) := by
      rw [show 957 ^ 2 + Int.natAbs ((957 : ℤ) - (89 : ℤ)) ^ 2 = 97 * 17209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_958 (h3 : 3 < 958) : ∃ p : ℕ, IsLeastPrimeSumSq 958 p ∧ p < 958 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (958 ^ 2 + Int.natAbs ((958 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 958 ^ 2 + Int.natAbs ((958 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 915850 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (958 ^ 2 + Int.natAbs ((958 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 958 ^ 2 + Int.natAbs ((958 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 140753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (958 ^ 2 + Int.natAbs ((958 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 958 ^ 2 + Int.natAbs ((958 : ℤ) - (5 : ℤ)) ^ 2 = 193 * 9461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (958 ^ 2 + Int.natAbs ((958 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 958 ^ 2 + Int.natAbs ((958 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 364433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_959 (h3 : 3 < 959) : ∃ p : ℕ, IsLeastPrimeSumSq 959 p ∧ p < 959 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (959 ^ 2 + Int.natAbs ((959 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 959 ^ 2 + Int.natAbs ((959 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 917765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (959 ^ 2 + Int.natAbs ((959 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 959 ^ 2 + Int.natAbs ((959 : ℤ) - (3 : ℤ)) ^ 2 = 337 * 5441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_960 (h3 : 3 < 960) : ∃ p : ℕ, IsLeastPrimeSumSq 960 p ∧ p < 960 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (960 ^ 2 + Int.natAbs ((960 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 960 ^ 2 + Int.natAbs ((960 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 919682 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (960 ^ 2 + Int.natAbs ((960 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 960 ^ 2 + Int.natAbs ((960 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 612483 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (960 ^ 2 + Int.natAbs ((960 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 960 ^ 2 + Int.natAbs ((960 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 366725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (960 ^ 2 + Int.natAbs ((960 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 960 ^ 2 + Int.natAbs ((960 : ℤ) - (7 : ℤ)) ^ 2 = 113 * 16193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (960 ^ 2 + Int.natAbs ((960 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 960 ^ 2 + Int.natAbs ((960 : ℤ) - (11 : ℤ)) ^ 2 = 241 * 7561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_961 (h3 : 3 < 961) : ∃ p : ℕ, IsLeastPrimeSumSq 961 p ∧ p < 961 := by
  refine ⟨71, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 921601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 368257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 49661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 141049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 107413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 364445 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 139589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 362177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 360673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 358429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (31 : ℤ)) ^ 2 = 31 * 57691 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (37 : ℤ)) ^ 2 = 101 * 17597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (41 : ℤ)) ^ 2 = 17 * 104113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 353249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (47 : ℤ)) ^ 2 = 233 * 7549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 349597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 347425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (61 : ℤ)) ^ 2 = 41 * 42281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (961 ^ 2 + Int.natAbs ((961 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 961 ^ 2 + Int.natAbs ((961 : ℤ) - (67 : ℤ)) ^ 2 = 37 * 46561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_962 (h3 : 3 < 962) : ∃ p : ℕ, IsLeastPrimeSumSq 962 p ∧ p < 962 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (962 ^ 2 + Int.natAbs ((962 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 962 ^ 2 + Int.natAbs ((962 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 923522 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (962 ^ 2 + Int.natAbs ((962 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 962 ^ 2 + Int.natAbs ((962 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 369025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_963 (h3 : 3 < 963) : ∃ p : ℕ, IsLeastPrimeSumSq 963 p ∧ p < 963 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (963 ^ 2 + Int.natAbs ((963 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 963 ^ 2 + Int.natAbs ((963 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 925445 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (963 ^ 2 + Int.natAbs ((963 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 963 ^ 2 + Int.natAbs ((963 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 616323 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_964 (h3 : 3 < 964) : ∃ p : ℕ, IsLeastPrimeSumSq 964 p ∧ p < 964 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (964 ^ 2 + Int.natAbs ((964 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 964 ^ 2 + Int.natAbs ((964 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 927370 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_965 (h3 : 3 < 965) : ∃ p : ℕ, IsLeastPrimeSumSq 965 p ∧ p < 965 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (965 ^ 2 + Int.natAbs ((965 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 965 ^ 2 + Int.natAbs ((965 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 929297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (965 ^ 2 + Int.natAbs ((965 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 965 ^ 2 + Int.natAbs ((965 : ℤ) - (3 : ℤ)) ^ 2 = 317 * 5857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (965 ^ 2 + Int.natAbs ((965 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 965 ^ 2 + Int.natAbs ((965 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 370565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (965 ^ 2 + Int.natAbs ((965 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 965 ^ 2 + Int.natAbs ((965 : ℤ) - (7 : ℤ)) ^ 2 = 157 * 11777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (965 ^ 2 + Int.natAbs ((965 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 965 ^ 2 + Int.natAbs ((965 : ℤ) - (11 : ℤ)) ^ 2 = 1153 * 1597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_966 (h3 : 3 < 966) : ∃ p : ℕ, IsLeastPrimeSumSq 966 p ∧ p < 966 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 931226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 620175 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (5 : ℤ)) ^ 2 = 97 * 19141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 264691 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 141937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 368273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 63233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 365993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 364481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 362225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (31 : ℤ)) ^ 2 = 233 * 7757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (37 : ℤ)) ^ 2 = 13 * 138169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (41 : ℤ)) ^ 2 = 953 * 1877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (966 ^ 2 + Int.natAbs ((966 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 966 ^ 2 + Int.natAbs ((966 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 357017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_967 (h3 : 3 < 967) : ∃ p : ℕ, IsLeastPrimeSumSq 967 p ∧ p < 967 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (967 ^ 2 + Int.natAbs ((967 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 967 ^ 2 + Int.natAbs ((967 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 933157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (967 ^ 2 + Int.natAbs ((967 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 967 ^ 2 + Int.natAbs ((967 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 372877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_968 (h3 : 3 < 968) : ∃ p : ℕ, IsLeastPrimeSumSq 968 p ∧ p < 968 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (968 ^ 2 + Int.natAbs ((968 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 968 ^ 2 + Int.natAbs ((968 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 935090 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (968 ^ 2 + Int.natAbs ((968 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 968 ^ 2 + Int.natAbs ((968 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 109897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (968 ^ 2 + Int.natAbs ((968 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 968 ^ 2 + Int.natAbs ((968 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 50389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (968 ^ 2 + Int.natAbs ((968 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 968 ^ 2 + Int.natAbs ((968 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 372109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (968 ^ 2 + Int.natAbs ((968 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 968 ^ 2 + Int.natAbs ((968 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 168443 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_969 (h3 : 3 < 969) : ∃ p : ℕ, IsLeastPrimeSumSq 969 p ∧ p < 969 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (969 ^ 2 + Int.natAbs ((969 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 969 ^ 2 + Int.natAbs ((969 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 937025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (969 ^ 2 + Int.natAbs ((969 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 969 ^ 2 + Int.natAbs ((969 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 624039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_970 (h3 : 3 < 970) : ∃ p : ℕ, IsLeastPrimeSumSq 970 p ∧ p < 970 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (970 ^ 2 + Int.natAbs ((970 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 970 ^ 2 + Int.natAbs ((970 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 938962 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_971 (h3 : 3 < 971) : ∃ p : ℕ, IsLeastPrimeSumSq 971 p ∧ p < 971 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (971 ^ 2 + Int.natAbs ((971 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 971 ^ 2 + Int.natAbs ((971 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 940901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (971 ^ 2 + Int.natAbs ((971 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 971 ^ 2 + Int.natAbs ((971 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 375973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_972 (h3 : 3 < 972) : ∃ p : ℕ, IsLeastPrimeSumSq 972 p ∧ p < 972 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (972 ^ 2 + Int.natAbs ((972 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 972 ^ 2 + Int.natAbs ((972 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 942842 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (972 ^ 2 + Int.natAbs ((972 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 972 ^ 2 + Int.natAbs ((972 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 627915 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_973 (h3 : 3 < 973) : ∃ p : ℕ, IsLeastPrimeSumSq 973 p ∧ p < 973 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (973 ^ 2 + Int.natAbs ((973 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 973 ^ 2 + Int.natAbs ((973 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 944785 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (973 ^ 2 + Int.natAbs ((973 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 973 ^ 2 + Int.natAbs ((973 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 111037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (973 ^ 2 + Int.natAbs ((973 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 973 ^ 2 + Int.natAbs ((973 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 110809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (973 ^ 2 + Int.natAbs ((973 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 973 ^ 2 + Int.natAbs ((973 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 375977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_974 (h3 : 3 < 974) : ∃ p : ℕ, IsLeastPrimeSumSq 974 p ∧ p < 974 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (974 ^ 2 + Int.natAbs ((974 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 974 ^ 2 + Int.natAbs ((974 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 946730 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (974 ^ 2 + Int.natAbs ((974 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 974 ^ 2 + Int.natAbs ((974 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 35689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_975 (h3 : 3 < 975) : ∃ p : ℕ, IsLeastPrimeSumSq 975 p ∧ p < 975 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (975 ^ 2 + Int.natAbs ((975 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 975 ^ 2 + Int.natAbs ((975 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 948677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (975 ^ 2 + Int.natAbs ((975 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 975 ^ 2 + Int.natAbs ((975 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 631803 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (975 ^ 2 + Int.natAbs ((975 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 975 ^ 2 + Int.natAbs ((975 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 378305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (975 ^ 2 + Int.natAbs ((975 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 975 ^ 2 + Int.natAbs ((975 : ℤ) - (7 : ℤ)) ^ 2 = 181 * 10429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_976 (h3 : 3 < 976) : ∃ p : ℕ, IsLeastPrimeSumSq 976 p ∧ p < 976 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (976 ^ 2 + Int.natAbs ((976 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 976 ^ 2 + Int.natAbs ((976 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 950626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (976 ^ 2 + Int.natAbs ((976 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 976 ^ 2 + Int.natAbs ((976 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 379861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (976 ^ 2 + Int.natAbs ((976 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 976 ^ 2 + Int.natAbs ((976 : ℤ) - (5 : ℤ)) ^ 2 = 293 * 6469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_977 (h3 : 3 < 977) : ∃ p : ℕ, IsLeastPrimeSumSq 977 p ∧ p < 977 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (977 ^ 2 + Int.natAbs ((977 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 977 ^ 2 + Int.natAbs ((977 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 952577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (977 ^ 2 + Int.natAbs ((977 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 977 ^ 2 + Int.natAbs ((977 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 380641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (977 ^ 2 + Int.natAbs ((977 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 977 ^ 2 + Int.natAbs ((977 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 146101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (977 ^ 2 + Int.natAbs ((977 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 977 ^ 2 + Int.natAbs ((977 : ℤ) - (7 : ℤ)) ^ 2 = 149 * 12721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (977 ^ 2 + Int.natAbs ((977 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 977 ^ 2 + Int.natAbs ((977 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 377537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (977 ^ 2 + Int.natAbs ((977 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 977 ^ 2 + Int.natAbs ((977 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 376765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_978 (h3 : 3 < 978) : ∃ p : ℕ, IsLeastPrimeSumSq 978 p ∧ p < 978 := by
  refine ⟨61, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 954530 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 635703 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 146401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 379865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 111269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (13 : ℤ)) ^ 2 = 1321 * 1429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 376001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 375233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (23 : ℤ)) ^ 2 = 601 * 3109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 371417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 142561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 368393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (41 : ℤ)) ^ 2 = 17 * 107909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (43 : ℤ)) ^ 2 = 797 * 2297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 364649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (53 : ℤ)) ^ 2 = 13 * 139393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (978 ^ 2 + Int.natAbs ((978 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 978 ^ 2 + Int.natAbs ((978 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 360209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_979 (h3 : 3 < 979) : ∃ p : ℕ, IsLeastPrimeSumSq 979 p ∧ p < 979 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (979 ^ 2 + Int.natAbs ((979 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 979 ^ 2 + Int.natAbs ((979 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 956485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_980 (h3 : 3 < 980) : ∃ p : ℕ, IsLeastPrimeSumSq 980 p ∧ p < 980 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (980 ^ 2 + Int.natAbs ((980 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 980 ^ 2 + Int.natAbs ((980 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 958442 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (980 ^ 2 + Int.natAbs ((980 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 980 ^ 2 + Int.natAbs ((980 : ℤ) - (3 : ℤ)) ^ 2 = 157 * 12197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (980 ^ 2 + Int.natAbs ((980 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 980 ^ 2 + Int.natAbs ((980 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 382205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (980 ^ 2 + Int.natAbs ((980 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 980 ^ 2 + Int.natAbs ((980 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 272447 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (980 ^ 2 + Int.natAbs ((980 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 980 ^ 2 + Int.natAbs ((980 : ℤ) - (11 : ℤ)) ^ 2 = 53 * 35837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_981 (h3 : 3 < 981) : ∃ p : ℕ, IsLeastPrimeSumSq 981 p ∧ p < 981 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (981 ^ 2 + Int.natAbs ((981 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 981 ^ 2 + Int.natAbs ((981 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 960401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (981 ^ 2 + Int.natAbs ((981 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 981 ^ 2 + Int.natAbs ((981 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 639615 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (981 ^ 2 + Int.natAbs ((981 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 981 ^ 2 + Int.natAbs ((981 : ℤ) - (5 : ℤ)) ^ 2 = 173 * 11069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_982 (h3 : 3 < 982) : ∃ p : ℕ, IsLeastPrimeSumSq 982 p ∧ p < 982 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (982 ^ 2 + Int.natAbs ((982 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 982 ^ 2 + Int.natAbs ((982 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 962362 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (982 ^ 2 + Int.natAbs ((982 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 982 ^ 2 + Int.natAbs ((982 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 384553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (982 ^ 2 + Int.natAbs ((982 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 982 ^ 2 + Int.natAbs ((982 : ℤ) - (5 : ℤ)) ^ 2 = 113 * 16981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_983 (h3 : 3 < 983) : ∃ p : ℕ, IsLeastPrimeSumSq 983 p ∧ p < 983 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (983 ^ 2 + Int.natAbs ((983 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 983 ^ 2 + Int.natAbs ((983 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 964325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (983 ^ 2 + Int.natAbs ((983 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 983 ^ 2 + Int.natAbs ((983 : ℤ) - (3 : ℤ)) ^ 2 = 73 * 26393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_984 (h3 : 3 < 984) : ∃ p : ℕ, IsLeastPrimeSumSq 984 p ∧ p < 984 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (984 ^ 2 + Int.natAbs ((984 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 984 ^ 2 + Int.natAbs ((984 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 966290 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (984 ^ 2 + Int.natAbs ((984 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 984 ^ 2 + Int.natAbs ((984 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 643539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_985 (h3 : 3 < 985) : ∃ p : ℕ, IsLeastPrimeSumSq 985 p ∧ p < 985 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (985 ^ 2 + Int.natAbs ((985 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 985 ^ 2 + Int.natAbs ((985 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 968257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (985 ^ 2 + Int.natAbs ((985 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 985 ^ 2 + Int.natAbs ((985 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 113797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (985 ^ 2 + Int.natAbs ((985 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 985 ^ 2 + Int.natAbs ((985 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 386125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (985 ^ 2 + Int.natAbs ((985 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 985 ^ 2 + Int.natAbs ((985 : ℤ) - (7 : ℤ)) ^ 2 = 53 * 36353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (985 ^ 2 + Int.natAbs ((985 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 985 ^ 2 + Int.natAbs ((985 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 66169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (985 ^ 2 + Int.natAbs ((985 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 985 ^ 2 + Int.natAbs ((985 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 51757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_986 (h3 : 3 < 986) : ∃ p : ℕ, IsLeastPrimeSumSq 986 p ∧ p < 986 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (986 ^ 2 + Int.natAbs ((986 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 986 ^ 2 + Int.natAbs ((986 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 970226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (986 ^ 2 + Int.natAbs ((986 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 986 ^ 2 + Int.natAbs ((986 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 387697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (986 ^ 2 + Int.natAbs ((986 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 986 ^ 2 + Int.natAbs ((986 : ℤ) - (5 : ℤ)) ^ 2 = 1373 * 1409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (986 ^ 2 + Int.natAbs ((986 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 986 ^ 2 + Int.natAbs ((986 : ℤ) - (7 : ℤ)) ^ 2 = 509 * 3793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_987 (h3 : 3 < 987) : ∃ p : ℕ, IsLeastPrimeSumSq 987 p ∧ p < 987 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (987 ^ 2 + Int.natAbs ((987 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 987 ^ 2 + Int.natAbs ((987 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 972197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (987 ^ 2 + Int.natAbs ((987 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 987 ^ 2 + Int.natAbs ((987 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 647475 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (987 ^ 2 + Int.natAbs ((987 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 987 ^ 2 + Int.natAbs ((987 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 114029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (987 ^ 2 + Int.natAbs ((987 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 987 ^ 2 + Int.natAbs ((987 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 276367 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (987 ^ 2 + Int.natAbs ((987 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 987 ^ 2 + Int.natAbs ((987 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 385349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (987 ^ 2 + Int.natAbs ((987 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 987 ^ 2 + Int.natAbs ((987 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 384569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (987 ^ 2 + Int.natAbs ((987 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 987 ^ 2 + Int.natAbs ((987 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 147313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (987 ^ 2 + Int.natAbs ((987 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 987 ^ 2 + Int.natAbs ((987 : ℤ) - (19 : ℤ)) ^ 2 = 317 * 6029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (987 ^ 2 + Int.natAbs ((987 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 987 ^ 2 + Int.natAbs ((987 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 380693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_988 (h3 : 3 < 988) : ∃ p : ℕ, IsLeastPrimeSumSq 988 p ∧ p < 988 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (988 ^ 2 + Int.natAbs ((988 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 988 ^ 2 + Int.natAbs ((988 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 974170 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_989 (h3 : 3 < 989) : ∃ p : ℕ, IsLeastPrimeSumSq 989 p ∧ p < 989 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (989 ^ 2 + Int.natAbs ((989 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 989 ^ 2 + Int.natAbs ((989 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 976145 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_990 (h3 : 3 < 990) : ∃ p : ℕ, IsLeastPrimeSumSq 990 p ∧ p < 990 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (990 ^ 2 + Int.natAbs ((990 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 990 ^ 2 + Int.natAbs ((990 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 978122 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (990 ^ 2 + Int.natAbs ((990 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 990 ^ 2 + Int.natAbs ((990 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 651423 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (990 ^ 2 + Int.natAbs ((990 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 990 ^ 2 + Int.natAbs ((990 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 390065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_991 (h3 : 3 < 991) : ∃ p : ℕ, IsLeastPrimeSumSq 991 p ∧ p < 991 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (991 ^ 2 + Int.natAbs ((991 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 991 ^ 2 + Int.natAbs ((991 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 980101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (991 ^ 2 + Int.natAbs ((991 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 991 ^ 2 + Int.natAbs ((991 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 391645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (991 ^ 2 + Int.natAbs ((991 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 991 ^ 2 + Int.natAbs ((991 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 150329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (991 ^ 2 + Int.natAbs ((991 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 991 ^ 2 + Int.natAbs ((991 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 67253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_992 (h3 : 3 < 992) : ∃ p : ℕ, IsLeastPrimeSumSq 992 p ∧ p < 992 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (992 ^ 2 + Int.natAbs ((992 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 992 ^ 2 + Int.natAbs ((992 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 982082 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (992 ^ 2 + Int.natAbs ((992 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 992 ^ 2 + Int.natAbs ((992 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 392437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_993 (h3 : 3 < 993) : ∃ p : ℕ, IsLeastPrimeSumSq 993 p ∧ p < 993 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (993 ^ 2 + Int.natAbs ((993 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 993 ^ 2 + Int.natAbs ((993 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 984065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (993 ^ 2 + Int.natAbs ((993 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 993 ^ 2 + Int.natAbs ((993 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 655383 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_994 (h3 : 3 < 994) : ∃ p : ℕ, IsLeastPrimeSumSq 994 p ∧ p < 994 := by
  refine ⟨53, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 986050 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 32297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (5 : ℤ)) ^ 2 = 281 * 6997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 392441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 390865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (13 : ℤ)) ^ 2 = 1009 * 1933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 388513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (19 : ℤ)) ^ 2 = 73 * 26557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 148529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (29 : ℤ)) ^ 2 = 353 * 5437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 383081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 380777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 379249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (43 : ℤ)) ^ 2 = 41 * 46157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (994 ^ 2 + Int.natAbs ((994 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 994 ^ 2 + Int.natAbs ((994 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 376969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_995 (h3 : 3 < 995) : ∃ p : ℕ, IsLeastPrimeSumSq 995 p ∧ p < 995 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (995 ^ 2 + Int.natAbs ((995 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 995 ^ 2 + Int.natAbs ((995 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 988037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (995 ^ 2 + Int.natAbs ((995 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 995 ^ 2 + Int.natAbs ((995 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 151853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (995 ^ 2 + Int.natAbs ((995 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 995 ^ 2 + Int.natAbs ((995 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 394025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (995 ^ 2 + Int.natAbs ((995 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 995 ^ 2 + Int.natAbs ((995 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 115657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (995 ^ 2 + Int.natAbs ((995 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 995 ^ 2 + Int.natAbs ((995 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 150637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_996 (h3 : 3 < 996) : ∃ p : ℕ, IsLeastPrimeSumSq 996 p ∧ p < 996 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (996 ^ 2 + Int.natAbs ((996 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 996 ^ 2 + Int.natAbs ((996 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 990026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (996 ^ 2 + Int.natAbs ((996 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 996 ^ 2 + Int.natAbs ((996 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 659355 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (996 ^ 2 + Int.natAbs ((996 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 996 ^ 2 + Int.natAbs ((996 : ℤ) - (5 : ℤ)) ^ 2 = 593 * 3329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (996 ^ 2 + Int.natAbs ((996 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 996 ^ 2 + Int.natAbs ((996 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 151549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (996 ^ 2 + Int.natAbs ((996 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 996 ^ 2 + Int.natAbs ((996 : ℤ) - (11 : ℤ)) ^ 2 = 733 * 2677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (996 ^ 2 + Int.natAbs ((996 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 996 ^ 2 + Int.natAbs ((996 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 391661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_997 (h3 : 3 < 997) : ∃ p : ℕ, IsLeastPrimeSumSq 997 p ∧ p < 997 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (997 ^ 2 + Int.natAbs ((997 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 997 ^ 2 + Int.natAbs ((997 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 992017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (997 ^ 2 + Int.natAbs ((997 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 997 ^ 2 + Int.natAbs ((997 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 396409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (997 ^ 2 + Int.natAbs ((997 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 997 ^ 2 + Int.natAbs ((997 : ℤ) - (5 : ℤ)) ^ 2 = 1277 * 1549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (997 ^ 2 + Int.natAbs ((997 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 997 ^ 2 + Int.natAbs ((997 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 48149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (997 ^ 2 + Int.natAbs ((997 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 997 ^ 2 + Int.natAbs ((997 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 393241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (997 ^ 2 + Int.natAbs ((997 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 997 ^ 2 + Int.natAbs ((997 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 392453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (997 ^ 2 + Int.natAbs ((997 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 997 ^ 2 + Int.natAbs ((997 : ℤ) - (17 : ℤ)) ^ 2 = 641 * 3049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (997 ^ 2 + Int.natAbs ((997 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 997 ^ 2 + Int.natAbs ((997 : ℤ) - (19 : ℤ)) ^ 2 = 41 * 47573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (997 ^ 2 + Int.natAbs ((997 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 997 ^ 2 + Int.natAbs ((997 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 388537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (997 ^ 2 + Int.natAbs ((997 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 997 ^ 2 + Int.natAbs ((997 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 148541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (997 ^ 2 + Int.natAbs ((997 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 997 ^ 2 + Int.natAbs ((997 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 385433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_998 (h3 : 3 < 998) : ∃ p : ℕ, IsLeastPrimeSumSq 998 p ∧ p < 998 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (998 ^ 2 + Int.natAbs ((998 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 998 ^ 2 + Int.natAbs ((998 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 994010 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_999 (h3 : 3 < 999) : ∃ p : ℕ, IsLeastPrimeSumSq 999 p ∧ p < 999 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (999 ^ 2 + Int.natAbs ((999 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 999 ^ 2 + Int.natAbs ((999 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 996005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (999 ^ 2 + Int.natAbs ((999 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 999 ^ 2 + Int.natAbs ((999 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 663339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1000 (h3 : 3 < 1000) : ∃ p : ℕ, IsLeastPrimeSumSq 1000 p ∧ p < 1000 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 998002 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (3 : ℤ)) ^ 2 = 449 * 4441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 398005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 152773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (11 : ℤ)) ^ 2 = 97 * 20393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (13 : ℤ)) ^ 2 = 797 * 2477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 151253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 115433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1000 ^ 2 + Int.natAbs ((1000 : ℤ) - (23 : ℤ)) ^ 2 = 89 * 21961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1001 (h3 : 3 < 1001) : ∃ p : ℕ, IsLeastPrimeSumSq 1001 p ∧ p < 1001 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1001 ^ 2 + Int.natAbs ((1001 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1001 ^ 2 + Int.natAbs ((1001 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1000001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1001 ^ 2 + Int.natAbs ((1001 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1001 ^ 2 + Int.natAbs ((1001 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 399601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1001 ^ 2 + Int.natAbs ((1001 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1001 ^ 2 + Int.natAbs ((1001 : ℤ) - (5 : ℤ)) ^ 2 = 769 * 2593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1001 ^ 2 + Int.natAbs ((1001 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1001 ^ 2 + Int.natAbs ((1001 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 284291 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1001 ^ 2 + Int.natAbs ((1001 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1001 ^ 2 + Int.natAbs ((1001 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 180191 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1001 ^ 2 + Int.natAbs ((1001 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1001 ^ 2 + Int.natAbs ((1001 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 395629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1002 (h3 : 3 < 1002) : ∃ p : ℕ, IsLeastPrimeSumSq 1002 p ∧ p < 1002 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1002 ^ 2 + Int.natAbs ((1002 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1002 ^ 2 + Int.natAbs ((1002 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1002002 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1002 ^ 2 + Int.natAbs ((1002 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1002 ^ 2 + Int.natAbs ((1002 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 667335 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1002 ^ 2 + Int.natAbs ((1002 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1002 ^ 2 + Int.natAbs ((1002 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 68897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1002 ^ 2 + Int.natAbs ((1002 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1002 ^ 2 + Int.natAbs ((1002 : ℤ) - (7 : ℤ)) ^ 2 = 61 * 32689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1002 ^ 2 + Int.natAbs ((1002 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1002 ^ 2 + Int.natAbs ((1002 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 397217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1002 ^ 2 + Int.natAbs ((1002 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1002 ^ 2 + Int.natAbs ((1002 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 396425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1003 (h3 : 3 < 1003) : ∃ p : ℕ, IsLeastPrimeSumSq 1003 p ∧ p < 1003 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1003 ^ 2 + Int.natAbs ((1003 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1003 ^ 2 + Int.natAbs ((1003 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1004005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1004 (h3 : 3 < 1004) : ∃ p : ℕ, IsLeastPrimeSumSq 1004 p ∧ p < 1004 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1004 ^ 2 + Int.natAbs ((1004 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1004 ^ 2 + Int.natAbs ((1004 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1006010 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1005 (h3 : 3 < 1005) : ∃ p : ℕ, IsLeastPrimeSumSq 1005 p ∧ p < 1005 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1005 ^ 2 + Int.natAbs ((1005 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1005 ^ 2 + Int.natAbs ((1005 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1008017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1005 ^ 2 + Int.natAbs ((1005 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1005 ^ 2 + Int.natAbs ((1005 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 671343 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1005 ^ 2 + Int.natAbs ((1005 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1005 ^ 2 + Int.natAbs ((1005 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 402005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1005 ^ 2 + Int.natAbs ((1005 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1005 ^ 2 + Int.natAbs ((1005 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 54217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1005 ^ 2 + Int.natAbs ((1005 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1005 ^ 2 + Int.natAbs ((1005 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 153697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1005 ^ 2 + Int.natAbs ((1005 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1005 ^ 2 + Int.natAbs ((1005 : ℤ) - (13 : ℤ)) ^ 2 = 613 * 3253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1006 (h3 : 3 < 1006) : ∃ p : ℕ, IsLeastPrimeSumSq 1006 p ∧ p < 1006 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1006 ^ 2 + Int.natAbs ((1006 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1006 ^ 2 + Int.natAbs ((1006 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1010026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1006 ^ 2 + Int.natAbs ((1006 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1006 ^ 2 + Int.natAbs ((1006 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 403609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1006 ^ 2 + Int.natAbs ((1006 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1006 ^ 2 + Int.natAbs ((1006 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 33017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1007 (h3 : 3 < 1007) : ∃ p : ℕ, IsLeastPrimeSumSq 1007 p ∧ p < 1007 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1007 ^ 2 + Int.natAbs ((1007 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1007 ^ 2 + Int.natAbs ((1007 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1012037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1007 ^ 2 + Int.natAbs ((1007 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1007 ^ 2 + Int.natAbs ((1007 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 404413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1007 ^ 2 + Int.natAbs ((1007 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1007 ^ 2 + Int.natAbs ((1007 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 118709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1008 (h3 : 3 < 1008) : ∃ p : ℕ, IsLeastPrimeSumSq 1008 p ∧ p < 1008 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1014050 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 675363 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (5 : ℤ)) ^ 2 = 269 * 7517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 403613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 154621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 48929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 399629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1008 ^ 2 + Int.natAbs ((1008 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 398837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1009 (h3 : 3 < 1009) : ∃ p : ℕ, IsLeastPrimeSumSq 1009 p ∧ p < 1009 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1009 ^ 2 + Int.natAbs ((1009 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1009 ^ 2 + Int.natAbs ((1009 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1016065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1010 (h3 : 3 < 1010) : ∃ p : ℕ, IsLeastPrimeSumSq 1010 p ∧ p < 1010 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1010 ^ 2 + Int.natAbs ((1010 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1010 ^ 2 + Int.natAbs ((1010 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1018082 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1010 ^ 2 + Int.natAbs ((1010 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1010 ^ 2 + Int.natAbs ((1010 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 156473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1010 ^ 2 + Int.natAbs ((1010 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1010 ^ 2 + Int.natAbs ((1010 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 406025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1011 (h3 : 3 < 1011) : ∃ p : ℕ, IsLeastPrimeSumSq 1011 p ∧ p < 1011 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1011 ^ 2 + Int.natAbs ((1011 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1011 ^ 2 + Int.natAbs ((1011 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1020101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1011 ^ 2 + Int.natAbs ((1011 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1011 ^ 2 + Int.natAbs ((1011 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 679395 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1012 (h3 : 3 < 1012) : ∃ p : ℕ, IsLeastPrimeSumSq 1012 p ∧ p < 1012 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1022122 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 408445 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 33413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 119657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 405229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 404429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (17 : ℤ)) ^ 2 = 37 * 54437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 69317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1012 ^ 2 + Int.natAbs ((1012 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 400453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1013 (h3 : 3 < 1013) : ∃ p : ℕ, IsLeastPrimeSumSq 1013 p ∧ p < 1013 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1013 ^ 2 + Int.natAbs ((1013 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1013 ^ 2 + Int.natAbs ((1013 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1024145 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1013 ^ 2 + Int.natAbs ((1013 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1013 ^ 2 + Int.natAbs ((1013 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 70561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1014 (h3 : 3 < 1014) : ∃ p : ℕ, IsLeastPrimeSumSq 1014 p ∧ p < 1014 := by
  refine ⟨59, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1026170 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 683439 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 38609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 408449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 406841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 156169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 404441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (19 : ℤ)) ^ 2 = 257 * 7853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (23 : ℤ)) ^ 2 = 569 * 3533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (29 : ℤ)) ^ 2 = 61 * 32761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 398897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 396545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 394985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (43 : ℤ)) ^ 2 = 733 * 2689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 392657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1014 ^ 2 + Int.natAbs ((1014 : ℤ) - (53 : ℤ)) ^ 2 = 1213 * 1609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1015 (h3 : 3 < 1015) : ∃ p : ℕ, IsLeastPrimeSumSq 1015 p ∧ p < 1015 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1015 ^ 2 + Int.natAbs ((1015 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1015 ^ 2 + Int.natAbs ((1015 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1028197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1016 (h3 : 3 < 1016) : ∃ p : ℕ, IsLeastPrimeSumSq 1016 p ∧ p < 1016 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1016 ^ 2 + Int.natAbs ((1016 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1016 ^ 2 + Int.natAbs ((1016 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1030226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1016 ^ 2 + Int.natAbs ((1016 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1016 ^ 2 + Int.natAbs ((1016 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 411685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1016 ^ 2 + Int.natAbs ((1016 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1016 ^ 2 + Int.natAbs ((1016 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 158029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1017 (h3 : 3 < 1017) : ∃ p : ℕ, IsLeastPrimeSumSq 1017 p ∧ p < 1017 := by
  refine ⟨59, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1032257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 687495 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 158341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 70841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 409265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 408461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (17 : ℤ)) ^ 2 = 61 * 33349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 119429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 404465 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (29 : ℤ)) ^ 2 = 173 * 11621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 401297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (37 : ℤ)) ^ 2 = 577 * 3457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 397373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 396593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (47 : ℤ)) ^ 2 = 109 * 18121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1017 ^ 2 + Int.natAbs ((1017 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 392717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1018 (h3 : 3 < 1018) : ∃ p : ℕ, IsLeastPrimeSumSq 1018 p ∧ p < 1018 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1018 ^ 2 + Int.natAbs ((1018 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1018 ^ 2 + Int.natAbs ((1018 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1034290 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1019 (h3 : 3 < 1019) : ∃ p : ℕ, IsLeastPrimeSumSq 1019 p ∧ p < 1019 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1019 ^ 2 + Int.natAbs ((1019 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1019 ^ 2 + Int.natAbs ((1019 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1036325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1019 ^ 2 + Int.natAbs ((1019 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1019 ^ 2 + Int.natAbs ((1019 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 121801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1019 ^ 2 + Int.natAbs ((1019 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1019 ^ 2 + Int.natAbs ((1019 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 28309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1019 ^ 2 + Int.natAbs ((1019 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1019 ^ 2 + Int.natAbs ((1019 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 412501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1019 ^ 2 + Int.natAbs ((1019 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1019 ^ 2 + Int.natAbs ((1019 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 410885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1020 (h3 : 3 < 1020) : ∃ p : ℕ, IsLeastPrimeSumSq 1020 p ∧ p < 1020 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1020 ^ 2 + Int.natAbs ((1020 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1020 ^ 2 + Int.natAbs ((1020 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1038362 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1020 ^ 2 + Int.natAbs ((1020 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1020 ^ 2 + Int.natAbs ((1020 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 691563 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1020 ^ 2 + Int.natAbs ((1020 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1020 ^ 2 + Int.natAbs ((1020 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 414125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1020 ^ 2 + Int.natAbs ((1020 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1020 ^ 2 + Int.natAbs ((1020 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 71261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1020 ^ 2 + Int.natAbs ((1020 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1020 ^ 2 + Int.natAbs ((1020 : ℤ) - (11 : ℤ)) ^ 2 = 89 * 23129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1021 (h3 : 3 < 1021) : ∃ p : ℕ, IsLeastPrimeSumSq 1021 p ∧ p < 1021 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1040401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 415753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 122041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (7 : ℤ)) ^ 2 = 173 * 11969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 158657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 411701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (17 : ℤ)) ^ 2 = 281 * 7297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 409289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 407689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 405301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 118973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1021 ^ 2 + Int.natAbs ((1021 : ℤ) - (37 : ℤ)) ^ 2 = 13 * 154669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1022 (h3 : 3 < 1022) : ∃ p : ℕ, IsLeastPrimeSumSq 1022 p ∧ p < 1022 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1042442 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 416569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 23357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 296387 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 413321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 412513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1022 ^ 2 + Int.natAbs ((1022 : ℤ) - (17 : ℤ)) ^ 2 = 277 * 7417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1023 (h3 : 3 < 1023) : ∃ p : ℕ, IsLeastPrimeSumSq 1023 p ∧ p < 1023 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1023 ^ 2 + Int.natAbs ((1023 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1023 ^ 2 + Int.natAbs ((1023 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1044485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1023 ^ 2 + Int.natAbs ((1023 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1023 ^ 2 + Int.natAbs ((1023 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 695643 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1024 (h3 : 3 < 1024) : ∃ p : ℕ, IsLeastPrimeSumSq 1024 p ∧ p < 1024 := by
  refine ⟨79, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1046530 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 123001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 122761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 416573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 414949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (13 : ℤ)) ^ 2 = 193 * 10729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 412525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (19 : ℤ)) ^ 2 = 313 * 6577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (23 : ℤ)) ^ 2 = 37 * 55421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (29 : ℤ)) ^ 2 = 757 * 2693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 406925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 404549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 402973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (43 : ℤ)) ^ 2 = 1009 * 1993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 400621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (53 : ℤ)) ^ 2 = 101 * 19717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (59 : ℤ)) ^ 2 = 29 * 68269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (61 : ℤ)) ^ 2 = 5 * 395189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (67 : ℤ)) ^ 2 = 5 * 392885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (71 : ℤ)) ^ 2 = 5 * 391357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 1024 ^ 2 + Int.natAbs ((1024 : ℤ) - (73 : ℤ)) ^ 2 = 13 * 150229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1025 (h3 : 3 < 1025) : ∃ p : ℕ, IsLeastPrimeSumSq 1025 p ∧ p < 1025 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1025 ^ 2 + Int.natAbs ((1025 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1025 ^ 2 + Int.natAbs ((1025 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1048577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1026 (h3 : 3 < 1026) : ∃ p : ℕ, IsLeastPrimeSumSq 1026 p ∧ p < 1026 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1026 ^ 2 + Int.natAbs ((1026 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1026 ^ 2 + Int.natAbs ((1026 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1050626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1026 ^ 2 + Int.natAbs ((1026 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1026 ^ 2 + Int.natAbs ((1026 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 699735 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1027 (h3 : 3 < 1027) : ∃ p : ℕ, IsLeastPrimeSumSq 1027 p ∧ p < 1027 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1027 ^ 2 + Int.natAbs ((1027 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1027 ^ 2 + Int.natAbs ((1027 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1052677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1027 ^ 2 + Int.natAbs ((1027 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1027 ^ 2 + Int.natAbs ((1027 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 420661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1028 (h3 : 3 < 1028) : ∃ p : ℕ, IsLeastPrimeSumSq 1028 p ∧ p < 1028 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1054730 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 56957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (5 : ℤ)) ^ 2 = 653 * 3221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 419845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (11 : ℤ)) ^ 2 = 277 * 7549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (13 : ℤ)) ^ 2 = 577 * 3617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 415781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 414973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 121577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 410957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (31 : ℤ)) ^ 2 = 29 * 70717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1028 ^ 2 + Int.natAbs ((1028 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 407773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1029 (h3 : 3 < 1029) : ∃ p : ℕ, IsLeastPrimeSumSq 1029 p ∧ p < 1029 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1029 ^ 2 + Int.natAbs ((1029 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1029 ^ 2 + Int.natAbs ((1029 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1056785 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1029 ^ 2 + Int.natAbs ((1029 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1029 ^ 2 + Int.natAbs ((1029 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 703839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1029 ^ 2 + Int.natAbs ((1029 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1029 ^ 2 + Int.natAbs ((1029 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 162109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1029 ^ 2 + Int.natAbs ((1029 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1029 ^ 2 + Int.natAbs ((1029 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 420665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1029 ^ 2 + Int.natAbs ((1029 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1029 ^ 2 + Int.natAbs ((1029 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 419033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1030 (h3 : 3 < 1030) : ∃ p : ℕ, IsLeastPrimeSumSq 1030 p ∧ p < 1030 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1030 ^ 2 + Int.natAbs ((1030 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1030 ^ 2 + Int.natAbs ((1030 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1058842 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1031 (h3 : 3 < 1031) : ∃ p : ℕ, IsLeastPrimeSumSq 1031 p ∧ p < 1031 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1060901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 423949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 72953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (7 : ℤ)) ^ 2 = 317 * 6661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 161797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 419857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (17 : ℤ)) ^ 2 = 241 * 8677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 417421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 415805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 413393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (31 : ℤ)) ^ 2 = 269 * 7669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1031 ^ 2 + Int.natAbs ((1031 : ℤ) - (37 : ℤ)) ^ 2 = 13 * 157769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1032 (h3 : 3 < 1032) : ∃ p : ℕ, IsLeastPrimeSumSq 1032 p ∧ p < 1032 := by
  refine ⟨59, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1062962 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 707955 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (5 : ℤ)) ^ 2 = 829 * 2557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (7 : ℤ)) ^ 2 = 281 * 7529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 421493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 420677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 161173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 160861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 416621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (29 : ℤ)) ^ 2 = 41 * 50513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 413405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (37 : ℤ)) ^ 2 = 661 * 3109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 409421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 408629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (47 : ℤ)) ^ 2 = 29 * 70181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1032 ^ 2 + Int.natAbs ((1032 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 404693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1033 (h3 : 3 < 1033) : ∃ p : ℕ, IsLeastPrimeSumSq 1033 p ∧ p < 1033 := by
  refine ⟨71, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1065025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (3 : ℤ)) ^ 2 = 233 * 9133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 73237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 423953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (11 : ℤ)) ^ 2 = 53 * 39841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (13 : ℤ)) ^ 2 = 61 * 34549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 419869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 419057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 160553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 415021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 121829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 411821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (41 : ℤ)) ^ 2 = 13 * 157781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (43 : ℤ)) ^ 2 = 1093 * 1873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 407857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (53 : ℤ)) ^ 2 = 37 * 54797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 403153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (61 : ℤ)) ^ 2 = 1229 * 1637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1033 ^ 2 + Int.natAbs ((1033 : ℤ) - (67 : ℤ)) ^ 2 = 5 * 400049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1034 (h3 : 3 < 1034) : ∃ p : ℕ, IsLeastPrimeSumSq 1034 p ∧ p < 1034 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1034 ^ 2 + Int.natAbs ((1034 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1034 ^ 2 + Int.natAbs ((1034 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1067090 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1034 ^ 2 + Int.natAbs ((1034 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1034 ^ 2 + Int.natAbs ((1034 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 164009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1035 (h3 : 3 < 1035) : ∃ p : ℕ, IsLeastPrimeSumSq 1035 p ∧ p < 1035 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1069157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 712083 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 426425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 163693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (11 : ℤ)) ^ 2 = 137 * 15473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (13 : ℤ)) ^ 2 = 181 * 11689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (17 : ℤ)) ^ 2 = 293 * 7193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (19 : ℤ)) ^ 2 = 977 * 2153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1035 ^ 2 + Int.natAbs ((1035 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 123257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1036 (h3 : 3 < 1036) : ∃ p : ℕ, IsLeastPrimeSumSq 1036 p ∧ p < 1036 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1071226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 428077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (5 : ℤ)) ^ 2 = 397 * 5381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 304591 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (11 : ℤ)) ^ 2 = 173 * 12277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 423965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (17 : ℤ)) ^ 2 = 109 * 19373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 421517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 419893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1036 ^ 2 + Int.natAbs ((1036 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 417469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1037 (h3 : 3 < 1037) : ∃ p : ℕ, IsLeastPrimeSumSq 1037 p ∧ p < 1037 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1037 ^ 2 + Int.natAbs ((1037 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1037 ^ 2 + Int.natAbs ((1037 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1073297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1037 ^ 2 + Int.natAbs ((1037 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1037 ^ 2 + Int.natAbs ((1037 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 428905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1038 (h3 : 3 < 1038) : ∃ p : ℕ, IsLeastPrimeSumSq 1038 p ∧ p < 1038 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1075370 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 716223 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 126149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 428081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (11 : ℤ)) ^ 2 = 89 * 23957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (13 : ℤ)) ^ 2 = 773 * 2753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 423977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1038 ^ 2 + Int.natAbs ((1038 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 423161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1039 (h3 : 3 < 1039) : ∃ p : ℕ, IsLeastPrimeSumSq 1039 p ∧ p < 1039 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1039 ^ 2 + Int.natAbs ((1039 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1039 ^ 2 + Int.natAbs ((1039 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1077445 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1040 (h3 : 3 < 1040) : ∃ p : ℕ, IsLeastPrimeSumSq 1040 p ∧ p < 1040 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1040 ^ 2 + Int.natAbs ((1040 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1040 ^ 2 + Int.natAbs ((1040 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1079522 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1040 ^ 2 + Int.natAbs ((1040 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1040 ^ 2 + Int.natAbs ((1040 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 52609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1040 ^ 2 + Int.natAbs ((1040 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1040 ^ 2 + Int.natAbs ((1040 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 430565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1040 ^ 2 + Int.natAbs ((1040 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1040 ^ 2 + Int.natAbs ((1040 : ℤ) - (7 : ℤ)) ^ 2 = 277 * 7757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1041 (h3 : 3 < 1041) : ∃ p : ℕ, IsLeastPrimeSumSq 1041 p ∧ p < 1041 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1041 ^ 2 + Int.natAbs ((1041 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1041 ^ 2 + Int.natAbs ((1041 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1081601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1041 ^ 2 + Int.natAbs ((1041 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1041 ^ 2 + Int.natAbs ((1041 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 720375 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1041 ^ 2 + Int.natAbs ((1041 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1041 ^ 2 + Int.natAbs ((1041 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 126881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1042 (h3 : 3 < 1042) : ∃ p : ℕ, IsLeastPrimeSumSq 1042 p ∧ p < 1042 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1042 ^ 2 + Int.natAbs ((1042 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1042 ^ 2 + Int.natAbs ((1042 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1083682 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1042 ^ 2 + Int.natAbs ((1042 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1042 ^ 2 + Int.natAbs ((1042 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 433057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1042 ^ 2 + Int.natAbs ((1042 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1042 ^ 2 + Int.natAbs ((1042 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 166241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1042 ^ 2 + Int.natAbs ((1042 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1042 ^ 2 + Int.natAbs ((1042 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 58297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1042 ^ 2 + Int.natAbs ((1042 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1042 ^ 2 + Int.natAbs ((1042 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 429745 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1042 ^ 2 + Int.natAbs ((1042 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1042 ^ 2 + Int.natAbs ((1042 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 428921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1043 (h3 : 3 < 1043) : ∃ p : ℕ, IsLeastPrimeSumSq 1043 p ∧ p < 1043 := by
  refine ⟨71, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1085765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 40933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 166561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 432229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 74237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 126397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 428105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 427285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (23 : ℤ)) ^ 2 = 457 * 4657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 423209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 162461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 419977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (41 : ℤ)) ^ 2 = 137 * 15269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (43 : ℤ)) ^ 2 = 977 * 2137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 415973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (53 : ℤ)) ^ 2 = 13 * 159073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 411221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (61 : ℤ)) ^ 2 = 41 * 50053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1043 ^ 2 + Int.natAbs ((1043 : ℤ) - (67 : ℤ)) ^ 2 = 5 * 408085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1044 (h3 : 3 < 1044) : ∃ p : ℕ, IsLeastPrimeSumSq 1044 p ∧ p < 1044 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1044 ^ 2 + Int.natAbs ((1044 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1044 ^ 2 + Int.natAbs ((1044 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1087850 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1044 ^ 2 + Int.natAbs ((1044 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1044 ^ 2 + Int.natAbs ((1044 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 724539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1045 (h3 : 3 < 1045) : ∃ p : ℕ, IsLeastPrimeSumSq 1045 p ∧ p < 1045 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1045 ^ 2 + Int.natAbs ((1045 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1045 ^ 2 + Int.natAbs ((1045 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1089937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1046 (h3 : 3 < 1046) : ∃ p : ℕ, IsLeastPrimeSumSq 1046 p ∧ p < 1046 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1046 ^ 2 + Int.natAbs ((1046 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1046 ^ 2 + Int.natAbs ((1046 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1092026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1046 ^ 2 + Int.natAbs ((1046 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1046 ^ 2 + Int.natAbs ((1046 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 436393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1046 ^ 2 + Int.natAbs ((1046 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1046 ^ 2 + Int.natAbs ((1046 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 53117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1046 ^ 2 + Int.natAbs ((1046 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1046 ^ 2 + Int.natAbs ((1046 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 127861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1046 ^ 2 + Int.natAbs ((1046 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1046 ^ 2 + Int.natAbs ((1046 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 127373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1046 ^ 2 + Int.natAbs ((1046 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1046 ^ 2 + Int.natAbs ((1046 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 432241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1047 (h3 : 3 < 1047) : ∃ p : ℕ, IsLeastPrimeSumSq 1047 p ∧ p < 1047 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1047 ^ 2 + Int.natAbs ((1047 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1047 ^ 2 + Int.natAbs ((1047 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1094117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1047 ^ 2 + Int.natAbs ((1047 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1047 ^ 2 + Int.natAbs ((1047 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 728715 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1048 (h3 : 3 < 1048) : ∃ p : ℕ, IsLeastPrimeSumSq 1048 p ∧ p < 1048 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1048 ^ 2 + Int.natAbs ((1048 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1048 ^ 2 + Int.natAbs ((1048 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1096210 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1049 (h3 : 3 < 1049) : ∃ p : ℕ, IsLeastPrimeSumSq 1049 p ∧ p < 1049 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1049 ^ 2 + Int.natAbs ((1049 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1049 ^ 2 + Int.natAbs ((1049 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1098305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1049 ^ 2 + Int.natAbs ((1049 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1049 ^ 2 + Int.natAbs ((1049 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 168809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1050 (h3 : 3 < 1050) : ∃ p : ℕ, IsLeastPrimeSumSq 1050 p ∧ p < 1050 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1050 ^ 2 + Int.natAbs ((1050 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1050 ^ 2 + Int.natAbs ((1050 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1100402 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1050 ^ 2 + Int.natAbs ((1050 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1050 ^ 2 + Int.natAbs ((1050 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 732903 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1050 ^ 2 + Int.natAbs ((1050 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1050 ^ 2 + Int.natAbs ((1050 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 438905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1050 ^ 2 + Int.natAbs ((1050 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1050 ^ 2 + Int.natAbs ((1050 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 312907 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1051 (h3 : 3 < 1051) : ∃ p : ℕ, IsLeastPrimeSumSq 1051 p ∧ p < 1051 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1051 ^ 2 + Int.natAbs ((1051 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1051 ^ 2 + Int.natAbs ((1051 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1102501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1051 ^ 2 + Int.natAbs ((1051 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1051 ^ 2 + Int.natAbs ((1051 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 440581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1051 ^ 2 + Int.natAbs ((1051 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1051 ^ 2 + Int.natAbs ((1051 : ℤ) - (5 : ℤ)) ^ 2 = 197 * 11161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1052 (h3 : 3 < 1052) : ∃ p : ℕ, IsLeastPrimeSumSq 1052 p ∧ p < 1052 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1052 ^ 2 + Int.natAbs ((1052 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1052 ^ 2 + Int.natAbs ((1052 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1104602 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1052 ^ 2 + Int.natAbs ((1052 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1052 ^ 2 + Int.natAbs ((1052 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 441421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1053 (h3 : 3 < 1053) : ∃ p : ℕ, IsLeastPrimeSumSq 1053 p ∧ p < 1053 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1053 ^ 2 + Int.natAbs ((1053 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1053 ^ 2 + Int.natAbs ((1053 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1106705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1053 ^ 2 + Int.natAbs ((1053 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1053 ^ 2 + Int.natAbs ((1053 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 737103 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1054 (h3 : 3 < 1054) : ∃ p : ℕ, IsLeastPrimeSumSq 1054 p ∧ p < 1054 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1108810 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 54037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (5 : ℤ)) ^ 2 = 137 * 16141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 441425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 439753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (13 : ℤ)) ^ 2 = 61 * 35977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 437257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1054 ^ 2 + Int.natAbs ((1054 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 167857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1055 (h3 : 3 < 1055) : ∃ p : ℕ, IsLeastPrimeSumSq 1055 p ∧ p < 1055 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1055 ^ 2 + Int.natAbs ((1055 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1055 ^ 2 + Int.natAbs ((1055 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1110917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1055 ^ 2 + Int.natAbs ((1055 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1055 ^ 2 + Int.natAbs ((1055 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 36389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1055 ^ 2 + Int.natAbs ((1055 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1055 ^ 2 + Int.natAbs ((1055 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 443105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1056 (h3 : 3 < 1056) : ∃ p : ℕ, IsLeastPrimeSumSq 1056 p ∧ p < 1056 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1056 ^ 2 + Int.natAbs ((1056 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1056 ^ 2 + Int.natAbs ((1056 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1113026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1056 ^ 2 + Int.natAbs ((1056 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1056 ^ 2 + Int.natAbs ((1056 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 741315 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1056 ^ 2 + Int.natAbs ((1056 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1056 ^ 2 + Int.natAbs ((1056 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 170749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1057 (h3 : 3 < 1057) : ∃ p : ℕ, IsLeastPrimeSumSq 1057 p ∧ p < 1057 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1115137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 445633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (5 : ℤ)) ^ 2 = 113 * 19681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 317107 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 442273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 441437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (17 : ℤ)) ^ 2 = 193 * 11393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (19 : ℤ)) ^ 2 = 593 * 3701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1057 ^ 2 + Int.natAbs ((1057 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 437281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1058 (h3 : 3 < 1058) : ∃ p : ℕ, IsLeastPrimeSumSq 1058 p ∧ p < 1058 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1058 ^ 2 + Int.natAbs ((1058 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1058 ^ 2 + Int.natAbs ((1058 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1117250 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1058 ^ 2 + Int.natAbs ((1058 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1058 ^ 2 + Int.natAbs ((1058 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 131317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1058 ^ 2 + Int.natAbs ((1058 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1058 ^ 2 + Int.natAbs ((1058 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 131069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1058 ^ 2 + Int.natAbs ((1058 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1058 ^ 2 + Int.natAbs ((1058 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 444793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1059 (h3 : 3 < 1059) : ∃ p : ℕ, IsLeastPrimeSumSq 1059 p ∧ p < 1059 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1119365 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 745539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (5 : ℤ)) ^ 2 = 797 * 2801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 445637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 443957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 59881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 441449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 129593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 168829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (29 : ℤ)) ^ 2 = 53 * 41177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 435653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 433193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1059 ^ 2 + Int.natAbs ((1059 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 431561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1060 (h3 : 3 < 1060) : ∃ p : ℕ, IsLeastPrimeSumSq 1060 p ∧ p < 1060 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1121482 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 172373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 447325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 54449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 171077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 130577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1060 ^ 2 + Int.natAbs ((1060 : ℤ) - (17 : ℤ)) ^ 2 = 269 * 8221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1061 (h3 : 3 < 1061) : ∃ p : ℕ, IsLeastPrimeSumSq 1061 p ∧ p < 1061 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1061 ^ 2 + Int.natAbs ((1061 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1061 ^ 2 + Int.natAbs ((1061 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1123601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1061 ^ 2 + Int.natAbs ((1061 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1061 ^ 2 + Int.natAbs ((1061 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 449017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1062 (h3 : 3 < 1062) : ∃ p : ℕ, IsLeastPrimeSumSq 1062 p ∧ p < 1062 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1062 ^ 2 + Int.natAbs ((1062 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1062 ^ 2 + Int.natAbs ((1062 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1125722 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1062 ^ 2 + Int.natAbs ((1062 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1062 ^ 2 + Int.natAbs ((1062 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 749775 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1062 ^ 2 + Int.natAbs ((1062 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1062 ^ 2 + Int.natAbs ((1062 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 77417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1062 ^ 2 + Int.natAbs ((1062 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1062 ^ 2 + Int.natAbs ((1062 : ℤ) - (7 : ℤ)) ^ 2 = 173 * 12953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1062 ^ 2 + Int.natAbs ((1062 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1062 ^ 2 + Int.natAbs ((1062 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 446489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1062 ^ 2 + Int.natAbs ((1062 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1062 ^ 2 + Int.natAbs ((1062 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 445649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1063 (h3 : 3 < 1063) : ∃ p : ℕ, IsLeastPrimeSumSq 1063 p ∧ p < 1063 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1127845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (3 : ℤ)) ^ 2 = 89 * 25321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (5 : ℤ)) ^ 2 = 97 * 23189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 449021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 131569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 60337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 444817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 443981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (23 : ℤ)) ^ 2 = 29 * 76261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1063 ^ 2 + Int.natAbs ((1063 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 439825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1064 (h3 : 3 < 1064) : ∃ p : ℕ, IsLeastPrimeSumSq 1064 p ∧ p < 1064 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1064 ^ 2 + Int.natAbs ((1064 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1064 ^ 2 + Int.natAbs ((1064 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1129970 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1064 ^ 2 + Int.natAbs ((1064 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1064 ^ 2 + Int.natAbs ((1064 : ℤ) - (3 : ℤ)) ^ 2 = 73 * 30929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1064 ^ 2 + Int.natAbs ((1064 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1064 ^ 2 + Int.natAbs ((1064 : ℤ) - (5 : ℤ)) ^ 2 = 1193 * 1889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1064 ^ 2 + Int.natAbs ((1064 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1064 ^ 2 + Int.natAbs ((1064 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 449869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1064 ^ 2 + Int.natAbs ((1064 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1064 ^ 2 + Int.natAbs ((1064 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 448181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1065 (h3 : 3 < 1065) : ∃ p : ℕ, IsLeastPrimeSumSq 1065 p ∧ p < 1065 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1065 ^ 2 + Int.natAbs ((1065 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1065 ^ 2 + Int.natAbs ((1065 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1132097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1065 ^ 2 + Int.natAbs ((1065 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1065 ^ 2 + Int.natAbs ((1065 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 754023 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1065 ^ 2 + Int.natAbs ((1065 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1065 ^ 2 + Int.natAbs ((1065 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 451565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1065 ^ 2 + Int.natAbs ((1065 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1065 ^ 2 + Int.natAbs ((1065 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 173353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1066 (h3 : 3 < 1066) : ∃ p : ℕ, IsLeastPrimeSumSq 1066 p ∧ p < 1066 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1066 ^ 2 + Int.natAbs ((1066 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1066 ^ 2 + Int.natAbs ((1066 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1134226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1066 ^ 2 + Int.natAbs ((1066 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1066 ^ 2 + Int.natAbs ((1066 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 453265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1066 ^ 2 + Int.natAbs ((1066 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1066 ^ 2 + Int.natAbs ((1066 : ℤ) - (5 : ℤ)) ^ 2 = 109 * 20753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1067 (h3 : 3 < 1067) : ∃ p : ℕ, IsLeastPrimeSumSq 1067 p ∧ p < 1067 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1136357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 454117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 42761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (7 : ℤ)) ^ 2 = 641 * 3529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 450725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 449881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (17 : ℤ)) ^ 2 = 1009 * 2221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 172061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 445685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (29 : ℤ)) ^ 2 = 17 * 130349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 442357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (37 : ℤ)) ^ 2 = 29 * 75841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 438233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1067 ^ 2 + Int.natAbs ((1067 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 437413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1068 (h3 : 3 < 1068) : ∃ p : ℕ, IsLeastPrimeSumSq 1068 p ∧ p < 1068 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1068 ^ 2 + Int.natAbs ((1068 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1068 ^ 2 + Int.natAbs ((1068 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1138490 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1068 ^ 2 + Int.natAbs ((1068 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1068 ^ 2 + Int.natAbs ((1068 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 758283 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1068 ^ 2 + Int.natAbs ((1068 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1068 ^ 2 + Int.natAbs ((1068 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 174661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1068 ^ 2 + Int.natAbs ((1068 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1068 ^ 2 + Int.natAbs ((1068 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 453269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1069 (h3 : 3 < 1069) : ∃ p : ℕ, IsLeastPrimeSumSq 1069 p ∧ p < 1069 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1069 ^ 2 + Int.natAbs ((1069 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1069 ^ 2 + Int.natAbs ((1069 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1140625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1070 (h3 : 3 < 1070) : ∃ p : ℕ, IsLeastPrimeSumSq 1070 p ∧ p < 1070 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1070 ^ 2 + Int.natAbs ((1070 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1070 ^ 2 + Int.natAbs ((1070 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1142762 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1070 ^ 2 + Int.natAbs ((1070 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1070 ^ 2 + Int.natAbs ((1070 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 134317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1070 ^ 2 + Int.natAbs ((1070 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1070 ^ 2 + Int.natAbs ((1070 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 455825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1070 ^ 2 + Int.natAbs ((1070 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1070 ^ 2 + Int.natAbs ((1070 : ℤ) - (7 : ℤ)) ^ 2 = 1153 * 1973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1070 ^ 2 + Int.natAbs ((1070 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1070 ^ 2 + Int.natAbs ((1070 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 174337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1071 (h3 : 3 < 1071) : ∃ p : ℕ, IsLeastPrimeSumSq 1071 p ∧ p < 1071 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1071 ^ 2 + Int.natAbs ((1071 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1071 ^ 2 + Int.natAbs ((1071 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1144901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1071 ^ 2 + Int.natAbs ((1071 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1071 ^ 2 + Int.natAbs ((1071 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 762555 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1071 ^ 2 + Int.natAbs ((1071 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1071 ^ 2 + Int.natAbs ((1071 : ℤ) - (5 : ℤ)) ^ 2 = 569 * 4013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1071 ^ 2 + Int.natAbs ((1071 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1071 ^ 2 + Int.natAbs ((1071 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 325591 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1072 (h3 : 3 < 1072) : ∃ p : ℕ, IsLeastPrimeSumSq 1072 p ∧ p < 1072 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1072 ^ 2 + Int.natAbs ((1072 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1072 ^ 2 + Int.natAbs ((1072 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1147042 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1072 ^ 2 + Int.natAbs ((1072 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1072 ^ 2 + Int.natAbs ((1072 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 458389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1072 ^ 2 + Int.natAbs ((1072 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1072 ^ 2 + Int.natAbs ((1072 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 134569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1073 (h3 : 3 < 1073) : ∃ p : ℕ, IsLeastPrimeSumSq 1073 p ∧ p < 1073 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1149185 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 176633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 37573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 457537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 175321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (13 : ℤ)) ^ 2 = 89 * 25561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 453293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 452449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (23 : ℤ)) ^ 2 = 461 * 4889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 448253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (31 : ℤ)) ^ 2 = 157 * 14249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 444925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1073 ^ 2 + Int.natAbs ((1073 : ℤ) - (41 : ℤ)) ^ 2 = 73 * 30361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1074 (h3 : 3 < 1074) : ∃ p : ℕ, IsLeastPrimeSumSq 1074 p ∧ p < 1074 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1074 ^ 2 + Int.natAbs ((1074 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1074 ^ 2 + Int.natAbs ((1074 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1151330 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1074 ^ 2 + Int.natAbs ((1074 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1074 ^ 2 + Int.natAbs ((1074 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 766839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1075 (h3 : 3 < 1075) : ∃ p : ℕ, IsLeastPrimeSumSq 1075 p ∧ p < 1075 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1153477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 177293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 460105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 79181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (11 : ℤ)) ^ 2 = 661 * 3461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (13 : ℤ)) ^ 2 = 937 * 2437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (17 : ℤ)) ^ 2 = 181 * 12569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1075 ^ 2 + Int.natAbs ((1075 : ℤ) - (19 : ℤ)) ^ 2 = 281 * 8081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1076 (h3 : 3 < 1076) : ∃ p : ℕ, IsLeastPrimeSumSq 1076 p ∧ p < 1076 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1076 ^ 2 + Int.natAbs ((1076 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1076 ^ 2 + Int.natAbs ((1076 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1155626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1076 ^ 2 + Int.natAbs ((1076 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1076 ^ 2 + Int.natAbs ((1076 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 461821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1076 ^ 2 + Int.natAbs ((1076 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1076 ^ 2 + Int.natAbs ((1076 : ℤ) - (5 : ℤ)) ^ 2 = 97 * 23761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1076 ^ 2 + Int.natAbs ((1076 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1076 ^ 2 + Int.natAbs ((1076 : ℤ) - (7 : ℤ)) ^ 2 = 401 * 5737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1077 (h3 : 3 < 1077) : ∃ p : ℕ, IsLeastPrimeSumSq 1077 p ∧ p < 1077 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1077 ^ 2 + Int.natAbs ((1077 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1077 ^ 2 + Int.natAbs ((1077 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1157777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1077 ^ 2 + Int.natAbs ((1077 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1077 ^ 2 + Int.natAbs ((1077 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 771135 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1078 (h3 : 3 < 1078) : ∃ p : ℕ, IsLeastPrimeSumSq 1078 p ∧ p < 1078 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1078 ^ 2 + Int.natAbs ((1078 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1078 ^ 2 + Int.natAbs ((1078 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1159930 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1078 ^ 2 + Int.natAbs ((1078 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1078 ^ 2 + Int.natAbs ((1078 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 79921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1079 (h3 : 3 < 1079) : ∃ p : ℕ, IsLeastPrimeSumSq 1079 p ∧ p < 1079 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1162085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (3 : ℤ)) ^ 2 = 457 * 5081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 62641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 462685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 460973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 176969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 458417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (19 : ℤ)) ^ 2 = 41 * 55801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 134081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (29 : ℤ)) ^ 2 = 89 * 25469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 452509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 450001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1079 ^ 2 + Int.natAbs ((1079 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 448337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1080 (h3 : 3 < 1080) : ∃ p : ℕ, IsLeastPrimeSumSq 1080 p ∧ p < 1080 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1164242 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 775443 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 464405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 136337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 135833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (13 : ℤ)) ^ 2 = 1381 * 1669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 56009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1080 ^ 2 + Int.natAbs ((1080 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 176317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1081 (h3 : 3 < 1081) : ∃ p : ℕ, IsLeastPrimeSumSq 1081 p ∧ p < 1081 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1081 ^ 2 + Int.natAbs ((1081 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1081 ^ 2 + Int.natAbs ((1081 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1166401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1081 ^ 2 + Int.natAbs ((1081 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1081 ^ 2 + Int.natAbs ((1081 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 466129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1081 ^ 2 + Int.natAbs ((1081 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1081 ^ 2 + Int.natAbs ((1081 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 178949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1081 ^ 2 + Int.natAbs ((1081 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1081 ^ 2 + Int.natAbs ((1081 : ℤ) - (7 : ℤ)) ^ 2 = 113 * 20549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1082 (h3 : 3 < 1082) : ∃ p : ℕ, IsLeastPrimeSumSq 1082 p ∧ p < 1082 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1082 ^ 2 + Int.natAbs ((1082 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1082 ^ 2 + Int.natAbs ((1082 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1168562 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1082 ^ 2 + Int.natAbs ((1082 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1082 ^ 2 + Int.natAbs ((1082 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 466993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1082 ^ 2 + Int.natAbs ((1082 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1082 ^ 2 + Int.natAbs ((1082 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 179281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1083 (h3 : 3 < 1083) : ∃ p : ℕ, IsLeastPrimeSumSq 1083 p ∧ p < 1083 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1083 ^ 2 + Int.natAbs ((1083 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1083 ^ 2 + Int.natAbs ((1083 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1170725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1083 ^ 2 + Int.natAbs ((1083 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1083 ^ 2 + Int.natAbs ((1083 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 779763 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1083 ^ 2 + Int.natAbs ((1083 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1083 ^ 2 + Int.natAbs ((1083 : ℤ) - (5 : ℤ)) ^ 2 = 677 * 3449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1083 ^ 2 + Int.natAbs ((1083 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1083 ^ 2 + Int.natAbs ((1083 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 466133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1083 ^ 2 + Int.natAbs ((1083 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1083 ^ 2 + Int.natAbs ((1083 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 178621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1084 (h3 : 3 < 1084) : ∃ p : ℕ, IsLeastPrimeSumSq 1084 p ∧ p < 1084 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1084 ^ 2 + Int.natAbs ((1084 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1084 ^ 2 + Int.natAbs ((1084 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1172890 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1084 ^ 2 + Int.natAbs ((1084 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1084 ^ 2 + Int.natAbs ((1084 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 63341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1085 (h3 : 3 < 1085) : ∃ p : ℕ, IsLeastPrimeSumSq 1085 p ∧ p < 1085 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1085 ^ 2 + Int.natAbs ((1085 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1085 ^ 2 + Int.natAbs ((1085 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1175057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1086 (h3 : 3 < 1086) : ∃ p : ℕ, IsLeastPrimeSumSq 1086 p ∧ p < 1086 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1086 ^ 2 + Int.natAbs ((1086 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1086 ^ 2 + Int.natAbs ((1086 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1177226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1086 ^ 2 + Int.natAbs ((1086 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1086 ^ 2 + Int.natAbs ((1086 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 784095 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1087 (h3 : 3 < 1087) : ∃ p : ℕ, IsLeastPrimeSumSq 1087 p ∧ p < 1087 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1087 ^ 2 + Int.natAbs ((1087 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1087 ^ 2 + Int.natAbs ((1087 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1179397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1087 ^ 2 + Int.natAbs ((1087 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1087 ^ 2 + Int.natAbs ((1087 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 471325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1087 ^ 2 + Int.natAbs ((1087 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1087 ^ 2 + Int.natAbs ((1087 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 57373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1087 ^ 2 + Int.natAbs ((1087 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1087 ^ 2 + Int.natAbs ((1087 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 180613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1087 ^ 2 + Int.natAbs ((1087 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1087 ^ 2 + Int.natAbs ((1087 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 467869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1087 ^ 2 + Int.natAbs ((1087 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1087 ^ 2 + Int.natAbs ((1087 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 467009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1088 (h3 : 3 < 1088) : ∃ p : ℕ, IsLeastPrimeSumSq 1088 p ∧ p < 1088 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1088 ^ 2 + Int.natAbs ((1088 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1088 ^ 2 + Int.natAbs ((1088 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1181570 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1088 ^ 2 + Int.natAbs ((1088 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1088 ^ 2 + Int.natAbs ((1088 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 181613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1088 ^ 2 + Int.natAbs ((1088 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1088 ^ 2 + Int.natAbs ((1088 : ℤ) - (5 : ℤ)) ^ 2 = 101 * 23333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1088 ^ 2 + Int.natAbs ((1088 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1088 ^ 2 + Int.natAbs ((1088 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 470461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1088 ^ 2 + Int.natAbs ((1088 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1088 ^ 2 + Int.natAbs ((1088 : ℤ) - (11 : ℤ)) ^ 2 = 809 * 2897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1089 (h3 : 3 < 1089) : ∃ p : ℕ, IsLeastPrimeSumSq 1089 p ∧ p < 1089 := by
  refine ⟨53, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1183745 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 788439 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 138881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 471329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 469601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (13 : ℤ)) ^ 2 = 277 * 8461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 467021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (19 : ℤ)) ^ 2 = 89 * 26189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (23 : ℤ)) ^ 2 = 89 * 26093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (29 : ℤ)) ^ 2 = 61 * 37861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 461057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 458525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 456845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (43 : ℤ)) ^ 2 = 641 * 3557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1089 ^ 2 + Int.natAbs ((1089 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 454337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1090 (h3 : 3 < 1090) : ∃ p : ℕ, IsLeastPrimeSumSq 1090 p ∧ p < 1090 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1090 ^ 2 + Int.natAbs ((1090 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1090 ^ 2 + Int.natAbs ((1090 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1185922 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1090 ^ 2 + Int.natAbs ((1090 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1090 ^ 2 + Int.natAbs ((1090 : ℤ) - (3 : ℤ)) ^ 2 = 373 * 6353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1090 ^ 2 + Int.natAbs ((1090 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1090 ^ 2 + Int.natAbs ((1090 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 473065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1090 ^ 2 + Int.natAbs ((1090 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1090 ^ 2 + Int.natAbs ((1090 : ℤ) - (7 : ℤ)) ^ 2 = 233 * 10133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1090 ^ 2 + Int.natAbs ((1090 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1090 ^ 2 + Int.natAbs ((1090 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 138373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1090 ^ 2 + Int.natAbs ((1090 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1090 ^ 2 + Int.natAbs ((1090 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 57269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1091 (h3 : 3 < 1091) : ∃ p : ℕ, IsLeastPrimeSumSq 1091 p ∧ p < 1091 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1091 ^ 2 + Int.natAbs ((1091 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1091 ^ 2 + Int.natAbs ((1091 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1188101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1091 ^ 2 + Int.natAbs ((1091 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1091 ^ 2 + Int.natAbs ((1091 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 474805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1091 ^ 2 + Int.natAbs ((1091 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1091 ^ 2 + Int.natAbs ((1091 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 81713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1091 ^ 2 + Int.natAbs ((1091 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1091 ^ 2 + Int.natAbs ((1091 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 181949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1092 (h3 : 3 < 1092) : ∃ p : ℕ, IsLeastPrimeSumSq 1092 p ∧ p < 1092 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1092 ^ 2 + Int.natAbs ((1092 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1092 ^ 2 + Int.natAbs ((1092 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1190282 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1092 ^ 2 + Int.natAbs ((1092 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1092 ^ 2 + Int.natAbs ((1092 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 792795 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1092 ^ 2 + Int.natAbs ((1092 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1092 ^ 2 + Int.natAbs ((1092 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 139649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1092 ^ 2 + Int.natAbs ((1092 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1092 ^ 2 + Int.natAbs ((1092 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 338527 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1092 ^ 2 + Int.natAbs ((1092 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1092 ^ 2 + Int.natAbs ((1092 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 472205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1092 ^ 2 + Int.natAbs ((1092 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1092 ^ 2 + Int.natAbs ((1092 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 471341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1093 (h3 : 3 < 1093) : ∃ p : ℕ, IsLeastPrimeSumSq 1093 p ∧ p < 1093 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1093 ^ 2 + Int.natAbs ((1093 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1093 ^ 2 + Int.natAbs ((1093 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1192465 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1094 (h3 : 3 < 1094) : ∃ p : ℕ, IsLeastPrimeSumSq 1094 p ∧ p < 1094 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1094 ^ 2 + Int.natAbs ((1094 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1094 ^ 2 + Int.natAbs ((1094 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1194650 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1095 (h3 : 3 < 1095) : ∃ p : ℕ, IsLeastPrimeSumSq 1095 p ∧ p < 1095 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1095 ^ 2 + Int.natAbs ((1095 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1095 ^ 2 + Int.natAbs ((1095 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1196837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1095 ^ 2 + Int.natAbs ((1095 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1095 ^ 2 + Int.natAbs ((1095 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 797163 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1095 ^ 2 + Int.natAbs ((1095 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1095 ^ 2 + Int.natAbs ((1095 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 477425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1096 (h3 : 3 < 1096) : ∃ p : ℕ, IsLeastPrimeSumSq 1096 p ∧ p < 1096 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1096 ^ 2 + Int.natAbs ((1096 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1096 ^ 2 + Int.natAbs ((1096 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1199026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1096 ^ 2 + Int.natAbs ((1096 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1096 ^ 2 + Int.natAbs ((1096 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 479173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1096 ^ 2 + Int.natAbs ((1096 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1096 ^ 2 + Int.natAbs ((1096 : ℤ) - (5 : ℤ)) ^ 2 = 1117 * 2141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1097 (h3 : 3 < 1097) : ∃ p : ℕ, IsLeastPrimeSumSq 1097 p ∧ p < 1097 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1097 ^ 2 + Int.natAbs ((1097 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1097 ^ 2 + Int.natAbs ((1097 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1201217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1097 ^ 2 + Int.natAbs ((1097 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1097 ^ 2 + Int.natAbs ((1097 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 480049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1098 (h3 : 3 < 1098) : ∃ p : ℕ, IsLeastPrimeSumSq 1098 p ∧ p < 1098 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1098 ^ 2 + Int.natAbs ((1098 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1098 ^ 2 + Int.natAbs ((1098 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1203410 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1098 ^ 2 + Int.natAbs ((1098 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1098 ^ 2 + Int.natAbs ((1098 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 801543 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1099 (h3 : 3 < 1099) : ∃ p : ℕ, IsLeastPrimeSumSq 1099 p ∧ p < 1099 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1099 ^ 2 + Int.natAbs ((1099 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1099 ^ 2 + Int.natAbs ((1099 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1205605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1099 ^ 2 + Int.natAbs ((1099 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1099 ^ 2 + Int.natAbs ((1099 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 185309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1099 ^ 2 + Int.natAbs ((1099 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1099 ^ 2 + Int.natAbs ((1099 : ℤ) - (5 : ℤ)) ^ 2 = 277 * 8681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1099 ^ 2 + Int.natAbs ((1099 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1099 ^ 2 + Int.natAbs ((1099 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 480053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1099 ^ 2 + Int.natAbs ((1099 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1099 ^ 2 + Int.natAbs ((1099 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 478309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1100 (h3 : 3 < 1100) : ∃ p : ℕ, IsLeastPrimeSumSq 1100 p ∧ p < 1100 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1207802 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 83221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 481805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 184973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 217811 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 64637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (17 : ℤ)) ^ 2 = 317 * 7517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1100 ^ 2 + Int.natAbs ((1100 : ℤ) - (19 : ℤ)) ^ 2 = 1453 * 1637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)

private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
  · exact exists_960 h0
  · exact exists_961 h0
  · exact exists_962 h0
  · exact exists_963 h0
  · exact exists_964 h0
  · exact exists_965 h0
  · exact exists_966 h0
  · exact exists_967 h0
  · exact exists_968 h0
  · exact exists_969 h0
  · exact exists_970 h0
  · exact exists_971 h0
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
  · exact exists_985 h0
  · exact exists_986 h0
  · exact exists_987 h0
  · exact exists_988 h0
  · exact exists_989 h0
  · exact exists_990 h0
  · exact exists_991 h0
  · exact exists_992 h0
  · exact exists_993 h0
  · exact exists_994 h0
  · exact exists_995 h0
  · exact exists_996 h0
  · exact exists_997 h0
  · exact exists_998 h0
  · exact exists_999 h0
  · exact exists_1000 h0
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
  · exact exists_1005 h0
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
  · exact exists_1010 h0
  · exact exists_1011 h0
  · exact exists_1012 h0
  · exact exists_1013 h0
  · exact exists_1014 h0
  · exact exists_1015 h0
  · exact exists_1016 h0
  · exact exists_1017 h0
  · exact exists_1018 h0
  · exact exists_1019 h0
  · exact exists_1020 h0
  · exact exists_1021 h0
  · exact exists_1022 h0
  · exact exists_1023 h0
  · exact exists_1024 h0
  · exact exists_1025 h0
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
  · exact exists_1030 h0
  · exact exists_1031 h0
  · exact exists_1032 h0
  · exact exists_1033 h0
  · exact exists_1034 h0
  · exact exists_1035 h0
  · exact exists_1036 h0
  · exact exists_1037 h0
  · exact exists_1038 h0
  · exact exists_1039 h0
  · exact exists_1040 h0
  · exact exists_1041 h0
  · exact exists_1042 h0
  · exact exists_1043 h0
  · exact exists_1044 h0
  · exact exists_1045 h0
  · exact exists_1046 h0
  · exact exists_1047 h0
  · exact exists_1048 h0
  · exact exists_1049 h0
  · exact exists_1050 h0
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1051 h0
  · exact exists_1052 h0
  · exact exists_1053 h0
  · exact exists_1054 h0
  · exact exists_1055 h0
  · exact exists_1056 h0
  · exact exists_1057 h0
  · exact exists_1058 h0
  · exact exists_1059 h0
  · exact exists_1060 h0
  · exact exists_1061 h0
  · exact exists_1062 h0
  · exact exists_1063 h0
  · exact exists_1064 h0
  · exact exists_1065 h0
  · exact exists_1066 h0
  · exact exists_1067 h0
  · exact exists_1068 h0
  · exact exists_1069 h0
  · exact exists_1070 h0
  · exact exists_1071 h0
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
  · exact exists_1079 h0
  · exact exists_1080 h0
  · exact exists_1081 h0
  · exact exists_1082 h0
  · exact exists_1083 h0
  · exact exists_1084 h0
  · exact exists_1085 h0
  · exact exists_1086 h0
  · exact exists_1087 h0
  · exact exists_1088 h0
  · exact exists_1089 h0
  · exact exists_1090 h0
  · exact exists_1091 h0
  · exact exists_1092 h0
  · exact exists_1093 h0
  · exact exists_1094 h0
  · exact exists_1095 h0
  · exact exists_1096 h0
  · exact exists_1097 h0
  · exact exists_1098 h0
  · exact exists_1099 h0
  · exact exists_1100 h0

private theorem of_range (n : ℕ) (hlo : 951 ≤ n) (hN : n ≤ 1100) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n hlo (Nat.lt_succ_iff.mp h976) h0
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051) h0
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076) h0
  exact block_1076_1100 n h1076 hN h0

def H1 : Prop := ∀ n : ℕ, 950 < n → n ≤ 1100 → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

def H2 : Prop := ∀ n : ℕ, 1100 < n → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 951 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1100
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
