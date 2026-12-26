import OMAReductions.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281158.R1.H2.R1.H2.R1.H2.R1 at n = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281158

private theorem exists_651 (h3 : 3 < 651) : ∃ p : ℕ, IsLeastPrimeSumSq 651 p ∧ p < 651 := by
  refine ⟨67, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 422501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 281235 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (5 : ℤ)) ^ 2 = 229 * 3673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 119791 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (11 : ℤ)) ^ 2 = 337 * 2473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 166169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (17 : ℤ)) ^ 2 = 61 * 13537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 164645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 163637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 162137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (31 : ℤ)) ^ 2 = 29 * 27869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (37 : ℤ)) ^ 2 = 401 * 1997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (41 : ℤ)) ^ 2 = 53 * 15017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 158693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (47 : ℤ)) ^ 2 = 181 * 4357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 156281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 154853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (651 ^ 2 + Int.natAbs ((651 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 651 ^ 2 + Int.natAbs ((651 : ℤ) - (61 : ℤ)) ^ 2 = 13 * 59377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_652 (h3 : 3 < 652) : ∃ p : ℕ, IsLeastPrimeSumSq 652 p ∧ p < 652 := by
  refine ⟨59, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 423802 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 169261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 64901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (7 : ℤ)) ^ 2 = 61 * 13789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 167197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 166685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (17 : ℤ)) ^ 2 = 433 * 1913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (19 : ℤ)) ^ 2 = 53 * 15581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 164149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (29 : ℤ)) ^ 2 = 181 * 4493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 162149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (37 : ℤ)) ^ 2 = 29 * 27701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 159685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 159197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (47 : ℤ)) ^ 2 = 17 * 46537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (652 ^ 2 + Int.natAbs ((652 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 652 ^ 2 + Int.natAbs ((652 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 156781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_653 (h3 : 3 < 653) : ∃ p : ℕ, IsLeastPrimeSumSq 653 p ∧ p < 653 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (653 ^ 2 + Int.natAbs ((653 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 653 ^ 2 + Int.natAbs ((653 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 425105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_654 (h3 : 3 < 654) : ∃ p : ℕ, IsLeastPrimeSumSq 654 p ∧ p < 654 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (654 ^ 2 + Int.natAbs ((654 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 654 ^ 2 + Int.natAbs ((654 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 426410 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (654 ^ 2 + Int.natAbs ((654 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 654 ^ 2 + Int.natAbs ((654 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 283839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (654 ^ 2 + Int.natAbs ((654 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 654 ^ 2 + Int.natAbs ((654 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 29273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (654 ^ 2 + Int.natAbs ((654 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 654 ^ 2 + Int.natAbs ((654 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 169265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (654 ^ 2 + Int.natAbs ((654 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 654 ^ 2 + Int.natAbs ((654 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 168233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_655 (h3 : 3 < 655) : ∃ p : ℕ, IsLeastPrimeSumSq 655 p ∧ p < 655 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (655 ^ 2 + Int.natAbs ((655 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 655 ^ 2 + Int.natAbs ((655 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 427717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_656 (h3 : 3 < 656) : ∃ p : ℕ, IsLeastPrimeSumSq 656 p ∧ p < 656 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (656 ^ 2 + Int.natAbs ((656 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 656 ^ 2 + Int.natAbs ((656 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 429026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (656 ^ 2 + Int.natAbs ((656 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 656 ^ 2 + Int.natAbs ((656 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 171349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (656 ^ 2 + Int.natAbs ((656 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 656 ^ 2 + Int.natAbs ((656 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 29453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_657 (h3 : 3 < 657) : ∃ p : ℕ, IsLeastPrimeSumSq 657 p ∧ p < 657 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (657 ^ 2 + Int.natAbs ((657 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 657 ^ 2 + Int.natAbs ((657 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 430337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (657 ^ 2 + Int.natAbs ((657 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 657 ^ 2 + Int.natAbs ((657 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 286455 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (657 ^ 2 + Int.natAbs ((657 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 657 ^ 2 + Int.natAbs ((657 : ℤ) - (5 : ℤ)) ^ 2 = 197 * 4349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_658 (h3 : 3 < 658) : ∃ p : ℕ, IsLeastPrimeSumSq 658 p ∧ p < 658 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (658 ^ 2 + Int.natAbs ((658 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 658 ^ 2 + Int.natAbs ((658 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 431650 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (658 ^ 2 + Int.natAbs ((658 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 658 ^ 2 + Int.natAbs ((658 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 23297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_659 (h3 : 3 < 659) : ∃ p : ℕ, IsLeastPrimeSumSq 659 p ∧ p < 659 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (659 ^ 2 + Int.natAbs ((659 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 659 ^ 2 + Int.natAbs ((659 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 432965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (659 ^ 2 + Int.natAbs ((659 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 659 ^ 2 + Int.natAbs ((659 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 66509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_660 (h3 : 3 < 660) : ∃ p : ℕ, IsLeastPrimeSumSq 660 p ∧ p < 660 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (660 ^ 2 + Int.natAbs ((660 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 660 ^ 2 + Int.natAbs ((660 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 434282 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (660 ^ 2 + Int.natAbs ((660 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 660 ^ 2 + Int.natAbs ((660 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 289083 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (660 ^ 2 + Int.natAbs ((660 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 660 ^ 2 + Int.natAbs ((660 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 172925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_661 (h3 : 3 < 661) : ∃ p : ℕ, IsLeastPrimeSumSq 661 p ∧ p < 661 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (661 ^ 2 + Int.natAbs ((661 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 661 ^ 2 + Int.natAbs ((661 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 435601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (661 ^ 2 + Int.natAbs ((661 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 661 ^ 2 + Int.natAbs ((661 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 173977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_662 (h3 : 3 < 662) : ∃ p : ℕ, IsLeastPrimeSumSq 662 p ∧ p < 662 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (662 ^ 2 + Int.natAbs ((662 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 662 ^ 2 + Int.natAbs ((662 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 436922 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (662 ^ 2 + Int.natAbs ((662 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 662 ^ 2 + Int.natAbs ((662 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 174505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_663 (h3 : 3 < 663) : ∃ p : ℕ, IsLeastPrimeSumSq 663 p ∧ p < 663 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (663 ^ 2 + Int.natAbs ((663 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 663 ^ 2 + Int.natAbs ((663 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 438245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (663 ^ 2 + Int.natAbs ((663 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 663 ^ 2 + Int.natAbs ((663 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 291723 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_664 (h3 : 3 < 664) : ∃ p : ℕ, IsLeastPrimeSumSq 664 p ∧ p < 664 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (664 ^ 2 + Int.natAbs ((664 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 664 ^ 2 + Int.natAbs ((664 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 439570 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_665 (h3 : 3 < 665) : ∃ p : ℕ, IsLeastPrimeSumSq 665 p ∧ p < 665 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (665 ^ 2 + Int.natAbs ((665 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 665 ^ 2 + Int.natAbs ((665 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 440897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (665 ^ 2 + Int.natAbs ((665 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 665 ^ 2 + Int.natAbs ((665 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 30361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (665 ^ 2 + Int.natAbs ((665 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 665 ^ 2 + Int.natAbs ((665 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 175565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (665 ^ 2 + Int.natAbs ((665 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 665 ^ 2 + Int.natAbs ((665 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 125027 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (665 ^ 2 + Int.natAbs ((665 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 665 ^ 2 + Int.natAbs ((665 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 51173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (665 ^ 2 + Int.natAbs ((665 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 665 ^ 2 + Int.natAbs ((665 : ℤ) - (13 : ℤ)) ^ 2 = 149 * 5821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_666 (h3 : 3 < 666) : ∃ p : ℕ, IsLeastPrimeSumSq 666 p ∧ p < 666 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (666 ^ 2 + Int.natAbs ((666 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 666 ^ 2 + Int.natAbs ((666 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 442226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (666 ^ 2 + Int.natAbs ((666 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 666 ^ 2 + Int.natAbs ((666 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 294375 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (666 ^ 2 + Int.natAbs ((666 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 666 ^ 2 + Int.natAbs ((666 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 67729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_667 (h3 : 3 < 667) : ∃ p : ℕ, IsLeastPrimeSumSq 667 p ∧ p < 667 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (667 ^ 2 + Int.natAbs ((667 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 667 ^ 2 + Int.natAbs ((667 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 443557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (667 ^ 2 + Int.natAbs ((667 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 667 ^ 2 + Int.natAbs ((667 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 177157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (667 ^ 2 + Int.natAbs ((667 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 667 ^ 2 + Int.natAbs ((667 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 51949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (667 ^ 2 + Int.natAbs ((667 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 667 ^ 2 + Int.natAbs ((667 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 23797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (667 ^ 2 + Int.natAbs ((667 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 667 ^ 2 + Int.natAbs ((667 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 175045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (667 ^ 2 + Int.natAbs ((667 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 667 ^ 2 + Int.natAbs ((667 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 174521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_668 (h3 : 3 < 668) : ∃ p : ℕ, IsLeastPrimeSumSq 668 p ∧ p < 668 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (668 ^ 2 + Int.natAbs ((668 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 668 ^ 2 + Int.natAbs ((668 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 444890 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (668 ^ 2 + Int.natAbs ((668 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 668 ^ 2 + Int.natAbs ((668 : ℤ) - (3 : ℤ)) ^ 2 = 257 * 3457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_669 (h3 : 3 < 669) : ∃ p : ℕ, IsLeastPrimeSumSq 669 p ∧ p < 669 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (669 ^ 2 + Int.natAbs ((669 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 669 ^ 2 + Int.natAbs ((669 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 446225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (669 ^ 2 + Int.natAbs ((669 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 669 ^ 2 + Int.natAbs ((669 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 297039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_670 (h3 : 3 < 670) : ∃ p : ℕ, IsLeastPrimeSumSq 670 p ∧ p < 670 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (670 ^ 2 + Int.natAbs ((670 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 670 ^ 2 + Int.natAbs ((670 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 447562 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (670 ^ 2 + Int.natAbs ((670 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 670 ^ 2 + Int.natAbs ((670 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 68753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (670 ^ 2 + Int.natAbs ((670 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 670 ^ 2 + Int.natAbs ((670 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 178225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_671 (h3 : 3 < 671) : ∃ p : ℕ, IsLeastPrimeSumSq 671 p ∧ p < 671 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (671 ^ 2 + Int.natAbs ((671 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 671 ^ 2 + Int.natAbs ((671 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 448901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (671 ^ 2 + Int.natAbs ((671 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 671 ^ 2 + Int.natAbs ((671 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 179293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_672 (h3 : 3 < 672) : ∃ p : ℕ, IsLeastPrimeSumSq 672 p ∧ p < 672 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 450242 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 299715 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 24229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 127687 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 177701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 177173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (17 : ℤ)) ^ 2 = 113 * 7793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (19 : ℤ)) ^ 2 = 101 * 8693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 174557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 66541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 172493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (37 : ℤ)) ^ 2 = 41 * 20849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 169949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (672 ^ 2 + Int.natAbs ((672 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 672 ^ 2 + Int.natAbs ((672 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 169445 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_673 (h3 : 3 < 673) : ∃ p : ℕ, IsLeastPrimeSumSq 673 p ∧ p < 673 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (673 ^ 2 + Int.natAbs ((673 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 673 ^ 2 + Int.natAbs ((673 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 451585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (673 ^ 2 + Int.natAbs ((673 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 673 ^ 2 + Int.natAbs ((673 : ℤ) - (3 : ℤ)) ^ 2 = 101 * 8929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_674 (h3 : 3 < 674) : ∃ p : ℕ, IsLeastPrimeSumSq 674 p ∧ p < 674 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (674 ^ 2 + Int.natAbs ((674 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 674 ^ 2 + Int.natAbs ((674 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 452930 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_675 (h3 : 3 < 675) : ∃ p : ℕ, IsLeastPrimeSumSq 675 p ∧ p < 675 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (675 ^ 2 + Int.natAbs ((675 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 675 ^ 2 + Int.natAbs ((675 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 454277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (675 ^ 2 + Int.natAbs ((675 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 675 ^ 2 + Int.natAbs ((675 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 302403 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (675 ^ 2 + Int.natAbs ((675 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 675 ^ 2 + Int.natAbs ((675 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 180905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (675 ^ 2 + Int.natAbs ((675 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 675 ^ 2 + Int.natAbs ((675 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 69373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_676 (h3 : 3 < 676) : ∃ p : ℕ, IsLeastPrimeSumSq 676 p ∧ p < 676 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (676 ^ 2 + Int.natAbs ((676 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 676 ^ 2 + Int.natAbs ((676 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 455626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (676 ^ 2 + Int.natAbs ((676 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 676 ^ 2 + Int.natAbs ((676 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 181981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_677 (h3 : 3 < 677) : ∃ p : ℕ, IsLeastPrimeSumSq 677 p ∧ p < 677 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (677 ^ 2 + Int.natAbs ((677 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 677 ^ 2 + Int.natAbs ((677 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 456977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (677 ^ 2 + Int.natAbs ((677 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 677 ^ 2 + Int.natAbs ((677 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 182521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (677 ^ 2 + Int.natAbs ((677 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 677 ^ 2 + Int.natAbs ((677 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 22193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_678 (h3 : 3 < 678) : ∃ p : ℕ, IsLeastPrimeSumSq 678 p ∧ p < 678 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (678 ^ 2 + Int.natAbs ((678 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 678 ^ 2 + Int.natAbs ((678 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 458330 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (678 ^ 2 + Int.natAbs ((678 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 678 ^ 2 + Int.natAbs ((678 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 305103 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (678 ^ 2 + Int.natAbs ((678 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 678 ^ 2 + Int.natAbs ((678 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 70201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (678 ^ 2 + Int.natAbs ((678 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 678 ^ 2 + Int.natAbs ((678 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 181985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_679 (h3 : 3 < 679) : ∃ p : ℕ, IsLeastPrimeSumSq 679 p ∧ p < 679 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (679 ^ 2 + Int.natAbs ((679 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 679 ^ 2 + Int.natAbs ((679 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 459685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (679 ^ 2 + Int.natAbs ((679 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 679 ^ 2 + Int.natAbs ((679 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 54001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (679 ^ 2 + Int.natAbs ((679 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 679 ^ 2 + Int.natAbs ((679 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 70409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (679 ^ 2 + Int.natAbs ((679 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 679 ^ 2 + Int.natAbs ((679 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 182525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (679 ^ 2 + Int.natAbs ((679 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 679 ^ 2 + Int.natAbs ((679 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 181453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (679 ^ 2 + Int.natAbs ((679 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 679 ^ 2 + Int.natAbs ((679 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 31193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (679 ^ 2 + Int.natAbs ((679 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 679 ^ 2 + Int.natAbs ((679 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 179857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (679 ^ 2 + Int.natAbs ((679 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 679 ^ 2 + Int.natAbs ((679 : ℤ) - (19 : ℤ)) ^ 2 = 521 * 1721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_680 (h3 : 3 < 680) : ∃ p : ℕ, IsLeastPrimeSumSq 680 p ∧ p < 680 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (680 ^ 2 + Int.natAbs ((680 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 680 ^ 2 + Int.natAbs ((680 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 461042 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_681 (h3 : 3 < 681) : ∃ p : ℕ, IsLeastPrimeSumSq 681 p ∧ p < 681 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 462401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 307815 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 54161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (7 : ℤ)) ^ 2 = 137 * 6701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (11 : ℤ)) ^ 2 = 233 * 3917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 181997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 69589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 180401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 179345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 177773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 52133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (37 : ℤ)) ^ 2 = 29 * 30293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (41 : ℤ)) ^ 2 = 433 * 2017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (681 ^ 2 + Int.natAbs ((681 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 681 ^ 2 + Int.natAbs ((681 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 174161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_682 (h3 : 3 < 682) : ∃ p : ℕ, IsLeastPrimeSumSq 682 p ∧ p < 682 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (682 ^ 2 + Int.natAbs ((682 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 682 ^ 2 + Int.natAbs ((682 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 463762 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (682 ^ 2 + Int.natAbs ((682 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 682 ^ 2 + Int.natAbs ((682 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 185233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_683 (h3 : 3 < 683) : ∃ p : ℕ, IsLeastPrimeSumSq 683 p ∧ p < 683 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (683 ^ 2 + Int.natAbs ((683 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 683 ^ 2 + Int.natAbs ((683 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 465125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (683 ^ 2 + Int.natAbs ((683 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 683 ^ 2 + Int.natAbs ((683 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 71453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (683 ^ 2 + Int.natAbs ((683 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 683 ^ 2 + Int.natAbs ((683 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 31937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (683 ^ 2 + Int.natAbs ((683 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 683 ^ 2 + Int.natAbs ((683 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 184693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (683 ^ 2 + Int.natAbs ((683 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 683 ^ 2 + Int.natAbs ((683 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 70621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (683 ^ 2 + Int.natAbs ((683 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 683 ^ 2 + Int.natAbs ((683 : ℤ) - (13 : ℤ)) ^ 2 = 97 * 9437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (683 ^ 2 + Int.natAbs ((683 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 683 ^ 2 + Int.natAbs ((683 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 182009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (683 ^ 2 + Int.natAbs ((683 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 683 ^ 2 + Int.natAbs ((683 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 181477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_684 (h3 : 3 < 684) : ∃ p : ℕ, IsLeastPrimeSumSq 684 p ∧ p < 684 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (684 ^ 2 + Int.natAbs ((684 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 684 ^ 2 + Int.natAbs ((684 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 466490 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (684 ^ 2 + Int.natAbs ((684 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 684 ^ 2 + Int.natAbs ((684 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 310539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (684 ^ 2 + Int.natAbs ((684 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 684 ^ 2 + Int.natAbs ((684 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 54641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (684 ^ 2 + Int.natAbs ((684 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 684 ^ 2 + Int.natAbs ((684 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 185237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (684 ^ 2 + Int.natAbs ((684 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 684 ^ 2 + Int.natAbs ((684 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 184157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (684 ^ 2 + Int.natAbs ((684 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 684 ^ 2 + Int.natAbs ((684 : ℤ) - (13 : ℤ)) ^ 2 = 269 * 3413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (684 ^ 2 + Int.natAbs ((684 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 684 ^ 2 + Int.natAbs ((684 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 182549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (684 ^ 2 + Int.natAbs ((684 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 684 ^ 2 + Int.natAbs ((684 : ℤ) - (19 : ℤ)) ^ 2 = 19 * 47899 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_685 (h3 : 3 < 685) : ∃ p : ℕ, IsLeastPrimeSumSq 685 p ∧ p < 685 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (685 ^ 2 + Int.natAbs ((685 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 685 ^ 2 + Int.natAbs ((685 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 467857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (685 ^ 2 + Int.natAbs ((685 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 685 ^ 2 + Int.natAbs ((685 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 71873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (685 ^ 2 + Int.natAbs ((685 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 685 ^ 2 + Int.natAbs ((685 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 186325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (685 ^ 2 + Int.natAbs ((685 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 685 ^ 2 + Int.natAbs ((685 : ℤ) - (7 : ℤ)) ^ 2 = 193 * 4813 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_686 (h3 : 3 < 686) : ∃ p : ℕ, IsLeastPrimeSumSq 686 p ∧ p < 686 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (686 ^ 2 + Int.natAbs ((686 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 686 ^ 2 + Int.natAbs ((686 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 469226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (686 ^ 2 + Int.natAbs ((686 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 686 ^ 2 + Int.natAbs ((686 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 187417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (686 ^ 2 + Int.natAbs ((686 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 686 ^ 2 + Int.natAbs ((686 : ℤ) - (5 : ℤ)) ^ 2 = 241 * 3877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (686 ^ 2 + Int.natAbs ((686 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 686 ^ 2 + Int.natAbs ((686 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 133091 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (686 ^ 2 + Int.natAbs ((686 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 686 ^ 2 + Int.natAbs ((686 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 25033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (686 ^ 2 + Int.natAbs ((686 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 686 ^ 2 + Int.natAbs ((686 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 184705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_687 (h3 : 3 < 687) : ∃ p : ℕ, IsLeastPrimeSumSq 687 p ∧ p < 687 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (687 ^ 2 + Int.natAbs ((687 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 687 ^ 2 + Int.natAbs ((687 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 470597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (687 ^ 2 + Int.natAbs ((687 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 687 ^ 2 + Int.natAbs ((687 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 313275 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (687 ^ 2 + Int.natAbs ((687 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 687 ^ 2 + Int.natAbs ((687 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 17681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (687 ^ 2 + Int.natAbs ((687 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 687 ^ 2 + Int.natAbs ((687 : ℤ) - (7 : ℤ)) ^ 2 = 449 * 2081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (687 ^ 2 + Int.natAbs ((687 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 687 ^ 2 + Int.natAbs ((687 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 185789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (687 ^ 2 + Int.natAbs ((687 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 687 ^ 2 + Int.natAbs ((687 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 185249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_688 (h3 : 3 < 688) : ∃ p : ℕ, IsLeastPrimeSumSq 688 p ∧ p < 688 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (688 ^ 2 + Int.natAbs ((688 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 688 ^ 2 + Int.natAbs ((688 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 471970 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_689 (h3 : 3 < 689) : ∃ p : ℕ, IsLeastPrimeSumSq 689 p ∧ p < 689 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (689 ^ 2 + Int.natAbs ((689 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 689 ^ 2 + Int.natAbs ((689 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 473345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (689 ^ 2 + Int.natAbs ((689 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 689 ^ 2 + Int.natAbs ((689 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 15497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_690 (h3 : 3 < 690) : ∃ p : ℕ, IsLeastPrimeSumSq 690 p ∧ p < 690 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (690 ^ 2 + Int.natAbs ((690 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 690 ^ 2 + Int.natAbs ((690 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 474722 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (690 ^ 2 + Int.natAbs ((690 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 690 ^ 2 + Int.natAbs ((690 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 316023 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (690 ^ 2 + Int.natAbs ((690 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 690 ^ 2 + Int.natAbs ((690 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 189065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (690 ^ 2 + Int.natAbs ((690 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 690 ^ 2 + Int.natAbs ((690 : ℤ) - (7 : ℤ)) ^ 2 = 337 * 2797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (690 ^ 2 + Int.natAbs ((690 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 690 ^ 2 + Int.natAbs ((690 : ℤ) - (11 : ℤ)) ^ 2 = 173 * 5417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_691 (h3 : 3 < 691) : ∃ p : ℕ, IsLeastPrimeSumSq 691 p ∧ p < 691 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (691 ^ 2 + Int.natAbs ((691 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 691 ^ 2 + Int.natAbs ((691 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 476101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (691 ^ 2 + Int.natAbs ((691 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 691 ^ 2 + Int.natAbs ((691 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 190165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (691 ^ 2 + Int.natAbs ((691 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 691 ^ 2 + Int.natAbs ((691 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 72929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (691 ^ 2 + Int.natAbs ((691 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 691 ^ 2 + Int.natAbs ((691 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 23057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_692 (h3 : 3 < 692) : ∃ p : ℕ, IsLeastPrimeSumSq 692 p ∧ p < 692 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (692 ^ 2 + Int.natAbs ((692 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 692 ^ 2 + Int.natAbs ((692 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 477482 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (692 ^ 2 + Int.natAbs ((692 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 692 ^ 2 + Int.natAbs ((692 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 190717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (692 ^ 2 + Int.natAbs ((692 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 692 ^ 2 + Int.natAbs ((692 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 73141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_693 (h3 : 3 < 693) : ∃ p : ℕ, IsLeastPrimeSumSq 693 p ∧ p < 693 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (693 ^ 2 + Int.natAbs ((693 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 693 ^ 2 + Int.natAbs ((693 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 478865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (693 ^ 2 + Int.natAbs ((693 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 693 ^ 2 + Int.natAbs ((693 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 318783 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_694 (h3 : 3 < 694) : ∃ p : ℕ, IsLeastPrimeSumSq 694 p ∧ p < 694 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (694 ^ 2 + Int.natAbs ((694 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 694 ^ 2 + Int.natAbs ((694 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 480250 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (694 ^ 2 + Int.natAbs ((694 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 694 ^ 2 + Int.natAbs ((694 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 33073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_695 (h3 : 3 < 695) : ∃ p : ℕ, IsLeastPrimeSumSq 695 p ∧ p < 695 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (695 ^ 2 + Int.natAbs ((695 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 695 ^ 2 + Int.natAbs ((695 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 481637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (695 ^ 2 + Int.natAbs ((695 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 695 ^ 2 + Int.natAbs ((695 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 25997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (695 ^ 2 + Int.natAbs ((695 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 695 ^ 2 + Int.natAbs ((695 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 191825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (695 ^ 2 + Int.natAbs ((695 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 695 ^ 2 + Int.natAbs ((695 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 56257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (695 ^ 2 + Int.natAbs ((695 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 695 ^ 2 + Int.natAbs ((695 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 32789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_696 (h3 : 3 < 696) : ∃ p : ℕ, IsLeastPrimeSumSq 696 p ∧ p < 696 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (696 ^ 2 + Int.natAbs ((696 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 696 ^ 2 + Int.natAbs ((696 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 483026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (696 ^ 2 + Int.natAbs ((696 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 696 ^ 2 + Int.natAbs ((696 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 321555 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (696 ^ 2 + Int.natAbs ((696 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 696 ^ 2 + Int.natAbs ((696 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 18149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (696 ^ 2 + Int.natAbs ((696 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 696 ^ 2 + Int.natAbs ((696 : ℤ) - (7 : ℤ)) ^ 2 = 137 * 7001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (696 ^ 2 + Int.natAbs ((696 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 696 ^ 2 + Int.natAbs ((696 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 73357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (696 ^ 2 + Int.natAbs ((696 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 696 ^ 2 + Int.natAbs ((696 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 190181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_697 (h3 : 3 < 697) : ∃ p : ℕ, IsLeastPrimeSumSq 697 p ∧ p < 697 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (697 ^ 2 + Int.natAbs ((697 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 697 ^ 2 + Int.natAbs ((697 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 484417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (697 ^ 2 + Int.natAbs ((697 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 697 ^ 2 + Int.natAbs ((697 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 193489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (697 ^ 2 + Int.natAbs ((697 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 697 ^ 2 + Int.natAbs ((697 : ℤ) - (5 : ℤ)) ^ 2 = 281 * 3433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (697 ^ 2 + Int.natAbs ((697 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 697 ^ 2 + Int.natAbs ((697 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 73993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (697 ^ 2 + Int.natAbs ((697 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 697 ^ 2 + Int.natAbs ((697 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 191281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (697 ^ 2 + Int.natAbs ((697 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 697 ^ 2 + Int.natAbs ((697 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 190733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (697 ^ 2 + Int.natAbs ((697 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 697 ^ 2 + Int.natAbs ((697 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 55777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (697 ^ 2 + Int.natAbs ((697 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 697 ^ 2 + Int.natAbs ((697 : ℤ) - (19 : ℤ)) ^ 2 = 757 * 1249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (697 ^ 2 + Int.natAbs ((697 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 697 ^ 2 + Int.natAbs ((697 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 188017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (697 ^ 2 + Int.natAbs ((697 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 697 ^ 2 + Int.natAbs ((697 : ℤ) - (29 : ℤ)) ^ 2 = 293 * 3181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (697 ^ 2 + Int.natAbs ((697 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 697 ^ 2 + Int.natAbs ((697 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 185873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_698 (h3 : 3 < 698) : ∃ p : ℕ, IsLeastPrimeSumSq 698 p ∧ p < 698 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (698 ^ 2 + Int.natAbs ((698 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 698 ^ 2 + Int.natAbs ((698 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 485810 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (698 ^ 2 + Int.natAbs ((698 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 698 ^ 2 + Int.natAbs ((698 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 74633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (698 ^ 2 + Int.natAbs ((698 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 698 ^ 2 + Int.natAbs ((698 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 56909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (698 ^ 2 + Int.natAbs ((698 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 698 ^ 2 + Int.natAbs ((698 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 192937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_699 (h3 : 3 < 699) : ∃ p : ℕ, IsLeastPrimeSumSq 699 p ∧ p < 699 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (699 ^ 2 + Int.natAbs ((699 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 699 ^ 2 + Int.natAbs ((699 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 487205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (699 ^ 2 + Int.natAbs ((699 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 699 ^ 2 + Int.natAbs ((699 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 324339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_700 (h3 : 3 < 700) : ∃ p : ℕ, IsLeastPrimeSumSq 700 p ∧ p < 700 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (700 ^ 2 + Int.natAbs ((700 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 700 ^ 2 + Int.natAbs ((700 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 488602 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (700 ^ 2 + Int.natAbs ((700 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 700 ^ 2 + Int.natAbs ((700 : ℤ) - (3 : ℤ)) ^ 2 = 241 * 4049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (700 ^ 2 + Int.natAbs ((700 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 700 ^ 2 + Int.natAbs ((700 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 194605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (700 ^ 2 + Int.natAbs ((700 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 700 ^ 2 + Int.natAbs ((700 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 138607 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_701 (h3 : 3 < 701) : ∃ p : ℕ, IsLeastPrimeSumSq 701 p ∧ p < 701 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (701 ^ 2 + Int.natAbs ((701 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 701 ^ 2 + Int.natAbs ((701 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 490001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (701 ^ 2 + Int.natAbs ((701 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 701 ^ 2 + Int.natAbs ((701 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 195721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (701 ^ 2 + Int.natAbs ((701 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 701 ^ 2 + Int.natAbs ((701 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 57401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (701 ^ 2 + Int.natAbs ((701 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 701 ^ 2 + Int.natAbs ((701 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 74849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_702 (h3 : 3 < 702) : ∃ p : ℕ, IsLeastPrimeSumSq 702 p ∧ p < 702 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (702 ^ 2 + Int.natAbs ((702 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 702 ^ 2 + Int.natAbs ((702 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 491402 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (702 ^ 2 + Int.natAbs ((702 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 702 ^ 2 + Int.natAbs ((702 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 327135 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (702 ^ 2 + Int.natAbs ((702 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 702 ^ 2 + Int.natAbs ((702 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 26449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (702 ^ 2 + Int.natAbs ((702 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 702 ^ 2 + Int.natAbs ((702 : ℤ) - (7 : ℤ)) ^ 2 = 257 * 3797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (702 ^ 2 + Int.natAbs ((702 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 702 ^ 2 + Int.natAbs ((702 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 194057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (702 ^ 2 + Int.natAbs ((702 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 702 ^ 2 + Int.natAbs ((702 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 193505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (702 ^ 2 + Int.natAbs ((702 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 702 ^ 2 + Int.natAbs ((702 : ℤ) - (17 : ℤ)) ^ 2 = 229 * 4201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (702 ^ 2 + Int.natAbs ((702 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 702 ^ 2 + Int.natAbs ((702 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 56429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (702 ^ 2 + Int.natAbs ((702 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 702 ^ 2 + Int.natAbs ((702 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 190769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_703 (h3 : 3 < 703) : ∃ p : ℕ, IsLeastPrimeSumSq 703 p ∧ p < 703 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (703 ^ 2 + Int.natAbs ((703 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 703 ^ 2 + Int.natAbs ((703 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 492805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (703 ^ 2 + Int.natAbs ((703 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 703 ^ 2 + Int.natAbs ((703 : ℤ) - (3 : ℤ)) ^ 2 = 433 * 2273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (703 ^ 2 + Int.natAbs ((703 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 703 ^ 2 + Int.natAbs ((703 : ℤ) - (5 : ℤ)) ^ 2 = 613 * 1601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (703 ^ 2 + Int.natAbs ((703 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 703 ^ 2 + Int.natAbs ((703 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 195725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_704 (h3 : 3 < 704) : ∃ p : ℕ, IsLeastPrimeSumSq 704 p ∧ p < 704 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (704 ^ 2 + Int.natAbs ((704 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 704 ^ 2 + Int.natAbs ((704 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 494210 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (704 ^ 2 + Int.natAbs ((704 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 704 ^ 2 + Int.natAbs ((704 : ℤ) - (3 : ℤ)) ^ 2 = 761 * 1297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (704 ^ 2 + Int.natAbs ((704 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 704 ^ 2 + Int.natAbs ((704 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 75709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (704 ^ 2 + Int.natAbs ((704 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 704 ^ 2 + Int.natAbs ((704 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 196285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (704 ^ 2 + Int.natAbs ((704 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 704 ^ 2 + Int.natAbs ((704 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 195173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (704 ^ 2 + Int.natAbs ((704 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 704 ^ 2 + Int.natAbs ((704 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 57241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (704 ^ 2 + Int.natAbs ((704 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 704 ^ 2 + Int.natAbs ((704 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 193517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (704 ^ 2 + Int.natAbs ((704 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 704 ^ 2 + Int.natAbs ((704 : ℤ) - (19 : ℤ)) ^ 2 = 73 * 13217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_705 (h3 : 3 < 705) : ∃ p : ℕ, IsLeastPrimeSumSq 705 p ∧ p < 705 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (705 ^ 2 + Int.natAbs ((705 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 705 ^ 2 + Int.natAbs ((705 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 495617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (705 ^ 2 + Int.natAbs ((705 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 705 ^ 2 + Int.natAbs ((705 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 329943 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (705 ^ 2 + Int.natAbs ((705 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 705 ^ 2 + Int.natAbs ((705 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 197405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (705 ^ 2 + Int.natAbs ((705 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 705 ^ 2 + Int.natAbs ((705 : ℤ) - (7 : ℤ)) ^ 2 = 661 * 1489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (705 ^ 2 + Int.natAbs ((705 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 705 ^ 2 + Int.natAbs ((705 : ℤ) - (11 : ℤ)) ^ 2 = 173 * 5657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (705 ^ 2 + Int.natAbs ((705 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 705 ^ 2 + Int.natAbs ((705 : ℤ) - (13 : ℤ)) ^ 2 = 53 * 18413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (705 ^ 2 + Int.natAbs ((705 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 705 ^ 2 + Int.natAbs ((705 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 33461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (705 ^ 2 + Int.natAbs ((705 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 705 ^ 2 + Int.natAbs ((705 : ℤ) - (19 : ℤ)) ^ 2 = 53 * 18257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (705 ^ 2 + Int.natAbs ((705 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 705 ^ 2 + Int.natAbs ((705 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 56597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_706 (h3 : 3 < 706) : ∃ p : ℕ, IsLeastPrimeSumSq 706 p ∧ p < 706 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (706 ^ 2 + Int.natAbs ((706 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 706 ^ 2 + Int.natAbs ((706 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 497026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (706 ^ 2 + Int.natAbs ((706 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 706 ^ 2 + Int.natAbs ((706 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 198529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_707 (h3 : 3 < 707) : ∃ p : ℕ, IsLeastPrimeSumSq 707 p ∧ p < 707 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (707 ^ 2 + Int.natAbs ((707 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 707 ^ 2 + Int.natAbs ((707 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 498437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (707 ^ 2 + Int.natAbs ((707 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 707 ^ 2 + Int.natAbs ((707 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 199093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (707 ^ 2 + Int.natAbs ((707 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 707 ^ 2 + Int.natAbs ((707 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 16273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (707 ^ 2 + Int.natAbs ((707 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 707 ^ 2 + Int.natAbs ((707 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 141407 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (707 ^ 2 + Int.natAbs ((707 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 707 ^ 2 + Int.natAbs ((707 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 196853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (707 ^ 2 + Int.natAbs ((707 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 707 ^ 2 + Int.natAbs ((707 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 196297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (707 ^ 2 + Int.natAbs ((707 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 707 ^ 2 + Int.natAbs ((707 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 75073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (707 ^ 2 + Int.natAbs ((707 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 707 ^ 2 + Int.natAbs ((707 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 74861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (707 ^ 2 + Int.natAbs ((707 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 707 ^ 2 + Int.natAbs ((707 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 193541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_708 (h3 : 3 < 708) : ∃ p : ℕ, IsLeastPrimeSumSq 708 p ∧ p < 708 := by
  refine ⟨53, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 499850 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 332763 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (5 : ℤ)) ^ 2 = 641 * 1553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 198533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 34037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 33941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 195749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 195197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 74653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 192461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (31 : ℤ)) ^ 2 = 401 * 2393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 190301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (41 : ℤ)) ^ 2 = 13 * 72781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (43 : ℤ)) ^ 2 = 89 * 10601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (708 ^ 2 + Int.natAbs ((708 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 708 ^ 2 + Int.natAbs ((708 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 187637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_709 (h3 : 3 < 709) : ∃ p : ℕ, IsLeastPrimeSumSq 709 p ∧ p < 709 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (709 ^ 2 + Int.natAbs ((709 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 709 ^ 2 + Int.natAbs ((709 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 501265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (709 ^ 2 + Int.natAbs ((709 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 709 ^ 2 + Int.natAbs ((709 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 77009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (709 ^ 2 + Int.natAbs ((709 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 709 ^ 2 + Int.natAbs ((709 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 26981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (709 ^ 2 + Int.natAbs ((709 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 709 ^ 2 + Int.natAbs ((709 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 199097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (709 ^ 2 + Int.natAbs ((709 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 709 ^ 2 + Int.natAbs ((709 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 197977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_710 (h3 : 3 < 710) : ∃ p : ℕ, IsLeastPrimeSumSq 710 p ∧ p < 710 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (710 ^ 2 + Int.natAbs ((710 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 710 ^ 2 + Int.natAbs ((710 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 502682 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (710 ^ 2 + Int.natAbs ((710 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 710 ^ 2 + Int.natAbs ((710 : ℤ) - (3 : ℤ)) ^ 2 = 593 * 1693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (710 ^ 2 + Int.natAbs ((710 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 710 ^ 2 + Int.natAbs ((710 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 200225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (710 ^ 2 + Int.natAbs ((710 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 710 ^ 2 + Int.natAbs ((710 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 76793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_711 (h3 : 3 < 711) : ∃ p : ℕ, IsLeastPrimeSumSq 711 p ∧ p < 711 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (711 ^ 2 + Int.natAbs ((711 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 711 ^ 2 + Int.natAbs ((711 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 504101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (711 ^ 2 + Int.natAbs ((711 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 711 ^ 2 + Int.natAbs ((711 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 335595 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_712 (h3 : 3 < 712) : ∃ p : ℕ, IsLeastPrimeSumSq 712 p ∧ p < 712 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (712 ^ 2 + Int.natAbs ((712 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 712 ^ 2 + Int.natAbs ((712 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 505522 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (712 ^ 2 + Int.natAbs ((712 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 712 ^ 2 + Int.natAbs ((712 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 201925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (712 ^ 2 + Int.natAbs ((712 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 712 ^ 2 + Int.natAbs ((712 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 34717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (712 ^ 2 + Int.natAbs ((712 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 712 ^ 2 + Int.natAbs ((712 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 59057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (712 ^ 2 + Int.natAbs ((712 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 712 ^ 2 + Int.natAbs ((712 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 199669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (712 ^ 2 + Int.natAbs ((712 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 712 ^ 2 + Int.natAbs ((712 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 199109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (712 ^ 2 + Int.natAbs ((712 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 712 ^ 2 + Int.natAbs ((712 : ℤ) - (17 : ℤ)) ^ 2 = 61 * 16229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_713 (h3 : 3 < 713) : ∃ p : ℕ, IsLeastPrimeSumSq 713 p ∧ p < 713 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (713 ^ 2 + Int.natAbs ((713 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 713 ^ 2 + Int.natAbs ((713 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 506945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (713 ^ 2 + Int.natAbs ((713 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 713 ^ 2 + Int.natAbs ((713 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 59557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (713 ^ 2 + Int.natAbs ((713 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 713 ^ 2 + Int.natAbs ((713 : ℤ) - (5 : ℤ)) ^ 2 = 281 * 3593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (713 ^ 2 + Int.natAbs ((713 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 713 ^ 2 + Int.natAbs ((713 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 201361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_714 (h3 : 3 < 714) : ∃ p : ℕ, IsLeastPrimeSumSq 714 p ∧ p < 714 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (714 ^ 2 + Int.natAbs ((714 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 714 ^ 2 + Int.natAbs ((714 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 508370 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (714 ^ 2 + Int.natAbs ((714 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 714 ^ 2 + Int.natAbs ((714 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 338439 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (714 ^ 2 + Int.natAbs ((714 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 714 ^ 2 + Int.natAbs ((714 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 34913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (714 ^ 2 + Int.natAbs ((714 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 714 ^ 2 + Int.natAbs ((714 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 201929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (714 ^ 2 + Int.natAbs ((714 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 714 ^ 2 + Int.natAbs ((714 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 200801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_715 (h3 : 3 < 715) : ∃ p : ℕ, IsLeastPrimeSumSq 715 p ∧ p < 715 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (715 ^ 2 + Int.natAbs ((715 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 715 ^ 2 + Int.natAbs ((715 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 509797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (715 ^ 2 + Int.natAbs ((715 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 715 ^ 2 + Int.natAbs ((715 : ℤ) - (3 : ℤ)) ^ 2 = 109 * 9341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (715 ^ 2 + Int.natAbs ((715 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 715 ^ 2 + Int.natAbs ((715 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 203065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_716 (h3 : 3 < 716) : ∃ p : ℕ, IsLeastPrimeSumSq 716 p ∧ p < 716 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (716 ^ 2 + Int.natAbs ((716 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 716 ^ 2 + Int.natAbs ((716 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 511226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (716 ^ 2 + Int.natAbs ((716 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 716 ^ 2 + Int.natAbs ((716 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 204205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_717 (h3 : 3 < 717) : ∃ p : ℕ, IsLeastPrimeSumSq 717 p ∧ p < 717 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (717 ^ 2 + Int.natAbs ((717 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 717 ^ 2 + Int.natAbs ((717 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 512657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (717 ^ 2 + Int.natAbs ((717 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 717 ^ 2 + Int.natAbs ((717 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 341295 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (717 ^ 2 + Int.natAbs ((717 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 717 ^ 2 + Int.natAbs ((717 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 78541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (717 ^ 2 + Int.natAbs ((717 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 717 ^ 2 + Int.natAbs ((717 : ℤ) - (7 : ℤ)) ^ 2 = 313 * 3253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (717 ^ 2 + Int.natAbs ((717 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 717 ^ 2 + Int.natAbs ((717 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 202505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (717 ^ 2 + Int.natAbs ((717 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 717 ^ 2 + Int.natAbs ((717 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 201941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_718 (h3 : 3 < 718) : ∃ p : ℕ, IsLeastPrimeSumSq 718 p ∧ p < 718 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (718 ^ 2 + Int.natAbs ((718 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 718 ^ 2 + Int.natAbs ((718 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 514090 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (718 ^ 2 + Int.natAbs ((718 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 718 ^ 2 + Int.natAbs ((718 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 60397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (718 ^ 2 + Int.natAbs ((718 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 718 ^ 2 + Int.natAbs ((718 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 78761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (718 ^ 2 + Int.natAbs ((718 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 718 ^ 2 + Int.natAbs ((718 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 204209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (718 ^ 2 + Int.natAbs ((718 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 718 ^ 2 + Int.natAbs ((718 : ℤ) - (11 : ℤ)) ^ 2 = 193 * 5261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_719 (h3 : 3 < 719) : ∃ p : ℕ, IsLeastPrimeSumSq 719 p ∧ p < 719 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (719 ^ 2 + Int.natAbs ((719 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 719 ^ 2 + Int.natAbs ((719 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 515525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_720 (h3 : 3 < 720) : ∃ p : ℕ, IsLeastPrimeSumSq 720 p ∧ p < 720 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (720 ^ 2 + Int.natAbs ((720 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 720 ^ 2 + Int.natAbs ((720 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 516962 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (720 ^ 2 + Int.natAbs ((720 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 720 ^ 2 + Int.natAbs ((720 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 344163 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (720 ^ 2 + Int.natAbs ((720 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 720 ^ 2 + Int.natAbs ((720 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 205925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (720 ^ 2 + Int.natAbs ((720 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 720 ^ 2 + Int.natAbs ((720 : ℤ) - (7 : ℤ)) ^ 2 = 53 * 19373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_721 (h3 : 3 < 721) : ∃ p : ℕ, IsLeastPrimeSumSq 721 p ∧ p < 721 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (721 ^ 2 + Int.natAbs ((721 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 721 ^ 2 + Int.natAbs ((721 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 518401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (721 ^ 2 + Int.natAbs ((721 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 721 ^ 2 + Int.natAbs ((721 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 207073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_722 (h3 : 3 < 722) : ∃ p : ℕ, IsLeastPrimeSumSq 722 p ∧ p < 722 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (722 ^ 2 + Int.natAbs ((722 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 722 ^ 2 + Int.natAbs ((722 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 519842 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (722 ^ 2 + Int.natAbs ((722 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 722 ^ 2 + Int.natAbs ((722 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 207649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (722 ^ 2 + Int.natAbs ((722 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 722 ^ 2 + Int.natAbs ((722 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 25253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_723 (h3 : 3 < 723) : ∃ p : ℕ, IsLeastPrimeSumSq 723 p ∧ p < 723 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (723 ^ 2 + Int.natAbs ((723 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 723 ^ 2 + Int.natAbs ((723 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 521285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (723 ^ 2 + Int.natAbs ((723 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 723 ^ 2 + Int.natAbs ((723 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 347043 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_724 (h3 : 3 < 724) : ∃ p : ℕ, IsLeastPrimeSumSq 724 p ∧ p < 724 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (724 ^ 2 + Int.natAbs ((724 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 724 ^ 2 + Int.natAbs ((724 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 522730 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (724 ^ 2 + Int.natAbs ((724 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 724 ^ 2 + Int.natAbs ((724 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 80309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_725 (h3 : 3 < 725) : ∃ p : ℕ, IsLeastPrimeSumSq 725 p ∧ p < 725 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (725 ^ 2 + Int.natAbs ((725 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 725 ^ 2 + Int.natAbs ((725 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 524177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (725 ^ 2 + Int.natAbs ((725 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 725 ^ 2 + Int.natAbs ((725 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 19753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (725 ^ 2 + Int.natAbs ((725 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 725 ^ 2 + Int.natAbs ((725 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 208805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_726 (h3 : 3 < 726) : ∃ p : ℕ, IsLeastPrimeSumSq 726 p ∧ p < 726 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (726 ^ 2 + Int.natAbs ((726 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 726 ^ 2 + Int.natAbs ((726 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 525626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (726 ^ 2 + Int.natAbs ((726 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 726 ^ 2 + Int.natAbs ((726 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 349935 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_727 (h3 : 3 < 727) : ∃ p : ℕ, IsLeastPrimeSumSq 727 p ∧ p < 727 := by
  refine ⟨107, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 527077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 210541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 14381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 80533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 208237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 207665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 79433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (19 : ℤ)) ^ 2 = 241 * 4273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 204829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (29 : ℤ)) ^ 2 = 17 * 59749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 202589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (37 : ℤ)) ^ 2 = 97 * 10357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 199825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 199277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (47 : ℤ)) ^ 2 = 41 * 24169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 196561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (59 : ℤ)) ^ 2 = 13 * 74981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (61 : ℤ)) ^ 2 = 5 * 194417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (67 : ℤ)) ^ 2 = 173 * 5573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (71 : ℤ)) ^ 2 = 5 * 191773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (73 : ℤ)) ^ 2 = 5 * 191249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (79 : ℤ)) ^ 2 = 397 * 2389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (83 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (83 : ℤ)) ^ 2 = 5 * 188653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (89 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (89 : ℤ)) ^ 2 = 137 * 6829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (97 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (97 : ℤ)) ^ 2 = 17 * 54437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (101 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (101 : ℤ)) ^ 2 = 5 * 184081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (727 ^ 2 + Int.natAbs ((727 : ℤ) - (103 : ℤ)) ^ 2) := by
      rw [show 727 ^ 2 + Int.natAbs ((727 : ℤ) - (103 : ℤ)) ^ 2 = 5 * 183581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_728 (h3 : 3 < 728) : ∃ p : ℕ, IsLeastPrimeSumSq 728 p ∧ p < 728 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (728 ^ 2 + Int.natAbs ((728 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 728 ^ 2 + Int.natAbs ((728 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 528530 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_729 (h3 : 3 < 729) : ∃ p : ℕ, IsLeastPrimeSumSq 729 p ∧ p < 729 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (729 ^ 2 + Int.natAbs ((729 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 729 ^ 2 + Int.natAbs ((729 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 529985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (729 ^ 2 + Int.natAbs ((729 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 729 ^ 2 + Int.natAbs ((729 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 352839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (729 ^ 2 + Int.natAbs ((729 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 729 ^ 2 + Int.natAbs ((729 : ℤ) - (5 : ℤ)) ^ 2 = 661 * 1597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (729 ^ 2 + Int.natAbs ((729 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 729 ^ 2 + Int.natAbs ((729 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 210545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (729 ^ 2 + Int.natAbs ((729 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 729 ^ 2 + Int.natAbs ((729 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 209393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_730 (h3 : 3 < 730) : ∃ p : ℕ, IsLeastPrimeSumSq 730 p ∧ p < 730 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (730 ^ 2 + Int.natAbs ((730 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 730 ^ 2 + Int.natAbs ((730 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 531442 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (730 ^ 2 + Int.natAbs ((730 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 730 ^ 2 + Int.natAbs ((730 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 62437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (730 ^ 2 + Int.natAbs ((730 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 730 ^ 2 + Int.natAbs ((730 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 211705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (730 ^ 2 + Int.natAbs ((730 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 730 ^ 2 + Int.natAbs ((730 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 36401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_731 (h3 : 3 < 731) : ∃ p : ℕ, IsLeastPrimeSumSq 731 p ∧ p < 731 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (731 ^ 2 + Int.natAbs ((731 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 731 ^ 2 + Int.natAbs ((731 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 532901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (731 ^ 2 + Int.natAbs ((731 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 731 ^ 2 + Int.natAbs ((731 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 212869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (731 ^ 2 + Int.natAbs ((731 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 731 ^ 2 + Int.natAbs ((731 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 81649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (731 ^ 2 + Int.natAbs ((731 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 731 ^ 2 + Int.natAbs ((731 : ℤ) - (7 : ℤ)) ^ 2 = 709 * 1493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (731 ^ 2 + Int.natAbs ((731 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 731 ^ 2 + Int.natAbs ((731 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 28453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (731 ^ 2 + Int.natAbs ((731 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 731 ^ 2 + Int.natAbs ((731 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 209977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (731 ^ 2 + Int.natAbs ((731 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 731 ^ 2 + Int.natAbs ((731 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 61421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (731 ^ 2 + Int.natAbs ((731 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 731 ^ 2 + Int.natAbs ((731 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 208261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (731 ^ 2 + Int.natAbs ((731 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 731 ^ 2 + Int.natAbs ((731 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 207125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (731 ^ 2 + Int.natAbs ((731 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 731 ^ 2 + Int.natAbs ((731 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 205433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (731 ^ 2 + Int.natAbs ((731 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 731 ^ 2 + Int.natAbs ((731 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 78797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (731 ^ 2 + Int.natAbs ((731 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 731 ^ 2 + Int.natAbs ((731 : ℤ) - (37 : ℤ)) ^ 2 = 709 * 1433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_732 (h3 : 3 < 732) : ∃ p : ℕ, IsLeastPrimeSumSq 732 p ∧ p < 732 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (732 ^ 2 + Int.natAbs ((732 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 732 ^ 2 + Int.natAbs ((732 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 534362 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (732 ^ 2 + Int.natAbs ((732 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 732 ^ 2 + Int.natAbs ((732 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 355755 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (732 ^ 2 + Int.natAbs ((732 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 732 ^ 2 + Int.natAbs ((732 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 62609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (732 ^ 2 + Int.natAbs ((732 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 732 ^ 2 + Int.natAbs ((732 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 25889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (732 ^ 2 + Int.natAbs ((732 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 732 ^ 2 + Int.natAbs ((732 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 211133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (732 ^ 2 + Int.natAbs ((732 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 732 ^ 2 + Int.natAbs ((732 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 210557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (732 ^ 2 + Int.natAbs ((732 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 732 ^ 2 + Int.natAbs ((732 : ℤ) - (17 : ℤ)) ^ 2 = 617 * 1697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_733 (h3 : 3 < 733) : ∃ p : ℕ, IsLeastPrimeSumSq 733 p ∧ p < 733 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (733 ^ 2 + Int.natAbs ((733 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 733 ^ 2 + Int.natAbs ((733 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 535825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_734 (h3 : 3 < 734) : ∃ p : ℕ, IsLeastPrimeSumSq 734 p ∧ p < 734 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (734 ^ 2 + Int.natAbs ((734 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 734 ^ 2 + Int.natAbs ((734 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 537290 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_735 (h3 : 3 < 735) : ∃ p : ℕ, IsLeastPrimeSumSq 735 p ∧ p < 735 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (735 ^ 2 + Int.natAbs ((735 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 735 ^ 2 + Int.natAbs ((735 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 538757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (735 ^ 2 + Int.natAbs ((735 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 735 ^ 2 + Int.natAbs ((735 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 358683 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (735 ^ 2 + Int.natAbs ((735 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 735 ^ 2 + Int.natAbs ((735 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 214625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (735 ^ 2 + Int.natAbs ((735 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 735 ^ 2 + Int.natAbs ((735 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 152887 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (735 ^ 2 + Int.natAbs ((735 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 735 ^ 2 + Int.natAbs ((735 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 81877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_736 (h3 : 3 < 736) : ∃ p : ℕ, IsLeastPrimeSumSq 736 p ∧ p < 736 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (736 ^ 2 + Int.natAbs ((736 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 736 ^ 2 + Int.natAbs ((736 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 540226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (736 ^ 2 + Int.natAbs ((736 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 736 ^ 2 + Int.natAbs ((736 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 215797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_737 (h3 : 3 < 737) : ∃ p : ℕ, IsLeastPrimeSumSq 737 p ∧ p < 737 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (737 ^ 2 + Int.natAbs ((737 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 737 ^ 2 + Int.natAbs ((737 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 541697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (737 ^ 2 + Int.natAbs ((737 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 737 ^ 2 + Int.natAbs ((737 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 216385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_738 (h3 : 3 < 738) : ∃ p : ℕ, IsLeastPrimeSumSq 738 p ∧ p < 738 := by
  refine ⟨61, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 543170 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 361623 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 14821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 215801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (11 : ℤ)) ^ 2 = 61 * 17593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 62957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 212897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 212321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (23 : ℤ)) ^ 2 = 37 * 28537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 209465 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (31 : ℤ)) ^ 2 = 29 * 36017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 207209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (41 : ℤ)) ^ 2 = 41 * 25133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (43 : ℤ)) ^ 2 = 593 * 1733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 204425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (53 : ℤ)) ^ 2 = 29 * 34961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (738 ^ 2 + Int.natAbs ((738 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 738 ^ 2 + Int.natAbs ((738 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 201137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_739 (h3 : 3 < 739) : ∃ p : ℕ, IsLeastPrimeSumSq 739 p ∧ p < 739 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (739 ^ 2 + Int.natAbs ((739 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 739 ^ 2 + Int.natAbs ((739 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 544645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_740 (h3 : 3 < 740) : ∃ p : ℕ, IsLeastPrimeSumSq 740 p ∧ p < 740 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (740 ^ 2 + Int.natAbs ((740 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 740 ^ 2 + Int.natAbs ((740 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 546122 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_741 (h3 : 3 < 741) : ∃ p : ℕ, IsLeastPrimeSumSq 741 p ∧ p < 741 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (741 ^ 2 + Int.natAbs ((741 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 741 ^ 2 + Int.natAbs ((741 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 547601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (741 ^ 2 + Int.natAbs ((741 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 741 ^ 2 + Int.natAbs ((741 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 364575 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (741 ^ 2 + Int.natAbs ((741 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 741 ^ 2 + Int.natAbs ((741 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 37613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (741 ^ 2 + Int.natAbs ((741 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 741 ^ 2 + Int.natAbs ((741 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 29401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_742 (h3 : 3 < 742) : ∃ p : ℕ, IsLeastPrimeSumSq 742 p ∧ p < 742 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (742 ^ 2 + Int.natAbs ((742 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 742 ^ 2 + Int.natAbs ((742 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 549082 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (742 ^ 2 + Int.natAbs ((742 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 742 ^ 2 + Int.natAbs ((742 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 219337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_743 (h3 : 3 < 743) : ∃ p : ℕ, IsLeastPrimeSumSq 743 p ∧ p < 743 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (743 ^ 2 + Int.natAbs ((743 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 743 ^ 2 + Int.natAbs ((743 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 550565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_744 (h3 : 3 < 744) : ∃ p : ℕ, IsLeastPrimeSumSq 744 p ∧ p < 744 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (744 ^ 2 + Int.natAbs ((744 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 744 ^ 2 + Int.natAbs ((744 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 552050 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (744 ^ 2 + Int.natAbs ((744 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 744 ^ 2 + Int.natAbs ((744 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 367539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (744 ^ 2 + Int.natAbs ((744 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 744 ^ 2 + Int.natAbs ((744 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 84589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (744 ^ 2 + Int.natAbs ((744 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 744 ^ 2 + Int.natAbs ((744 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 219341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (744 ^ 2 + Int.natAbs ((744 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 744 ^ 2 + Int.natAbs ((744 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 218165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_745 (h3 : 3 < 745) : ∃ p : ℕ, IsLeastPrimeSumSq 745 p ∧ p < 745 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (745 ^ 2 + Int.natAbs ((745 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 745 ^ 2 + Int.natAbs ((745 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 553537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_746 (h3 : 3 < 746) : ∃ p : ℕ, IsLeastPrimeSumSq 746 p ∧ p < 746 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (746 ^ 2 + Int.natAbs ((746 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 746 ^ 2 + Int.natAbs ((746 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 555026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (746 ^ 2 + Int.natAbs ((746 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 746 ^ 2 + Int.natAbs ((746 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 221713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (746 ^ 2 + Int.natAbs ((746 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 746 ^ 2 + Int.natAbs ((746 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 29881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (746 ^ 2 + Int.natAbs ((746 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 746 ^ 2 + Int.natAbs ((746 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 64861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_747 (h3 : 3 < 747) : ∃ p : ℕ, IsLeastPrimeSumSq 747 p ∧ p < 747 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (747 ^ 2 + Int.natAbs ((747 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 747 ^ 2 + Int.natAbs ((747 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 556517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (747 ^ 2 + Int.natAbs ((747 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 747 ^ 2 + Int.natAbs ((747 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 370515 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_748 (h3 : 3 < 748) : ∃ p : ℕ, IsLeastPrimeSumSq 748 p ∧ p < 748 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (748 ^ 2 + Int.natAbs ((748 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 748 ^ 2 + Int.natAbs ((748 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 558010 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (748 ^ 2 + Int.natAbs ((748 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 748 ^ 2 + Int.natAbs ((748 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 85733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_749 (h3 : 3 < 749) : ∃ p : ℕ, IsLeastPrimeSumSq 749 p ∧ p < 749 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (749 ^ 2 + Int.natAbs ((749 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 749 ^ 2 + Int.natAbs ((749 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 559505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (749 ^ 2 + Int.natAbs ((749 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 749 ^ 2 + Int.natAbs ((749 : ℤ) - (3 : ℤ)) ^ 2 = 241 * 4637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (749 ^ 2 + Int.natAbs ((749 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 749 ^ 2 + Int.natAbs ((749 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 65561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (749 ^ 2 + Int.natAbs ((749 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 749 ^ 2 + Int.natAbs ((749 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 222313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (749 ^ 2 + Int.natAbs ((749 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 749 ^ 2 + Int.natAbs ((749 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 221129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (749 ^ 2 + Int.natAbs ((749 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 749 ^ 2 + Int.natAbs ((749 : ℤ) - (13 : ℤ)) ^ 2 = 61 * 18077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (749 ^ 2 + Int.natAbs ((749 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 749 ^ 2 + Int.natAbs ((749 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 219365 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_750 (h3 : 3 < 750) : ∃ p : ℕ, IsLeastPrimeSumSq 750 p ∧ p < 750 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (750 ^ 2 + Int.natAbs ((750 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 750 ^ 2 + Int.natAbs ((750 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 561002 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (750 ^ 2 + Int.natAbs ((750 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 750 ^ 2 + Int.natAbs ((750 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 373503 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (750 ^ 2 + Int.natAbs ((750 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 750 ^ 2 + Int.natAbs ((750 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 223505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_751 (h3 : 3 < 751) : ∃ p : ℕ, IsLeastPrimeSumSq 751 p ∧ p < 751 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (751 ^ 2 + Int.natAbs ((751 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 751 ^ 2 + Int.natAbs ((751 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 562501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (751 ^ 2 + Int.natAbs ((751 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 751 ^ 2 + Int.natAbs ((751 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 224701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_752 (h3 : 3 < 752) : ∃ p : ℕ, IsLeastPrimeSumSq 752 p ∧ p < 752 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (752 ^ 2 + Int.natAbs ((752 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 752 ^ 2 + Int.natAbs ((752 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 564002 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (752 ^ 2 + Int.natAbs ((752 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 752 ^ 2 + Int.natAbs ((752 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 225301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (752 ^ 2 + Int.natAbs ((752 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 752 ^ 2 + Int.natAbs ((752 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 66089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_753 (h3 : 3 < 753) : ∃ p : ℕ, IsLeastPrimeSumSq 753 p ∧ p < 753 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (753 ^ 2 + Int.natAbs ((753 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 753 ^ 2 + Int.natAbs ((753 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 565505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (753 ^ 2 + Int.natAbs ((753 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 753 ^ 2 + Int.natAbs ((753 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 376503 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_754 (h3 : 3 < 754) : ∃ p : ℕ, IsLeastPrimeSumSq 754 p ∧ p < 754 := by
  refine ⟨103, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 567010 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (3 : ℤ)) ^ 2 = 181 * 6257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (5 : ℤ)) ^ 2 = 173 * 6529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 225305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 224113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 85969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 222337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (19 : ℤ)) ^ 2 = 137 * 8093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (23 : ℤ)) ^ 2 = 53 * 20809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (29 : ℤ)) ^ 2 = 29 * 37729 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 218249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 216521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 215377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (43 : ℤ)) ^ 2 = 157 * 6841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 213673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (53 : ℤ)) ^ 2 = 233 * 4549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (59 : ℤ)) ^ 2 = 461 * 2281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (61 : ℤ)) ^ 2 = 5 * 209753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (67 : ℤ)) ^ 2 = 5 * 208097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (71 : ℤ)) ^ 2 = 5 * 207001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (73 : ℤ)) ^ 2 = 941 * 1097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (79 : ℤ)) ^ 2 = 937 * 1093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (83 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (83 : ℤ)) ^ 2 = 953 * 1069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (89 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (89 : ℤ)) ^ 2 = 193 * 5237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (97 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (97 : ℤ)) ^ 2 = 5 * 200033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (754 ^ 2 + Int.natAbs ((754 : ℤ) - (101 : ℤ)) ^ 2) := by
      rw [show 754 ^ 2 + Int.natAbs ((754 : ℤ) - (101 : ℤ)) ^ 2 = 5 * 198985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_755 (h3 : 3 < 755) : ∃ p : ℕ, IsLeastPrimeSumSq 755 p ∧ p < 755 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (755 ^ 2 + Int.natAbs ((755 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 755 ^ 2 + Int.natAbs ((755 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 568517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (755 ^ 2 + Int.natAbs ((755 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 755 ^ 2 + Int.natAbs ((755 : ℤ) - (3 : ℤ)) ^ 2 = 149 * 7621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (755 ^ 2 + Int.natAbs ((755 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 755 ^ 2 + Int.natAbs ((755 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 226505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (755 ^ 2 + Int.natAbs ((755 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 755 ^ 2 + Int.natAbs ((755 : ℤ) - (7 : ℤ)) ^ 2 = 73 * 15473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_756 (h3 : 3 < 756) : ∃ p : ℕ, IsLeastPrimeSumSq 756 p ∧ p < 756 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (756 ^ 2 + Int.natAbs ((756 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 756 ^ 2 + Int.natAbs ((756 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 570026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (756 ^ 2 + Int.natAbs ((756 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 756 ^ 2 + Int.natAbs ((756 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 379515 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (756 ^ 2 + Int.natAbs ((756 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 756 ^ 2 + Int.natAbs ((756 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 87349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (756 ^ 2 + Int.natAbs ((756 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 756 ^ 2 + Int.natAbs ((756 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 161791 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_757 (h3 : 3 < 757) : ∃ p : ℕ, IsLeastPrimeSumSq 757 p ∧ p < 757 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (757 ^ 2 + Int.natAbs ((757 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 757 ^ 2 + Int.natAbs ((757 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 571537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (757 ^ 2 + Int.natAbs ((757 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 757 ^ 2 + Int.natAbs ((757 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 228313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (757 ^ 2 + Int.natAbs ((757 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 757 ^ 2 + Int.natAbs ((757 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 87581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (757 ^ 2 + Int.natAbs ((757 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 757 ^ 2 + Int.natAbs ((757 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 66797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (757 ^ 2 + Int.natAbs ((757 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 757 ^ 2 + Int.natAbs ((757 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 225913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (757 ^ 2 + Int.natAbs ((757 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 757 ^ 2 + Int.natAbs ((757 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 225317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_758 (h3 : 3 < 758) : ∃ p : ℕ, IsLeastPrimeSumSq 758 p ∧ p < 758 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (758 ^ 2 + Int.natAbs ((758 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 758 ^ 2 + Int.natAbs ((758 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 573050 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_759 (h3 : 3 < 759) : ∃ p : ℕ, IsLeastPrimeSumSq 759 p ∧ p < 759 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (759 ^ 2 + Int.natAbs ((759 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 759 ^ 2 + Int.natAbs ((759 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 574565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (759 ^ 2 + Int.natAbs ((759 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 759 ^ 2 + Int.natAbs ((759 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 382539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (759 ^ 2 + Int.natAbs ((759 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 759 ^ 2 + Int.natAbs ((759 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 27917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (759 ^ 2 + Int.natAbs ((759 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 759 ^ 2 + Int.natAbs ((759 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 228317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (759 ^ 2 + Int.natAbs ((759 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 759 ^ 2 + Int.natAbs ((759 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 227117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_760 (h3 : 3 < 760) : ∃ p : ℕ, IsLeastPrimeSumSq 760 p ∧ p < 760 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (760 ^ 2 + Int.natAbs ((760 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 760 ^ 2 + Int.natAbs ((760 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 576082 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_761 (h3 : 3 < 761) : ∃ p : ℕ, IsLeastPrimeSumSq 761 p ∧ p < 761 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (761 ^ 2 + Int.natAbs ((761 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 761 ^ 2 + Int.natAbs ((761 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 577601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (761 ^ 2 + Int.natAbs ((761 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 761 ^ 2 + Int.natAbs ((761 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 230737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_762 (h3 : 3 < 762) : ∃ p : ℕ, IsLeastPrimeSumSq 762 p ∧ p < 762 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (762 ^ 2 + Int.natAbs ((762 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 762 ^ 2 + Int.natAbs ((762 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 579122 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (762 ^ 2 + Int.natAbs ((762 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 762 ^ 2 + Int.natAbs ((762 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 385575 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (762 ^ 2 + Int.natAbs ((762 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 762 ^ 2 + Int.natAbs ((762 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 18913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (762 ^ 2 + Int.natAbs ((762 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 762 ^ 2 + Int.natAbs ((762 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 88513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (762 ^ 2 + Int.natAbs ((762 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 762 ^ 2 + Int.natAbs ((762 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 228929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (762 ^ 2 + Int.natAbs ((762 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 762 ^ 2 + Int.natAbs ((762 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 228329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (762 ^ 2 + Int.natAbs ((762 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 762 ^ 2 + Int.natAbs ((762 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 39161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (762 ^ 2 + Int.natAbs ((762 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 762 ^ 2 + Int.natAbs ((762 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 66629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (762 ^ 2 + Int.natAbs ((762 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 762 ^ 2 + Int.natAbs ((762 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 225353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_763 (h3 : 3 < 763) : ∃ p : ℕ, IsLeastPrimeSumSq 763 p ∧ p < 763 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (763 ^ 2 + Int.natAbs ((763 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 763 ^ 2 + Int.natAbs ((763 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 580645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (763 ^ 2 + Int.natAbs ((763 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 763 ^ 2 + Int.natAbs ((763 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 89213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (763 ^ 2 + Int.natAbs ((763 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 763 ^ 2 + Int.natAbs ((763 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 28213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (763 ^ 2 + Int.natAbs ((763 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 763 ^ 2 + Int.natAbs ((763 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 230741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (763 ^ 2 + Int.natAbs ((763 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 763 ^ 2 + Int.natAbs ((763 : ℤ) - (11 : ℤ)) ^ 2 = 569 * 2017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (763 ^ 2 + Int.natAbs ((763 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 763 ^ 2 + Int.natAbs ((763 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 30937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (763 ^ 2 + Int.natAbs ((763 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 763 ^ 2 + Int.natAbs ((763 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 227737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (763 ^ 2 + Int.natAbs ((763 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 763 ^ 2 + Int.natAbs ((763 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 227141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (763 ^ 2 + Int.natAbs ((763 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 763 ^ 2 + Int.natAbs ((763 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 66457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (763 ^ 2 + Int.natAbs ((763 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 763 ^ 2 + Int.natAbs ((763 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 224185 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_764 (h3 : 3 < 764) : ∃ p : ℕ, IsLeastPrimeSumSq 764 p ∧ p < 764 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (764 ^ 2 + Int.natAbs ((764 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 764 ^ 2 + Int.natAbs ((764 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 582170 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (764 ^ 2 + Int.natAbs ((764 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 764 ^ 2 + Int.natAbs ((764 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 68401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_765 (h3 : 3 < 765) : ∃ p : ℕ, IsLeastPrimeSumSq 765 p ∧ p < 765 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (765 ^ 2 + Int.natAbs ((765 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 765 ^ 2 + Int.natAbs ((765 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 583697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (765 ^ 2 + Int.natAbs ((765 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 765 ^ 2 + Int.natAbs ((765 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 388623 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (765 ^ 2 + Int.natAbs ((765 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 765 ^ 2 + Int.natAbs ((765 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 232565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_766 (h3 : 3 < 766) : ∃ p : ℕ, IsLeastPrimeSumSq 766 p ∧ p < 766 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (766 ^ 2 + Int.natAbs ((766 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 766 ^ 2 + Int.natAbs ((766 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 585226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (766 ^ 2 + Int.natAbs ((766 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 766 ^ 2 + Int.natAbs ((766 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 233785 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (766 ^ 2 + Int.natAbs ((766 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 766 ^ 2 + Int.natAbs ((766 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 68581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (766 ^ 2 + Int.natAbs ((766 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 766 ^ 2 + Int.natAbs ((766 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 89449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (766 ^ 2 + Int.natAbs ((766 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 766 ^ 2 + Int.natAbs ((766 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 39889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (766 ^ 2 + Int.natAbs ((766 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 766 ^ 2 + Int.natAbs ((766 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 230753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (766 ^ 2 + Int.natAbs ((766 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 766 ^ 2 + Int.natAbs ((766 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 88289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (766 ^ 2 + Int.natAbs ((766 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 766 ^ 2 + Int.natAbs ((766 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 228953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (766 ^ 2 + Int.natAbs ((766 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 766 ^ 2 + Int.natAbs ((766 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 227761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (766 ^ 2 + Int.natAbs ((766 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 766 ^ 2 + Int.natAbs ((766 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 225985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (766 ^ 2 + Int.natAbs ((766 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 766 ^ 2 + Int.natAbs ((766 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 66293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_767 (h3 : 3 < 767) : ∃ p : ℕ, IsLeastPrimeSumSq 767 p ∧ p < 767 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (767 ^ 2 + Int.natAbs ((767 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 767 ^ 2 + Int.natAbs ((767 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 586757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (767 ^ 2 + Int.natAbs ((767 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 767 ^ 2 + Int.natAbs ((767 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 234397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_768 (h3 : 3 < 768) : ∃ p : ℕ, IsLeastPrimeSumSq 768 p ∧ p < 768 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (768 ^ 2 + Int.natAbs ((768 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 768 ^ 2 + Int.natAbs ((768 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 588290 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (768 ^ 2 + Int.natAbs ((768 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 768 ^ 2 + Int.natAbs ((768 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 391683 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (768 ^ 2 + Int.natAbs ((768 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 768 ^ 2 + Int.natAbs ((768 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 19213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (768 ^ 2 + Int.natAbs ((768 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 768 ^ 2 + Int.natAbs ((768 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 233789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (768 ^ 2 + Int.natAbs ((768 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 768 ^ 2 + Int.natAbs ((768 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 31429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (768 ^ 2 + Int.natAbs ((768 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 768 ^ 2 + Int.natAbs ((768 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 28289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (768 ^ 2 + Int.natAbs ((768 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 768 ^ 2 + Int.natAbs ((768 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 230765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (768 ^ 2 + Int.natAbs ((768 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 768 ^ 2 + Int.natAbs ((768 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 230165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (768 ^ 2 + Int.natAbs ((768 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 768 ^ 2 + Int.natAbs ((768 : ℤ) - (23 : ℤ)) ^ 2 = 829 * 1381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (768 ^ 2 + Int.natAbs ((768 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 768 ^ 2 + Int.natAbs ((768 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 227189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_769 (h3 : 3 < 769) : ∃ p : ℕ, IsLeastPrimeSumSq 769 p ∧ p < 769 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (769 ^ 2 + Int.natAbs ((769 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 769 ^ 2 + Int.natAbs ((769 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 589825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (769 ^ 2 + Int.natAbs ((769 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 769 ^ 2 + Int.natAbs ((769 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 69301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (769 ^ 2 + Int.natAbs ((769 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 769 ^ 2 + Int.natAbs ((769 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 90389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (769 ^ 2 + Int.natAbs ((769 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 769 ^ 2 + Int.natAbs ((769 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 234401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (769 ^ 2 + Int.natAbs ((769 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 769 ^ 2 + Int.natAbs ((769 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 233185 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_770 (h3 : 3 < 770) : ∃ p : ℕ, IsLeastPrimeSumSq 770 p ∧ p < 770 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (770 ^ 2 + Int.natAbs ((770 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 770 ^ 2 + Int.natAbs ((770 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 591362 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (770 ^ 2 + Int.natAbs ((770 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 770 ^ 2 + Int.natAbs ((770 : ℤ) - (3 : ℤ)) ^ 2 = 113 * 10453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (770 ^ 2 + Int.natAbs ((770 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 770 ^ 2 + Int.natAbs ((770 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 235625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (770 ^ 2 + Int.natAbs ((770 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 770 ^ 2 + Int.natAbs ((770 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 167867 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (770 ^ 2 + Int.natAbs ((770 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 770 ^ 2 + Int.natAbs ((770 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 106271 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_771 (h3 : 3 < 771) : ∃ p : ℕ, IsLeastPrimeSumSq 771 p ∧ p < 771 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (771 ^ 2 + Int.natAbs ((771 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 771 ^ 2 + Int.natAbs ((771 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 592901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (771 ^ 2 + Int.natAbs ((771 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 771 ^ 2 + Int.natAbs ((771 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 394755 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_772 (h3 : 3 < 772) : ∃ p : ℕ, IsLeastPrimeSumSq 772 p ∧ p < 772 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (772 ^ 2 + Int.natAbs ((772 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 772 ^ 2 + Int.natAbs ((772 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 594442 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (772 ^ 2 + Int.natAbs ((772 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 772 ^ 2 + Int.natAbs ((772 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 237469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (772 ^ 2 + Int.natAbs ((772 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 772 ^ 2 + Int.natAbs ((772 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 40837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_773 (h3 : 3 < 773) : ∃ p : ℕ, IsLeastPrimeSumSq 773 p ∧ p < 773 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (773 ^ 2 + Int.natAbs ((773 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 773 ^ 2 + Int.natAbs ((773 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 595985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_774 (h3 : 3 < 774) : ∃ p : ℕ, IsLeastPrimeSumSq 774 p ∧ p < 774 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (774 ^ 2 + Int.natAbs ((774 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 774 ^ 2 + Int.natAbs ((774 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 597530 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (774 ^ 2 + Int.natAbs ((774 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 774 ^ 2 + Int.natAbs ((774 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 397839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (774 ^ 2 + Int.natAbs ((774 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 774 ^ 2 + Int.natAbs ((774 : ℤ) - (5 : ℤ)) ^ 2 = 181 * 6577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (774 ^ 2 + Int.natAbs ((774 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 774 ^ 2 + Int.natAbs ((774 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 237473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (774 ^ 2 + Int.natAbs ((774 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 774 ^ 2 + Int.natAbs ((774 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 236249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_775 (h3 : 3 < 775) : ∃ p : ℕ, IsLeastPrimeSumSq 775 p ∧ p < 775 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (775 ^ 2 + Int.natAbs ((775 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 775 ^ 2 + Int.natAbs ((775 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 599077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_776 (h3 : 3 < 776) : ∃ p : ℕ, IsLeastPrimeSumSq 776 p ∧ p < 776 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (776 ^ 2 + Int.natAbs ((776 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 776 ^ 2 + Int.natAbs ((776 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 600626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (776 ^ 2 + Int.natAbs ((776 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 776 ^ 2 + Int.natAbs ((776 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 239941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (776 ^ 2 + Int.natAbs ((776 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 776 ^ 2 + Int.natAbs ((776 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 32341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_777 (h3 : 3 < 777) : ∃ p : ℕ, IsLeastPrimeSumSq 777 p ∧ p < 777 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (777 ^ 2 + Int.natAbs ((777 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 777 ^ 2 + Int.natAbs ((777 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 602177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (777 ^ 2 + Int.natAbs ((777 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 777 ^ 2 + Int.natAbs ((777 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 400935 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (777 ^ 2 + Int.natAbs ((777 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 777 ^ 2 + Int.natAbs ((777 : ℤ) - (5 : ℤ)) ^ 2 = 509 * 2357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (777 ^ 2 + Int.natAbs ((777 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 777 ^ 2 + Int.natAbs ((777 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 170947 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (777 ^ 2 + Int.natAbs ((777 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 777 ^ 2 + Int.natAbs ((777 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 238097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (777 ^ 2 + Int.natAbs ((777 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 777 ^ 2 + Int.natAbs ((777 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 237485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_778 (h3 : 3 < 778) : ∃ p : ℕ, IsLeastPrimeSumSq 778 p ∧ p < 778 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (778 ^ 2 + Int.natAbs ((778 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 778 ^ 2 + Int.natAbs ((778 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 603730 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (778 ^ 2 + Int.natAbs ((778 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 778 ^ 2 + Int.natAbs ((778 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 22753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_779 (h3 : 3 < 779) : ∃ p : ℕ, IsLeastPrimeSumSq 779 p ∧ p < 779 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (779 ^ 2 + Int.natAbs ((779 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 779 ^ 2 + Int.natAbs ((779 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 605285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_780 (h3 : 3 < 780) : ∃ p : ℕ, IsLeastPrimeSumSq 780 p ∧ p < 780 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (780 ^ 2 + Int.natAbs ((780 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 780 ^ 2 + Int.natAbs ((780 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 606842 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (780 ^ 2 + Int.natAbs ((780 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 780 ^ 2 + Int.natAbs ((780 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 404043 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (780 ^ 2 + Int.natAbs ((780 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 780 ^ 2 + Int.natAbs ((780 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 241805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (780 ^ 2 + Int.natAbs ((780 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 780 ^ 2 + Int.natAbs ((780 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 70937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (780 ^ 2 + Int.natAbs ((780 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 780 ^ 2 + Int.natAbs ((780 : ℤ) - (11 : ℤ)) ^ 2 = 53 * 22637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (780 ^ 2 + Int.natAbs ((780 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 780 ^ 2 + Int.natAbs ((780 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 92053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (780 ^ 2 + Int.natAbs ((780 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 780 ^ 2 + Int.natAbs ((780 : ℤ) - (17 : ℤ)) ^ 2 = 401 * 2969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (780 ^ 2 + Int.natAbs ((780 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 780 ^ 2 + Int.natAbs ((780 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 40949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (780 ^ 2 + Int.natAbs ((780 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 780 ^ 2 + Int.natAbs ((780 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 69497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_781 (h3 : 3 < 781) : ∃ p : ℕ, IsLeastPrimeSumSq 781 p ∧ p < 781 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (781 ^ 2 + Int.natAbs ((781 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 781 ^ 2 + Int.natAbs ((781 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 608401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (781 ^ 2 + Int.natAbs ((781 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 781 ^ 2 + Int.natAbs ((781 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 243049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (781 ^ 2 + Int.natAbs ((781 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 781 ^ 2 + Int.natAbs ((781 : ℤ) - (5 : ℤ)) ^ 2 = 1093 * 1109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (781 ^ 2 + Int.natAbs ((781 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 781 ^ 2 + Int.natAbs ((781 : ℤ) - (7 : ℤ)) ^ 2 = 233 * 5189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (781 ^ 2 + Int.natAbs ((781 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 781 ^ 2 + Int.natAbs ((781 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 109351 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (781 ^ 2 + Int.natAbs ((781 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 781 ^ 2 + Int.natAbs ((781 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 239957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (781 ^ 2 + Int.natAbs ((781 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 781 ^ 2 + Int.natAbs ((781 : ℤ) - (17 : ℤ)) ^ 2 = 37 * 32261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (781 ^ 2 + Int.natAbs ((781 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 781 ^ 2 + Int.natAbs ((781 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 238121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (781 ^ 2 + Int.natAbs ((781 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 781 ^ 2 + Int.natAbs ((781 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 236905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (781 ^ 2 + Int.natAbs ((781 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 781 ^ 2 + Int.natAbs ((781 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 235093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_782 (h3 : 3 < 782) : ∃ p : ℕ, IsLeastPrimeSumSq 782 p ∧ p < 782 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (782 ^ 2 + Int.natAbs ((782 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 782 ^ 2 + Int.natAbs ((782 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 609962 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (782 ^ 2 + Int.natAbs ((782 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 782 ^ 2 + Int.natAbs ((782 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 243673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (782 ^ 2 + Int.natAbs ((782 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 782 ^ 2 + Int.natAbs ((782 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 93481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_783 (h3 : 3 < 783) : ∃ p : ℕ, IsLeastPrimeSumSq 783 p ∧ p < 783 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (783 ^ 2 + Int.natAbs ((783 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 783 ^ 2 + Int.natAbs ((783 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 611525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (783 ^ 2 + Int.natAbs ((783 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 783 ^ 2 + Int.natAbs ((783 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 407163 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (783 ^ 2 + Int.natAbs ((783 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 783 ^ 2 + Int.natAbs ((783 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 93721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (783 ^ 2 + Int.natAbs ((783 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 783 ^ 2 + Int.natAbs ((783 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 243053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_784 (h3 : 3 < 784) : ∃ p : ℕ, IsLeastPrimeSumSq 784 p ∧ p < 784 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (784 ^ 2 + Int.natAbs ((784 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 784 ^ 2 + Int.natAbs ((784 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 613090 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (784 ^ 2 + Int.natAbs ((784 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 784 ^ 2 + Int.natAbs ((784 : ℤ) - (3 : ℤ)) ^ 2 = 277 * 4421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (784 ^ 2 + Int.natAbs ((784 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 784 ^ 2 + Int.natAbs ((784 : ℤ) - (5 : ℤ)) ^ 2 = 193 * 6329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (784 ^ 2 + Int.natAbs ((784 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 784 ^ 2 + Int.natAbs ((784 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 243677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (784 ^ 2 + Int.natAbs ((784 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 784 ^ 2 + Int.natAbs ((784 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 242437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (784 ^ 2 + Int.natAbs ((784 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 784 ^ 2 + Int.natAbs ((784 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 41693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (784 ^ 2 + Int.natAbs ((784 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 784 ^ 2 + Int.natAbs ((784 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 240589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (784 ^ 2 + Int.natAbs ((784 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 784 ^ 2 + Int.natAbs ((784 : ℤ) - (19 : ℤ)) ^ 2 = 193 * 6217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (784 ^ 2 + Int.natAbs ((784 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 784 ^ 2 + Int.natAbs ((784 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 91829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (784 ^ 2 + Int.natAbs ((784 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 784 ^ 2 + Int.natAbs ((784 : ℤ) - (29 : ℤ)) ^ 2 = 61 * 19421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (784 ^ 2 + Int.natAbs ((784 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 784 ^ 2 + Int.natAbs ((784 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 236333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (784 ^ 2 + Int.natAbs ((784 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 784 ^ 2 + Int.natAbs ((784 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 234533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (784 ^ 2 + Int.natAbs ((784 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 784 ^ 2 + Int.natAbs ((784 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 233341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_785 (h3 : 3 < 785) : ∃ p : ℕ, IsLeastPrimeSumSq 785 p ∧ p < 785 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (785 ^ 2 + Int.natAbs ((785 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 785 ^ 2 + Int.natAbs ((785 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 614657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (785 ^ 2 + Int.natAbs ((785 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 785 ^ 2 + Int.natAbs ((785 : ℤ) - (3 : ℤ)) ^ 2 = 829 * 1481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (785 ^ 2 + Int.natAbs ((785 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 785 ^ 2 + Int.natAbs ((785 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 244925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (785 ^ 2 + Int.natAbs ((785 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 785 ^ 2 + Int.natAbs ((785 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 42121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_786 (h3 : 3 < 786) : ∃ p : ℕ, IsLeastPrimeSumSq 786 p ∧ p < 786 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (786 ^ 2 + Int.natAbs ((786 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 786 ^ 2 + Int.natAbs ((786 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 616226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (786 ^ 2 + Int.natAbs ((786 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 786 ^ 2 + Int.natAbs ((786 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 410295 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (786 ^ 2 + Int.natAbs ((786 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 786 ^ 2 + Int.natAbs ((786 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 72221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_787 (h3 : 3 < 787) : ∃ p : ℕ, IsLeastPrimeSumSq 787 p ∧ p < 787 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (787 ^ 2 + Int.natAbs ((787 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 787 ^ 2 + Int.natAbs ((787 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 617797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (787 ^ 2 + Int.natAbs ((787 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 787 ^ 2 + Int.natAbs ((787 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 246805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (787 ^ 2 + Int.natAbs ((787 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 787 ^ 2 + Int.natAbs ((787 : ℤ) - (5 : ℤ)) ^ 2 = 293 * 4201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_788 (h3 : 3 < 788) : ∃ p : ℕ, IsLeastPrimeSumSq 788 p ∧ p < 788 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (788 ^ 2 + Int.natAbs ((788 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 788 ^ 2 + Int.natAbs ((788 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 619370 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (788 ^ 2 + Int.natAbs ((788 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 788 ^ 2 + Int.natAbs ((788 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 42661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (788 ^ 2 + Int.natAbs ((788 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 788 ^ 2 + Int.natAbs ((788 : ℤ) - (5 : ℤ)) ^ 2 = 593 * 2081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (788 ^ 2 + Int.natAbs ((788 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 788 ^ 2 + Int.natAbs ((788 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 246181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_789 (h3 : 3 < 789) : ∃ p : ℕ, IsLeastPrimeSumSq 789 p ∧ p < 789 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (789 ^ 2 + Int.natAbs ((789 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 789 ^ 2 + Int.natAbs ((789 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 620945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (789 ^ 2 + Int.natAbs ((789 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 789 ^ 2 + Int.natAbs ((789 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 413439 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_790 (h3 : 3 < 790) : ∃ p : ℕ, IsLeastPrimeSumSq 790 p ∧ p < 790 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (790 ^ 2 + Int.natAbs ((790 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 790 ^ 2 + Int.natAbs ((790 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 622522 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (790 ^ 2 + Int.natAbs ((790 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 790 ^ 2 + Int.natAbs ((790 : ℤ) - (3 : ℤ)) ^ 2 = 601 * 2069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (790 ^ 2 + Int.natAbs ((790 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 790 ^ 2 + Int.natAbs ((790 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 248065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (790 ^ 2 + Int.natAbs ((790 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 790 ^ 2 + Int.natAbs ((790 : ℤ) - (7 : ℤ)) ^ 2 = 89 * 13901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_791 (h3 : 3 < 791) : ∃ p : ℕ, IsLeastPrimeSumSq 791 p ∧ p < 791 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (791 ^ 2 + Int.natAbs ((791 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 791 ^ 2 + Int.natAbs ((791 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 624101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (791 ^ 2 + Int.natAbs ((791 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 791 ^ 2 + Int.natAbs ((791 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 249325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_792 (h3 : 3 < 792) : ∃ p : ℕ, IsLeastPrimeSumSq 792 p ∧ p < 792 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (792 ^ 2 + Int.natAbs ((792 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 792 ^ 2 + Int.natAbs ((792 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 625682 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (792 ^ 2 + Int.natAbs ((792 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 792 ^ 2 + Int.natAbs ((792 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 416595 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (792 ^ 2 + Int.natAbs ((792 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 792 ^ 2 + Int.natAbs ((792 : ℤ) - (5 : ℤ)) ^ 2 = 109 * 11437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (792 ^ 2 + Int.natAbs ((792 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 792 ^ 2 + Int.natAbs ((792 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 95653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (792 ^ 2 + Int.natAbs ((792 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 792 ^ 2 + Int.natAbs ((792 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 247445 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (792 ^ 2 + Int.natAbs ((792 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 792 ^ 2 + Int.natAbs ((792 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 246821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (792 ^ 2 + Int.natAbs ((792 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 792 ^ 2 + Int.natAbs ((792 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 94453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (792 ^ 2 + Int.natAbs ((792 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 792 ^ 2 + Int.natAbs ((792 : ℤ) - (19 : ℤ)) ^ 2 = 41 * 29873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (792 ^ 2 + Int.natAbs ((792 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 792 ^ 2 + Int.natAbs ((792 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 243725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (792 ^ 2 + Int.natAbs ((792 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 792 ^ 2 + Int.natAbs ((792 : ℤ) - (29 : ℤ)) ^ 2 = 149 * 8117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (792 ^ 2 + Int.natAbs ((792 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 792 ^ 2 + Int.natAbs ((792 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 241277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_793 (h3 : 3 < 793) : ∃ p : ℕ, IsLeastPrimeSumSq 793 p ∧ p < 793 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (793 ^ 2 + Int.natAbs ((793 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 793 ^ 2 + Int.natAbs ((793 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 627265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (793 ^ 2 + Int.natAbs ((793 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 793 ^ 2 + Int.natAbs ((793 : ℤ) - (3 : ℤ)) ^ 2 = 97 * 12917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (793 ^ 2 + Int.natAbs ((793 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 793 ^ 2 + Int.natAbs ((793 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 23581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (793 ^ 2 + Int.natAbs ((793 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 793 ^ 2 + Int.natAbs ((793 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 249329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (793 ^ 2 + Int.natAbs ((793 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 793 ^ 2 + Int.natAbs ((793 : ℤ) - (11 : ℤ)) ^ 2 = 41 * 30253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (793 ^ 2 + Int.natAbs ((793 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 793 ^ 2 + Int.natAbs ((793 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 95173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (793 ^ 2 + Int.natAbs ((793 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 793 ^ 2 + Int.natAbs ((793 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 246205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (793 ^ 2 + Int.natAbs ((793 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 793 ^ 2 + Int.natAbs ((793 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 245585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_794 (h3 : 3 < 794) : ∃ p : ℕ, IsLeastPrimeSumSq 794 p ∧ p < 794 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (794 ^ 2 + Int.natAbs ((794 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 794 ^ 2 + Int.natAbs ((794 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 628850 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (794 ^ 2 + Int.natAbs ((794 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 794 ^ 2 + Int.natAbs ((794 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 30637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_795 (h3 : 3 < 795) : ∃ p : ℕ, IsLeastPrimeSumSq 795 p ∧ p < 795 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (795 ^ 2 + Int.natAbs ((795 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 795 ^ 2 + Int.natAbs ((795 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 630437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (795 ^ 2 + Int.natAbs ((795 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 795 ^ 2 + Int.natAbs ((795 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 419763 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (795 ^ 2 + Int.natAbs ((795 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 795 ^ 2 + Int.natAbs ((795 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 251225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (795 ^ 2 + Int.natAbs ((795 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 795 ^ 2 + Int.natAbs ((795 : ℤ) - (7 : ℤ)) ^ 2 = 389 * 3221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (795 ^ 2 + Int.natAbs ((795 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 795 ^ 2 + Int.natAbs ((795 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 42989 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (795 ^ 2 + Int.natAbs ((795 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 795 ^ 2 + Int.natAbs ((795 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 42881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_796 (h3 : 3 < 796) : ∃ p : ℕ, IsLeastPrimeSumSq 796 p ∧ p < 796 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (796 ^ 2 + Int.natAbs ((796 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 796 ^ 2 + Int.natAbs ((796 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 632026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (796 ^ 2 + Int.natAbs ((796 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 796 ^ 2 + Int.natAbs ((796 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 252493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (796 ^ 2 + Int.natAbs ((796 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 796 ^ 2 + Int.natAbs ((796 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 96869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (796 ^ 2 + Int.natAbs ((796 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 796 ^ 2 + Int.natAbs ((796 : ℤ) - (7 : ℤ)) ^ 2 = 101 * 12437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_797 (h3 : 3 < 797) : ∃ p : ℕ, IsLeastPrimeSumSq 797 p ∧ p < 797 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (797 ^ 2 + Int.natAbs ((797 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 797 ^ 2 + Int.natAbs ((797 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 633617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (797 ^ 2 + Int.natAbs ((797 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 797 ^ 2 + Int.natAbs ((797 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 253129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (797 ^ 2 + Int.natAbs ((797 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 797 ^ 2 + Int.natAbs ((797 : ℤ) - (5 : ℤ)) ^ 2 = 881 * 1433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (797 ^ 2 + Int.natAbs ((797 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 797 ^ 2 + Int.natAbs ((797 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 74077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (797 ^ 2 + Int.natAbs ((797 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 797 ^ 2 + Int.natAbs ((797 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 250601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (797 ^ 2 + Int.natAbs ((797 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 797 ^ 2 + Int.natAbs ((797 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 249973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_798 (h3 : 3 < 798) : ∃ p : ℕ, IsLeastPrimeSumSq 798 p ∧ p < 798 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (798 ^ 2 + Int.natAbs ((798 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 798 ^ 2 + Int.natAbs ((798 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 635210 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (798 ^ 2 + Int.natAbs ((798 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 798 ^ 2 + Int.natAbs ((798 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 422943 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_799 (h3 : 3 < 799) : ∃ p : ℕ, IsLeastPrimeSumSq 799 p ∧ p < 799 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (799 ^ 2 + Int.natAbs ((799 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 799 ^ 2 + Int.natAbs ((799 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 636805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (799 ^ 2 + Int.natAbs ((799 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 799 ^ 2 + Int.natAbs ((799 : ℤ) - (3 : ℤ)) ^ 2 = 449 * 2833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (799 ^ 2 + Int.natAbs ((799 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 799 ^ 2 + Int.natAbs ((799 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 43753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (799 ^ 2 + Int.natAbs ((799 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 799 ^ 2 + Int.natAbs ((799 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 253133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (799 ^ 2 + Int.natAbs ((799 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 799 ^ 2 + Int.natAbs ((799 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 251869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_800 (h3 : 3 < 800) : ∃ p : ℕ, IsLeastPrimeSumSq 800 p ∧ p < 800 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (800 ^ 2 + Int.natAbs ((800 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 800 ^ 2 + Int.natAbs ((800 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 638402 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (800 ^ 2 + Int.natAbs ((800 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 800 ^ 2 + Int.natAbs ((800 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 98093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (800 ^ 2 + Int.natAbs ((800 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 800 ^ 2 + Int.natAbs ((800 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 254405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)

private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
  · exact exists_759 h0
  · exact exists_760 h0
  · exact exists_761 h0
  · exact exists_762 h0
  · exact exists_763 h0
  · exact exists_764 h0
  · exact exists_765 h0
  · exact exists_766 h0
  · exact exists_767 h0
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
  · exact exists_781 h0
  · exact exists_782 h0
  · exact exists_783 h0
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0

private theorem of_range (n : ℕ) (hlo : 651 ≤ n) (hN : n ≤ 800) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n hlo (Nat.lt_succ_iff.mp h676) h0
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact block_726_750 n h726 (Nat.lt_succ_iff.mp h751) h0
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n h751 (Nat.lt_succ_iff.mp h776) h0
  exact block_776_800 n h776 hN h0

def H1 : Prop := ∀ n : ℕ, 650 < n → n ≤ 800 → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

def H2 : Prop := ∀ n : ℕ, 800 < n → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 651 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 800
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1
