import OMAReductions.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281158.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1250 (cases in [1101, 1250]). -/

namespace OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281158

private theorem exists_1101 (h3 : 3 < 1101) : ∃ p : ℕ, IsLeastPrimeSumSq 1101 p ∧ p < 1101 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1210001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 805935 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (5 : ℤ)) ^ 2 = 457 * 5281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 58757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 82769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 479189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (17 : ℤ)) ^ 2 = 761 * 3137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 476585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 474857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 472277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1101 ^ 2 + Int.natAbs ((1101 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 138653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1102 (h3 : 3 < 1102) : ∃ p : ℕ, IsLeastPrimeSumSq 1102 p ∧ p < 1102 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1102 ^ 2 + Int.natAbs ((1102 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1102 ^ 2 + Int.natAbs ((1102 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1212202 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1102 ^ 2 + Int.natAbs ((1102 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1102 ^ 2 + Int.natAbs ((1102 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 484441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1103 (h3 : 3 < 1103) : ∃ p : ℕ, IsLeastPrimeSumSq 1103 p ∧ p < 1103 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1103 ^ 2 + Int.natAbs ((1103 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1103 ^ 2 + Int.natAbs ((1103 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1214405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1104 (h3 : 3 < 1104) : ∃ p : ℕ, IsLeastPrimeSumSq 1104 p ∧ p < 1104 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1104 ^ 2 + Int.natAbs ((1104 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1104 ^ 2 + Int.natAbs ((1104 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1216610 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1104 ^ 2 + Int.natAbs ((1104 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1104 ^ 2 + Int.natAbs ((1104 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 810339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1105 (h3 : 3 < 1105) : ∃ p : ℕ, IsLeastPrimeSumSq 1105 p ∧ p < 1105 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1218817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (3 : ℤ)) ^ 2 = 877 * 2777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 486205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (7 : ℤ)) ^ 2 = 241 * 10069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (11 : ℤ)) ^ 2 = 113 * 21397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 185653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 141457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (19 : ℤ)) ^ 2 = 409 * 5869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1105 ^ 2 + Int.natAbs ((1105 : ℤ) - (23 : ℤ)) ^ 2 = 61 * 39209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1106 (h3 : 3 < 1106) : ∃ p : ℕ, IsLeastPrimeSumSq 1106 p ∧ p < 1106 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1106 ^ 2 + Int.natAbs ((1106 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1106 ^ 2 + Int.natAbs ((1106 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1221026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1106 ^ 2 + Int.natAbs ((1106 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1106 ^ 2 + Int.natAbs ((1106 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 487969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1106 ^ 2 + Int.natAbs ((1106 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1106 ^ 2 + Int.natAbs ((1106 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 143261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1106 ^ 2 + Int.natAbs ((1106 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1106 ^ 2 + Int.natAbs ((1106 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 347291 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1107 (h3 : 3 < 1107) : ∃ p : ℕ, IsLeastPrimeSumSq 1107 p ∧ p < 1107 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1107 ^ 2 + Int.natAbs ((1107 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1107 ^ 2 + Int.natAbs ((1107 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1223237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1107 ^ 2 + Int.natAbs ((1107 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1107 ^ 2 + Int.natAbs ((1107 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 814755 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1107 ^ 2 + Int.natAbs ((1107 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1107 ^ 2 + Int.natAbs ((1107 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 187681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1107 ^ 2 + Int.natAbs ((1107 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1107 ^ 2 + Int.natAbs ((1107 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 83981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1107 ^ 2 + Int.natAbs ((1107 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1107 ^ 2 + Int.natAbs ((1107 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 485333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1107 ^ 2 + Int.natAbs ((1107 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1107 ^ 2 + Int.natAbs ((1107 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 484457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1108 (h3 : 3 < 1108) : ∃ p : ℕ, IsLeastPrimeSumSq 1108 p ∧ p < 1108 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1108 ^ 2 + Int.natAbs ((1108 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1108 ^ 2 + Int.natAbs ((1108 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1225450 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1109 (h3 : 3 < 1109) : ∃ p : ℕ, IsLeastPrimeSumSq 1109 p ∧ p < 1109 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1109 ^ 2 + Int.natAbs ((1109 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1109 ^ 2 + Int.natAbs ((1109 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1227665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1109 ^ 2 + Int.natAbs ((1109 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1109 ^ 2 + Int.natAbs ((1109 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 144301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1109 ^ 2 + Int.natAbs ((1109 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1109 ^ 2 + Int.natAbs ((1109 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 144041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1109 ^ 2 + Int.natAbs ((1109 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1109 ^ 2 + Int.natAbs ((1109 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 488857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1109 ^ 2 + Int.natAbs ((1109 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1109 ^ 2 + Int.natAbs ((1109 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 487097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1110 (h3 : 3 < 1110) : ∃ p : ℕ, IsLeastPrimeSumSq 1110 p ∧ p < 1110 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1110 ^ 2 + Int.natAbs ((1110 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1110 ^ 2 + Int.natAbs ((1110 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1229882 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1110 ^ 2 + Int.natAbs ((1110 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1110 ^ 2 + Int.natAbs ((1110 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 819183 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1110 ^ 2 + Int.natAbs ((1110 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1110 ^ 2 + Int.natAbs ((1110 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 490625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1110 ^ 2 + Int.natAbs ((1110 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1110 ^ 2 + Int.natAbs ((1110 : ℤ) - (7 : ℤ)) ^ 2 = 677 * 3617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1111 (h3 : 3 < 1111) : ∃ p : ℕ, IsLeastPrimeSumSq 1111 p ∧ p < 1111 := by
  refine ⟨61, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1232101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 492397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 46369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 66301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 222211 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 487985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 83833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 485357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 483613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 481009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (31 : ℤ)) ^ 2 = 173 * 13877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (37 : ℤ)) ^ 2 = 773 * 3089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (41 : ℤ)) ^ 2 = 13 * 183017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 474989 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (47 : ℤ)) ^ 2 = 17 * 139201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 470737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1111 ^ 2 + Int.natAbs ((1111 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 468205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1112 (h3 : 3 < 1112) : ∃ p : ℕ, IsLeastPrimeSumSq 1112 p ∧ p < 1112 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1112 ^ 2 + Int.natAbs ((1112 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1112 ^ 2 + Int.natAbs ((1112 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1234322 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1112 ^ 2 + Int.natAbs ((1112 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1112 ^ 2 + Int.natAbs ((1112 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 493285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1113 (h3 : 3 < 1113) : ∃ p : ℕ, IsLeastPrimeSumSq 1113 p ∧ p < 1113 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1113 ^ 2 + Int.natAbs ((1113 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1113 ^ 2 + Int.natAbs ((1113 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1236545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1113 ^ 2 + Int.natAbs ((1113 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1113 ^ 2 + Int.natAbs ((1113 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 823623 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1114 (h3 : 3 < 1114) : ∃ p : ℕ, IsLeastPrimeSumSq 1114 p ∧ p < 1114 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1114 ^ 2 + Int.natAbs ((1114 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1114 ^ 2 + Int.natAbs ((1114 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1238770 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1114 ^ 2 + Int.natAbs ((1114 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1114 ^ 2 + Int.natAbs ((1114 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 190409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1115 (h3 : 3 < 1115) : ∃ p : ℕ, IsLeastPrimeSumSq 1115 p ∧ p < 1115 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1115 ^ 2 + Int.natAbs ((1115 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1115 ^ 2 + Int.natAbs ((1115 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1240997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1116 (h3 : 3 < 1116) : ∃ p : ℕ, IsLeastPrimeSumSq 1116 p ∧ p < 1116 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1116 ^ 2 + Int.natAbs ((1116 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1116 ^ 2 + Int.natAbs ((1116 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1243226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1116 ^ 2 + Int.natAbs ((1116 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1116 ^ 2 + Int.natAbs ((1116 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 828075 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1116 ^ 2 + Int.natAbs ((1116 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1116 ^ 2 + Int.natAbs ((1116 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 67021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1116 ^ 2 + Int.natAbs ((1116 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1116 ^ 2 + Int.natAbs ((1116 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 66901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1117 (h3 : 3 < 1117) : ∃ p : ℕ, IsLeastPrimeSumSq 1117 p ∧ p < 1117 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1117 ^ 2 + Int.natAbs ((1117 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1117 ^ 2 + Int.natAbs ((1117 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1245457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1117 ^ 2 + Int.natAbs ((1117 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1117 ^ 2 + Int.natAbs ((1117 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 497737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1118 (h3 : 3 < 1118) : ∃ p : ℕ, IsLeastPrimeSumSq 1118 p ∧ p < 1118 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1118 ^ 2 + Int.natAbs ((1118 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1118 ^ 2 + Int.natAbs ((1118 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1247690 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1119 (h3 : 3 < 1119) : ∃ p : ℕ, IsLeastPrimeSumSq 1119 p ∧ p < 1119 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1119 ^ 2 + Int.natAbs ((1119 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1119 ^ 2 + Int.natAbs ((1119 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1249925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1119 ^ 2 + Int.natAbs ((1119 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1119 ^ 2 + Int.natAbs ((1119 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 832539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1119 ^ 2 + Int.natAbs ((1119 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1119 ^ 2 + Int.natAbs ((1119 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 28013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1119 ^ 2 + Int.natAbs ((1119 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1119 ^ 2 + Int.natAbs ((1119 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 497741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1119 ^ 2 + Int.natAbs ((1119 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1119 ^ 2 + Int.natAbs ((1119 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 495965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1120 (h3 : 3 < 1120) : ∃ p : ℕ, IsLeastPrimeSumSq 1120 p ∧ p < 1120 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1120 ^ 2 + Int.natAbs ((1120 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1120 ^ 2 + Int.natAbs ((1120 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1252162 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1121 (h3 : 3 < 1121) : ∃ p : ℕ, IsLeastPrimeSumSq 1121 p ∧ p < 1121 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1121 ^ 2 + Int.natAbs ((1121 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1121 ^ 2 + Int.natAbs ((1121 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1254401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1121 ^ 2 + Int.natAbs ((1121 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1121 ^ 2 + Int.natAbs ((1121 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 501313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1121 ^ 2 + Int.natAbs ((1121 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1121 ^ 2 + Int.natAbs ((1121 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 192469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1122 (h3 : 3 < 1122) : ∃ p : ℕ, IsLeastPrimeSumSq 1122 p ∧ p < 1122 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1256642 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 837015 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (5 : ℤ)) ^ 2 = 277 * 9049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (7 : ℤ)) ^ 2 = 157 * 15937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 498641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 497753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1122 ^ 2 + Int.natAbs ((1122 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 145877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1123 (h3 : 3 < 1123) : ∃ p : ℕ, IsLeastPrimeSumSq 1123 p ∧ p < 1123 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1123 ^ 2 + Int.natAbs ((1123 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1123 ^ 2 + Int.natAbs ((1123 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1258885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1124 (h3 : 3 < 1124) : ∃ p : ℕ, IsLeastPrimeSumSq 1124 p ∧ p < 1124 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1124 ^ 2 + Int.natAbs ((1124 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1124 ^ 2 + Int.natAbs ((1124 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1261130 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1125 (h3 : 3 < 1125) : ∃ p : ℕ, IsLeastPrimeSumSq 1125 p ∧ p < 1125 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1125 ^ 2 + Int.natAbs ((1125 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1125 ^ 2 + Int.natAbs ((1125 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1263377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1125 ^ 2 + Int.natAbs ((1125 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1125 ^ 2 + Int.natAbs ((1125 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 841503 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1125 ^ 2 + Int.natAbs ((1125 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1125 ^ 2 + Int.natAbs ((1125 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 504005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1125 ^ 2 + Int.natAbs ((1125 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1125 ^ 2 + Int.natAbs ((1125 : ℤ) - (7 : ℤ)) ^ 2 = 569 * 4421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1125 ^ 2 + Int.natAbs ((1125 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1125 ^ 2 + Int.natAbs ((1125 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 192817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1126 (h3 : 3 < 1126) : ∃ p : ℕ, IsLeastPrimeSumSq 1126 p ∧ p < 1126 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1126 ^ 2 + Int.natAbs ((1126 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1126 ^ 2 + Int.natAbs ((1126 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1265626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1126 ^ 2 + Int.natAbs ((1126 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1126 ^ 2 + Int.natAbs ((1126 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 505801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1126 ^ 2 + Int.natAbs ((1126 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1126 ^ 2 + Int.natAbs ((1126 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 148501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1126 ^ 2 + Int.natAbs ((1126 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1126 ^ 2 + Int.natAbs ((1126 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 193849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1127 (h3 : 3 < 1127) : ∃ p : ℕ, IsLeastPrimeSumSq 1127 p ∧ p < 1127 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1127 ^ 2 + Int.natAbs ((1127 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1127 ^ 2 + Int.natAbs ((1127 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1267877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1127 ^ 2 + Int.natAbs ((1127 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1127 ^ 2 + Int.natAbs ((1127 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 506701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1128 (h3 : 3 < 1128) : ∃ p : ℕ, IsLeastPrimeSumSq 1128 p ∧ p < 1128 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1128 ^ 2 + Int.natAbs ((1128 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1128 ^ 2 + Int.natAbs ((1128 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1270130 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1128 ^ 2 + Int.natAbs ((1128 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1128 ^ 2 + Int.natAbs ((1128 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 846003 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1128 ^ 2 + Int.natAbs ((1128 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1128 ^ 2 + Int.natAbs ((1128 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 61793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1128 ^ 2 + Int.natAbs ((1128 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1128 ^ 2 + Int.natAbs ((1128 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 505805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1129 (h3 : 3 < 1129) : ∃ p : ℕ, IsLeastPrimeSumSq 1129 p ∧ p < 1129 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1129 ^ 2 + Int.natAbs ((1129 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1129 ^ 2 + Int.natAbs ((1129 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1272385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1129 ^ 2 + Int.natAbs ((1129 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1129 ^ 2 + Int.natAbs ((1129 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 87673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1130 (h3 : 3 < 1130) : ∃ p : ℕ, IsLeastPrimeSumSq 1130 p ∧ p < 1130 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1130 ^ 2 + Int.natAbs ((1130 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1130 ^ 2 + Int.natAbs ((1130 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1274642 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1131 (h3 : 3 < 1131) : ∃ p : ℕ, IsLeastPrimeSumSq 1131 p ∧ p < 1131 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1131 ^ 2 + Int.natAbs ((1131 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1131 ^ 2 + Int.natAbs ((1131 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1276901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1131 ^ 2 + Int.natAbs ((1131 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1131 ^ 2 + Int.natAbs ((1131 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 850515 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1132 (h3 : 3 < 1132) : ∃ p : ℕ, IsLeastPrimeSumSq 1132 p ∧ p < 1132 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1132 ^ 2 + Int.natAbs ((1132 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1132 ^ 2 + Int.natAbs ((1132 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1279162 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1132 ^ 2 + Int.natAbs ((1132 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1132 ^ 2 + Int.natAbs ((1132 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 511213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1132 ^ 2 + Int.natAbs ((1132 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1132 ^ 2 + Int.natAbs ((1132 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 62233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1132 ^ 2 + Int.natAbs ((1132 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1132 ^ 2 + Int.natAbs ((1132 : ℤ) - (7 : ℤ)) ^ 2 = 293 * 8693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1132 ^ 2 + Int.natAbs ((1132 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1132 ^ 2 + Int.natAbs ((1132 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 507613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1132 ^ 2 + Int.natAbs ((1132 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1132 ^ 2 + Int.natAbs ((1132 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 506717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1133 (h3 : 3 < 1133) : ∃ p : ℕ, IsLeastPrimeSumSq 1133 p ∧ p < 1133 := by
  refine ⟨101, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1281425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 48313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 196621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 510313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 231143 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 68597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 505829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 504937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (23 : ℤ)) ^ 2 = 397 * 6337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 500501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 192161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 496981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (41 : ℤ)) ^ 2 = 109 * 22717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (43 : ℤ)) ^ 2 = 1481 * 1669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 492617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (53 : ℤ)) ^ 2 = 197 * 12437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 487433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (61 : ℤ)) ^ 2 = 1061 * 2293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (67 : ℤ)) ^ 2 = 5 * 484009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (71 : ℤ)) ^ 2 = 113 * 21341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (73 : ℤ)) ^ 2 = 193 * 12473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (79 : ℤ)) ^ 2 = 5 * 478921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (83 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (83 : ℤ)) ^ 2 = 13 * 183553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (89 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (89 : ℤ)) ^ 2 = 5 * 474725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (97 : ℤ)) ^ 2) := by
      rw [show 1133 ^ 2 + Int.natAbs ((1133 : ℤ) - (97 : ℤ)) ^ 2 = 5 * 471397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1134 (h3 : 3 < 1134) : ∃ p : ℕ, IsLeastPrimeSumSq 1134 p ∧ p < 1134 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1134 ^ 2 + Int.natAbs ((1134 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1134 ^ 2 + Int.natAbs ((1134 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1283690 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1134 ^ 2 + Int.natAbs ((1134 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1134 ^ 2 + Int.natAbs ((1134 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 855039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1134 ^ 2 + Int.natAbs ((1134 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1134 ^ 2 + Int.natAbs ((1134 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 196969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1134 ^ 2 + Int.natAbs ((1134 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1134 ^ 2 + Int.natAbs ((1134 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 511217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1134 ^ 2 + Int.natAbs ((1134 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1134 ^ 2 + Int.natAbs ((1134 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 509417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1135 (h3 : 3 < 1135) : ∃ p : ℕ, IsLeastPrimeSumSq 1135 p ∧ p < 1135 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1135 ^ 2 + Int.natAbs ((1135 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1135 ^ 2 + Int.natAbs ((1135 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1285957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1136 (h3 : 3 < 1136) : ∃ p : ℕ, IsLeastPrimeSumSq 1136 p ∧ p < 1136 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1136 ^ 2 + Int.natAbs ((1136 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1136 ^ 2 + Int.natAbs ((1136 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1288226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1136 ^ 2 + Int.natAbs ((1136 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1136 ^ 2 + Int.natAbs ((1136 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 514837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1136 ^ 2 + Int.natAbs ((1136 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1136 ^ 2 + Int.natAbs ((1136 : ℤ) - (5 : ℤ)) ^ 2 = 181 * 14197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1136 ^ 2 + Int.natAbs ((1136 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1136 ^ 2 + Int.natAbs ((1136 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 88453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1137 (h3 : 3 < 1137) : ∃ p : ℕ, IsLeastPrimeSumSq 1137 p ∧ p < 1137 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1137 ^ 2 + Int.natAbs ((1137 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1137 ^ 2 + Int.natAbs ((1137 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1290497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1137 ^ 2 + Int.natAbs ((1137 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1137 ^ 2 + Int.natAbs ((1137 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 859575 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1138 (h3 : 3 < 1138) : ∃ p : ℕ, IsLeastPrimeSumSq 1138 p ∧ p < 1138 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1138 ^ 2 + Int.natAbs ((1138 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1138 ^ 2 + Int.natAbs ((1138 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1292770 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1138 ^ 2 + Int.natAbs ((1138 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1138 ^ 2 + Int.natAbs ((1138 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 198713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1139 (h3 : 3 < 1139) : ∃ p : ℕ, IsLeastPrimeSumSq 1139 p ∧ p < 1139 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1295045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 69941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (5 : ℤ)) ^ 2 = 101 * 25577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 515749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 513941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (13 : ℤ)) ^ 2 = 401 * 6397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 511241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (19 : ℤ)) ^ 2 = 157 * 16253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1139 ^ 2 + Int.natAbs ((1139 : ℤ) - (23 : ℤ)) ^ 2 = 733 * 3469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1140 (h3 : 3 < 1140) : ∃ p : ℕ, IsLeastPrimeSumSq 1140 p ∧ p < 1140 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1297322 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 864123 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 517565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (7 : ℤ)) ^ 2 = 61 * 42349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (11 : ℤ)) ^ 2 = 281 * 9161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (13 : ℤ)) ^ 2 = 277 * 9277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 88301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (19 : ℤ)) ^ 2 = 19 * 134539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (23 : ℤ)) ^ 2 = 41 * 62129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 194917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1140 ^ 2 + Int.natAbs ((1140 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 148793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1141 (h3 : 3 < 1141) : ∃ p : ℕ, IsLeastPrimeSumSq 1141 p ∧ p < 1141 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1141 ^ 2 + Int.natAbs ((1141 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1141 ^ 2 + Int.natAbs ((1141 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1299601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1141 ^ 2 + Int.natAbs ((1141 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1141 ^ 2 + Int.natAbs ((1141 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 519385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1141 ^ 2 + Int.natAbs ((1141 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1141 ^ 2 + Int.natAbs ((1141 : ℤ) - (5 : ℤ)) ^ 2 = 613 * 4229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1141 ^ 2 + Int.natAbs ((1141 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1141 ^ 2 + Int.natAbs ((1141 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 369691 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1141 ^ 2 + Int.natAbs ((1141 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1141 ^ 2 + Int.natAbs ((1141 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 151693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1141 ^ 2 + Int.natAbs ((1141 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1141 ^ 2 + Int.natAbs ((1141 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 514853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1142 (h3 : 3 < 1142) : ∃ p : ℕ, IsLeastPrimeSumSq 1142 p ∧ p < 1142 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1142 ^ 2 + Int.natAbs ((1142 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1142 ^ 2 + Int.natAbs ((1142 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1301882 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1142 ^ 2 + Int.natAbs ((1142 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1142 ^ 2 + Int.natAbs ((1142 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 520297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1143 (h3 : 3 < 1143) : ∃ p : ℕ, IsLeastPrimeSumSq 1143 p ∧ p < 1143 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1304165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 868683 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 153029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 519389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 89237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 89081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 514865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1143 ^ 2 + Int.natAbs ((1143 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 513965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1144 (h3 : 3 < 1144) : ∃ p : ℕ, IsLeastPrimeSumSq 1144 p ∧ p < 1144 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1306450 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 42797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (5 : ℤ)) ^ 2 = 317 * 8221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 520301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 518485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 199069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 515773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1144 ^ 2 + Int.natAbs ((1144 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 151433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1145 (h3 : 3 < 1145) : ∃ p : ℕ, IsLeastPrimeSumSq 1145 p ∧ p < 1145 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1145 ^ 2 + Int.natAbs ((1145 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1145 ^ 2 + Int.natAbs ((1145 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1308737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1146 (h3 : 3 < 1146) : ∃ p : ℕ, IsLeastPrimeSumSq 1146 p ∧ p < 1146 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1146 ^ 2 + Int.natAbs ((1146 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1146 ^ 2 + Int.natAbs ((1146 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1311026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1146 ^ 2 + Int.natAbs ((1146 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1146 ^ 2 + Int.natAbs ((1146 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 873255 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1146 ^ 2 + Int.natAbs ((1146 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1146 ^ 2 + Int.natAbs ((1146 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 201169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1146 ^ 2 + Int.natAbs ((1146 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1146 ^ 2 + Int.natAbs ((1146 : ℤ) - (7 : ℤ)) ^ 2 = 89 * 29333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1146 ^ 2 + Int.natAbs ((1146 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1146 ^ 2 + Int.natAbs ((1146 : ℤ) - (11 : ℤ)) ^ 2 = 397 * 6553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1146 ^ 2 + Int.natAbs ((1146 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1146 ^ 2 + Int.natAbs ((1146 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 519401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1147 (h3 : 3 < 1147) : ∃ p : ℕ, IsLeastPrimeSumSq 1147 p ∧ p < 1147 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1147 ^ 2 + Int.natAbs ((1147 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1147 ^ 2 + Int.natAbs ((1147 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1313317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1147 ^ 2 + Int.natAbs ((1147 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1147 ^ 2 + Int.natAbs ((1147 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 524869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1147 ^ 2 + Int.natAbs ((1147 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1147 ^ 2 + Int.natAbs ((1147 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 201521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1148 (h3 : 3 < 1148) : ∃ p : ℕ, IsLeastPrimeSumSq 1148 p ∧ p < 1148 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1148 ^ 2 + Int.natAbs ((1148 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1148 ^ 2 + Int.natAbs ((1148 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1315610 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1148 ^ 2 + Int.natAbs ((1148 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1148 ^ 2 + Int.natAbs ((1148 : ℤ) - (3 : ℤ)) ^ 2 = 101 * 26029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1149 (h3 : 3 < 1149) : ∃ p : ℕ, IsLeastPrimeSumSq 1149 p ∧ p < 1149 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1317905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 877839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 90653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 524873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 523049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (13 : ℤ)) ^ 2 = 1021 * 2557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 520325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1149 ^ 2 + Int.natAbs ((1149 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 199777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1150 (h3 : 3 < 1150) : ∃ p : ℕ, IsLeastPrimeSumSq 1150 p ∧ p < 1150 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1150 ^ 2 + Int.natAbs ((1150 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1150 ^ 2 + Int.natAbs ((1150 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1320202 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1150 ^ 2 + Int.natAbs ((1150 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1150 ^ 2 + Int.natAbs ((1150 : ℤ) - (3 : ℤ)) ^ 2 = 97 * 27197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1150 ^ 2 + Int.natAbs ((1150 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1150 ^ 2 + Int.natAbs ((1150 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 526705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1150 ^ 2 + Int.natAbs ((1150 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1150 ^ 2 + Int.natAbs ((1150 : ℤ) - (7 : ℤ)) ^ 2 = 73 * 36013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1151 (h3 : 3 < 1151) : ∃ p : ℕ, IsLeastPrimeSumSq 1151 p ∧ p < 1151 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1151 ^ 2 + Int.natAbs ((1151 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1151 ^ 2 + Int.natAbs ((1151 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1322501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1151 ^ 2 + Int.natAbs ((1151 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1151 ^ 2 + Int.natAbs ((1151 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 528541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1151 ^ 2 + Int.natAbs ((1151 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1151 ^ 2 + Int.natAbs ((1151 : ℤ) - (5 : ℤ)) ^ 2 = 193 * 13669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1152 (h3 : 3 < 1152) : ∃ p : ℕ, IsLeastPrimeSumSq 1152 p ∧ p < 1152 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1152 ^ 2 + Int.natAbs ((1152 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1152 ^ 2 + Int.natAbs ((1152 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1324802 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1152 ^ 2 + Int.natAbs ((1152 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1152 ^ 2 + Int.natAbs ((1152 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 882435 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1153 (h3 : 3 < 1153) : ∃ p : ℕ, IsLeastPrimeSumSq 1153 p ∧ p < 1153 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1153 ^ 2 + Int.natAbs ((1153 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1153 ^ 2 + Int.natAbs ((1153 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1327105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1153 ^ 2 + Int.natAbs ((1153 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1153 ^ 2 + Int.natAbs ((1153 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 203993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1153 ^ 2 + Int.natAbs ((1153 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1153 ^ 2 + Int.natAbs ((1153 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 71549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1153 ^ 2 + Int.natAbs ((1153 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1153 ^ 2 + Int.natAbs ((1153 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 528545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1153 ^ 2 + Int.natAbs ((1153 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1153 ^ 2 + Int.natAbs ((1153 : ℤ) - (11 : ℤ)) ^ 2 = 1237 * 2129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1154 (h3 : 3 < 1154) : ∃ p : ℕ, IsLeastPrimeSumSq 1154 p ∧ p < 1154 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1154 ^ 2 + Int.natAbs ((1154 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1154 ^ 2 + Int.natAbs ((1154 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1329410 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1154 ^ 2 + Int.natAbs ((1154 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1154 ^ 2 + Int.natAbs ((1154 : ℤ) - (3 : ℤ)) ^ 2 = 113 * 23509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1154 ^ 2 + Int.natAbs ((1154 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1154 ^ 2 + Int.natAbs ((1154 : ℤ) - (5 : ℤ)) ^ 2 = 173 * 15329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1154 ^ 2 + Int.natAbs ((1154 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1154 ^ 2 + Int.natAbs ((1154 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 529465 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1154 ^ 2 + Int.natAbs ((1154 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1154 ^ 2 + Int.natAbs ((1154 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 527633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1155 (h3 : 3 < 1155) : ∃ p : ℕ, IsLeastPrimeSumSq 1155 p ∧ p < 1155 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1331717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 887043 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 531305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 378847 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 240251 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (13 : ℤ)) ^ 2 = 61 * 43249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (17 : ℤ)) ^ 2 = 241 * 10909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1155 ^ 2 + Int.natAbs ((1155 : ℤ) - (19 : ℤ)) ^ 2 = 37 * 70933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1156 (h3 : 3 < 1156) : ∃ p : ℕ, IsLeastPrimeSumSq 1156 p ∧ p < 1156 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1156 ^ 2 + Int.natAbs ((1156 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1156 ^ 2 + Int.natAbs ((1156 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1334026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1156 ^ 2 + Int.natAbs ((1156 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1156 ^ 2 + Int.natAbs ((1156 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 533149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1157 (h3 : 3 < 1157) : ∃ p : ℕ, IsLeastPrimeSumSq 1157 p ∧ p < 1157 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1336337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 534073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 156809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (7 : ℤ)) ^ 2 = 389 * 6841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 530393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 529477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (17 : ℤ)) ^ 2 = 773 * 3413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 90817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 524921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (29 : ℤ)) ^ 2 = 853 * 3061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 521305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (37 : ℤ)) ^ 2 = 61 * 42509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 516821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1157 ^ 2 + Int.natAbs ((1157 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 515929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1158 (h3 : 3 < 1158) : ∃ p : ℕ, IsLeastPrimeSumSq 1158 p ∧ p < 1158 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1158 ^ 2 + Int.natAbs ((1158 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1158 ^ 2 + Int.natAbs ((1158 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1338650 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1158 ^ 2 + Int.natAbs ((1158 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1158 ^ 2 + Int.natAbs ((1158 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 891663 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1159 (h3 : 3 < 1159) : ∃ p : ℕ, IsLeastPrimeSumSq 1159 p ∧ p < 1159 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1159 ^ 2 + Int.natAbs ((1159 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1159 ^ 2 + Int.natAbs ((1159 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1340965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1160 (h3 : 3 < 1160) : ∃ p : ℕ, IsLeastPrimeSumSq 1160 p ∧ p < 1160 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1160 ^ 2 + Int.natAbs ((1160 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1160 ^ 2 + Int.natAbs ((1160 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1343282 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1160 ^ 2 + Int.natAbs ((1160 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1160 ^ 2 + Int.natAbs ((1160 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 157897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1160 ^ 2 + Int.natAbs ((1160 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1160 ^ 2 + Int.natAbs ((1160 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 535925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1161 (h3 : 3 < 1161) : ∃ p : ℕ, IsLeastPrimeSumSq 1161 p ∧ p < 1161 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1161 ^ 2 + Int.natAbs ((1161 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1161 ^ 2 + Int.natAbs ((1161 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1345601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1161 ^ 2 + Int.natAbs ((1161 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1161 ^ 2 + Int.natAbs ((1161 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 896295 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1162 (h3 : 3 < 1162) : ∃ p : ℕ, IsLeastPrimeSumSq 1162 p ∧ p < 1162 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1347922 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 538705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (5 : ℤ)) ^ 2 = 1493 * 1801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 383467 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 535009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 534089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 204713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 204361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 529513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (29 : ℤ)) ^ 2 = 1609 * 1637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1162 ^ 2 + Int.natAbs ((1162 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 525881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1163 (h3 : 3 < 1163) : ∃ p : ℕ, IsLeastPrimeSumSq 1163 p ∧ p < 1163 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1163 ^ 2 + Int.natAbs ((1163 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1163 ^ 2 + Int.natAbs ((1163 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1350245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1163 ^ 2 + Int.natAbs ((1163 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1163 ^ 2 + Int.natAbs ((1163 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 65809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1164 (h3 : 3 < 1164) : ∃ p : ℕ, IsLeastPrimeSumSq 1164 p ∧ p < 1164 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1164 ^ 2 + Int.natAbs ((1164 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1164 ^ 2 + Int.natAbs ((1164 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1352570 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1164 ^ 2 + Int.natAbs ((1164 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1164 ^ 2 + Int.natAbs ((1164 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 900939 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1164 ^ 2 + Int.natAbs ((1164 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1164 ^ 2 + Int.natAbs ((1164 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 50909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1164 ^ 2 + Int.natAbs ((1164 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1164 ^ 2 + Int.natAbs ((1164 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 538709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1164 ^ 2 + Int.natAbs ((1164 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1164 ^ 2 + Int.natAbs ((1164 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 536861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1165 (h3 : 3 < 1165) : ∃ p : ℕ, IsLeastPrimeSumSq 1165 p ∧ p < 1165 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1165 ^ 2 + Int.natAbs ((1165 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1165 ^ 2 + Int.natAbs ((1165 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1354897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1165 ^ 2 + Int.natAbs ((1165 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1165 ^ 2 + Int.natAbs ((1165 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 93361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1165 ^ 2 + Int.natAbs ((1165 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1165 ^ 2 + Int.natAbs ((1165 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 540565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1165 ^ 2 + Int.natAbs ((1165 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1165 ^ 2 + Int.natAbs ((1165 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 207553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1165 ^ 2 + Int.natAbs ((1165 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1165 ^ 2 + Int.natAbs ((1165 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 158173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1165 ^ 2 + Int.natAbs ((1165 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1165 ^ 2 + Int.natAbs ((1165 : ℤ) - (13 : ℤ)) ^ 2 = 89 * 30161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1166 (h3 : 3 < 1166) : ∃ p : ℕ, IsLeastPrimeSumSq 1166 p ∧ p < 1166 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1166 ^ 2 + Int.natAbs ((1166 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1166 ^ 2 + Int.natAbs ((1166 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1357226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1166 ^ 2 + Int.natAbs ((1166 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1166 ^ 2 + Int.natAbs ((1166 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 542425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1167 (h3 : 3 < 1167) : ∃ p : ℕ, IsLeastPrimeSumSq 1167 p ∧ p < 1167 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1167 ^ 2 + Int.natAbs ((1167 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1167 ^ 2 + Int.natAbs ((1167 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1359557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1167 ^ 2 + Int.natAbs ((1167 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1167 ^ 2 + Int.natAbs ((1167 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 905595 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1168 (h3 : 3 < 1168) : ∃ p : ℕ, IsLeastPrimeSumSq 1168 p ∧ p < 1168 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1168 ^ 2 + Int.natAbs ((1168 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1168 ^ 2 + Int.natAbs ((1168 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1361890 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1169 (h3 : 3 < 1169) : ∃ p : ℕ, IsLeastPrimeSumSq 1169 p ∧ p < 1169 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1169 ^ 2 + Int.natAbs ((1169 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1169 ^ 2 + Int.natAbs ((1169 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1364225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1169 ^ 2 + Int.natAbs ((1169 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1169 ^ 2 + Int.natAbs ((1169 : ℤ) - (3 : ℤ)) ^ 2 = 857 * 3181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1169 ^ 2 + Int.natAbs ((1169 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1169 ^ 2 + Int.natAbs ((1169 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 66377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1169 ^ 2 + Int.natAbs ((1169 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1169 ^ 2 + Int.natAbs ((1169 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 543361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1169 ^ 2 + Int.natAbs ((1169 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1169 ^ 2 + Int.natAbs ((1169 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 541505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1170 (h3 : 3 < 1170) : ∃ p : ℕ, IsLeastPrimeSumSq 1170 p ∧ p < 1170 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1170 ^ 2 + Int.natAbs ((1170 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1170 ^ 2 + Int.natAbs ((1170 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1366562 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1170 ^ 2 + Int.natAbs ((1170 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1170 ^ 2 + Int.natAbs ((1170 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 910263 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1170 ^ 2 + Int.natAbs ((1170 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1170 ^ 2 + Int.natAbs ((1170 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 545225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1170 ^ 2 + Int.natAbs ((1170 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1170 ^ 2 + Int.natAbs ((1170 : ℤ) - (7 : ℤ)) ^ 2 = 1453 * 1873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1171 (h3 : 3 < 1171) : ∃ p : ℕ, IsLeastPrimeSumSq 1171 p ∧ p < 1171 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1171 ^ 2 + Int.natAbs ((1171 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1171 ^ 2 + Int.natAbs ((1171 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1368901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1171 ^ 2 + Int.natAbs ((1171 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1171 ^ 2 + Int.natAbs ((1171 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 547093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1172 (h3 : 3 < 1172) : ∃ p : ℕ, IsLeastPrimeSumSq 1172 p ∧ p < 1172 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1172 ^ 2 + Int.natAbs ((1172 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1172 ^ 2 + Int.natAbs ((1172 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1371242 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1172 ^ 2 + Int.natAbs ((1172 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1172 ^ 2 + Int.natAbs ((1172 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 548029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1172 ^ 2 + Int.natAbs ((1172 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1172 ^ 2 + Int.natAbs ((1172 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 210421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1172 ^ 2 + Int.natAbs ((1172 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1172 ^ 2 + Int.natAbs ((1172 : ℤ) - (7 : ℤ)) ^ 2 = 1613 * 1693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1172 ^ 2 + Int.natAbs ((1172 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1172 ^ 2 + Int.natAbs ((1172 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 544301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1172 ^ 2 + Int.natAbs ((1172 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1172 ^ 2 + Int.natAbs ((1172 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 543373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1173 (h3 : 3 < 1173) : ∃ p : ℕ, IsLeastPrimeSumSq 1173 p ∧ p < 1173 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1373585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 914943 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 210781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 547097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (11 : ℤ)) ^ 2 = 641 * 4253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (13 : ℤ)) ^ 2 = 97 * 28057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 542453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 541529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (23 : ℤ)) ^ 2 = 23 * 117323 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 536933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 206161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1173 ^ 2 + Int.natAbs ((1173 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 533285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1174 (h3 : 3 < 1174) : ∃ p : ℕ, IsLeastPrimeSumSq 1174 p ∧ p < 1174 := by
  refine ⟨59, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1375930 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (3 : ℤ)) ^ 2 = 353 * 7789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 161461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 548033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 546169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 73681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 543385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (19 : ℤ)) ^ 2 = 293 * 9257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 207929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (29 : ℤ)) ^ 2 = 149 * 18049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 536945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 534209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 532393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (43 : ℤ)) ^ 2 = 1277 * 2081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 529681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1174 ^ 2 + Int.natAbs ((1174 : ℤ) - (53 : ℤ)) ^ 2 = 853 * 3089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1175 (h3 : 3 < 1175) : ∃ p : ℕ, IsLeastPrimeSumSq 1175 p ∧ p < 1175 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1175 ^ 2 + Int.natAbs ((1175 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1175 ^ 2 + Int.natAbs ((1175 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1378277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1175 ^ 2 + Int.natAbs ((1175 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1175 ^ 2 + Int.natAbs ((1175 : ℤ) - (3 : ℤ)) ^ 2 = 613 * 4493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1175 ^ 2 + Int.natAbs ((1175 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1175 ^ 2 + Int.natAbs ((1175 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 549905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1175 ^ 2 + Int.natAbs ((1175 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1175 ^ 2 + Int.natAbs ((1175 : ℤ) - (7 : ℤ)) ^ 2 = 89 * 30841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1175 ^ 2 + Int.natAbs ((1175 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1175 ^ 2 + Int.natAbs ((1175 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 160913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1176 (h3 : 3 < 1176) : ∃ p : ℕ, IsLeastPrimeSumSq 1176 p ∧ p < 1176 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1380626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 919635 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 94973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 392791 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (11 : ℤ)) ^ 2 = 73 * 37537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 547109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (17 : ℤ)) ^ 2 = 373 * 7309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 544325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 542477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1176 ^ 2 + Int.natAbs ((1176 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 539717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1177 (h3 : 3 < 1177) : ∃ p : ℕ, IsLeastPrimeSumSq 1177 p ∧ p < 1177 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1177 ^ 2 + Int.natAbs ((1177 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1177 ^ 2 + Int.natAbs ((1177 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1382977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1177 ^ 2 + Int.natAbs ((1177 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1177 ^ 2 + Int.natAbs ((1177 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 552721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1177 ^ 2 + Int.natAbs ((1177 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1177 ^ 2 + Int.natAbs ((1177 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 162289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1177 ^ 2 + Int.natAbs ((1177 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1177 ^ 2 + Int.natAbs ((1177 : ℤ) - (7 : ℤ)) ^ 2 = 701 * 3929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1177 ^ 2 + Int.natAbs ((1177 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1177 ^ 2 + Int.natAbs ((1177 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 548977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1177 ^ 2 + Int.natAbs ((1177 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1177 ^ 2 + Int.natAbs ((1177 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 548045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1178 (h3 : 3 < 1178) : ∃ p : ℕ, IsLeastPrimeSumSq 1178 p ∧ p < 1178 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1178 ^ 2 + Int.natAbs ((1178 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1178 ^ 2 + Int.natAbs ((1178 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1385330 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1178 ^ 2 + Int.natAbs ((1178 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1178 ^ 2 + Int.natAbs ((1178 : ℤ) - (3 : ℤ)) ^ 2 = 101 * 27409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1178 ^ 2 + Int.natAbs ((1178 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1178 ^ 2 + Int.natAbs ((1178 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 95297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1178 ^ 2 + Int.natAbs ((1178 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1178 ^ 2 + Int.natAbs ((1178 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 551785 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1179 (h3 : 3 < 1179) : ∃ p : ℕ, IsLeastPrimeSumSq 1179 p ∧ p < 1179 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1179 ^ 2 + Int.natAbs ((1179 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1179 ^ 2 + Int.natAbs ((1179 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1387685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1179 ^ 2 + Int.natAbs ((1179 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1179 ^ 2 + Int.natAbs ((1179 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 924339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1180 (h3 : 3 < 1180) : ∃ p : ℕ, IsLeastPrimeSumSq 1180 p ∧ p < 1180 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1180 ^ 2 + Int.natAbs ((1180 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1180 ^ 2 + Int.natAbs ((1180 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1390042 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1181 (h3 : 3 < 1181) : ∃ p : ℕ, IsLeastPrimeSumSq 1181 p ∧ p < 1181 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1181 ^ 2 + Int.natAbs ((1181 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1181 ^ 2 + Int.natAbs ((1181 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1392401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1181 ^ 2 + Int.natAbs ((1181 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1181 ^ 2 + Int.natAbs ((1181 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 556489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1181 ^ 2 + Int.natAbs ((1181 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1181 ^ 2 + Int.natAbs ((1181 : ℤ) - (5 : ℤ)) ^ 2 = 1033 * 2689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1182 (h3 : 3 < 1182) : ∃ p : ℕ, IsLeastPrimeSumSq 1182 p ∧ p < 1182 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1394762 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 929055 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (5 : ℤ)) ^ 2 = 449 * 6197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 213673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 553673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 552737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 211873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 94817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 548081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (29 : ℤ)) ^ 2 = 953 * 2861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1182 ^ 2 + Int.natAbs ((1182 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 544385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1183 (h3 : 3 < 1183) : ∃ p : ℕ, IsLeastPrimeSumSq 1183 p ∧ p < 1183 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1183 ^ 2 + Int.natAbs ((1183 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1183 ^ 2 + Int.natAbs ((1183 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1397125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1183 ^ 2 + Int.natAbs ((1183 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1183 ^ 2 + Int.natAbs ((1183 : ℤ) - (3 : ℤ)) ^ 2 = 881 * 3169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1183 ^ 2 + Int.natAbs ((1183 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1183 ^ 2 + Int.natAbs ((1183 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 75329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1183 ^ 2 + Int.natAbs ((1183 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1183 ^ 2 + Int.natAbs ((1183 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 556493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1184 (h3 : 3 < 1184) : ∃ p : ℕ, IsLeastPrimeSumSq 1184 p ∧ p < 1184 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1184 ^ 2 + Int.natAbs ((1184 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1184 ^ 2 + Int.natAbs ((1184 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1399490 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1185 (h3 : 3 < 1185) : ∃ p : ℕ, IsLeastPrimeSumSq 1185 p ∧ p < 1185 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1185 ^ 2 + Int.natAbs ((1185 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1185 ^ 2 + Int.natAbs ((1185 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1401857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1185 ^ 2 + Int.natAbs ((1185 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1185 ^ 2 + Int.natAbs ((1185 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 933783 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1185 ^ 2 + Int.natAbs ((1185 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1185 ^ 2 + Int.natAbs ((1185 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 559325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1185 ^ 2 + Int.natAbs ((1185 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1185 ^ 2 + Int.natAbs ((1185 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 75457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1186 (h3 : 3 < 1186) : ∃ p : ℕ, IsLeastPrimeSumSq 1186 p ∧ p < 1186 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1404226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 561217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 215489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (7 : ℤ)) ^ 2 = 113 * 24749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (11 : ℤ)) ^ 2 = 41 * 67981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 556505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (17 : ℤ)) ^ 2 = 101 * 27457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 553697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 551833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 549049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 210817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (37 : ℤ)) ^ 2 = 53 * 51449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (41 : ℤ)) ^ 2 = 1153 * 2357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1186 ^ 2 + Int.natAbs ((1186 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 542609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1187 (h3 : 3 < 1187) : ∃ p : ℕ, IsLeastPrimeSumSq 1187 p ∧ p < 1187 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1187 ^ 2 + Int.natAbs ((1187 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1187 ^ 2 + Int.natAbs ((1187 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1406597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1187 ^ 2 + Int.natAbs ((1187 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1187 ^ 2 + Int.natAbs ((1187 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 562165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1188 (h3 : 3 < 1188) : ∃ p : ℕ, IsLeastPrimeSumSq 1188 p ∧ p < 1188 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1188 ^ 2 + Int.natAbs ((1188 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1188 ^ 2 + Int.natAbs ((1188 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1408970 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1188 ^ 2 + Int.natAbs ((1188 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1188 ^ 2 + Int.natAbs ((1188 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 938523 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1189 (h3 : 3 < 1189) : ∃ p : ℕ, IsLeastPrimeSumSq 1189 p ∧ p < 1189 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1411345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 165901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 46157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 562169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 560281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (13 : ℤ)) ^ 2 = 557 * 5021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 557461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (19 : ℤ)) ^ 2 = 293 * 9497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 213329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (29 : ℤ)) ^ 2 = 17 * 162313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 550937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 548165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1189 ^ 2 + Int.natAbs ((1189 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 546325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1190 (h3 : 3 < 1190) : ∃ p : ℕ, IsLeastPrimeSumSq 1190 p ∧ p < 1190 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1413722 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 217313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 564065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 402227 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 215857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 96601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 164237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (19 : ℤ)) ^ 2 = 1601 * 1741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (23 : ℤ)) ^ 2 = 1637 * 1697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 212617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (31 : ℤ)) ^ 2 = 821 * 3361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (37 : ℤ)) ^ 2 = 13 * 211193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1190 ^ 2 + Int.natAbs ((1190 : ℤ) - (41 : ℤ)) ^ 2 = 137 * 19973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1191 (h3 : 3 < 1191) : ∃ p : ℕ, IsLeastPrimeSumSq 1191 p ∧ p < 1191 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1191 ^ 2 + Int.natAbs ((1191 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1191 ^ 2 + Int.natAbs ((1191 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1416101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1191 ^ 2 + Int.natAbs ((1191 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1191 ^ 2 + Int.natAbs ((1191 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 943275 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1191 ^ 2 + Int.natAbs ((1191 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1191 ^ 2 + Int.natAbs ((1191 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 166181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1191 ^ 2 + Int.natAbs ((1191 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1191 ^ 2 + Int.natAbs ((1191 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 216949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1192 (h3 : 3 < 1192) : ∃ p : ℕ, IsLeastPrimeSumSq 1192 p ∧ p < 1192 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1418482 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 566917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (5 : ℤ)) ^ 2 = 313 * 9041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (7 : ℤ)) ^ 2 = 929 * 3041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 563125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 562181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 68329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (19 : ℤ)) ^ 2 = 37 * 75589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 557485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 213341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1192 ^ 2 + Int.natAbs ((1192 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 553757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1193 (h3 : 3 < 1193) : ∃ p : ℕ, IsLeastPrimeSumSq 1193 p ∧ p < 1193 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1193 ^ 2 + Int.natAbs ((1193 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1193 ^ 2 + Int.natAbs ((1193 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1420865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1194 (h3 : 3 < 1194) : ∃ p : ℕ, IsLeastPrimeSumSq 1194 p ∧ p < 1194 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1423250 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 948039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 167021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 566921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 565025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (13 : ℤ)) ^ 2 = 281 * 10037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1194 ^ 2 + Int.natAbs ((1194 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 562193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1195 (h3 : 3 < 1195) : ∃ p : ℕ, IsLeastPrimeSumSq 1195 p ∧ p < 1195 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1195 ^ 2 + Int.natAbs ((1195 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1195 ^ 2 + Int.natAbs ((1195 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1425637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1195 ^ 2 + Int.natAbs ((1195 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1195 ^ 2 + Int.natAbs ((1195 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 76997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1195 ^ 2 + Int.natAbs ((1195 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1195 ^ 2 + Int.natAbs ((1195 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 568825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1195 ^ 2 + Int.natAbs ((1195 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1195 ^ 2 + Int.natAbs ((1195 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 218413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1196 (h3 : 3 < 1196) : ∃ p : ℕ, IsLeastPrimeSumSq 1196 p ∧ p < 1196 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1196 ^ 2 + Int.natAbs ((1196 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1196 ^ 2 + Int.natAbs ((1196 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1428026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1196 ^ 2 + Int.natAbs ((1196 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1196 ^ 2 + Int.natAbs ((1196 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 570733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1197 (h3 : 3 < 1197) : ∃ p : ℕ, IsLeastPrimeSumSq 1197 p ∧ p < 1197 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1197 ^ 2 + Int.natAbs ((1197 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1197 ^ 2 + Int.natAbs ((1197 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1430417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1197 ^ 2 + Int.natAbs ((1197 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1197 ^ 2 + Int.natAbs ((1197 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 952815 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1198 (h3 : 3 < 1198) : ∃ p : ℕ, IsLeastPrimeSumSq 1198 p ∧ p < 1198 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1198 ^ 2 + Int.natAbs ((1198 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1198 ^ 2 + Int.natAbs ((1198 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1432810 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1199 (h3 : 3 < 1199) : ∃ p : ℕ, IsLeastPrimeSumSq 1199 p ∧ p < 1199 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1199 ^ 2 + Int.natAbs ((1199 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1199 ^ 2 + Int.natAbs ((1199 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1435205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1200 (h3 : 3 < 1200) : ∃ p : ℕ, IsLeastPrimeSumSq 1200 p ∧ p < 1200 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1437602 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 957603 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 573605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (7 : ℤ)) ^ 2 = 101 * 28349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 219517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (13 : ℤ)) ^ 2 = 1249 * 2281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (17 : ℤ)) ^ 2 = 61 * 46549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (19 : ℤ)) ^ 2 = 521 * 5441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1200 ^ 2 + Int.natAbs ((1200 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 217333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1201 (h3 : 3 < 1201) : ∃ p : ℕ, IsLeastPrimeSumSq 1201 p ∧ p < 1201 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1201 ^ 2 + Int.natAbs ((1201 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1201 ^ 2 + Int.natAbs ((1201 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1440001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1201 ^ 2 + Int.natAbs ((1201 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1201 ^ 2 + Int.natAbs ((1201 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 575521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1202 (h3 : 3 < 1202) : ∃ p : ℕ, IsLeastPrimeSumSq 1202 p ∧ p < 1202 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1442402 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 576481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (5 : ℤ)) ^ 2 = 809 * 3557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 70069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 572657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 571705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (17 : ℤ)) ^ 2 = 149 * 19121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (19 : ℤ)) ^ 2 = 41 * 69373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1202 ^ 2 + Int.natAbs ((1202 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 566969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1203 (h3 : 3 < 1203) : ∃ p : ℕ, IsLeastPrimeSumSq 1203 p ∧ p < 1203 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1203 ^ 2 + Int.natAbs ((1203 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1203 ^ 2 + Int.natAbs ((1203 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1444805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1203 ^ 2 + Int.natAbs ((1203 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1203 ^ 2 + Int.natAbs ((1203 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 962403 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1204 (h3 : 3 < 1204) : ∃ p : ℕ, IsLeastPrimeSumSq 1204 p ∧ p < 1204 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1204 ^ 2 + Int.natAbs ((1204 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1204 ^ 2 + Int.natAbs ((1204 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1447210 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1204 ^ 2 + Int.natAbs ((1204 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1204 ^ 2 + Int.natAbs ((1204 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 70537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1205 (h3 : 3 < 1205) : ∃ p : ℕ, IsLeastPrimeSumSq 1205 p ∧ p < 1205 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1205 ^ 2 + Int.natAbs ((1205 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1205 ^ 2 + Int.natAbs ((1205 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1449617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1205 ^ 2 + Int.natAbs ((1205 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1205 ^ 2 + Int.natAbs ((1205 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 222833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1205 ^ 2 + Int.natAbs ((1205 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1205 ^ 2 + Int.natAbs ((1205 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 578405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1205 ^ 2 + Int.natAbs ((1205 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1205 ^ 2 + Int.natAbs ((1205 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 169837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1206 (h3 : 3 < 1206) : ∃ p : ℕ, IsLeastPrimeSumSq 1206 p ∧ p < 1206 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1206 ^ 2 + Int.natAbs ((1206 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1206 ^ 2 + Int.natAbs ((1206 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1452026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1206 ^ 2 + Int.natAbs ((1206 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1206 ^ 2 + Int.natAbs ((1206 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 967215 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1207 (h3 : 3 < 1207) : ∃ p : ℕ, IsLeastPrimeSumSq 1207 p ∧ p < 1207 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1207 ^ 2 + Int.natAbs ((1207 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1207 ^ 2 + Int.natAbs ((1207 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1454437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1207 ^ 2 + Int.natAbs ((1207 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1207 ^ 2 + Int.natAbs ((1207 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 581293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1207 ^ 2 + Int.natAbs ((1207 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1207 ^ 2 + Int.natAbs ((1207 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 100057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1208 (h3 : 3 < 1208) : ∃ p : ℕ, IsLeastPrimeSumSq 1208 p ∧ p < 1208 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1208 ^ 2 + Int.natAbs ((1208 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1208 ^ 2 + Int.natAbs ((1208 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1456850 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1208 ^ 2 + Int.natAbs ((1208 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1208 ^ 2 + Int.natAbs ((1208 : ℤ) - (3 : ℤ)) ^ 2 = 853 * 3413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1208 ^ 2 + Int.natAbs ((1208 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1208 ^ 2 + Int.natAbs ((1208 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 170969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1208 ^ 2 + Int.natAbs ((1208 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1208 ^ 2 + Int.natAbs ((1208 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 580333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1209 (h3 : 3 < 1209) : ∃ p : ℕ, IsLeastPrimeSumSq 1209 p ∧ p < 1209 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1209 ^ 2 + Int.natAbs ((1209 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1209 ^ 2 + Int.natAbs ((1209 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1459265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1209 ^ 2 + Int.natAbs ((1209 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1209 ^ 2 + Int.natAbs ((1209 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 972039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1210 (h3 : 3 < 1210) : ∃ p : ℕ, IsLeastPrimeSumSq 1210 p ∧ p < 1210 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1210 ^ 2 + Int.natAbs ((1210 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1210 ^ 2 + Int.natAbs ((1210 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1461682 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1210 ^ 2 + Int.natAbs ((1210 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1210 ^ 2 + Int.natAbs ((1210 : ℤ) - (3 : ℤ)) ^ 2 = 73 * 40013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1210 ^ 2 + Int.natAbs ((1210 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1210 ^ 2 + Int.natAbs ((1210 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 583225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1211 (h3 : 3 < 1211) : ∃ p : ℕ, IsLeastPrimeSumSq 1211 p ∧ p < 1211 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1211 ^ 2 + Int.natAbs ((1211 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1211 ^ 2 + Int.natAbs ((1211 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1464101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1211 ^ 2 + Int.natAbs ((1211 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1211 ^ 2 + Int.natAbs ((1211 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 585157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1211 ^ 2 + Int.natAbs ((1211 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1211 ^ 2 + Int.natAbs ((1211 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 224689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1211 ^ 2 + Int.natAbs ((1211 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1211 ^ 2 + Int.natAbs ((1211 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 416591 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1212 (h3 : 3 < 1212) : ∃ p : ℕ, IsLeastPrimeSumSq 1212 p ∧ p < 1212 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1212 ^ 2 + Int.natAbs ((1212 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1212 ^ 2 + Int.natAbs ((1212 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1466522 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1212 ^ 2 + Int.natAbs ((1212 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1212 ^ 2 + Int.natAbs ((1212 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 976875 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1212 ^ 2 + Int.natAbs ((1212 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1212 ^ 2 + Int.natAbs ((1212 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 225061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1213 (h3 : 3 < 1213) : ∃ p : ℕ, IsLeastPrimeSumSq 1213 p ∧ p < 1213 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1213 ^ 2 + Int.natAbs ((1213 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1213 ^ 2 + Int.natAbs ((1213 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1468945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1213 ^ 2 + Int.natAbs ((1213 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1213 ^ 2 + Int.natAbs ((1213 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 79337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1214 (h3 : 3 < 1214) : ∃ p : ℕ, IsLeastPrimeSumSq 1214 p ∧ p < 1214 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1214 ^ 2 + Int.natAbs ((1214 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1214 ^ 2 + Int.natAbs ((1214 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1471370 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1215 (h3 : 3 < 1215) : ∃ p : ℕ, IsLeastPrimeSumSq 1215 p ∧ p < 1215 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1215 ^ 2 + Int.natAbs ((1215 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1215 ^ 2 + Int.natAbs ((1215 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1473797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1215 ^ 2 + Int.natAbs ((1215 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1215 ^ 2 + Int.natAbs ((1215 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 981723 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1215 ^ 2 + Int.natAbs ((1215 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1215 ^ 2 + Int.natAbs ((1215 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 588065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1215 ^ 2 + Int.natAbs ((1215 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1215 ^ 2 + Int.natAbs ((1215 : ℤ) - (7 : ℤ)) ^ 2 = 829 * 3541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1216 (h3 : 3 < 1216) : ∃ p : ℕ, IsLeastPrimeSumSq 1216 p ∧ p < 1216 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1216 ^ 2 + Int.natAbs ((1216 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1216 ^ 2 + Int.natAbs ((1216 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1476226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1216 ^ 2 + Int.natAbs ((1216 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1216 ^ 2 + Int.natAbs ((1216 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 590005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1217 (h3 : 3 < 1217) : ∃ p : ℕ, IsLeastPrimeSumSq 1217 p ∧ p < 1217 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1217 ^ 2 + Int.natAbs ((1217 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1217 ^ 2 + Int.natAbs ((1217 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1478657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1217 ^ 2 + Int.natAbs ((1217 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1217 ^ 2 + Int.natAbs ((1217 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 590977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1217 ^ 2 + Int.natAbs ((1217 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1217 ^ 2 + Int.natAbs ((1217 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 55661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1217 ^ 2 + Int.natAbs ((1217 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1217 ^ 2 + Int.natAbs ((1217 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 226553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1217 ^ 2 + Int.natAbs ((1217 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1217 ^ 2 + Int.natAbs ((1217 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 587105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1217 ^ 2 + Int.natAbs ((1217 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1217 ^ 2 + Int.natAbs ((1217 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 586141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1218 (h3 : 3 < 1218) : ∃ p : ℕ, IsLeastPrimeSumSq 1218 p ∧ p < 1218 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1218 ^ 2 + Int.natAbs ((1218 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1218 ^ 2 + Int.natAbs ((1218 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1481090 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1218 ^ 2 + Int.natAbs ((1218 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1218 ^ 2 + Int.natAbs ((1218 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 986583 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1219 (h3 : 3 < 1219) : ∃ p : ℕ, IsLeastPrimeSumSq 1219 p ∧ p < 1219 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1219 ^ 2 + Int.natAbs ((1219 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1219 ^ 2 + Int.natAbs ((1219 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1483525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1220 (h3 : 3 < 1220) : ∃ p : ℕ, IsLeastPrimeSumSq 1220 p ∧ p < 1220 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1220 ^ 2 + Int.natAbs ((1220 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1220 ^ 2 + Int.natAbs ((1220 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1485962 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1221 (h3 : 3 < 1221) : ∃ p : ℕ, IsLeastPrimeSumSq 1221 p ∧ p < 1221 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1221 ^ 2 + Int.natAbs ((1221 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1221 ^ 2 + Int.natAbs ((1221 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1488401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1221 ^ 2 + Int.natAbs ((1221 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1221 ^ 2 + Int.natAbs ((1221 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 991455 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1222 (h3 : 3 < 1222) : ∃ p : ℕ, IsLeastPrimeSumSq 1222 p ∧ p < 1222 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1222 ^ 2 + Int.natAbs ((1222 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1222 ^ 2 + Int.natAbs ((1222 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1490842 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1222 ^ 2 + Int.natAbs ((1222 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1222 ^ 2 + Int.natAbs ((1222 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 595849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1222 ^ 2 + Int.natAbs ((1222 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1222 ^ 2 + Int.natAbs ((1222 : ℤ) - (5 : ℤ)) ^ 2 = 181 * 16433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1222 ^ 2 + Int.natAbs ((1222 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1222 ^ 2 + Int.natAbs ((1222 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 174677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1222 ^ 2 + Int.natAbs ((1222 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1222 ^ 2 + Int.natAbs ((1222 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 591961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1222 ^ 2 + Int.natAbs ((1222 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1222 ^ 2 + Int.natAbs ((1222 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 590993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1223 (h3 : 3 < 1223) : ∃ p : ℕ, IsLeastPrimeSumSq 1223 p ∧ p < 1223 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1223 ^ 2 + Int.natAbs ((1223 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1223 ^ 2 + Int.natAbs ((1223 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1493285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1223 ^ 2 + Int.natAbs ((1223 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1223 ^ 2 + Int.natAbs ((1223 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 175537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1224 (h3 : 3 < 1224) : ∃ p : ℕ, IsLeastPrimeSumSq 1224 p ∧ p < 1224 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1224 ^ 2 + Int.natAbs ((1224 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1224 ^ 2 + Int.natAbs ((1224 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1495730 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1224 ^ 2 + Int.natAbs ((1224 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1224 ^ 2 + Int.natAbs ((1224 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 996339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1224 ^ 2 + Int.natAbs ((1224 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1224 ^ 2 + Int.natAbs ((1224 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 229549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1224 ^ 2 + Int.natAbs ((1224 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1224 ^ 2 + Int.natAbs ((1224 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 595853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1224 ^ 2 + Int.natAbs ((1224 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1224 ^ 2 + Int.natAbs ((1224 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 593909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1225 (h3 : 3 < 1225) : ∃ p : ℕ, IsLeastPrimeSumSq 1225 p ∧ p < 1225 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1225 ^ 2 + Int.natAbs ((1225 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1225 ^ 2 + Int.natAbs ((1225 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1498177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1226 (h3 : 3 < 1226) : ∃ p : ℕ, IsLeastPrimeSumSq 1226 p ∧ p < 1226 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1226 ^ 2 + Int.natAbs ((1226 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1226 ^ 2 + Int.natAbs ((1226 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1500626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1226 ^ 2 + Int.natAbs ((1226 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1226 ^ 2 + Int.natAbs ((1226 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 599761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1226 ^ 2 + Int.natAbs ((1226 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1226 ^ 2 + Int.natAbs ((1226 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 56489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1227 (h3 : 3 < 1227) : ∃ p : ℕ, IsLeastPrimeSumSq 1227 p ∧ p < 1227 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1503077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1001235 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 81049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 80917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 596837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 595865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 228433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 228061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1227 ^ 2 + Int.natAbs ((1227 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 591029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1228 (h3 : 3 < 1228) : ∃ p : ℕ, IsLeastPrimeSumSq 1228 p ∧ p < 1228 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1228 ^ 2 + Int.natAbs ((1228 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1228 ^ 2 + Int.natAbs ((1228 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1505530 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1228 ^ 2 + Int.natAbs ((1228 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1228 ^ 2 + Int.natAbs ((1228 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 176977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1228 ^ 2 + Int.natAbs ((1228 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1228 ^ 2 + Int.natAbs ((1228 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 176689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1228 ^ 2 + Int.natAbs ((1228 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1228 ^ 2 + Int.natAbs ((1228 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 599765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1229 (h3 : 3 < 1229) : ∃ p : ℕ, IsLeastPrimeSumSq 1229 p ∧ p < 1229 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1229 ^ 2 + Int.natAbs ((1229 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1229 ^ 2 + Int.natAbs ((1229 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1507985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1229 ^ 2 + Int.natAbs ((1229 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1229 ^ 2 + Int.natAbs ((1229 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 231809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1230 (h3 : 3 < 1230) : ∃ p : ℕ, IsLeastPrimeSumSq 1230 p ∧ p < 1230 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1230 ^ 2 + Int.natAbs ((1230 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1230 ^ 2 + Int.natAbs ((1230 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1510442 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1230 ^ 2 + Int.natAbs ((1230 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1230 ^ 2 + Int.natAbs ((1230 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1006143 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1230 ^ 2 + Int.natAbs ((1230 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1230 ^ 2 + Int.natAbs ((1230 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 602705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1230 ^ 2 + Int.natAbs ((1230 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1230 ^ 2 + Int.natAbs ((1230 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 231433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1230 ^ 2 + Int.natAbs ((1230 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1230 ^ 2 + Int.natAbs ((1230 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 103409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1230 ^ 2 + Int.natAbs ((1230 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1230 ^ 2 + Int.natAbs ((1230 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 176117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1231 (h3 : 3 < 1231) : ∃ p : ℕ, IsLeastPrimeSumSq 1231 p ∧ p < 1231 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1231 ^ 2 + Int.natAbs ((1231 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1231 ^ 2 + Int.natAbs ((1231 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1512901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1231 ^ 2 + Int.natAbs ((1231 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1231 ^ 2 + Int.natAbs ((1231 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 604669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1232 (h3 : 3 < 1232) : ∃ p : ℕ, IsLeastPrimeSumSq 1232 p ∧ p < 1232 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1232 ^ 2 + Int.natAbs ((1232 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1232 ^ 2 + Int.natAbs ((1232 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1515362 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1232 ^ 2 + Int.natAbs ((1232 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1232 ^ 2 + Int.natAbs ((1232 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 605653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1233 (h3 : 3 < 1233) : ∃ p : ℕ, IsLeastPrimeSumSq 1233 p ∧ p < 1233 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1517825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1011063 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (5 : ℤ)) ^ 2 = 349 * 8677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 604673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 177269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (13 : ℤ)) ^ 2 = 101 * 29789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 599789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1233 ^ 2 + Int.natAbs ((1233 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 598817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1234 (h3 : 3 < 1234) : ∃ p : ℕ, IsLeastPrimeSumSq 1234 p ∧ p < 1234 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1520290 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (3 : ℤ)) ^ 2 = 293 * 10369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 104593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 605657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 603697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (13 : ℤ)) ^ 2 = 113 * 26669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1234 ^ 2 + Int.natAbs ((1234 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 600769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1235 (h3 : 3 < 1235) : ∃ p : ℕ, IsLeastPrimeSumSq 1235 p ∧ p < 1235 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1235 ^ 2 + Int.natAbs ((1235 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1235 ^ 2 + Int.natAbs ((1235 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1522757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1236 (h3 : 3 < 1236) : ∃ p : ℕ, IsLeastPrimeSumSq 1236 p ∧ p < 1236 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1236 ^ 2 + Int.natAbs ((1236 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1236 ^ 2 + Int.natAbs ((1236 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1525226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1236 ^ 2 + Int.natAbs ((1236 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1236 ^ 2 + Int.natAbs ((1236 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1015995 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1236 ^ 2 + Int.natAbs ((1236 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1236 ^ 2 + Int.natAbs ((1236 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 104933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1236 ^ 2 + Int.natAbs ((1236 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1236 ^ 2 + Int.natAbs ((1236 : ℤ) - (7 : ℤ)) ^ 2 = 97 * 31321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1237 (h3 : 3 < 1237) : ∃ p : ℕ, IsLeastPrimeSumSq 1237 p ∧ p < 1237 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1237 ^ 2 + Int.natAbs ((1237 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1237 ^ 2 + Int.natAbs ((1237 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1527697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1237 ^ 2 + Int.natAbs ((1237 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1237 ^ 2 + Int.natAbs ((1237 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 610585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1237 ^ 2 + Int.natAbs ((1237 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1237 ^ 2 + Int.natAbs ((1237 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 234461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1238 (h3 : 3 < 1238) : ∃ p : ℕ, IsLeastPrimeSumSq 1238 p ∧ p < 1238 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1238 ^ 2 + Int.natAbs ((1238 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1238 ^ 2 + Int.natAbs ((1238 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1530170 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1238 ^ 2 + Int.natAbs ((1238 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1238 ^ 2 + Int.natAbs ((1238 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 50129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1238 ^ 2 + Int.natAbs ((1238 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1238 ^ 2 + Int.natAbs ((1238 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 234841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1238 ^ 2 + Int.natAbs ((1238 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1238 ^ 2 + Int.natAbs ((1238 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 609601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1238 ^ 2 + Int.natAbs ((1238 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1238 ^ 2 + Int.natAbs ((1238 : ℤ) - (11 : ℤ)) ^ 2 = 1289 * 2357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1239 (h3 : 3 < 1239) : ∃ p : ℕ, IsLeastPrimeSumSq 1239 p ∧ p < 1239 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1239 ^ 2 + Int.natAbs ((1239 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1239 ^ 2 + Int.natAbs ((1239 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1532645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1239 ^ 2 + Int.natAbs ((1239 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1239 ^ 2 + Int.natAbs ((1239 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1020939 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1240 (h3 : 3 < 1240) : ∃ p : ℕ, IsLeastPrimeSumSq 1240 p ∧ p < 1240 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1240 ^ 2 + Int.natAbs ((1240 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1240 ^ 2 + Int.natAbs ((1240 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1535122 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1240 ^ 2 + Int.natAbs ((1240 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1240 ^ 2 + Int.natAbs ((1240 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 180457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1240 ^ 2 + Int.natAbs ((1240 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1240 ^ 2 + Int.natAbs ((1240 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 612565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1240 ^ 2 + Int.natAbs ((1240 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1240 ^ 2 + Int.natAbs ((1240 : ℤ) - (7 : ℤ)) ^ 2 = 157 * 19477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1241 (h3 : 3 < 1241) : ∃ p : ℕ, IsLeastPrimeSumSq 1241 p ∧ p < 1241 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1241 ^ 2 + Int.natAbs ((1241 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1241 ^ 2 + Int.natAbs ((1241 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1537601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1241 ^ 2 + Int.natAbs ((1241 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1241 ^ 2 + Int.natAbs ((1241 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 614545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1242 (h3 : 3 < 1242) : ∃ p : ℕ, IsLeastPrimeSumSq 1242 p ∧ p < 1242 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1242 ^ 2 + Int.natAbs ((1242 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1242 ^ 2 + Int.natAbs ((1242 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1540082 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1242 ^ 2 + Int.natAbs ((1242 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1242 ^ 2 + Int.natAbs ((1242 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1025895 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1242 ^ 2 + Int.natAbs ((1242 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1242 ^ 2 + Int.natAbs ((1242 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 180749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1243 (h3 : 3 < 1243) : ∃ p : ℕ, IsLeastPrimeSumSq 1243 p ∧ p < 1243 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1243 ^ 2 + Int.natAbs ((1243 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1243 ^ 2 + Int.natAbs ((1243 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1542565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1244 (h3 : 3 < 1244) : ∃ p : ℕ, IsLeastPrimeSumSq 1244 p ∧ p < 1244 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1244 ^ 2 + Int.natAbs ((1244 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1244 ^ 2 + Int.natAbs ((1244 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1545050 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1244 ^ 2 + Int.natAbs ((1244 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1244 ^ 2 + Int.natAbs ((1244 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 237509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1245 (h3 : 3 < 1245) : ∃ p : ℕ, IsLeastPrimeSumSq 1245 p ∧ p < 1245 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1245 ^ 2 + Int.natAbs ((1245 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1245 ^ 2 + Int.natAbs ((1245 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1547537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1245 ^ 2 + Int.natAbs ((1245 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1245 ^ 2 + Int.natAbs ((1245 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1030863 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1245 ^ 2 + Int.natAbs ((1245 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1245 ^ 2 + Int.natAbs ((1245 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 617525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1246 (h3 : 3 < 1246) : ∃ p : ℕ, IsLeastPrimeSumSq 1246 p ∧ p < 1246 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1246 ^ 2 + Int.natAbs ((1246 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1246 ^ 2 + Int.natAbs ((1246 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1550026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1246 ^ 2 + Int.natAbs ((1246 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1246 ^ 2 + Int.natAbs ((1246 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 619513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1247 (h3 : 3 < 1247) : ∃ p : ℕ, IsLeastPrimeSumSq 1247 p ∧ p < 1247 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1552517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 620509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (5 : ℤ)) ^ 2 = 241 * 12853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 237893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 616541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 615553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 235993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (19 : ℤ)) ^ 2 = 61 * 50213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 610637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (29 : ℤ)) ^ 2 = 29 * 104777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1247 ^ 2 + Int.natAbs ((1247 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 606733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1248 (h3 : 3 < 1248) : ∃ p : ℕ, IsLeastPrimeSumSq 1248 p ∧ p < 1248 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1248 ^ 2 + Int.natAbs ((1248 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1248 ^ 2 + Int.natAbs ((1248 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1555010 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1248 ^ 2 + Int.natAbs ((1248 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1248 ^ 2 + Int.natAbs ((1248 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1035843 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1248 ^ 2 + Int.natAbs ((1248 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1248 ^ 2 + Int.natAbs ((1248 : ℤ) - (5 : ℤ)) ^ 2 = 197 * 15749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1248 ^ 2 + Int.natAbs ((1248 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1248 ^ 2 + Int.natAbs ((1248 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 619517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1249 (h3 : 3 < 1249) : ∃ p : ℕ, IsLeastPrimeSumSq 1249 p ∧ p < 1249 := by
  refine ⟨59, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1557505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (3 : ℤ)) ^ 2 = 101 * 30817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 42569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 620513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 618529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (13 : ℤ)) ^ 2 = 641 * 4817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 615565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 236377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 180181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (29 : ℤ)) ^ 2 = 53 * 57517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 608705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 605789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 603853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (43 : ℤ)) ^ 2 = 61 * 49417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 600961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1249 ^ 2 + Int.natAbs ((1249 : ℤ) - (53 : ℤ)) ^ 2 = 41 * 72937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1250 (h3 : 3 < 1250) : ∃ p : ℕ, IsLeastPrimeSumSq 1250 p ∧ p < 1250 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1250 ^ 2 + Int.natAbs ((1250 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1250 ^ 2 + Int.natAbs ((1250 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1560002 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1250 ^ 2 + Int.natAbs ((1250 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1250 ^ 2 + Int.natAbs ((1250 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 84257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1250 ^ 2 + Int.natAbs ((1250 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1250 ^ 2 + Int.natAbs ((1250 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 622505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1250 ^ 2 + Int.natAbs ((1250 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1250 ^ 2 + Int.natAbs ((1250 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 182797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1250 ^ 2 + Int.natAbs ((1250 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1250 ^ 2 + Int.natAbs ((1250 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 182213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)

private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1101 h0
  · exact exists_1102 h0
  · exact exists_1103 h0
  · exact exists_1104 h0
  · exact exists_1105 h0
  · exact exists_1106 h0
  · exact exists_1107 h0
  · exact exists_1108 h0
  · exact exists_1109 h0
  · exact exists_1110 h0
  · exact exists_1111 h0
  · exact exists_1112 h0
  · exact exists_1113 h0
  · exact exists_1114 h0
  · exact exists_1115 h0
  · exact exists_1116 h0
  · exact exists_1117 h0
  · exact exists_1118 h0
  · exact exists_1119 h0
  · exact exists_1120 h0
  · exact exists_1121 h0
  · exact exists_1122 h0
  · exact exists_1123 h0
  · exact exists_1124 h0
  · exact exists_1125 h0
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1126 h0
  · exact exists_1127 h0
  · exact exists_1128 h0
  · exact exists_1129 h0
  · exact exists_1130 h0
  · exact exists_1131 h0
  · exact exists_1132 h0
  · exact exists_1133 h0
  · exact exists_1134 h0
  · exact exists_1135 h0
  · exact exists_1136 h0
  · exact exists_1137 h0
  · exact exists_1138 h0
  · exact exists_1139 h0
  · exact exists_1140 h0
  · exact exists_1141 h0
  · exact exists_1142 h0
  · exact exists_1143 h0
  · exact exists_1144 h0
  · exact exists_1145 h0
  · exact exists_1146 h0
  · exact exists_1147 h0
  · exact exists_1148 h0
  · exact exists_1149 h0
  · exact exists_1150 h0
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1151 h0
  · exact exists_1152 h0
  · exact exists_1153 h0
  · exact exists_1154 h0
  · exact exists_1155 h0
  · exact exists_1156 h0
  · exact exists_1157 h0
  · exact exists_1158 h0
  · exact exists_1159 h0
  · exact exists_1160 h0
  · exact exists_1161 h0
  · exact exists_1162 h0
  · exact exists_1163 h0
  · exact exists_1164 h0
  · exact exists_1165 h0
  · exact exists_1166 h0
  · exact exists_1167 h0
  · exact exists_1168 h0
  · exact exists_1169 h0
  · exact exists_1170 h0
  · exact exists_1171 h0
  · exact exists_1172 h0
  · exact exists_1173 h0
  · exact exists_1174 h0
  · exact exists_1175 h0
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1176 h0
  · exact exists_1177 h0
  · exact exists_1178 h0
  · exact exists_1179 h0
  · exact exists_1180 h0
  · exact exists_1181 h0
  · exact exists_1182 h0
  · exact exists_1183 h0
  · exact exists_1184 h0
  · exact exists_1185 h0
  · exact exists_1186 h0
  · exact exists_1187 h0
  · exact exists_1188 h0
  · exact exists_1189 h0
  · exact exists_1190 h0
  · exact exists_1191 h0
  · exact exists_1192 h0
  · exact exists_1193 h0
  · exact exists_1194 h0
  · exact exists_1195 h0
  · exact exists_1196 h0
  · exact exists_1197 h0
  · exact exists_1198 h0
  · exact exists_1199 h0
  · exact exists_1200 h0
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1201 h0
  · exact exists_1202 h0
  · exact exists_1203 h0
  · exact exists_1204 h0
  · exact exists_1205 h0
  · exact exists_1206 h0
  · exact exists_1207 h0
  · exact exists_1208 h0
  · exact exists_1209 h0
  · exact exists_1210 h0
  · exact exists_1211 h0
  · exact exists_1212 h0
  · exact exists_1213 h0
  · exact exists_1214 h0
  · exact exists_1215 h0
  · exact exists_1216 h0
  · exact exists_1217 h0
  · exact exists_1218 h0
  · exact exists_1219 h0
  · exact exists_1220 h0
  · exact exists_1221 h0
  · exact exists_1222 h0
  · exact exists_1223 h0
  · exact exists_1224 h0
  · exact exists_1225 h0
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1226 h0
  · exact exists_1227 h0
  · exact exists_1228 h0
  · exact exists_1229 h0
  · exact exists_1230 h0
  · exact exists_1231 h0
  · exact exists_1232 h0
  · exact exists_1233 h0
  · exact exists_1234 h0
  · exact exists_1235 h0
  · exact exists_1236 h0
  · exact exists_1237 h0
  · exact exists_1238 h0
  · exact exists_1239 h0
  · exact exists_1240 h0
  · exact exists_1241 h0
  · exact exists_1242 h0
  · exact exists_1243 h0
  · exact exists_1244 h0
  · exact exists_1245 h0
  · exact exists_1246 h0
  · exact exists_1247 h0
  · exact exists_1248 h0
  · exact exists_1249 h0
  · exact exists_1250 h0

private theorem of_range (n : ℕ) (hlo : 1101 ≤ n) (hN : n ≤ 1250) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n hlo (Nat.lt_succ_iff.mp h1126) h0
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0
  rcases Nat.lt_or_ge n 1201 with h1201 | h1201
  · exact block_1176_1200 n h1176 (Nat.lt_succ_iff.mp h1201) h0
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n h1201 (Nat.lt_succ_iff.mp h1226) h0
  exact block_1226_1250 n h1226 hN h0

def H1 : Prop := ∀ n : ℕ, 1100 < n → n ≤ 1250 → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

def H2 : Prop := ∀ n : ℕ, 1250 < n → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1101 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1250
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
