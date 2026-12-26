import OMAReductions.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281158.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1400 (cases in [1251, 1400]). -/

namespace OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281158

private theorem exists_1251 (h3 : 3 < 1251) : ∃ p : ℕ, IsLeastPrimeSumSq 1251 p ∧ p < 1251 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1251 ^ 2 + Int.natAbs ((1251 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1251 ^ 2 + Int.natAbs ((1251 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1562501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1251 ^ 2 + Int.natAbs ((1251 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1251 ^ 2 + Int.natAbs ((1251 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1040835 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1251 ^ 2 + Int.natAbs ((1251 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1251 ^ 2 + Int.natAbs ((1251 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 239809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1251 ^ 2 + Int.natAbs ((1251 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1251 ^ 2 + Int.natAbs ((1251 : ℤ) - (7 : ℤ)) ^ 2 = 1193 * 2609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1252 (h3 : 3 < 1252) : ∃ p : ℕ, IsLeastPrimeSumSq 1252 p ∧ p < 1252 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1252 ^ 2 + Int.natAbs ((1252 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1252 ^ 2 + Int.natAbs ((1252 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1565002 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1252 ^ 2 + Int.natAbs ((1252 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1252 ^ 2 + Int.natAbs ((1252 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 625501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1253 (h3 : 3 < 1253) : ∃ p : ℕ, IsLeastPrimeSumSq 1253 p ∧ p < 1253 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1253 ^ 2 + Int.natAbs ((1253 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1253 ^ 2 + Int.natAbs ((1253 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1567505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1253 ^ 2 + Int.natAbs ((1253 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1253 ^ 2 + Int.natAbs ((1253 : ℤ) - (3 : ℤ)) ^ 2 = 617 * 5077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1254 (h3 : 3 < 1254) : ∃ p : ℕ, IsLeastPrimeSumSq 1254 p ∧ p < 1254 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1254 ^ 2 + Int.natAbs ((1254 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1254 ^ 2 + Int.natAbs ((1254 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1570010 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1254 ^ 2 + Int.natAbs ((1254 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1254 ^ 2 + Int.natAbs ((1254 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1045839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1255 (h3 : 3 < 1255) : ∃ p : ℕ, IsLeastPrimeSumSq 1255 p ∧ p < 1255 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1255 ^ 2 + Int.natAbs ((1255 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1255 ^ 2 + Int.natAbs ((1255 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1572517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1255 ^ 2 + Int.natAbs ((1255 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1255 ^ 2 + Int.natAbs ((1255 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 241733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1255 ^ 2 + Int.natAbs ((1255 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1255 ^ 2 + Int.natAbs ((1255 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 627505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1256 (h3 : 3 < 1256) : ∃ p : ℕ, IsLeastPrimeSumSq 1256 p ∧ p < 1256 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1256 ^ 2 + Int.natAbs ((1256 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1256 ^ 2 + Int.natAbs ((1256 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1575026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1256 ^ 2 + Int.natAbs ((1256 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1256 ^ 2 + Int.natAbs ((1256 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 629509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1256 ^ 2 + Int.natAbs ((1256 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1256 ^ 2 + Int.natAbs ((1256 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 51517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1256 ^ 2 + Int.natAbs ((1256 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1256 ^ 2 + Int.natAbs ((1256 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 241349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1257 (h3 : 3 < 1257) : ∃ p : ℕ, IsLeastPrimeSumSq 1257 p ∧ p < 1257 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1577537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1050855 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 85069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (7 : ℤ)) ^ 2 = 1361 * 2309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 626513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 625517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1257 ^ 2 + Int.natAbs ((1257 : ℤ) - (17 : ℤ)) ^ 2 = 61 * 51109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1258 (h3 : 3 < 1258) : ∃ p : ℕ, IsLeastPrimeSumSq 1258 p ∧ p < 1258 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1258 ^ 2 + Int.natAbs ((1258 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1258 ^ 2 + Int.natAbs ((1258 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1580050 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1259 (h3 : 3 < 1259) : ∃ p : ℕ, IsLeastPrimeSumSq 1259 p ∧ p < 1259 := by
  refine ⟨83, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1582565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 77137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 185741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 630517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 628517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 108193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 625529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (19 : ℤ)) ^ 2 = 457 * 6833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (23 : ℤ)) ^ 2 = 137 * 22721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (29 : ℤ)) ^ 2 = 137 * 22613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 618613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 615673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 613721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (43 : ℤ)) ^ 2 = 73 * 41969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 610805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (53 : ℤ)) ^ 2 = 13 * 233809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (59 : ℤ)) ^ 2 = 53 * 57077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (61 : ℤ)) ^ 2 = 5 * 604057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (67 : ℤ)) ^ 2 = 5 * 601189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (71 : ℤ)) ^ 2 = 5 * 599285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (73 : ℤ)) ^ 2 = 13 * 230129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 1259 ^ 2 + Int.natAbs ((1259 : ℤ) - (79 : ℤ)) ^ 2 = 13 * 229037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1260 (h3 : 3 < 1260) : ∃ p : ℕ, IsLeastPrimeSumSq 1260 p ∧ p < 1260 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1585082 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1055883 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 632525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 451087 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 185153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 76649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1260 ^ 2 + Int.natAbs ((1260 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 240973 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1261 (h3 : 3 < 1261) : ∃ p : ℕ, IsLeastPrimeSumSq 1261 p ∧ p < 1261 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1261 ^ 2 + Int.natAbs ((1261 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1261 ^ 2 + Int.natAbs ((1261 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1587601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1261 ^ 2 + Int.natAbs ((1261 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1261 ^ 2 + Int.natAbs ((1261 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 634537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1262 (h3 : 3 < 1262) : ∃ p : ℕ, IsLeastPrimeSumSq 1262 p ∧ p < 1262 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1590122 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 635545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 186629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (7 : ℤ)) ^ 2 = 61 * 51929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 631529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 630529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (17 : ℤ)) ^ 2 = 37 * 84937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 241361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1262 ^ 2 + Int.natAbs ((1262 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 625553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1263 (h3 : 3 < 1263) : ∃ p : ℕ, IsLeastPrimeSumSq 1263 p ∧ p < 1263 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1263 ^ 2 + Int.natAbs ((1263 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1263 ^ 2 + Int.natAbs ((1263 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1592645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1263 ^ 2 + Int.natAbs ((1263 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1263 ^ 2 + Int.natAbs ((1263 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1060923 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1263 ^ 2 + Int.natAbs ((1263 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1263 ^ 2 + Int.natAbs ((1263 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 244441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1263 ^ 2 + Int.natAbs ((1263 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1263 ^ 2 + Int.natAbs ((1263 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 634541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1264 (h3 : 3 < 1264) : ∃ p : ℕ, IsLeastPrimeSumSq 1264 p ∧ p < 1264 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1595170 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (3 : ℤ)) ^ 2 = 733 * 4349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 244829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 635549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 633541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 186041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1264 ^ 2 + Int.natAbs ((1264 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 630541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1265 (h3 : 3 < 1265) : ∃ p : ℕ, IsLeastPrimeSumSq 1265 p ∧ p < 1265 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1597697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (3 : ℤ)) ^ 2 = 821 * 3889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 637565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 77629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 288431 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 186337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (17 : ℤ)) ^ 2 = 1777 * 1777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (19 : ℤ)) ^ 2 = 1669 * 1889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1265 ^ 2 + Int.natAbs ((1265 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 241753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1266 (h3 : 3 < 1266) : ∃ p : ℕ, IsLeastPrimeSumSq 1266 p ∧ p < 1266 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1266 ^ 2 + Int.natAbs ((1266 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1266 ^ 2 + Int.natAbs ((1266 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1600226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1266 ^ 2 + Int.natAbs ((1266 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1266 ^ 2 + Int.natAbs ((1266 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1065975 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1267 (h3 : 3 < 1267) : ∃ p : ℕ, IsLeastPrimeSumSq 1267 p ∧ p < 1267 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1602757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 640597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (5 : ℤ)) ^ 2 = 157 * 20369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 456127 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 636565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 635561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (17 : ℤ)) ^ 2 = 157 * 20177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (19 : ℤ)) ^ 2 = 89 * 35537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 630565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (29 : ℤ)) ^ 2 = 37 * 84809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 626597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (37 : ℤ)) ^ 2 = 277 * 11257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 621673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1267 ^ 2 + Int.natAbs ((1267 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 620693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1268 (h3 : 3 < 1268) : ∃ p : ℕ, IsLeastPrimeSumSq 1268 p ∧ p < 1268 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1268 ^ 2 + Int.natAbs ((1268 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1268 ^ 2 + Int.natAbs ((1268 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1605290 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1268 ^ 2 + Int.natAbs ((1268 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1268 ^ 2 + Int.natAbs ((1268 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 246773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1269 (h3 : 3 < 1269) : ∃ p : ℕ, IsLeastPrimeSumSq 1269 p ∧ p < 1269 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1607825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1071039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (5 : ℤ)) ^ 2 = 293 * 10949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 640601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 638585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (13 : ℤ)) ^ 2 = 53 * 60149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 635573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1269 ^ 2 + Int.natAbs ((1269 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 109409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1270 (h3 : 3 < 1270) : ∃ p : ℕ, IsLeastPrimeSumSq 1270 p ∧ p < 1270 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1610362 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 247553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 642625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (7 : ℤ)) ^ 2 = 1069 * 3001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (11 : ℤ)) ^ 2 = 937 * 3413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (13 : ℤ)) ^ 2 = 97 * 32917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1270 ^ 2 + Int.natAbs ((1270 : ℤ) - (17 : ℤ)) ^ 2 = 109 * 29201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1271 (h3 : 3 < 1271) : ∃ p : ℕ, IsLeastPrimeSumSq 1271 p ∧ p < 1271 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1271 ^ 2 + Int.natAbs ((1271 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1271 ^ 2 + Int.natAbs ((1271 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1612901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1271 ^ 2 + Int.natAbs ((1271 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1271 ^ 2 + Int.natAbs ((1271 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 644653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1271 ^ 2 + Int.natAbs ((1271 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1271 ^ 2 + Int.natAbs ((1271 : ℤ) - (5 : ℤ)) ^ 2 = 389 * 8273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1272 (h3 : 3 < 1272) : ∃ p : ℕ, IsLeastPrimeSumSq 1272 p ∧ p < 1272 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1272 ^ 2 + Int.natAbs ((1272 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1272 ^ 2 + Int.natAbs ((1272 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1615442 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1272 ^ 2 + Int.natAbs ((1272 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1272 ^ 2 + Int.natAbs ((1272 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1076115 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1273 (h3 : 3 < 1273) : ∃ p : ℕ, IsLeastPrimeSumSq 1273 p ∧ p < 1273 := by
  refine ⟨71, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1617985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (3 : ℤ)) ^ 2 = 797 * 4057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (5 : ℤ)) ^ 2 = 173 * 18661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 644657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (11 : ℤ)) ^ 2 = 1609 * 1997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (13 : ℤ)) ^ 2 = 137 * 23417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 639613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 638609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 187237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 633613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (31 : ℤ)) ^ 2 = 37 * 85489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 629645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (41 : ℤ)) ^ 2 = 17 * 184609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (43 : ℤ)) ^ 2 = 13 * 241033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 624721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (53 : ℤ)) ^ 2 = 257 * 12097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 618865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (61 : ℤ)) ^ 2 = 41 * 75353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1273 ^ 2 + Int.natAbs ((1273 : ℤ) - (67 : ℤ)) ^ 2 = 5 * 614993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1274 (h3 : 3 < 1274) : ∃ p : ℕ, IsLeastPrimeSumSq 1274 p ∧ p < 1274 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1274 ^ 2 + Int.natAbs ((1274 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1274 ^ 2 + Int.natAbs ((1274 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1620530 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1274 ^ 2 + Int.natAbs ((1274 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1274 ^ 2 + Int.natAbs ((1274 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 190501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1275 (h3 : 3 < 1275) : ∃ p : ℕ, IsLeastPrimeSumSq 1275 p ∧ p < 1275 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1623077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1081203 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 647705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (7 : ℤ)) ^ 2 = 149 * 21701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 111149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (13 : ℤ)) ^ 2 = 761 * 4229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 188717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1275 ^ 2 + Int.natAbs ((1275 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 246397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1276 (h3 : 3 < 1276) : ∃ p : ℕ, IsLeastPrimeSumSq 1276 p ∧ p < 1276 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1276 ^ 2 + Int.natAbs ((1276 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1276 ^ 2 + Int.natAbs ((1276 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1625626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1276 ^ 2 + Int.natAbs ((1276 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1276 ^ 2 + Int.natAbs ((1276 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 649741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1276 ^ 2 + Int.natAbs ((1276 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1276 ^ 2 + Int.natAbs ((1276 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 249509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1277 (h3 : 3 < 1277) : ∃ p : ℕ, IsLeastPrimeSumSq 1277 p ∧ p < 1277 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1277 ^ 2 + Int.natAbs ((1277 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1277 ^ 2 + Int.natAbs ((1277 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1628177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1277 ^ 2 + Int.natAbs ((1277 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1277 ^ 2 + Int.natAbs ((1277 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 650761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1277 ^ 2 + Int.natAbs ((1277 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1277 ^ 2 + Int.natAbs ((1277 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 249901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1278 (h3 : 3 < 1278) : ∃ p : ℕ, IsLeastPrimeSumSq 1278 p ∧ p < 1278 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1278 ^ 2 + Int.natAbs ((1278 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1278 ^ 2 + Int.natAbs ((1278 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1630730 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1278 ^ 2 + Int.natAbs ((1278 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1278 ^ 2 + Int.natAbs ((1278 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1086303 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1279 (h3 : 3 < 1279) : ∃ p : ℕ, IsLeastPrimeSumSq 1279 p ∧ p < 1279 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1279 ^ 2 + Int.natAbs ((1279 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1279 ^ 2 + Int.natAbs ((1279 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1633285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1279 ^ 2 + Int.natAbs ((1279 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1279 ^ 2 + Int.natAbs ((1279 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 192001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1279 ^ 2 + Int.natAbs ((1279 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1279 ^ 2 + Int.natAbs ((1279 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 191701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1279 ^ 2 + Int.natAbs ((1279 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1279 ^ 2 + Int.natAbs ((1279 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 650765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1279 ^ 2 + Int.natAbs ((1279 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1279 ^ 2 + Int.natAbs ((1279 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 648733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1280 (h3 : 3 < 1280) : ∃ p : ℕ, IsLeastPrimeSumSq 1280 p ∧ p < 1280 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1280 ^ 2 + Int.natAbs ((1280 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1280 ^ 2 + Int.natAbs ((1280 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1635842 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1280 ^ 2 + Int.natAbs ((1280 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1280 ^ 2 + Int.natAbs ((1280 : ℤ) - (3 : ℤ)) ^ 2 = 613 * 5333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1280 ^ 2 + Int.natAbs ((1280 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1280 ^ 2 + Int.natAbs ((1280 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 652805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1281 (h3 : 3 < 1281) : ∃ p : ℕ, IsLeastPrimeSumSq 1281 p ∧ p < 1281 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1638401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1091415 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (5 : ℤ)) ^ 2 = 409 * 7993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 466291 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 250297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 649757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (17 : ℤ)) ^ 2 = 1249 * 2593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 646721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 644705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1281 ^ 2 + Int.natAbs ((1281 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 641693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1282 (h3 : 3 < 1282) : ∃ p : ℕ, IsLeastPrimeSumSq 1282 p ∧ p < 1282 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1282 ^ 2 + Int.natAbs ((1282 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1282 ^ 2 + Int.natAbs ((1282 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1640962 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1282 ^ 2 + Int.natAbs ((1282 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1282 ^ 2 + Int.natAbs ((1282 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 655873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1283 (h3 : 3 < 1283) : ∃ p : ℕ, IsLeastPrimeSumSq 1283 p ∧ p < 1283 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1283 ^ 2 + Int.natAbs ((1283 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1283 ^ 2 + Int.natAbs ((1283 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1643525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1283 ^ 2 + Int.natAbs ((1283 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1283 ^ 2 + Int.natAbs ((1283 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 252653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1283 ^ 2 + Int.natAbs ((1283 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1283 ^ 2 + Int.natAbs ((1283 : ℤ) - (5 : ℤ)) ^ 2 = 113 * 29021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1283 ^ 2 + Int.natAbs ((1283 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1283 ^ 2 + Int.natAbs ((1283 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 654853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1284 (h3 : 3 < 1284) : ∃ p : ℕ, IsLeastPrimeSumSq 1284 p ∧ p < 1284 := by
  refine ⟨83, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1646090 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1096539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (5 : ℤ)) ^ 2 = 109 * 30133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 655877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 653837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (13 : ℤ)) ^ 2 = 233 * 14009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 650789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (19 : ℤ)) ^ 2 = 41 * 79241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (23 : ℤ)) ^ 2 = 53 * 61109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (29 : ℤ)) ^ 2 = 157 * 20533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 643733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 640733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 638741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (43 : ℤ)) ^ 2 = 461 * 6917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 635765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (53 : ℤ)) ^ 2 = 197 * 16061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (59 : ℤ)) ^ 2 = 101 * 31181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (61 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (61 : ℤ)) ^ 2 = 5 * 628877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (67 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (67 : ℤ)) ^ 2 = 5 * 625949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (71 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (71 : ℤ)) ^ 2 = 5 * 624005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (73 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (73 : ℤ)) ^ 2 = 13 * 239629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (79 : ℤ)) ^ 2) := by
      rw [show 1284 ^ 2 + Int.natAbs ((1284 : ℤ) - (79 : ℤ)) ^ 2 = 17 * 182393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1285 (h3 : 3 < 1285) : ∃ p : ℕ, IsLeastPrimeSumSq 1285 p ∧ p < 1285 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1285 ^ 2 + Int.natAbs ((1285 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1285 ^ 2 + Int.natAbs ((1285 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1648657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1286 (h3 : 3 < 1286) : ∃ p : ℕ, IsLeastPrimeSumSq 1286 p ∧ p < 1286 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1651226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 659977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (5 : ℤ)) ^ 2 = 509 * 6473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 253049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 88633 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 654865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 251089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 651817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 649793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 646769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (31 : ℤ)) ^ 2 = 773 * 4177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (37 : ℤ)) ^ 2 = 281 * 11437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (41 : ℤ)) ^ 2 = 101 * 31721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1286 ^ 2 + Int.natAbs ((1286 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 639769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1287 (h3 : 3 < 1287) : ∃ p : ℕ, IsLeastPrimeSumSq 1287 p ∧ p < 1287 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1287 ^ 2 + Int.natAbs ((1287 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1287 ^ 2 + Int.natAbs ((1287 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1653797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1287 ^ 2 + Int.natAbs ((1287 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1287 ^ 2 + Int.natAbs ((1287 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1101675 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1287 ^ 2 + Int.natAbs ((1287 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1287 ^ 2 + Int.natAbs ((1287 : ℤ) - (5 : ℤ)) ^ 2 = 433 * 7621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1288 (h3 : 3 < 1288) : ∃ p : ℕ, IsLeastPrimeSumSq 1288 p ∧ p < 1288 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1288 ^ 2 + Int.natAbs ((1288 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1288 ^ 2 + Int.natAbs ((1288 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1656370 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1289 (h3 : 3 < 1289) : ∃ p : ℕ, IsLeastPrimeSumSq 1289 p ∧ p < 1289 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1289 ^ 2 + Int.natAbs ((1289 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1289 ^ 2 + Int.natAbs ((1289 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1658945 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1290 (h3 : 3 < 1290) : ∃ p : ℕ, IsLeastPrimeSumSq 1290 p ∧ p < 1290 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1290 ^ 2 + Int.natAbs ((1290 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1290 ^ 2 + Int.natAbs ((1290 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1661522 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1290 ^ 2 + Int.natAbs ((1290 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1290 ^ 2 + Int.natAbs ((1290 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1106823 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1290 ^ 2 + Int.natAbs ((1290 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1290 ^ 2 + Int.natAbs ((1290 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 663065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1290 ^ 2 + Int.natAbs ((1290 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1290 ^ 2 + Int.natAbs ((1290 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 194717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1291 (h3 : 3 < 1291) : ∃ p : ℕ, IsLeastPrimeSumSq 1291 p ∧ p < 1291 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1291 ^ 2 + Int.natAbs ((1291 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1291 ^ 2 + Int.natAbs ((1291 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1664101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1291 ^ 2 + Int.natAbs ((1291 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1291 ^ 2 + Int.natAbs ((1291 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 665125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1292 (h3 : 3 < 1292) : ∃ p : ℕ, IsLeastPrimeSumSq 1292 p ∧ p < 1292 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1666682 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 666157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 114677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (7 : ℤ)) ^ 2 = 881 * 3769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 662045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 661021 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 253453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 253061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1292 ^ 2 + Int.natAbs ((1292 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 655925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1293 (h3 : 3 < 1293) : ∃ p : ℕ, IsLeastPrimeSumSq 1293 p ∧ p < 1293 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1293 ^ 2 + Int.natAbs ((1293 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1293 ^ 2 + Int.natAbs ((1293 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1669265 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1293 ^ 2 + Int.natAbs ((1293 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1293 ^ 2 + Int.natAbs ((1293 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1111983 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1293 ^ 2 + Int.natAbs ((1293 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1293 ^ 2 + Int.natAbs ((1293 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 195929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1293 ^ 2 + Int.natAbs ((1293 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1293 ^ 2 + Int.natAbs ((1293 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 665129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1294 (h3 : 3 < 1294) : ∃ p : ℕ, IsLeastPrimeSumSq 1294 p ∧ p < 1294 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1671850 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 257009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 115033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 666161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 664105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (13 : ℤ)) ^ 2 = 773 * 4289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1294 ^ 2 + Int.natAbs ((1294 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 661033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1295 (h3 : 3 < 1295) : ∃ p : ℕ, IsLeastPrimeSumSq 1295 p ∧ p < 1295 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1295 ^ 2 + Int.natAbs ((1295 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1295 ^ 2 + Int.natAbs ((1295 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1674437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1295 ^ 2 + Int.natAbs ((1295 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1295 ^ 2 + Int.natAbs ((1295 : ℤ) - (3 : ℤ)) ^ 2 = 569 * 5881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1295 ^ 2 + Int.natAbs ((1295 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1295 ^ 2 + Int.natAbs ((1295 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 668225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1295 ^ 2 + Int.natAbs ((1295 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1295 ^ 2 + Int.natAbs ((1295 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 476567 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1296 (h3 : 3 < 1296) : ∃ p : ℕ, IsLeastPrimeSumSq 1296 p ∧ p < 1296 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1296 ^ 2 + Int.natAbs ((1296 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1296 ^ 2 + Int.natAbs ((1296 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1677026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1296 ^ 2 + Int.natAbs ((1296 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1296 ^ 2 + Int.natAbs ((1296 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1117155 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1296 ^ 2 + Int.natAbs ((1296 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1296 ^ 2 + Int.natAbs ((1296 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 196841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1296 ^ 2 + Int.natAbs ((1296 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1296 ^ 2 + Int.natAbs ((1296 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 90301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1296 ^ 2 + Int.natAbs ((1296 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1296 ^ 2 + Int.natAbs ((1296 : ℤ) - (11 : ℤ)) ^ 2 = 1709 * 1949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1296 ^ 2 + Int.natAbs ((1296 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1296 ^ 2 + Int.natAbs ((1296 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 665141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1297 (h3 : 3 < 1297) : ∃ p : ℕ, IsLeastPrimeSumSq 1297 p ∧ p < 1297 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1297 ^ 2 + Int.natAbs ((1297 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1297 ^ 2 + Int.natAbs ((1297 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1679617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1297 ^ 2 + Int.natAbs ((1297 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1297 ^ 2 + Int.natAbs ((1297 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 671329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1297 ^ 2 + Int.natAbs ((1297 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1297 ^ 2 + Int.natAbs ((1297 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 37657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1298 (h3 : 3 < 1298) : ∃ p : ℕ, IsLeastPrimeSumSq 1298 p ∧ p < 1298 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1298 ^ 2 + Int.natAbs ((1298 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1298 ^ 2 + Int.natAbs ((1298 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1682210 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1299 (h3 : 3 < 1299) : ∃ p : ℕ, IsLeastPrimeSumSq 1299 p ∧ p < 1299 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1684805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1122339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (5 : ℤ)) ^ 2 = 757 * 4441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 671333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 669269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 196541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1299 ^ 2 + Int.natAbs ((1299 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 666185 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1300 (h3 : 3 < 1300) : ∃ p : ℕ, IsLeastPrimeSumSq 1300 p ∧ p < 1300 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1300 ^ 2 + Int.natAbs ((1300 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1300 ^ 2 + Int.natAbs ((1300 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1687402 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1300 ^ 2 + Int.natAbs ((1300 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1300 ^ 2 + Int.natAbs ((1300 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 82249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1300 ^ 2 + Int.natAbs ((1300 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1300 ^ 2 + Int.natAbs ((1300 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 673405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1300 ^ 2 + Int.natAbs ((1300 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1300 ^ 2 + Int.natAbs ((1300 : ℤ) - (7 : ℤ)) ^ 2 = 373 * 9013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1301 (h3 : 3 < 1301) : ∃ p : ℕ, IsLeastPrimeSumSq 1301 p ∧ p < 1301 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1690001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 675481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 91141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 198061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 197453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 670309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (17 : ℤ)) ^ 2 = 257 * 13001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 667225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 665177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1301 ^ 2 + Int.natAbs ((1301 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 662117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1302 (h3 : 3 < 1302) : ∃ p : ℕ, IsLeastPrimeSumSq 1302 p ∧ p < 1302 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1692602 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1127535 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 259801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 481747 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 672377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 671345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (17 : ℤ)) ^ 2 = 281 * 11909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 115217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 666209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (29 : ℤ)) ^ 2 = 53 * 62561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 662129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (37 : ℤ)) ^ 2 = 937 * 3517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 657065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1302 ^ 2 + Int.natAbs ((1302 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 656057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1303 (h3 : 3 < 1303) : ∃ p : ℕ, IsLeastPrimeSumSq 1303 p ∧ p < 1303 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1695205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 116821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 260201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 675485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (11 : ℤ)) ^ 2 = 269 * 12517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (13 : ℤ)) ^ 2 = 173 * 19433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 670321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1303 ^ 2 + Int.natAbs ((1303 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 669293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1304 (h3 : 3 < 1304) : ∃ p : ℕ, IsLeastPrimeSumSq 1304 p ∧ p < 1304 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1304 ^ 2 + Int.natAbs ((1304 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1304 ^ 2 + Int.natAbs ((1304 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1697810 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1305 (h3 : 3 < 1305) : ∃ p : ℕ, IsLeastPrimeSumSq 1305 p ∧ p < 1305 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1700417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1132743 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 678605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (7 : ℤ)) ^ 2 = 109 * 31081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (11 : ℤ)) ^ 2 = 89 * 37949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (13 : ℤ)) ^ 2 = 101 * 33389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 258613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1305 ^ 2 + Int.natAbs ((1305 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 258217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1306 (h3 : 3 < 1306) : ∃ p : ℕ, IsLeastPrimeSumSq 1306 p ∧ p < 1306 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1306 ^ 2 + Int.natAbs ((1306 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1306 ^ 2 + Int.natAbs ((1306 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1703026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1306 ^ 2 + Int.natAbs ((1306 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1306 ^ 2 + Int.natAbs ((1306 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 680689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1306 ^ 2 + Int.natAbs ((1306 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1306 ^ 2 + Int.natAbs ((1306 : ℤ) - (5 : ℤ)) ^ 2 = 709 * 4793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1306 ^ 2 + Int.natAbs ((1306 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1306 ^ 2 + Int.natAbs ((1306 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 82757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1306 ^ 2 + Int.natAbs ((1306 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1306 ^ 2 + Int.natAbs ((1306 : ℤ) - (11 : ℤ)) ^ 2 = 557 * 6073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1306 ^ 2 + Int.natAbs ((1306 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1306 ^ 2 + Int.natAbs ((1306 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 675497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1307 (h3 : 3 < 1307) : ∃ p : ℕ, IsLeastPrimeSumSq 1307 p ∧ p < 1307 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1307 ^ 2 + Int.natAbs ((1307 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1307 ^ 2 + Int.natAbs ((1307 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1705637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1307 ^ 2 + Int.natAbs ((1307 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1307 ^ 2 + Int.natAbs ((1307 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 681733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1308 (h3 : 3 < 1308) : ∃ p : ℕ, IsLeastPrimeSumSq 1308 p ∧ p < 1308 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1308 ^ 2 + Int.natAbs ((1308 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1308 ^ 2 + Int.natAbs ((1308 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1708250 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1308 ^ 2 + Int.natAbs ((1308 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1308 ^ 2 + Int.natAbs ((1308 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1137963 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1308 ^ 2 + Int.natAbs ((1308 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1308 ^ 2 + Int.natAbs ((1308 : ℤ) - (5 : ℤ)) ^ 2 = 149 * 22877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1308 ^ 2 + Int.natAbs ((1308 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1308 ^ 2 + Int.natAbs ((1308 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 680693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1309 (h3 : 3 < 1309) : ∃ p : ℕ, IsLeastPrimeSumSq 1309 p ∧ p < 1309 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1309 ^ 2 + Int.natAbs ((1309 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1309 ^ 2 + Int.natAbs ((1309 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1710865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1309 ^ 2 + Int.natAbs ((1309 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1309 ^ 2 + Int.natAbs ((1309 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 263009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1310 (h3 : 3 < 1310) : ∃ p : ℕ, IsLeastPrimeSumSq 1310 p ∧ p < 1310 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1310 ^ 2 + Int.natAbs ((1310 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1310 ^ 2 + Int.natAbs ((1310 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1713482 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1310 ^ 2 + Int.natAbs ((1310 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1310 ^ 2 + Int.natAbs ((1310 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 118081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1310 ^ 2 + Int.natAbs ((1310 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1310 ^ 2 + Int.natAbs ((1310 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 683825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1310 ^ 2 + Int.natAbs ((1310 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1310 ^ 2 + Int.natAbs ((1310 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 117721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1310 ^ 2 + Int.natAbs ((1310 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1310 ^ 2 + Int.natAbs ((1310 : ℤ) - (11 : ℤ)) ^ 2 = 53 * 64217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1311 (h3 : 3 < 1311) : ∃ p : ℕ, IsLeastPrimeSumSq 1311 p ∧ p < 1311 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1716101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1143195 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 56137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (7 : ℤ)) ^ 2 = 1117 * 3061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 200513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 680705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (17 : ℤ)) ^ 2 = 97 * 34981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 677597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 675533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 672449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (31 : ℤ)) ^ 2 = 37 * 90733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1311 ^ 2 + Int.natAbs ((1311 : ℤ) - (37 : ℤ)) ^ 2 = 229 * 14593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1312 (h3 : 3 < 1312) : ∃ p : ℕ, IsLeastPrimeSumSq 1312 p ∧ p < 1312 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1312 ^ 2 + Int.natAbs ((1312 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1312 ^ 2 + Int.natAbs ((1312 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1718722 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1312 ^ 2 + Int.natAbs ((1312 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1312 ^ 2 + Int.natAbs ((1312 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 686965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1313 (h3 : 3 < 1313) : ∃ p : ℕ, IsLeastPrimeSumSq 1313 p ∧ p < 1313 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1721345 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 202357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 202049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 685921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (11 : ℤ)) ^ 2 = 761 * 4493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 262613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 680717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1313 ^ 2 + Int.natAbs ((1313 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 679681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1314 (h3 : 3 < 1314) : ∃ p : ℕ, IsLeastPrimeSumSq 1314 p ∧ p < 1314 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1314 ^ 2 + Int.natAbs ((1314 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1314 ^ 2 + Int.natAbs ((1314 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1723970 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1314 ^ 2 + Int.natAbs ((1314 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1314 ^ 2 + Int.natAbs ((1314 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1148439 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1315 (h3 : 3 < 1315) : ∃ p : ℕ, IsLeastPrimeSumSq 1315 p ∧ p < 1315 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1315 ^ 2 + Int.natAbs ((1315 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1315 ^ 2 + Int.natAbs ((1315 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1726597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1316 (h3 : 3 < 1316) : ∃ p : ℕ, IsLeastPrimeSumSq 1316 p ∧ p < 1316 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1316 ^ 2 + Int.natAbs ((1316 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1316 ^ 2 + Int.natAbs ((1316 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1729226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1316 ^ 2 + Int.natAbs ((1316 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1316 ^ 2 + Int.natAbs ((1316 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 691165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1316 ^ 2 + Int.natAbs ((1316 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1316 ^ 2 + Int.natAbs ((1316 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 265429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1316 ^ 2 + Int.natAbs ((1316 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1316 ^ 2 + Int.natAbs ((1316 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 492191 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1316 ^ 2 + Int.natAbs ((1316 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1316 ^ 2 + Int.natAbs ((1316 : ℤ) - (11 : ℤ)) ^ 2 = 577 * 5953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1316 ^ 2 + Int.natAbs ((1316 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1316 ^ 2 + Int.natAbs ((1316 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 685933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1317 (h3 : 3 < 1317) : ∃ p : ℕ, IsLeastPrimeSumSq 1317 p ∧ p < 1317 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1731857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1153695 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 56653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (7 : ℤ)) ^ 2 = 277 * 12457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 688025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 686981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1317 ^ 2 + Int.natAbs ((1317 : ℤ) - (17 : ℤ)) ^ 2 = 53 * 64613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1318 (h3 : 3 < 1318) : ∃ p : ℕ, IsLeastPrimeSumSq 1318 p ∧ p < 1318 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1318 ^ 2 + Int.natAbs ((1318 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1318 ^ 2 + Int.natAbs ((1318 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1734490 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1319 (h3 : 3 < 1319) : ∃ p : ℕ, IsLeastPrimeSumSq 1319 p ∧ p < 1319 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1319 ^ 2 + Int.natAbs ((1319 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1319 ^ 2 + Int.natAbs ((1319 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1737125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1320 (h3 : 3 < 1320) : ∃ p : ℕ, IsLeastPrimeSumSq 1320 p ∧ p < 1320 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1320 ^ 2 + Int.natAbs ((1320 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1320 ^ 2 + Int.natAbs ((1320 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1739762 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1320 ^ 2 + Int.natAbs ((1320 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1320 ^ 2 + Int.natAbs ((1320 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1158963 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1320 ^ 2 + Int.natAbs ((1320 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1320 ^ 2 + Int.natAbs ((1320 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 694325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1321 (h3 : 3 < 1321) : ∃ p : ℕ, IsLeastPrimeSumSq 1321 p ∧ p < 1321 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1321 ^ 2 + Int.natAbs ((1321 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1321 ^ 2 + Int.natAbs ((1321 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1742401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1321 ^ 2 + Int.natAbs ((1321 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1321 ^ 2 + Int.natAbs ((1321 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 696433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1321 ^ 2 + Int.natAbs ((1321 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1321 ^ 2 + Int.natAbs ((1321 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 119893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1321 ^ 2 + Int.natAbs ((1321 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1321 ^ 2 + Int.natAbs ((1321 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 267049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1322 (h3 : 3 < 1322) : ∃ p : ℕ, IsLeastPrimeSumSq 1322 p ∧ p < 1322 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1745042 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 697489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 47701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (7 : ℤ)) ^ 2 = 409 * 8501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 693281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 692233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1322 ^ 2 + Int.natAbs ((1322 : ℤ) - (17 : ℤ)) ^ 2 = 61 * 56569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1323 (h3 : 3 < 1323) : ∃ p : ℕ, IsLeastPrimeSumSq 1323 p ∧ p < 1323 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1323 ^ 2 + Int.natAbs ((1323 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1323 ^ 2 + Int.natAbs ((1323 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1747685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1323 ^ 2 + Int.natAbs ((1323 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1323 ^ 2 + Int.natAbs ((1323 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1164243 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1323 ^ 2 + Int.natAbs ((1323 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1323 ^ 2 + Int.natAbs ((1323 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 120257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1323 ^ 2 + Int.natAbs ((1323 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1323 ^ 2 + Int.natAbs ((1323 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 696437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1323 ^ 2 + Int.natAbs ((1323 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1323 ^ 2 + Int.natAbs ((1323 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 93829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1324 (h3 : 3 < 1324) : ∃ p : ℕ, IsLeastPrimeSumSq 1324 p ∧ p < 1324 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1324 ^ 2 + Int.natAbs ((1324 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1324 ^ 2 + Int.natAbs ((1324 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1750330 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1324 ^ 2 + Int.natAbs ((1324 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1324 ^ 2 + Int.natAbs ((1324 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 94541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1325 (h3 : 3 < 1325) : ∃ p : ℕ, IsLeastPrimeSumSq 1325 p ∧ p < 1325 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1752977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 206077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 699605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 268673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (11 : ℤ)) ^ 2 = 337 * 10333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (13 : ℤ)) ^ 2 = 1217 * 2857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 266653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1325 ^ 2 + Int.natAbs ((1325 : ℤ) - (19 : ℤ)) ^ 2 = 41 * 84421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1326 (h3 : 3 < 1326) : ∃ p : ℕ, IsLeastPrimeSumSq 1326 p ∧ p < 1326 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1326 ^ 2 + Int.natAbs ((1326 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1326 ^ 2 + Int.natAbs ((1326 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1755626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1326 ^ 2 + Int.natAbs ((1326 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1326 ^ 2 + Int.natAbs ((1326 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1169535 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1326 ^ 2 + Int.natAbs ((1326 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1326 ^ 2 + Int.natAbs ((1326 : ℤ) - (5 : ℤ)) ^ 2 = 1201 * 2917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1327 (h3 : 3 < 1327) : ∃ p : ℕ, IsLeastPrimeSumSq 1327 p ∧ p < 1327 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1327 ^ 2 + Int.natAbs ((1327 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1327 ^ 2 + Int.natAbs ((1327 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1758277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1327 ^ 2 + Int.natAbs ((1327 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1327 ^ 2 + Int.natAbs ((1327 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 702781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1327 ^ 2 + Int.natAbs ((1327 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1327 ^ 2 + Int.natAbs ((1327 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 206389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1328 (h3 : 3 < 1328) : ∃ p : ℕ, IsLeastPrimeSumSq 1328 p ∧ p < 1328 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1328 ^ 2 + Int.natAbs ((1328 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1328 ^ 2 + Int.natAbs ((1328 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1760930 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1329 (h3 : 3 < 1329) : ∃ p : ℕ, IsLeastPrimeSumSq 1329 p ∧ p < 1329 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1763585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1174839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 270709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 702785 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 700673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (13 : ℤ)) ^ 2 = 757 * 4621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1329 ^ 2 + Int.natAbs ((1329 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 697517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1330 (h3 : 3 < 1330) : ∃ p : ℕ, IsLeastPrimeSumSq 1330 p ∧ p < 1330 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1330 ^ 2 + Int.natAbs ((1330 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1330 ^ 2 + Int.natAbs ((1330 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1766242 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1330 ^ 2 + Int.natAbs ((1330 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1330 ^ 2 + Int.natAbs ((1330 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 207637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1330 ^ 2 + Int.natAbs ((1330 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1330 ^ 2 + Int.natAbs ((1330 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 704905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1330 ^ 2 + Int.natAbs ((1330 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1330 ^ 2 + Int.natAbs ((1330 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 502747 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1330 ^ 2 + Int.natAbs ((1330 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1330 ^ 2 + Int.natAbs ((1330 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 269897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1331 (h3 : 3 < 1331) : ∃ p : ℕ, IsLeastPrimeSumSq 1331 p ∧ p < 1331 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1331 ^ 2 + Int.natAbs ((1331 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1331 ^ 2 + Int.natAbs ((1331 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1768901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1331 ^ 2 + Int.natAbs ((1331 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1331 ^ 2 + Int.natAbs ((1331 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 707029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1331 ^ 2 + Int.natAbs ((1331 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1331 ^ 2 + Int.natAbs ((1331 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 95401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1332 (h3 : 3 < 1332) : ∃ p : ℕ, IsLeastPrimeSumSq 1332 p ∧ p < 1332 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1332 ^ 2 + Int.natAbs ((1332 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1332 ^ 2 + Int.natAbs ((1332 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1771562 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1332 ^ 2 + Int.natAbs ((1332 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1332 ^ 2 + Int.natAbs ((1332 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1180155 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1332 ^ 2 + Int.natAbs ((1332 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1332 ^ 2 + Int.natAbs ((1332 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 66701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1332 ^ 2 + Int.natAbs ((1332 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1332 ^ 2 + Int.natAbs ((1332 : ℤ) - (7 : ℤ)) ^ 2 = 101 * 34949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1332 ^ 2 + Int.natAbs ((1332 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1332 ^ 2 + Int.natAbs ((1332 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 703853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1332 ^ 2 + Int.natAbs ((1332 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1332 ^ 2 + Int.natAbs ((1332 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 702797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1333 (h3 : 3 < 1333) : ∃ p : ℕ, IsLeastPrimeSumSq 1333 p ∧ p < 1333 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1774225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 272753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 86353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 707033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 271121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 207017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 701749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1333 ^ 2 + Int.natAbs ((1333 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 700697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1334 (h3 : 3 < 1334) : ∃ p : ℕ, IsLeastPrimeSumSq 1334 p ∧ p < 1334 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1334 ^ 2 + Int.natAbs ((1334 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1334 ^ 2 + Int.natAbs ((1334 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1776890 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1334 ^ 2 + Int.natAbs ((1334 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1334 ^ 2 + Int.natAbs ((1334 : ℤ) - (3 : ℤ)) ^ 2 = 149 * 23833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1335 (h3 : 3 < 1335) : ∃ p : ℕ, IsLeastPrimeSumSq 1335 p ∧ p < 1335 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1335 ^ 2 + Int.natAbs ((1335 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1335 ^ 2 + Int.natAbs ((1335 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1779557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1335 ^ 2 + Int.natAbs ((1335 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1335 ^ 2 + Int.natAbs ((1335 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1185483 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1335 ^ 2 + Int.natAbs ((1335 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1335 ^ 2 + Int.natAbs ((1335 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 710225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1335 ^ 2 + Int.natAbs ((1335 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1335 ^ 2 + Int.natAbs ((1335 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 208577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1335 ^ 2 + Int.natAbs ((1335 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1335 ^ 2 + Int.natAbs ((1335 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 207953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1335 ^ 2 + Int.natAbs ((1335 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1335 ^ 2 + Int.natAbs ((1335 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 121721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1336 (h3 : 3 < 1336) : ∃ p : ℕ, IsLeastPrimeSumSq 1336 p ∧ p < 1336 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1336 ^ 2 + Int.natAbs ((1336 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1336 ^ 2 + Int.natAbs ((1336 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1782226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1336 ^ 2 + Int.natAbs ((1336 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1336 ^ 2 + Int.natAbs ((1336 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 712357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1337 (h3 : 3 < 1337) : ∃ p : ℕ, IsLeastPrimeSumSq 1337 p ∧ p < 1337 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1784897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 713425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 86873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 508067 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 709169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 708109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (17 : ℤ)) ^ 2 = 1553 * 2273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (19 : ℤ)) ^ 2 = 313 * 11261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 702833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (29 : ℤ)) ^ 2 = 229 * 15277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1337 ^ 2 + Int.natAbs ((1337 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 698641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1338 (h3 : 3 < 1338) : ∃ p : ℕ, IsLeastPrimeSumSq 1338 p ∧ p < 1338 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1338 ^ 2 + Int.natAbs ((1338 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1338 ^ 2 + Int.natAbs ((1338 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1787570 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1338 ^ 2 + Int.natAbs ((1338 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1338 ^ 2 + Int.natAbs ((1338 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1190823 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1338 ^ 2 + Int.natAbs ((1338 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1338 ^ 2 + Int.natAbs ((1338 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 96409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1338 ^ 2 + Int.natAbs ((1338 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1338 ^ 2 + Int.natAbs ((1338 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 712361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1339 (h3 : 3 < 1339) : ∃ p : ℕ, IsLeastPrimeSumSq 1339 p ∧ p < 1339 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1339 ^ 2 + Int.natAbs ((1339 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1339 ^ 2 + Int.natAbs ((1339 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1790245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1339 ^ 2 + Int.natAbs ((1339 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1339 ^ 2 + Int.natAbs ((1339 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 123373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1340 (h3 : 3 < 1340) : ∃ p : ℕ, IsLeastPrimeSumSq 1340 p ∧ p < 1340 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1340 ^ 2 + Int.natAbs ((1340 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1340 ^ 2 + Int.natAbs ((1340 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1792922 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1341 (h3 : 3 < 1341) : ∃ p : ℕ, IsLeastPrimeSumSq 1341 p ∧ p < 1341 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1341 ^ 2 + Int.natAbs ((1341 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1341 ^ 2 + Int.natAbs ((1341 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1795601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1341 ^ 2 + Int.natAbs ((1341 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1341 ^ 2 + Int.natAbs ((1341 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1196175 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1341 ^ 2 + Int.natAbs ((1341 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1341 ^ 2 + Int.natAbs ((1341 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 275629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1341 ^ 2 + Int.natAbs ((1341 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1341 ^ 2 + Int.natAbs ((1341 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 210461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1341 ^ 2 + Int.natAbs ((1341 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1341 ^ 2 + Int.natAbs ((1341 : ℤ) - (11 : ℤ)) ^ 2 = 1361 * 2621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1341 ^ 2 + Int.natAbs ((1341 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1341 ^ 2 + Int.natAbs ((1341 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 712373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1342 (h3 : 3 < 1342) : ∃ p : ℕ, IsLeastPrimeSumSq 1342 p ∧ p < 1342 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1342 ^ 2 + Int.natAbs ((1342 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1342 ^ 2 + Int.natAbs ((1342 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1798282 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1342 ^ 2 + Int.natAbs ((1342 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1342 ^ 2 + Int.natAbs ((1342 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 718777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1342 ^ 2 + Int.natAbs ((1342 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1342 ^ 2 + Int.natAbs ((1342 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 276041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1343 (h3 : 3 < 1343) : ∃ p : ℕ, IsLeastPrimeSumSq 1343 p ∧ p < 1343 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1800965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 97277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (5 : ℤ)) ^ 2 = 353 * 10181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 717709 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 275221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (13 : ℤ)) ^ 2 = 89 * 40141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 712385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 711325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 272773 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1343 ^ 2 + Int.natAbs ((1343 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 706049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1344 (h3 : 3 < 1344) : ∃ p : ℕ, IsLeastPrimeSumSq 1344 p ∧ p < 1344 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1344 ^ 2 + Int.natAbs ((1344 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1344 ^ 2 + Int.natAbs ((1344 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1803650 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1344 ^ 2 + Int.natAbs ((1344 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1344 ^ 2 + Int.natAbs ((1344 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1201539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1344 ^ 2 + Int.natAbs ((1344 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1344 ^ 2 + Int.natAbs ((1344 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 211721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1344 ^ 2 + Int.natAbs ((1344 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1344 ^ 2 + Int.natAbs ((1344 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 718781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1344 ^ 2 + Int.natAbs ((1344 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1344 ^ 2 + Int.natAbs ((1344 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 716645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1345 (h3 : 3 < 1345) : ∃ p : ℕ, IsLeastPrimeSumSq 1345 p ∧ p < 1345 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1345 ^ 2 + Int.natAbs ((1345 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1345 ^ 2 + Int.natAbs ((1345 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1806337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1345 ^ 2 + Int.natAbs ((1345 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1345 ^ 2 + Int.natAbs ((1345 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 68113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1345 ^ 2 + Int.natAbs ((1345 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1345 ^ 2 + Int.natAbs ((1345 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 720925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1346 (h3 : 3 < 1346) : ∃ p : ℕ, IsLeastPrimeSumSq 1346 p ∧ p < 1346 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1346 ^ 2 + Int.natAbs ((1346 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1346 ^ 2 + Int.natAbs ((1346 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1809026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1346 ^ 2 + Int.natAbs ((1346 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1346 ^ 2 + Int.natAbs ((1346 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 723073 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1347 (h3 : 3 < 1347) : ∃ p : ℕ, IsLeastPrimeSumSq 1347 p ∧ p < 1347 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1347 ^ 2 + Int.natAbs ((1347 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1347 ^ 2 + Int.natAbs ((1347 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1811717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1347 ^ 2 + Int.natAbs ((1347 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1347 ^ 2 + Int.natAbs ((1347 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1206915 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1347 ^ 2 + Int.natAbs ((1347 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1347 ^ 2 + Int.natAbs ((1347 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 212669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1347 ^ 2 + Int.natAbs ((1347 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1347 ^ 2 + Int.natAbs ((1347 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 277693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1347 ^ 2 + Int.natAbs ((1347 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1347 ^ 2 + Int.natAbs ((1347 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 719861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1347 ^ 2 + Int.natAbs ((1347 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1347 ^ 2 + Int.natAbs ((1347 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 718793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1348 (h3 : 3 < 1348) : ∃ p : ℕ, IsLeastPrimeSumSq 1348 p ∧ p < 1348 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1348 ^ 2 + Int.natAbs ((1348 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1348 ^ 2 + Int.natAbs ((1348 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1814410 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1348 ^ 2 + Int.natAbs ((1348 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1348 ^ 2 + Int.natAbs ((1348 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 278933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1349 (h3 : 3 < 1349) : ∃ p : ℕ, IsLeastPrimeSumSq 1349 p ∧ p < 1349 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1349 ^ 2 + Int.natAbs ((1349 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1349 ^ 2 + Int.natAbs ((1349 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1817105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1350 (h3 : 3 < 1350) : ∃ p : ℕ, IsLeastPrimeSumSq 1350 p ∧ p < 1350 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1350 ^ 2 + Int.natAbs ((1350 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1350 ^ 2 + Int.natAbs ((1350 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1819802 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1350 ^ 2 + Int.natAbs ((1350 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1350 ^ 2 + Int.natAbs ((1350 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1212303 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1350 ^ 2 + Int.natAbs ((1350 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1350 ^ 2 + Int.natAbs ((1350 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 726305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1351 (h3 : 3 < 1351) : ∃ p : ℕ, IsLeastPrimeSumSq 1351 p ∧ p < 1351 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1822501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 728461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (5 : ℤ)) ^ 2 = 397 * 9161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 518791 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (11 : ℤ)) ^ 2 = 53 * 68317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 723089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 277289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 719885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 717757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1351 ^ 2 + Int.natAbs ((1351 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 714577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1352 (h3 : 3 < 1352) : ∃ p : ℕ, IsLeastPrimeSumSq 1352 p ∧ p < 1352 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1352 ^ 2 + Int.natAbs ((1352 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1352 ^ 2 + Int.natAbs ((1352 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1825202 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1352 ^ 2 + Int.natAbs ((1352 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1352 ^ 2 + Int.natAbs ((1352 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 729541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1352 ^ 2 + Int.natAbs ((1352 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1352 ^ 2 + Int.natAbs ((1352 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 125597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1352 ^ 2 + Int.natAbs ((1352 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1352 ^ 2 + Int.natAbs ((1352 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 213937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1352 ^ 2 + Int.natAbs ((1352 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1352 ^ 2 + Int.natAbs ((1352 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 725237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1352 ^ 2 + Int.natAbs ((1352 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1352 ^ 2 + Int.natAbs ((1352 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 724165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1353 (h3 : 3 < 1353) : ∃ p : ℕ, IsLeastPrimeSumSq 1353 p ∧ p < 1353 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1353 ^ 2 + Int.natAbs ((1353 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1353 ^ 2 + Int.natAbs ((1353 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1827905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1353 ^ 2 + Int.natAbs ((1353 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1353 ^ 2 + Int.natAbs ((1353 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1217703 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1354 (h3 : 3 < 1354) : ∃ p : ℕ, IsLeastPrimeSumSq 1354 p ∧ p < 1354 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1354 ^ 2 + Int.natAbs ((1354 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1354 ^ 2 + Int.natAbs ((1354 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1830610 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1354 ^ 2 + Int.natAbs ((1354 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1354 ^ 2 + Int.natAbs ((1354 : ℤ) - (3 : ℤ)) ^ 2 = 853 * 4289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1354 ^ 2 + Int.natAbs ((1354 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1354 ^ 2 + Int.natAbs ((1354 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 281009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1354 ^ 2 + Int.natAbs ((1354 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1354 ^ 2 + Int.natAbs ((1354 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 729545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1354 ^ 2 + Int.natAbs ((1354 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1354 ^ 2 + Int.natAbs ((1354 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 727393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1355 (h3 : 3 < 1355) : ∃ p : ℕ, IsLeastPrimeSumSq 1355 p ∧ p < 1355 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1355 ^ 2 + Int.natAbs ((1355 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1355 ^ 2 + Int.natAbs ((1355 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1833317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1356 (h3 : 3 < 1356) : ∃ p : ℕ, IsLeastPrimeSumSq 1356 p ∧ p < 1356 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1836026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1223115 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (5 : ℤ)) ^ 2 = 401 * 9137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (7 : ℤ)) ^ 2 = 53 * 69029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 280597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 728477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 88577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 725261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 723125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 719933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 211433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1356 ^ 2 + Int.natAbs ((1356 : ℤ) - (37 : ℤ)) ^ 2 = 13 * 275269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1357 (h3 : 3 < 1357) : ∃ p : ℕ, IsLeastPrimeSumSq 1357 p ∧ p < 1357 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1357 ^ 2 + Int.natAbs ((1357 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1357 ^ 2 + Int.natAbs ((1357 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1838737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1357 ^ 2 + Int.natAbs ((1357 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1357 ^ 2 + Int.natAbs ((1357 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 734953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1358 (h3 : 3 < 1358) : ∃ p : ℕ, IsLeastPrimeSumSq 1358 p ∧ p < 1358 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1358 ^ 2 + Int.natAbs ((1358 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1358 ^ 2 + Int.natAbs ((1358 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1841450 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1358 ^ 2 + Int.natAbs ((1358 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1358 ^ 2 + Int.natAbs ((1358 : ℤ) - (3 : ℤ)) ^ 2 = 269 * 13681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1359 (h3 : 3 < 1359) : ∃ p : ℕ, IsLeastPrimeSumSq 1359 p ∧ p < 1359 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1844165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1228539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (5 : ℤ)) ^ 2 = 1657 * 2221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 734957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 732797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 98881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 729569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (19 : ℤ)) ^ 2 = 41 * 88841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (23 : ℤ)) ^ 2 = 97 * 37441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 278137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 722093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 718913 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1359 ^ 2 + Int.natAbs ((1359 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 716801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1360 (h3 : 3 < 1360) : ∃ p : ℕ, IsLeastPrimeSumSq 1360 p ∧ p < 1360 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1846882 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 60509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 737125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 283093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (11 : ℤ)) ^ 2 = 37 * 99173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (13 : ℤ)) ^ 2 = 1721 * 2129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 214897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1360 ^ 2 + Int.natAbs ((1360 : ℤ) - (19 : ℤ)) ^ 2 = 29 * 125789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1361 (h3 : 3 < 1361) : ∃ p : ℕ, IsLeastPrimeSumSq 1361 p ∧ p < 1361 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1849601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 739297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 217121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (7 : ℤ)) ^ 2 = 257 * 14341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (11 : ℤ)) ^ 2 = 593 * 6197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 733885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (17 : ℤ)) ^ 2 = 313 * 11689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 730657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 728513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 725309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 213013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (37 : ℤ)) ^ 2 = 197 * 18301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (41 : ℤ)) ^ 2 = 13 * 276517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1361 ^ 2 + Int.natAbs ((1361 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 717889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1362 (h3 : 3 < 1362) : ∃ p : ℕ, IsLeastPrimeSumSq 1362 p ∧ p < 1362 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1362 ^ 2 + Int.natAbs ((1362 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1362 ^ 2 + Int.natAbs ((1362 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1852322 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1362 ^ 2 + Int.natAbs ((1362 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1362 ^ 2 + Int.natAbs ((1362 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1233975 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1363 (h3 : 3 < 1363) : ∃ p : ℕ, IsLeastPrimeSumSq 1363 p ∧ p < 1363 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1363 ^ 2 + Int.natAbs ((1363 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1363 ^ 2 + Int.natAbs ((1363 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1855045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1364 (h3 : 3 < 1364) : ∃ p : ℕ, IsLeastPrimeSumSq 1364 p ∧ p < 1364 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1857770 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 218401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 218081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 740389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 738221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 127093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1364 ^ 2 + Int.natAbs ((1364 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 734981 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1365 (h3 : 3 < 1365) : ∃ p : ℕ, IsLeastPrimeSumSq 1365 p ∧ p < 1365 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1860497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1239423 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 742565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 529627 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (11 : ℤ)) ^ 2 = 149 * 24809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 283933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (17 : ℤ)) ^ 2 = 389 * 9461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1365 ^ 2 + Int.natAbs ((1365 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 216173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1366 (h3 : 3 < 1366) : ∃ p : ℕ, IsLeastPrimeSumSq 1366 p ∧ p < 1366 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1366 ^ 2 + Int.natAbs ((1366 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1366 ^ 2 + Int.natAbs ((1366 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1863226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1366 ^ 2 + Int.natAbs ((1366 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1366 ^ 2 + Int.natAbs ((1366 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 744745 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1367 (h3 : 3 < 1367) : ∃ p : ℕ, IsLeastPrimeSumSq 1367 p ∧ p < 1367 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1865957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 745837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 286441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (7 : ℤ)) ^ 2 = 173 * 21493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 741485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 740401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 90029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (19 : ℤ)) ^ 2 = 101 * 36493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 735005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (29 : ℤ)) ^ 2 = 557 * 6569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1367 ^ 2 + Int.natAbs ((1367 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 730717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1368 (h3 : 3 < 1368) : ∃ p : ℕ, IsLeastPrimeSumSq 1368 p ∧ p < 1368 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1368 ^ 2 + Int.natAbs ((1368 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1368 ^ 2 + Int.natAbs ((1368 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1868690 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1368 ^ 2 + Int.natAbs ((1368 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1368 ^ 2 + Int.natAbs ((1368 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1244883 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1368 ^ 2 + Int.natAbs ((1368 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1368 ^ 2 + Int.natAbs ((1368 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 286861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1368 ^ 2 + Int.natAbs ((1368 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1368 ^ 2 + Int.natAbs ((1368 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 744749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1369 (h3 : 3 < 1369) : ∃ p : ℕ, IsLeastPrimeSumSq 1369 p ∧ p < 1369 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1369 ^ 2 + Int.natAbs ((1369 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1369 ^ 2 + Int.natAbs ((1369 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1871425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1369 ^ 2 + Int.natAbs ((1369 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1369 ^ 2 + Int.natAbs ((1369 : ℤ) - (3 : ℤ)) ^ 2 = 109 * 34313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1370 (h3 : 3 < 1370) : ∃ p : ℕ, IsLeastPrimeSumSq 1370 p ∧ p < 1370 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1370 ^ 2 + Int.natAbs ((1370 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1370 ^ 2 + Int.natAbs ((1370 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1874162 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1371 (h3 : 3 < 1371) : ∃ p : ℕ, IsLeastPrimeSumSq 1371 p ∧ p < 1371 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1371 ^ 2 + Int.natAbs ((1371 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1371 ^ 2 + Int.natAbs ((1371 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1876901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1371 ^ 2 + Int.natAbs ((1371 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1371 ^ 2 + Int.natAbs ((1371 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1250355 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1372 (h3 : 3 < 1372) : ∃ p : ℕ, IsLeastPrimeSumSq 1372 p ∧ p < 1372 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1879642 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 751309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 61493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 535087 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 746941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 745853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 128221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (19 : ℤ)) ^ 2 = 1213 * 3061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 740437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 283541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 736133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (37 : ℤ)) ^ 2 = 13 * 281893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 730789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1372 ^ 2 + Int.natAbs ((1372 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 729725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1373 (h3 : 3 < 1373) : ∃ p : ℕ, IsLeastPrimeSumSq 1373 p ∧ p < 1373 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1373 ^ 2 + Int.natAbs ((1373 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1373 ^ 2 + Int.natAbs ((1373 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1882385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1373 ^ 2 + Int.natAbs ((1373 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1373 ^ 2 + Int.natAbs ((1373 : ℤ) - (3 : ℤ)) ^ 2 = 641 * 5869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1373 ^ 2 + Int.natAbs ((1373 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1373 ^ 2 + Int.natAbs ((1373 : ℤ) - (5 : ℤ)) ^ 2 = 293 * 12821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1373 ^ 2 + Int.natAbs ((1373 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1373 ^ 2 + Int.natAbs ((1373 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 750217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1374 (h3 : 3 < 1374) : ∃ p : ℕ, IsLeastPrimeSumSq 1374 p ∧ p < 1374 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1374 ^ 2 + Int.natAbs ((1374 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1374 ^ 2 + Int.natAbs ((1374 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1885130 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1374 ^ 2 + Int.natAbs ((1374 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1374 ^ 2 + Int.natAbs ((1374 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1255839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1374 ^ 2 + Int.natAbs ((1374 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1374 ^ 2 + Int.natAbs ((1374 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 91757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1374 ^ 2 + Int.natAbs ((1374 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1374 ^ 2 + Int.natAbs ((1374 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 751313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1374 ^ 2 + Int.natAbs ((1374 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1374 ^ 2 + Int.natAbs ((1374 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 749129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1375 (h3 : 3 < 1375) : ∃ p : ℕ, IsLeastPrimeSumSq 1375 p ∧ p < 1375 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1887877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (3 : ℤ)) ^ 2 = 97 * 38897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 753505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 221297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 341011 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 129161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (17 : ℤ)) ^ 2 = 389 * 9601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (19 : ℤ)) ^ 2 = 173 * 21557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 218737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (29 : ℤ)) ^ 2 = 41 * 90301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1375 ^ 2 + Int.natAbs ((1375 : ℤ) - (31 : ℤ)) ^ 2 = 97 * 38113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1376 (h3 : 3 < 1376) : ∃ p : ℕ, IsLeastPrimeSumSq 1376 p ∧ p < 1376 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1890626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 755701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 71189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (7 : ℤ)) ^ 2 = 1201 * 3137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (11 : ℤ)) ^ 2 = 89 * 42209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 750229 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (17 : ℤ)) ^ 2 = 229 * 16333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 746965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 744797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 741557 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (31 : ℤ)) ^ 2 = 29 * 127669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1376 ^ 2 + Int.natAbs ((1376 : ℤ) - (37 : ℤ)) ^ 2 = 17 * 216841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1377 (h3 : 3 < 1377) : ∃ p : ℕ, IsLeastPrimeSumSq 1377 p ∧ p < 1377 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1893377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1261335 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (5 : ℤ)) ^ 2 = 857 * 4409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 290233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 752417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 751325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 288133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (19 : ℤ)) ^ 2 = 37 * 101089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 745889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (29 : ℤ)) ^ 2 = 53 * 70061 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 741569 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (37 : ℤ)) ^ 2 = 29 * 127301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 736205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1377 ^ 2 + Int.natAbs ((1377 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 735137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1378 (h3 : 3 < 1378) : ∃ p : ℕ, IsLeastPrimeSumSq 1378 p ∧ p < 1378 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1378 ^ 2 + Int.natAbs ((1378 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1378 ^ 2 + Int.natAbs ((1378 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1896130 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1378 ^ 2 + Int.natAbs ((1378 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1378 ^ 2 + Int.natAbs ((1378 : ℤ) - (3 : ℤ)) ^ 2 = 157 * 24137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1378 ^ 2 + Int.natAbs ((1378 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1378 ^ 2 + Int.natAbs ((1378 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 222589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1378 ^ 2 + Int.natAbs ((1378 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1378 ^ 2 + Int.natAbs ((1378 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 755705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1379 (h3 : 3 < 1379) : ∃ p : ℕ, IsLeastPrimeSumSq 1379 p ∧ p < 1379 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1379 ^ 2 + Int.natAbs ((1379 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1379 ^ 2 + Int.natAbs ((1379 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1898885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1379 ^ 2 + Int.natAbs ((1379 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1379 ^ 2 + Int.natAbs ((1379 : ℤ) - (3 : ℤ)) ^ 2 = 1301 * 2917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1379 ^ 2 + Int.natAbs ((1379 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1379 ^ 2 + Int.natAbs ((1379 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 130673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1379 ^ 2 + Int.natAbs ((1379 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1379 ^ 2 + Int.natAbs ((1379 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 756805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1379 ^ 2 + Int.natAbs ((1379 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1379 ^ 2 + Int.natAbs ((1379 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 754613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1380 (h3 : 3 < 1380) : ∃ p : ℕ, IsLeastPrimeSumSq 1380 p ∧ p < 1380 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1380 ^ 2 + Int.natAbs ((1380 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1380 ^ 2 + Int.natAbs ((1380 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1901642 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1380 ^ 2 + Int.natAbs ((1380 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1380 ^ 2 + Int.natAbs ((1380 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1266843 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1380 ^ 2 + Int.natAbs ((1380 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1380 ^ 2 + Int.natAbs ((1380 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 759005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1381 (h3 : 3 < 1381) : ∃ p : ℕ, IsLeastPrimeSumSq 1381 p ∧ p < 1381 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1381 ^ 2 + Int.natAbs ((1381 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1381 ^ 2 + Int.natAbs ((1381 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1904401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1381 ^ 2 + Int.natAbs ((1381 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1381 ^ 2 + Int.natAbs ((1381 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 761209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1381 ^ 2 + Int.natAbs ((1381 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1381 ^ 2 + Int.natAbs ((1381 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 292349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1381 ^ 2 + Int.natAbs ((1381 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1381 ^ 2 + Int.natAbs ((1381 : ℤ) - (7 : ℤ)) ^ 2 = 137 * 27701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1381 ^ 2 + Int.natAbs ((1381 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1381 ^ 2 + Int.natAbs ((1381 : ℤ) - (11 : ℤ)) ^ 2 = 617 * 6133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1381 ^ 2 + Int.natAbs ((1381 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1381 ^ 2 + Int.natAbs ((1381 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 755717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1382 (h3 : 3 < 1382) : ∃ p : ℕ, IsLeastPrimeSumSq 1382 p ∧ p < 1382 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1382 ^ 2 + Int.natAbs ((1382 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1382 ^ 2 + Int.natAbs ((1382 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1907162 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1382 ^ 2 + Int.natAbs ((1382 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1382 ^ 2 + Int.natAbs ((1382 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 762313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1382 ^ 2 + Int.natAbs ((1382 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1382 ^ 2 + Int.natAbs ((1382 : ℤ) - (5 : ℤ)) ^ 2 = 1153 * 3301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1383 (h3 : 3 < 1383) : ∃ p : ℕ, IsLeastPrimeSumSq 1383 p ∧ p < 1383 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1383 ^ 2 + Int.natAbs ((1383 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1383 ^ 2 + Int.natAbs ((1383 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1909925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1383 ^ 2 + Int.natAbs ((1383 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1383 ^ 2 + Int.natAbs ((1383 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1272363 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1383 ^ 2 + Int.natAbs ((1383 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1383 ^ 2 + Int.natAbs ((1383 : ℤ) - (5 : ℤ)) ^ 2 = 1289 * 2957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1383 ^ 2 + Int.natAbs ((1383 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1383 ^ 2 + Int.natAbs ((1383 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 761213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1384 (h3 : 3 < 1384) : ∃ p : ℕ, IsLeastPrimeSumSq 1384 p ∧ p < 1384 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1912690 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (3 : ℤ)) ^ 2 = 1409 * 2713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 52289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 762317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 760117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 223241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1384 ^ 2 + Int.natAbs ((1384 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 756829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1385 (h3 : 3 < 1385) : ∃ p : ℕ, IsLeastPrimeSumSq 1385 p ∧ p < 1385 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1385 ^ 2 + Int.natAbs ((1385 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1385 ^ 2 + Int.natAbs ((1385 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1915457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1385 ^ 2 + Int.natAbs ((1385 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1385 ^ 2 + Int.natAbs ((1385 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 294473 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1385 ^ 2 + Int.natAbs ((1385 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1385 ^ 2 + Int.natAbs ((1385 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 764525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1385 ^ 2 + Int.natAbs ((1385 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1385 ^ 2 + Int.natAbs ((1385 : ℤ) - (7 : ℤ)) ^ 2 = 181 * 21089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1385 ^ 2 + Int.natAbs ((1385 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1385 ^ 2 + Int.natAbs ((1385 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 292777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1386 (h3 : 3 < 1386) : ∃ p : ℕ, IsLeastPrimeSumSq 1386 p ∧ p < 1386 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1386 ^ 2 + Int.natAbs ((1386 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1386 ^ 2 + Int.natAbs ((1386 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1918226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1386 ^ 2 + Int.natAbs ((1386 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1386 ^ 2 + Int.natAbs ((1386 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1277895 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1386 ^ 2 + Int.natAbs ((1386 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1386 ^ 2 + Int.natAbs ((1386 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 43013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1386 ^ 2 + Int.natAbs ((1386 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1386 ^ 2 + Int.natAbs ((1386 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 546091 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1386 ^ 2 + Int.natAbs ((1386 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1386 ^ 2 + Int.natAbs ((1386 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 346511 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1386 ^ 2 + Int.natAbs ((1386 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1386 ^ 2 + Int.natAbs ((1386 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 761225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1387 (h3 : 3 < 1387) : ∃ p : ℕ, IsLeastPrimeSumSq 1387 p ∧ p < 1387 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1387 ^ 2 + Int.natAbs ((1387 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1387 ^ 2 + Int.natAbs ((1387 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1920997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1387 ^ 2 + Int.natAbs ((1387 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1387 ^ 2 + Int.natAbs ((1387 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 767845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1387 ^ 2 + Int.natAbs ((1387 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1387 ^ 2 + Int.natAbs ((1387 : ℤ) - (5 : ℤ)) ^ 2 = 1669 * 2297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1388 (h3 : 3 < 1388) : ∃ p : ℕ, IsLeastPrimeSumSq 1388 p ∧ p < 1388 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1388 ^ 2 + Int.natAbs ((1388 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1388 ^ 2 + Int.natAbs ((1388 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1923770 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1388 ^ 2 + Int.natAbs ((1388 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1388 ^ 2 + Int.natAbs ((1388 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 63029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1389 (h3 : 3 < 1389) : ∃ p : ℕ, IsLeastPrimeSumSq 1389 p ∧ p < 1389 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1389 ^ 2 + Int.natAbs ((1389 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1389 ^ 2 + Int.natAbs ((1389 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1926545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1389 ^ 2 + Int.natAbs ((1389 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1389 ^ 2 + Int.natAbs ((1389 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1283439 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1390 (h3 : 3 < 1390) : ∃ p : ℕ, IsLeastPrimeSumSq 1390 p ∧ p < 1390 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1390 ^ 2 + Int.natAbs ((1390 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1390 ^ 2 + Int.natAbs ((1390 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1929322 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1390 ^ 2 + Int.natAbs ((1390 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1390 ^ 2 + Int.natAbs ((1390 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 132961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1390 ^ 2 + Int.natAbs ((1390 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1390 ^ 2 + Int.natAbs ((1390 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 770065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1390 ^ 2 + Int.natAbs ((1390 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1390 ^ 2 + Int.natAbs ((1390 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 295753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1390 ^ 2 + Int.natAbs ((1390 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1390 ^ 2 + Int.natAbs ((1390 : ℤ) - (11 : ℤ)) ^ 2 = 73 * 52517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1391 (h3 : 3 < 1391) : ∃ p : ℕ, IsLeastPrimeSumSq 1391 p ∧ p < 1391 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1391 ^ 2 + Int.natAbs ((1391 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1391 ^ 2 + Int.natAbs ((1391 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1932101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1391 ^ 2 + Int.natAbs ((1391 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1391 ^ 2 + Int.natAbs ((1391 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 772285 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1391 ^ 2 + Int.natAbs ((1391 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1391 ^ 2 + Int.natAbs ((1391 : ℤ) - (5 : ℤ)) ^ 2 = 101 * 38177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1391 ^ 2 + Int.natAbs ((1391 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1391 ^ 2 + Int.natAbs ((1391 : ℤ) - (7 : ℤ)) ^ 2 = 1609 * 2393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1391 ^ 2 + Int.natAbs ((1391 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1391 ^ 2 + Int.natAbs ((1391 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 132389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1391 ^ 2 + Int.natAbs ((1391 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1391 ^ 2 + Int.natAbs ((1391 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 766753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1392 (h3 : 3 < 1392) : ∃ p : ℕ, IsLeastPrimeSumSq 1392 p ∧ p < 1392 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1392 ^ 2 + Int.natAbs ((1392 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1392 ^ 2 + Int.natAbs ((1392 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1934882 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1392 ^ 2 + Int.natAbs ((1392 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1392 ^ 2 + Int.natAbs ((1392 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1288995 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1393 (h3 : 3 < 1393) : ∃ p : ℕ, IsLeastPrimeSumSq 1393 p ∧ p < 1393 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1393 ^ 2 + Int.natAbs ((1393 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1393 ^ 2 + Int.natAbs ((1393 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1937665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1393 ^ 2 + Int.natAbs ((1393 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1393 ^ 2 + Int.natAbs ((1393 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 227797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1393 ^ 2 + Int.natAbs ((1393 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1393 ^ 2 + Int.natAbs ((1393 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 297461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1393 ^ 2 + Int.natAbs ((1393 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1393 ^ 2 + Int.natAbs ((1393 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 772289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1394 (h3 : 3 < 1394) : ∃ p : ℕ, IsLeastPrimeSumSq 1394 p ∧ p < 1394 := by
  refine ⟨59, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1940450 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (3 : ℤ)) ^ 2 = 1889 * 2053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 297889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 773401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 771185 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (13 : ℤ)) ^ 2 = 53 * 72649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 767873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (19 : ℤ)) ^ 2 = 53 * 72337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (23 : ℤ)) ^ 2 = 37 * 103321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (29 : ℤ)) ^ 2 = 61 * 62401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 760201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 756937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 754769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (43 : ℤ)) ^ 2 = 113 * 33349 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 751529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 1394 ^ 2 + Int.natAbs ((1394 : ℤ) - (53 : ℤ)) ^ 2 = 13 * 287809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1395 (h3 : 3 < 1395) : ∃ p : ℕ, IsLeastPrimeSumSq 1395 p ∧ p < 1395 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1395 ^ 2 + Int.natAbs ((1395 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1395 ^ 2 + Int.natAbs ((1395 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1943237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1395 ^ 2 + Int.natAbs ((1395 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1395 ^ 2 + Int.natAbs ((1395 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1294563 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1395 ^ 2 + Int.natAbs ((1395 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1395 ^ 2 + Int.natAbs ((1395 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 775625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1395 ^ 2 + Int.natAbs ((1395 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1395 ^ 2 + Int.natAbs ((1395 : ℤ) - (7 : ℤ)) ^ 2 = 1621 * 2389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1395 ^ 2 + Int.natAbs ((1395 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1395 ^ 2 + Int.natAbs ((1395 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 297037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1396 (h3 : 3 < 1396) : ∃ p : ℕ, IsLeastPrimeSumSq 1396 p ∧ p < 1396 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1396 ^ 2 + Int.natAbs ((1396 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1396 ^ 2 + Int.natAbs ((1396 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1946026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1396 ^ 2 + Int.natAbs ((1396 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1396 ^ 2 + Int.natAbs ((1396 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 777853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1396 ^ 2 + Int.natAbs ((1396 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1396 ^ 2 + Int.natAbs ((1396 : ℤ) - (5 : ℤ)) ^ 2 = 113 * 34369 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_1397 (h3 : 3 < 1397) : ∃ p : ℕ, IsLeastPrimeSumSq 1397 p ∧ p < 1397 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1948817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 778969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (5 : ℤ)) ^ 2 = 317 * 12269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 133921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 774521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 773413 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 94049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (19 : ℤ)) ^ 2 = 1697 * 2269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 767897 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (29 : ℤ)) ^ 2 = 1709 * 2237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 763513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (37 : ℤ)) ^ 2 = 421 * 9029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 758069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 1397 ^ 2 + Int.natAbs ((1397 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 756985 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1398 (h3 : 3 < 1398) : ∃ p : ℕ, IsLeastPrimeSumSq 1398 p ∧ p < 1398 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1951610 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 1300143 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 229109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 777857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 298321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (13 : ℤ)) ^ 2 = 241 * 16069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 772313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1398 ^ 2 + Int.natAbs ((1398 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 771209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_1399 (h3 : 3 < 1399) : ∃ p : ℕ, IsLeastPrimeSumSq 1399 p ∧ p < 1399 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1399 ^ 2 + Int.natAbs ((1399 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1399 ^ 2 + Int.natAbs ((1399 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1954405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_1400 (h3 : 3 < 1400) : ∃ p : ℕ, IsLeastPrimeSumSq 1400 p ∧ p < 1400 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 1957202 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 300893 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 781205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 557207 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (11 : ℤ)) ^ 2 = 281 * 13841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 228457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 133541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 1400 ^ 2 + Int.natAbs ((1400 : ℤ) - (19 : ℤ)) ^ 2 = 41 * 94321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)

private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1251 h0
  · exact exists_1252 h0
  · exact exists_1253 h0
  · exact exists_1254 h0
  · exact exists_1255 h0
  · exact exists_1256 h0
  · exact exists_1257 h0
  · exact exists_1258 h0
  · exact exists_1259 h0
  · exact exists_1260 h0
  · exact exists_1261 h0
  · exact exists_1262 h0
  · exact exists_1263 h0
  · exact exists_1264 h0
  · exact exists_1265 h0
  · exact exists_1266 h0
  · exact exists_1267 h0
  · exact exists_1268 h0
  · exact exists_1269 h0
  · exact exists_1270 h0
  · exact exists_1271 h0
  · exact exists_1272 h0
  · exact exists_1273 h0
  · exact exists_1274 h0
  · exact exists_1275 h0
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1276 h0
  · exact exists_1277 h0
  · exact exists_1278 h0
  · exact exists_1279 h0
  · exact exists_1280 h0
  · exact exists_1281 h0
  · exact exists_1282 h0
  · exact exists_1283 h0
  · exact exists_1284 h0
  · exact exists_1285 h0
  · exact exists_1286 h0
  · exact exists_1287 h0
  · exact exists_1288 h0
  · exact exists_1289 h0
  · exact exists_1290 h0
  · exact exists_1291 h0
  · exact exists_1292 h0
  · exact exists_1293 h0
  · exact exists_1294 h0
  · exact exists_1295 h0
  · exact exists_1296 h0
  · exact exists_1297 h0
  · exact exists_1298 h0
  · exact exists_1299 h0
  · exact exists_1300 h0
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1301 h0
  · exact exists_1302 h0
  · exact exists_1303 h0
  · exact exists_1304 h0
  · exact exists_1305 h0
  · exact exists_1306 h0
  · exact exists_1307 h0
  · exact exists_1308 h0
  · exact exists_1309 h0
  · exact exists_1310 h0
  · exact exists_1311 h0
  · exact exists_1312 h0
  · exact exists_1313 h0
  · exact exists_1314 h0
  · exact exists_1315 h0
  · exact exists_1316 h0
  · exact exists_1317 h0
  · exact exists_1318 h0
  · exact exists_1319 h0
  · exact exists_1320 h0
  · exact exists_1321 h0
  · exact exists_1322 h0
  · exact exists_1323 h0
  · exact exists_1324 h0
  · exact exists_1325 h0
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1326 h0
  · exact exists_1327 h0
  · exact exists_1328 h0
  · exact exists_1329 h0
  · exact exists_1330 h0
  · exact exists_1331 h0
  · exact exists_1332 h0
  · exact exists_1333 h0
  · exact exists_1334 h0
  · exact exists_1335 h0
  · exact exists_1336 h0
  · exact exists_1337 h0
  · exact exists_1338 h0
  · exact exists_1339 h0
  · exact exists_1340 h0
  · exact exists_1341 h0
  · exact exists_1342 h0
  · exact exists_1343 h0
  · exact exists_1344 h0
  · exact exists_1345 h0
  · exact exists_1346 h0
  · exact exists_1347 h0
  · exact exists_1348 h0
  · exact exists_1349 h0
  · exact exists_1350 h0
private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1351 h0
  · exact exists_1352 h0
  · exact exists_1353 h0
  · exact exists_1354 h0
  · exact exists_1355 h0
  · exact exists_1356 h0
  · exact exists_1357 h0
  · exact exists_1358 h0
  · exact exists_1359 h0
  · exact exists_1360 h0
  · exact exists_1361 h0
  · exact exists_1362 h0
  · exact exists_1363 h0
  · exact exists_1364 h0
  · exact exists_1365 h0
  · exact exists_1366 h0
  · exact exists_1367 h0
  · exact exists_1368 h0
  · exact exists_1369 h0
  · exact exists_1370 h0
  · exact exists_1371 h0
  · exact exists_1372 h0
  · exact exists_1373 h0
  · exact exists_1374 h0
  · exact exists_1375 h0
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_1376 h0
  · exact exists_1377 h0
  · exact exists_1378 h0
  · exact exists_1379 h0
  · exact exists_1380 h0
  · exact exists_1381 h0
  · exact exists_1382 h0
  · exact exists_1383 h0
  · exact exists_1384 h0
  · exact exists_1385 h0
  · exact exists_1386 h0
  · exact exists_1387 h0
  · exact exists_1388 h0
  · exact exists_1389 h0
  · exact exists_1390 h0
  · exact exists_1391 h0
  · exact exists_1392 h0
  · exact exists_1393 h0
  · exact exists_1394 h0
  · exact exists_1395 h0
  · exact exists_1396 h0
  · exact exists_1397 h0
  · exact exists_1398 h0
  · exact exists_1399 h0
  · exact exists_1400 h0

private theorem of_range (n : ℕ) (hlo : 1251 ≤ n) (hN : n ≤ 1400) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n hlo (Nat.lt_succ_iff.mp h1276) h0
  rcases Nat.lt_or_ge n 1301 with h1301 | h1301
  · exact block_1276_1300 n h1276 (Nat.lt_succ_iff.mp h1301) h0
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n h1301 (Nat.lt_succ_iff.mp h1326) h0
  rcases Nat.lt_or_ge n 1351 with h1351 | h1351
  · exact block_1326_1350 n h1326 (Nat.lt_succ_iff.mp h1351) h0
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n h1351 (Nat.lt_succ_iff.mp h1376) h0
  exact block_1376_1400 n h1376 hN h0

def H1 : Prop := ∀ n : ℕ, 1250 < n → n ≤ 1400 → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

def H2 : Prop := ∀ n : ℕ, 1400 < n → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1251 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1400
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
