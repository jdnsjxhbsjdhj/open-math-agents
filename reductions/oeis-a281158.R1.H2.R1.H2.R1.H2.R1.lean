import OMAReductions.R_oeis_a281158_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281158.R1.H2.R1.H2.R1 at n = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a281158

private theorem exists_501 (h3 : 3 < 501) : ∃ p : ℕ, IsLeastPrimeSumSq 501 p ∧ p < 501 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (501 ^ 2 + Int.natAbs ((501 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 501 ^ 2 + Int.natAbs ((501 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 250001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (501 ^ 2 + Int.natAbs ((501 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 501 ^ 2 + Int.natAbs ((501 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 166335 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_502 (h3 : 3 < 502) : ∃ p : ℕ, IsLeastPrimeSumSq 502 p ∧ p < 502 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 251002 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 100201 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (5 : ℤ)) ^ 2 = 569 * 877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 38233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 98617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 98225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (17 : ℤ)) ^ 2 = 29 * 16801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (19 : ℤ)) ^ 2 = 149 * 3257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 96289 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (29 : ℤ)) ^ 2 = 281 * 1693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 94769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (37 : ℤ)) ^ 2 = 89 * 5261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 92905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (502 ^ 2 + Int.natAbs ((502 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 502 ^ 2 + Int.natAbs ((502 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 92537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_503 (h3 : 3 < 503) : ∃ p : ℕ, IsLeastPrimeSumSq 503 p ∧ p < 503 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (503 ^ 2 + Int.natAbs ((503 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 503 ^ 2 + Int.natAbs ((503 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 252005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (503 ^ 2 + Int.natAbs ((503 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 503 ^ 2 + Int.natAbs ((503 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 38693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_504 (h3 : 3 < 504) : ∃ p : ℕ, IsLeastPrimeSumSq 504 p ∧ p < 504 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (504 ^ 2 + Int.natAbs ((504 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 504 ^ 2 + Int.natAbs ((504 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 253010 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (504 ^ 2 + Int.natAbs ((504 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 504 ^ 2 + Int.natAbs ((504 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 168339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_505 (h3 : 3 < 505) : ∃ p : ℕ, IsLeastPrimeSumSq 505 p ∧ p < 505 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (505 ^ 2 + Int.natAbs ((505 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 505 ^ 2 + Int.natAbs ((505 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 254017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_506 (h3 : 3 < 506) : ∃ p : ℕ, IsLeastPrimeSumSq 506 p ∧ p < 506 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (506 ^ 2 + Int.natAbs ((506 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 506 ^ 2 + Int.natAbs ((506 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 255026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (506 ^ 2 + Int.natAbs ((506 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 506 ^ 2 + Int.natAbs ((506 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 101809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (506 ^ 2 + Int.natAbs ((506 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 506 ^ 2 + Int.natAbs ((506 : ℤ) - (5 : ℤ)) ^ 2 = 137 * 3701 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (506 ^ 2 + Int.natAbs ((506 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 506 ^ 2 + Int.natAbs ((506 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 38849 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (506 ^ 2 + Int.natAbs ((506 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 506 ^ 2 + Int.natAbs ((506 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 45551 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (506 ^ 2 + Int.natAbs ((506 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 506 ^ 2 + Int.natAbs ((506 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 99817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (506 ^ 2 + Int.natAbs ((506 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 506 ^ 2 + Int.natAbs ((506 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 38089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (506 ^ 2 + Int.natAbs ((506 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 506 ^ 2 + Int.natAbs ((506 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 98641 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (506 ^ 2 + Int.natAbs ((506 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 506 ^ 2 + Int.natAbs ((506 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 97865 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (506 ^ 2 + Int.natAbs ((506 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 506 ^ 2 + Int.natAbs ((506 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 96713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (506 ^ 2 + Int.natAbs ((506 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 506 ^ 2 + Int.natAbs ((506 : ℤ) - (31 : ℤ)) ^ 2 = 17 * 28333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_507 (h3 : 3 < 507) : ∃ p : ℕ, IsLeastPrimeSumSq 507 p ∧ p < 507 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (507 ^ 2 + Int.natAbs ((507 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 507 ^ 2 + Int.natAbs ((507 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 256037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (507 ^ 2 + Int.natAbs ((507 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 507 ^ 2 + Int.natAbs ((507 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 170355 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_508 (h3 : 3 < 508) : ∃ p : ℕ, IsLeastPrimeSumSq 508 p ∧ p < 508 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (508 ^ 2 + Int.natAbs ((508 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 508 ^ 2 + Int.natAbs ((508 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 257050 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (508 ^ 2 + Int.natAbs ((508 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 508 ^ 2 + Int.natAbs ((508 : ℤ) - (3 : ℤ)) ^ 2 = 241 * 2129 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (508 ^ 2 + Int.natAbs ((508 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 508 ^ 2 + Int.natAbs ((508 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 7001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (508 ^ 2 + Int.natAbs ((508 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 508 ^ 2 + Int.natAbs ((508 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 101813 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_509 (h3 : 3 < 509) : ∃ p : ℕ, IsLeastPrimeSumSq 509 p ∧ p < 509 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (509 ^ 2 + Int.natAbs ((509 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 509 ^ 2 + Int.natAbs ((509 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 258065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (509 ^ 2 + Int.natAbs ((509 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 509 ^ 2 + Int.natAbs ((509 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 30301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (509 ^ 2 + Int.natAbs ((509 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 509 ^ 2 + Int.natAbs ((509 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 39469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (509 ^ 2 + Int.natAbs ((509 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 509 ^ 2 + Int.natAbs ((509 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 102217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (509 ^ 2 + Int.natAbs ((509 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 509 ^ 2 + Int.natAbs ((509 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 101417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_510 (h3 : 3 < 510) : ∃ p : ℕ, IsLeastPrimeSumSq 510 p ∧ p < 510 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (510 ^ 2 + Int.natAbs ((510 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 510 ^ 2 + Int.natAbs ((510 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 259082 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (510 ^ 2 + Int.natAbs ((510 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 510 ^ 2 + Int.natAbs ((510 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 172383 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (510 ^ 2 + Int.natAbs ((510 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 510 ^ 2 + Int.natAbs ((510 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 103025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_511 (h3 : 3 < 511) : ∃ p : ℕ, IsLeastPrimeSumSq 511 p ∧ p < 511 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (511 ^ 2 + Int.natAbs ((511 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 511 ^ 2 + Int.natAbs ((511 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 260101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (511 ^ 2 + Int.natAbs ((511 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 511 ^ 2 + Int.natAbs ((511 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 103837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (511 ^ 2 + Int.natAbs ((511 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 511 ^ 2 + Int.natAbs ((511 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 30421 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (511 ^ 2 + Int.natAbs ((511 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 511 ^ 2 + Int.natAbs ((511 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 73591 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (511 ^ 2 + Int.natAbs ((511 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 511 ^ 2 + Int.natAbs ((511 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 39317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (511 ^ 2 + Int.natAbs ((511 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 511 ^ 2 + Int.natAbs ((511 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 101825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_512 (h3 : 3 < 512) : ∃ p : ℕ, IsLeastPrimeSumSq 512 p ∧ p < 512 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (512 ^ 2 + Int.natAbs ((512 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 512 ^ 2 + Int.natAbs ((512 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 261122 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (512 ^ 2 + Int.natAbs ((512 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 512 ^ 2 + Int.natAbs ((512 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 104245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_513 (h3 : 3 < 513) : ∃ p : ℕ, IsLeastPrimeSumSq 513 p ∧ p < 513 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (513 ^ 2 + Int.natAbs ((513 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 513 ^ 2 + Int.natAbs ((513 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 262145 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (513 ^ 2 + Int.natAbs ((513 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 513 ^ 2 + Int.natAbs ((513 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 174423 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (513 ^ 2 + Int.natAbs ((513 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 513 ^ 2 + Int.natAbs ((513 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 12713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (513 ^ 2 + Int.natAbs ((513 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 513 ^ 2 + Int.natAbs ((513 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 103841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_514 (h3 : 3 < 514) : ∃ p : ℕ, IsLeastPrimeSumSq 514 p ∧ p < 514 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (514 ^ 2 + Int.natAbs ((514 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 514 ^ 2 + Int.natAbs ((514 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 263170 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (514 ^ 2 + Int.natAbs ((514 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 514 ^ 2 + Int.natAbs ((514 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 40409 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (514 ^ 2 + Int.natAbs ((514 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 514 ^ 2 + Int.natAbs ((514 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 30781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (514 ^ 2 + Int.natAbs ((514 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 514 ^ 2 + Int.natAbs ((514 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 104249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (514 ^ 2 + Int.natAbs ((514 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 514 ^ 2 + Int.natAbs ((514 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 103441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (514 ^ 2 + Int.natAbs ((514 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 514 ^ 2 + Int.natAbs ((514 : ℤ) - (13 : ℤ)) ^ 2 = 677 * 761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (514 ^ 2 + Int.natAbs ((514 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 514 ^ 2 + Int.natAbs ((514 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 102241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_515 (h3 : 3 < 515) : ∃ p : ℕ, IsLeastPrimeSumSq 515 p ∧ p < 515 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (515 ^ 2 + Int.natAbs ((515 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 515 ^ 2 + Int.natAbs ((515 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 264197 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (515 ^ 2 + Int.natAbs ((515 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 515 ^ 2 + Int.natAbs ((515 : ℤ) - (3 : ℤ)) ^ 2 = 197 * 2677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (515 ^ 2 + Int.natAbs ((515 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 515 ^ 2 + Int.natAbs ((515 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 105065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (515 ^ 2 + Int.natAbs ((515 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 515 ^ 2 + Int.natAbs ((515 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 40253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (515 ^ 2 + Int.natAbs ((515 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 515 ^ 2 + Int.natAbs ((515 : ℤ) - (11 : ℤ)) ^ 2 = 53 * 9797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_516 (h3 : 3 < 516) : ∃ p : ℕ, IsLeastPrimeSumSq 516 p ∧ p < 516 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (516 ^ 2 + Int.natAbs ((516 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 516 ^ 2 + Int.natAbs ((516 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 265226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (516 ^ 2 + Int.natAbs ((516 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 516 ^ 2 + Int.natAbs ((516 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 176475 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_517 (h3 : 3 < 517) : ∃ p : ℕ, IsLeastPrimeSumSq 517 p ∧ p < 517 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (517 ^ 2 + Int.natAbs ((517 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 517 ^ 2 + Int.natAbs ((517 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 266257 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (517 ^ 2 + Int.natAbs ((517 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 517 ^ 2 + Int.natAbs ((517 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 106297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (517 ^ 2 + Int.natAbs ((517 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 517 ^ 2 + Int.natAbs ((517 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 14309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (517 ^ 2 + Int.natAbs ((517 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 517 ^ 2 + Int.natAbs ((517 : ℤ) - (7 : ℤ)) ^ 2 = 97 * 5437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (517 ^ 2 + Int.natAbs ((517 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 517 ^ 2 + Int.natAbs ((517 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 104665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (517 ^ 2 + Int.natAbs ((517 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 517 ^ 2 + Int.natAbs ((517 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 104261 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_518 (h3 : 3 < 518) : ∃ p : ℕ, IsLeastPrimeSumSq 518 p ∧ p < 518 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (518 ^ 2 + Int.natAbs ((518 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 518 ^ 2 + Int.natAbs ((518 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 267290 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_519 (h3 : 3 < 519) : ∃ p : ℕ, IsLeastPrimeSumSq 519 p ∧ p < 519 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (519 ^ 2 + Int.natAbs ((519 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 519 ^ 2 + Int.natAbs ((519 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 268325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (519 ^ 2 + Int.natAbs ((519 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 519 ^ 2 + Int.natAbs ((519 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 178539 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (519 ^ 2 + Int.natAbs ((519 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 519 ^ 2 + Int.natAbs ((519 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 7309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (519 ^ 2 + Int.natAbs ((519 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 519 ^ 2 + Int.natAbs ((519 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 106301 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (519 ^ 2 + Int.natAbs ((519 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 519 ^ 2 + Int.natAbs ((519 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 105485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_520 (h3 : 3 < 520) : ∃ p : ℕ, IsLeastPrimeSumSq 520 p ∧ p < 520 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (520 ^ 2 + Int.natAbs ((520 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 520 ^ 2 + Int.natAbs ((520 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 269362 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (520 ^ 2 + Int.natAbs ((520 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 520 ^ 2 + Int.natAbs ((520 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 18541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (520 ^ 2 + Int.natAbs ((520 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 520 ^ 2 + Int.natAbs ((520 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 107125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (520 ^ 2 + Int.natAbs ((520 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 520 ^ 2 + Int.natAbs ((520 : ℤ) - (7 : ℤ)) ^ 2 = 149 * 3581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (520 ^ 2 + Int.natAbs ((520 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 520 ^ 2 + Int.natAbs ((520 : ℤ) - (11 : ℤ)) ^ 2 = 601 * 881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (520 ^ 2 + Int.natAbs ((520 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 520 ^ 2 + Int.natAbs ((520 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 40573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (520 ^ 2 + Int.natAbs ((520 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 520 ^ 2 + Int.natAbs ((520 : ℤ) - (17 : ℤ)) ^ 2 = 89 * 5881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_521 (h3 : 3 < 521) : ∃ p : ℕ, IsLeastPrimeSumSq 521 p ∧ p < 521 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (521 ^ 2 + Int.natAbs ((521 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 521 ^ 2 + Int.natAbs ((521 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 270401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (521 ^ 2 + Int.natAbs ((521 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 521 ^ 2 + Int.natAbs ((521 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 107953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (521 ^ 2 + Int.natAbs ((521 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 521 ^ 2 + Int.natAbs ((521 : ℤ) - (5 : ℤ)) ^ 2 = 109 * 4933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_522 (h3 : 3 < 522) : ∃ p : ℕ, IsLeastPrimeSumSq 522 p ∧ p < 522 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (522 ^ 2 + Int.natAbs ((522 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 522 ^ 2 + Int.natAbs ((522 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 271442 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (522 ^ 2 + Int.natAbs ((522 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 522 ^ 2 + Int.natAbs ((522 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 180615 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (522 ^ 2 + Int.natAbs ((522 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 522 ^ 2 + Int.natAbs ((522 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 41521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_523 (h3 : 3 < 523) : ∃ p : ℕ, IsLeastPrimeSumSq 523 p ∧ p < 523 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (523 ^ 2 + Int.natAbs ((523 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 523 ^ 2 + Int.natAbs ((523 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 272485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_524 (h3 : 3 < 524) : ∃ p : ℕ, IsLeastPrimeSumSq 524 p ∧ p < 524 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (524 ^ 2 + Int.natAbs ((524 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 524 ^ 2 + Int.natAbs ((524 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 273530 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_525 (h3 : 3 < 525) : ∃ p : ℕ, IsLeastPrimeSumSq 525 p ∧ p < 525 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (525 ^ 2 + Int.natAbs ((525 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 525 ^ 2 + Int.natAbs ((525 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 274577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (525 ^ 2 + Int.natAbs ((525 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 525 ^ 2 + Int.natAbs ((525 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 182703 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (525 ^ 2 + Int.natAbs ((525 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 525 ^ 2 + Int.natAbs ((525 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 109205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (525 ^ 2 + Int.natAbs ((525 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 525 ^ 2 + Int.natAbs ((525 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 77707 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (525 ^ 2 + Int.natAbs ((525 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 525 ^ 2 + Int.natAbs ((525 : ℤ) - (11 : ℤ)) ^ 2 = 193 * 2797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_526 (h3 : 3 < 526) : ∃ p : ℕ, IsLeastPrimeSumSq 526 p ∧ p < 526 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (526 ^ 2 + Int.natAbs ((526 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 526 ^ 2 + Int.natAbs ((526 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 275626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (526 ^ 2 + Int.natAbs ((526 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 526 ^ 2 + Int.natAbs ((526 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 110041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_527 (h3 : 3 < 527) : ∃ p : ℕ, IsLeastPrimeSumSq 527 p ∧ p < 527 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (527 ^ 2 + Int.natAbs ((527 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 527 ^ 2 + Int.natAbs ((527 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 276677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (527 ^ 2 + Int.natAbs ((527 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 527 ^ 2 + Int.natAbs ((527 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 110461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_528 (h3 : 3 < 528) : ∃ p : ℕ, IsLeastPrimeSumSq 528 p ∧ p < 528 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (528 ^ 2 + Int.natAbs ((528 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 528 ^ 2 + Int.natAbs ((528 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 277730 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (528 ^ 2 + Int.natAbs ((528 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 528 ^ 2 + Int.natAbs ((528 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 184803 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (528 ^ 2 + Int.natAbs ((528 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 528 ^ 2 + Int.natAbs ((528 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 32489 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (528 ^ 2 + Int.natAbs ((528 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 528 ^ 2 + Int.natAbs ((528 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 110045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (528 ^ 2 + Int.natAbs ((528 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 528 ^ 2 + Int.natAbs ((528 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 49643 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_529 (h3 : 3 < 529) : ∃ p : ℕ, IsLeastPrimeSumSq 529 p ∧ p < 529 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (529 ^ 2 + Int.natAbs ((529 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 529 ^ 2 + Int.natAbs ((529 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 278785 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (529 ^ 2 + Int.natAbs ((529 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 529 ^ 2 + Int.natAbs ((529 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 42809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_530 (h3 : 3 < 530) : ∃ p : ℕ, IsLeastPrimeSumSq 530 p ∧ p < 530 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (530 ^ 2 + Int.natAbs ((530 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 530 ^ 2 + Int.natAbs ((530 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 279842 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_531 (h3 : 3 < 531) : ∃ p : ℕ, IsLeastPrimeSumSq 531 p ∧ p < 531 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (531 ^ 2 + Int.natAbs ((531 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 531 ^ 2 + Int.natAbs ((531 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 280901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (531 ^ 2 + Int.natAbs ((531 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 531 ^ 2 + Int.natAbs ((531 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 186915 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (531 ^ 2 + Int.natAbs ((531 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 531 ^ 2 + Int.natAbs ((531 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 32861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_532 (h3 : 3 < 532) : ∃ p : ℕ, IsLeastPrimeSumSq 532 p ∧ p < 532 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (532 ^ 2 + Int.natAbs ((532 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 532 ^ 2 + Int.natAbs ((532 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 281962 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (532 ^ 2 + Int.natAbs ((532 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 532 ^ 2 + Int.natAbs ((532 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 112573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_533 (h3 : 3 < 533) : ∃ p : ℕ, IsLeastPrimeSumSq 533 p ∧ p < 533 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (533 ^ 2 + Int.natAbs ((533 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 533 ^ 2 + Int.natAbs ((533 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 283025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_534 (h3 : 3 < 534) : ∃ p : ℕ, IsLeastPrimeSumSq 534 p ∧ p < 534 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (534 ^ 2 + Int.natAbs ((534 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 534 ^ 2 + Int.natAbs ((534 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 284090 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (534 ^ 2 + Int.natAbs ((534 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 534 ^ 2 + Int.natAbs ((534 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 189039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_535 (h3 : 3 < 535) : ∃ p : ℕ, IsLeastPrimeSumSq 535 p ∧ p < 535 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (535 ^ 2 + Int.natAbs ((535 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 535 ^ 2 + Int.natAbs ((535 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 285157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_536 (h3 : 3 < 536) : ∃ p : ℕ, IsLeastPrimeSumSq 536 p ∧ p < 536 := by
  refine ⟨61, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 286226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 114277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 43789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 33361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 33113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 112165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (17 : ℤ)) ^ 2 = 41 * 13577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 110917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 110093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 108869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 41717 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (37 : ℤ)) ^ 2 = 29 * 18493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (41 : ℤ)) ^ 2 = 17 * 31313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 106069 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (47 : ℤ)) ^ 2 = 149 * 3533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (53 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (53 : ℤ)) ^ 2 = 5 * 104117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (536 ^ 2 + Int.natAbs ((536 : ℤ) - (59 : ℤ)) ^ 2) := by
      rw [show 536 ^ 2 + Int.natAbs ((536 : ℤ) - (59 : ℤ)) ^ 2 = 5 * 102965 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_537 (h3 : 3 < 537) : ∃ p : ℕ, IsLeastPrimeSumSq 537 p ∧ p < 537 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (537 ^ 2 + Int.natAbs ((537 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 537 ^ 2 + Int.natAbs ((537 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 287297 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (537 ^ 2 + Int.natAbs ((537 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 537 ^ 2 + Int.natAbs ((537 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 191175 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (537 ^ 2 + Int.natAbs ((537 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 537 ^ 2 + Int.natAbs ((537 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 10781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_538 (h3 : 3 < 538) : ∃ p : ℕ, IsLeastPrimeSumSq 538 p ∧ p < 538 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (538 ^ 2 + Int.natAbs ((538 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 538 ^ 2 + Int.natAbs ((538 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 288370 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_539 (h3 : 3 < 539) : ∃ p : ℕ, IsLeastPrimeSumSq 539 p ∧ p < 539 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (539 ^ 2 + Int.natAbs ((539 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 539 ^ 2 + Int.natAbs ((539 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 289445 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_540 (h3 : 3 < 540) : ∃ p : ℕ, IsLeastPrimeSumSq 540 p ∧ p < 540 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (540 ^ 2 + Int.natAbs ((540 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 540 ^ 2 + Int.natAbs ((540 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 290522 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (540 ^ 2 + Int.natAbs ((540 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 540 ^ 2 + Int.natAbs ((540 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 193323 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (540 ^ 2 + Int.natAbs ((540 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 540 ^ 2 + Int.natAbs ((540 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 115565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_541 (h3 : 3 < 541) : ∃ p : ℕ, IsLeastPrimeSumSq 541 p ∧ p < 541 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (541 ^ 2 + Int.natAbs ((541 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 541 ^ 2 + Int.natAbs ((541 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 291601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (541 ^ 2 + Int.natAbs ((541 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 541 ^ 2 + Int.natAbs ((541 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 116425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (541 ^ 2 + Int.natAbs ((541 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 541 ^ 2 + Int.natAbs ((541 : ℤ) - (5 : ℤ)) ^ 2 = 337 * 1721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (541 ^ 2 + Int.natAbs ((541 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 541 ^ 2 + Int.natAbs ((541 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 44449 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (541 ^ 2 + Int.natAbs ((541 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 541 ^ 2 + Int.natAbs ((541 : ℤ) - (11 : ℤ)) ^ 2 = 709 * 809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (541 ^ 2 + Int.natAbs ((541 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 541 ^ 2 + Int.natAbs ((541 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 114293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_542 (h3 : 3 < 542) : ∃ p : ℕ, IsLeastPrimeSumSq 542 p ∧ p < 542 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 292682 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 116857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (5 : ℤ)) ^ 2 = 757 * 769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 34117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 115145 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 114721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (17 : ℤ)) ^ 2 = 353 * 1613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (19 : ℤ)) ^ 2 = 569 * 997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 112625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 42841 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 110977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (37 : ℤ)) ^ 2 = 293 * 1873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 108953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (542 ^ 2 + Int.natAbs ((542 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 542 ^ 2 + Int.natAbs ((542 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 108553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_543 (h3 : 3 < 543) : ∃ p : ℕ, IsLeastPrimeSumSq 543 p ∧ p < 543 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (543 ^ 2 + Int.natAbs ((543 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 543 ^ 2 + Int.natAbs ((543 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 293765 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (543 ^ 2 + Int.natAbs ((543 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 543 ^ 2 + Int.natAbs ((543 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 195483 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (543 ^ 2 + Int.natAbs ((543 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 543 ^ 2 + Int.natAbs ((543 : ℤ) - (5 : ℤ)) ^ 2 = 557 * 1049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (543 ^ 2 + Int.natAbs ((543 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 543 ^ 2 + Int.natAbs ((543 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 116429 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_544 (h3 : 3 < 544) : ∃ p : ℕ, IsLeastPrimeSumSq 544 p ∧ p < 544 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (544 ^ 2 + Int.natAbs ((544 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 544 ^ 2 + Int.natAbs ((544 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 294850 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (544 ^ 2 + Int.natAbs ((544 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 544 ^ 2 + Int.natAbs ((544 : ℤ) - (3 : ℤ)) ^ 2 = 113 * 5209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_545 (h3 : 3 < 545) : ∃ p : ℕ, IsLeastPrimeSumSq 545 p ∧ p < 545 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (545 ^ 2 + Int.natAbs ((545 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 545 ^ 2 + Int.natAbs ((545 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 295937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (545 ^ 2 + Int.natAbs ((545 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 545 ^ 2 + Int.natAbs ((545 : ℤ) - (3 : ℤ)) ^ 2 = 73 * 8093 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (545 ^ 2 + Int.natAbs ((545 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 545 ^ 2 + Int.natAbs ((545 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 117725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (545 ^ 2 + Int.natAbs ((545 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 545 ^ 2 + Int.natAbs ((545 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 45113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_546 (h3 : 3 < 546) : ∃ p : ℕ, IsLeastPrimeSumSq 546 p ∧ p < 546 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (546 ^ 2 + Int.natAbs ((546 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 546 ^ 2 + Int.natAbs ((546 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 297026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (546 ^ 2 + Int.natAbs ((546 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 546 ^ 2 + Int.natAbs ((546 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 197655 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_547 (h3 : 3 < 547) : ∃ p : ℕ, IsLeastPrimeSumSq 547 p ∧ p < 547 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (547 ^ 2 + Int.natAbs ((547 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 547 ^ 2 + Int.natAbs ((547 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 298117 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (547 ^ 2 + Int.natAbs ((547 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 547 ^ 2 + Int.natAbs ((547 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 119029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_548 (h3 : 3 < 548) : ∃ p : ℕ, IsLeastPrimeSumSq 548 p ∧ p < 548 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (548 ^ 2 + Int.natAbs ((548 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 548 ^ 2 + Int.natAbs ((548 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 299210 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (548 ^ 2 + Int.natAbs ((548 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 548 ^ 2 + Int.natAbs ((548 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 35137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (548 ^ 2 + Int.natAbs ((548 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 548 ^ 2 + Int.natAbs ((548 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 45781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (548 ^ 2 + Int.natAbs ((548 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 548 ^ 2 + Int.natAbs ((548 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 118597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_549 (h3 : 3 < 549) : ∃ p : ℕ, IsLeastPrimeSumSq 549 p ∧ p < 549 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (549 ^ 2 + Int.natAbs ((549 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 549 ^ 2 + Int.natAbs ((549 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 300305 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (549 ^ 2 + Int.natAbs ((549 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 549 ^ 2 + Int.natAbs ((549 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 199839 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (549 ^ 2 + Int.natAbs ((549 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 549 ^ 2 + Int.natAbs ((549 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 45949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (549 ^ 2 + Int.natAbs ((549 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 549 ^ 2 + Int.natAbs ((549 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 119033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (549 ^ 2 + Int.natAbs ((549 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 549 ^ 2 + Int.natAbs ((549 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 118169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (549 ^ 2 + Int.natAbs ((549 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 549 ^ 2 + Int.natAbs ((549 : ℤ) - (13 : ℤ)) ^ 2 = 461 * 1277 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (549 ^ 2 + Int.natAbs ((549 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 549 ^ 2 + Int.natAbs ((549 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 116885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (549 ^ 2 + Int.natAbs ((549 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 549 ^ 2 + Int.natAbs ((549 : ℤ) - (19 : ℤ)) ^ 2 = 17 * 34253 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_550 (h3 : 3 < 550) : ∃ p : ℕ, IsLeastPrimeSumSq 550 p ∧ p < 550 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (550 ^ 2 + Int.natAbs ((550 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 550 ^ 2 + Int.natAbs ((550 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 301402 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (550 ^ 2 + Int.natAbs ((550 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 550 ^ 2 + Int.natAbs ((550 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 11353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (550 ^ 2 + Int.natAbs ((550 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 550 ^ 2 + Int.natAbs ((550 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 119905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_551 (h3 : 3 < 551) : ∃ p : ℕ, IsLeastPrimeSumSq 551 p ∧ p < 551 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (551 ^ 2 + Int.natAbs ((551 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 551 ^ 2 + Int.natAbs ((551 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 302501 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (551 ^ 2 + Int.natAbs ((551 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 551 ^ 2 + Int.natAbs ((551 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 120781 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_552 (h3 : 3 < 552) : ∃ p : ℕ, IsLeastPrimeSumSq 552 p ∧ p < 552 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (552 ^ 2 + Int.natAbs ((552 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 552 ^ 2 + Int.natAbs ((552 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 303602 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (552 ^ 2 + Int.natAbs ((552 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 552 ^ 2 + Int.natAbs ((552 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 202035 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_553 (h3 : 3 < 553) : ∃ p : ℕ, IsLeastPrimeSumSq 553 p ∧ p < 553 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (553 ^ 2 + Int.natAbs ((553 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 553 ^ 2 + Int.natAbs ((553 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 304705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (553 ^ 2 + Int.natAbs ((553 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 553 ^ 2 + Int.natAbs ((553 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 46793 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_554 (h3 : 3 < 554) : ∃ p : ℕ, IsLeastPrimeSumSq 554 p ∧ p < 554 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (554 ^ 2 + Int.natAbs ((554 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 554 ^ 2 + Int.natAbs ((554 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 305810 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (554 ^ 2 + Int.natAbs ((554 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 554 ^ 2 + Int.natAbs ((554 : ℤ) - (3 : ℤ)) ^ 2 = 173 * 3529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (554 ^ 2 + Int.natAbs ((554 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 554 ^ 2 + Int.natAbs ((554 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 16441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (554 ^ 2 + Int.natAbs ((554 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 554 ^ 2 + Int.natAbs ((554 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 121225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (554 ^ 2 + Int.natAbs ((554 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 554 ^ 2 + Int.natAbs ((554 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 120353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_555 (h3 : 3 < 555) : ∃ p : ℕ, IsLeastPrimeSumSq 555 p ∧ p < 555 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (555 ^ 2 + Int.natAbs ((555 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 555 ^ 2 + Int.natAbs ((555 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 306917 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (555 ^ 2 + Int.natAbs ((555 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 555 ^ 2 + Int.natAbs ((555 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 204243 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (555 ^ 2 + Int.natAbs ((555 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 555 ^ 2 + Int.natAbs ((555 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 122105 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (555 ^ 2 + Int.natAbs ((555 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 555 ^ 2 + Int.natAbs ((555 : ℤ) - (7 : ℤ)) ^ 2 = 109 * 5581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (555 ^ 2 + Int.natAbs ((555 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 555 ^ 2 + Int.natAbs ((555 : ℤ) - (11 : ℤ)) ^ 2 = 61 * 9901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (555 ^ 2 + Int.natAbs ((555 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 555 ^ 2 + Int.natAbs ((555 : ℤ) - (13 : ℤ)) ^ 2 = 109 * 5521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (555 ^ 2 + Int.natAbs ((555 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 555 ^ 2 + Int.natAbs ((555 : ℤ) - (17 : ℤ)) ^ 2 = 53 * 11273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (555 ^ 2 + Int.natAbs ((555 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 555 ^ 2 + Int.natAbs ((555 : ℤ) - (19 : ℤ)) ^ 2 = 89 * 6689 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (555 ^ 2 + Int.natAbs ((555 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 555 ^ 2 + Int.natAbs ((555 : ℤ) - (23 : ℤ)) ^ 2 = 29 * 20381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (555 ^ 2 + Int.natAbs ((555 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 555 ^ 2 + Int.natAbs ((555 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 44977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_556 (h3 : 3 < 556) : ∃ p : ℕ, IsLeastPrimeSumSq 556 p ∧ p < 556 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (556 ^ 2 + Int.natAbs ((556 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 556 ^ 2 + Int.natAbs ((556 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 308026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (556 ^ 2 + Int.natAbs ((556 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 556 ^ 2 + Int.natAbs ((556 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 122989 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_557 (h3 : 3 < 557) : ∃ p : ℕ, IsLeastPrimeSumSq 557 p ∧ p < 557 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (557 ^ 2 + Int.natAbs ((557 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 557 ^ 2 + Int.natAbs ((557 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 309137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (557 ^ 2 + Int.natAbs ((557 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 557 ^ 2 + Int.natAbs ((557 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 123433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (557 ^ 2 + Int.natAbs ((557 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 557 ^ 2 + Int.natAbs ((557 : ℤ) - (5 : ℤ)) ^ 2 = 397 * 1549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (557 ^ 2 + Int.natAbs ((557 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 557 ^ 2 + Int.natAbs ((557 : ℤ) - (7 : ℤ)) ^ 2 = 97 * 6317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (557 ^ 2 + Int.natAbs ((557 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 557 ^ 2 + Int.natAbs ((557 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 121673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (557 ^ 2 + Int.natAbs ((557 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 557 ^ 2 + Int.natAbs ((557 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 121237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_558 (h3 : 3 < 558) : ∃ p : ℕ, IsLeastPrimeSumSq 558 p ∧ p < 558 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (558 ^ 2 + Int.natAbs ((558 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 558 ^ 2 + Int.natAbs ((558 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 310250 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (558 ^ 2 + Int.natAbs ((558 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 558 ^ 2 + Int.natAbs ((558 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 206463 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (558 ^ 2 + Int.natAbs ((558 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 558 ^ 2 + Int.natAbs ((558 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 15053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (558 ^ 2 + Int.natAbs ((558 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 558 ^ 2 + Int.natAbs ((558 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 122993 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (558 ^ 2 + Int.natAbs ((558 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 558 ^ 2 + Int.natAbs ((558 : ℤ) - (11 : ℤ)) ^ 2 = 157 * 3889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_559 (h3 : 3 < 559) : ∃ p : ℕ, IsLeastPrimeSumSq 559 p ∧ p < 559 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (559 ^ 2 + Int.natAbs ((559 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 559 ^ 2 + Int.natAbs ((559 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 311365 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_560 (h3 : 3 < 560) : ∃ p : ℕ, IsLeastPrimeSumSq 560 p ∧ p < 560 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (560 ^ 2 + Int.natAbs ((560 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 560 ^ 2 + Int.natAbs ((560 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 312482 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (560 ^ 2 + Int.natAbs ((560 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 560 ^ 2 + Int.natAbs ((560 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 36697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (560 ^ 2 + Int.natAbs ((560 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 560 ^ 2 + Int.natAbs ((560 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 124325 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (560 ^ 2 + Int.natAbs ((560 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 560 ^ 2 + Int.natAbs ((560 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 88487 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (560 ^ 2 + Int.natAbs ((560 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 560 ^ 2 + Int.natAbs ((560 : ℤ) - (11 : ℤ)) ^ 2 = 257 * 2393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_561 (h3 : 3 < 561) : ∃ p : ℕ, IsLeastPrimeSumSq 561 p ∧ p < 561 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (561 ^ 2 + Int.natAbs ((561 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 561 ^ 2 + Int.natAbs ((561 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 313601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (561 ^ 2 + Int.natAbs ((561 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 561 ^ 2 + Int.natAbs ((561 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 208695 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (561 ^ 2 + Int.natAbs ((561 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 561 ^ 2 + Int.natAbs ((561 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 47989 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (561 ^ 2 + Int.natAbs ((561 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 561 ^ 2 + Int.natAbs ((561 : ℤ) - (7 : ℤ)) ^ 2 = 37 * 16801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (561 ^ 2 + Int.natAbs ((561 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 561 ^ 2 + Int.natAbs ((561 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 56111 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (561 ^ 2 + Int.natAbs ((561 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 561 ^ 2 + Int.natAbs ((561 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 123005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (561 ^ 2 + Int.natAbs ((561 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 561 ^ 2 + Int.natAbs ((561 : ℤ) - (17 : ℤ)) ^ 2 = 17 * 35921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (561 ^ 2 + Int.natAbs ((561 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 561 ^ 2 + Int.natAbs ((561 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 121697 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (561 ^ 2 + Int.natAbs ((561 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 561 ^ 2 + Int.natAbs ((561 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 120833 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (561 ^ 2 + Int.natAbs ((561 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 561 ^ 2 + Int.natAbs ((561 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 119549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (561 ^ 2 + Int.natAbs ((561 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 561 ^ 2 + Int.natAbs ((561 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 45817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_562 (h3 : 3 < 562) : ∃ p : ℕ, IsLeastPrimeSumSq 562 p ∧ p < 562 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (562 ^ 2 + Int.natAbs ((562 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 562 ^ 2 + Int.natAbs ((562 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 314722 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (562 ^ 2 + Int.natAbs ((562 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 562 ^ 2 + Int.natAbs ((562 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 125665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (562 ^ 2 + Int.natAbs ((562 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 562 ^ 2 + Int.natAbs ((562 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 48161 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_563 (h3 : 3 < 563) : ∃ p : ℕ, IsLeastPrimeSumSq 563 p ∧ p < 563 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (563 ^ 2 + Int.natAbs ((563 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 563 ^ 2 + Int.natAbs ((563 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 315845 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (563 ^ 2 + Int.natAbs ((563 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 563 ^ 2 + Int.natAbs ((563 : ℤ) - (3 : ℤ)) ^ 2 = 389 * 1621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (563 ^ 2 + Int.natAbs ((563 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 563 ^ 2 + Int.natAbs ((563 : ℤ) - (5 : ℤ)) ^ 2 = 149 * 4217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (563 ^ 2 + Int.natAbs ((563 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 563 ^ 2 + Int.natAbs ((563 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 125221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (563 ^ 2 + Int.natAbs ((563 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 563 ^ 2 + Int.natAbs ((563 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 47821 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (563 ^ 2 + Int.natAbs ((563 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 563 ^ 2 + Int.natAbs ((563 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 21361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (563 ^ 2 + Int.natAbs ((563 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 563 ^ 2 + Int.natAbs ((563 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 123017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (563 ^ 2 + Int.natAbs ((563 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 563 ^ 2 + Int.natAbs ((563 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 122581 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (563 ^ 2 + Int.natAbs ((563 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 563 ^ 2 + Int.natAbs ((563 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 46813 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (563 ^ 2 + Int.natAbs ((563 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 563 ^ 2 + Int.natAbs ((563 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 120425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_564 (h3 : 3 < 564) : ∃ p : ℕ, IsLeastPrimeSumSq 564 p ∧ p < 564 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (564 ^ 2 + Int.natAbs ((564 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 564 ^ 2 + Int.natAbs ((564 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 316970 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (564 ^ 2 + Int.natAbs ((564 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 564 ^ 2 + Int.natAbs ((564 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 210939 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_565 (h3 : 3 < 565) : ∃ p : ℕ, IsLeastPrimeSumSq 565 p ∧ p < 565 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (565 ^ 2 + Int.natAbs ((565 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 565 ^ 2 + Int.natAbs ((565 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 318097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (565 ^ 2 + Int.natAbs ((565 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 565 ^ 2 + Int.natAbs ((565 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 37357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (565 ^ 2 + Int.natAbs ((565 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 565 ^ 2 + Int.natAbs ((565 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 126565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_566 (h3 : 3 < 566) : ∃ p : ℕ, IsLeastPrimeSumSq 566 p ∧ p < 566 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (566 ^ 2 + Int.natAbs ((566 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 566 ^ 2 + Int.natAbs ((566 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 319226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (566 ^ 2 + Int.natAbs ((566 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 566 ^ 2 + Int.natAbs ((566 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 127465 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (566 ^ 2 + Int.natAbs ((566 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 566 ^ 2 + Int.natAbs ((566 : ℤ) - (5 : ℤ)) ^ 2 = 313 * 2029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (566 ^ 2 + Int.natAbs ((566 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 566 ^ 2 + Int.natAbs ((566 : ℤ) - (7 : ℤ)) ^ 2 = 73 * 8669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (566 ^ 2 + Int.natAbs ((566 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 566 ^ 2 + Int.natAbs ((566 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 48337 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (566 ^ 2 + Int.natAbs ((566 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 566 ^ 2 + Int.natAbs ((566 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 125233 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_567 (h3 : 3 < 567) : ∃ p : ℕ, IsLeastPrimeSumSq 567 p ∧ p < 567 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (567 ^ 2 + Int.natAbs ((567 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 567 ^ 2 + Int.natAbs ((567 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 320357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (567 ^ 2 + Int.natAbs ((567 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 567 ^ 2 + Int.natAbs ((567 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 213195 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (567 ^ 2 + Int.natAbs ((567 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 567 ^ 2 + Int.natAbs ((567 : ℤ) - (5 : ℤ)) ^ 2 = 29 * 21977 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (567 ^ 2 + Int.natAbs ((567 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 567 ^ 2 + Int.natAbs ((567 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 90727 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (567 ^ 2 + Int.natAbs ((567 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 567 ^ 2 + Int.natAbs ((567 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 126125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (567 ^ 2 + Int.natAbs ((567 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 567 ^ 2 + Int.natAbs ((567 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 125681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_568 (h3 : 3 < 568) : ∃ p : ℕ, IsLeastPrimeSumSq 568 p ∧ p < 568 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (568 ^ 2 + Int.natAbs ((568 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 568 ^ 2 + Int.natAbs ((568 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 321490 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (568 ^ 2 + Int.natAbs ((568 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 568 ^ 2 + Int.natAbs ((568 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 49373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (568 ^ 2 + Int.natAbs ((568 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 568 ^ 2 + Int.natAbs ((568 : ℤ) - (5 : ℤ)) ^ 2 = 277 * 2309 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (568 ^ 2 + Int.natAbs ((568 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 568 ^ 2 + Int.natAbs ((568 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 127469 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (568 ^ 2 + Int.natAbs ((568 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 568 ^ 2 + Int.natAbs ((568 : ℤ) - (11 : ℤ)) ^ 2 = 53 * 11941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (568 ^ 2 + Int.natAbs ((568 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 568 ^ 2 + Int.natAbs ((568 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 37097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (568 ^ 2 + Int.natAbs ((568 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 568 ^ 2 + Int.natAbs ((568 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 125245 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (568 ^ 2 + Int.natAbs ((568 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 568 ^ 2 + Int.natAbs ((568 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 124805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (568 ^ 2 + Int.natAbs ((568 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 568 ^ 2 + Int.natAbs ((568 : ℤ) - (23 : ℤ)) ^ 2 = 277 * 2237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (568 ^ 2 + Int.natAbs ((568 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 568 ^ 2 + Int.natAbs ((568 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 122629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_569 (h3 : 3 < 569) : ∃ p : ℕ, IsLeastPrimeSumSq 569 p ∧ p < 569 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (569 ^ 2 + Int.natAbs ((569 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 569 ^ 2 + Int.natAbs ((569 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 322625 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_570 (h3 : 3 < 570) : ∃ p : ℕ, IsLeastPrimeSumSq 570 p ∧ p < 570 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (570 ^ 2 + Int.natAbs ((570 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 570 ^ 2 + Int.natAbs ((570 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 323762 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (570 ^ 2 + Int.natAbs ((570 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 570 ^ 2 + Int.natAbs ((570 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 215463 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (570 ^ 2 + Int.natAbs ((570 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 570 ^ 2 + Int.natAbs ((570 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 128825 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (570 ^ 2 + Int.natAbs ((570 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 570 ^ 2 + Int.natAbs ((570 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 37757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (570 ^ 2 + Int.natAbs ((570 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 570 ^ 2 + Int.natAbs ((570 : ℤ) - (11 : ℤ)) ^ 2 = 17 * 37493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_571 (h3 : 3 < 571) : ∃ p : ℕ, IsLeastPrimeSumSq 571 p ∧ p < 571 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (571 ^ 2 + Int.natAbs ((571 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 571 ^ 2 + Int.natAbs ((571 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 324901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (571 ^ 2 + Int.natAbs ((571 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 571 ^ 2 + Int.natAbs ((571 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 129733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_572 (h3 : 3 < 572) : ∃ p : ℕ, IsLeastPrimeSumSq 572 p ∧ p < 572 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (572 ^ 2 + Int.natAbs ((572 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 572 ^ 2 + Int.natAbs ((572 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 326042 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (572 ^ 2 + Int.natAbs ((572 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 572 ^ 2 + Int.natAbs ((572 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 130189 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (572 ^ 2 + Int.natAbs ((572 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 572 ^ 2 + Int.natAbs ((572 : ℤ) - (5 : ℤ)) ^ 2 = 193 * 3361 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (572 ^ 2 + Int.natAbs ((572 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 572 ^ 2 + Int.natAbs ((572 : ℤ) - (7 : ℤ)) ^ 2 = 373 * 1733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (572 ^ 2 + Int.natAbs ((572 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 572 ^ 2 + Int.natAbs ((572 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 128381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (572 ^ 2 + Int.natAbs ((572 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 572 ^ 2 + Int.natAbs ((572 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 127933 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (572 ^ 2 + Int.natAbs ((572 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 572 ^ 2 + Int.natAbs ((572 : ℤ) - (17 : ℤ)) ^ 2 = 797 * 797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_573 (h3 : 3 < 573) : ∃ p : ℕ, IsLeastPrimeSumSq 573 p ∧ p < 573 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (573 ^ 2 + Int.natAbs ((573 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 573 ^ 2 + Int.natAbs ((573 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 327185 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (573 ^ 2 + Int.natAbs ((573 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 573 ^ 2 + Int.natAbs ((573 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 217743 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_574 (h3 : 3 < 574) : ∃ p : ℕ, IsLeastPrimeSumSq 574 p ∧ p < 574 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (574 ^ 2 + Int.natAbs ((574 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 574 ^ 2 + Int.natAbs ((574 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 328330 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_575 (h3 : 3 < 575) : ∃ p : ℕ, IsLeastPrimeSumSq 575 p ∧ p < 575 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (575 ^ 2 + Int.natAbs ((575 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 575 ^ 2 + Int.natAbs ((575 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 329477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_576 (h3 : 3 < 576) : ∃ p : ℕ, IsLeastPrimeSumSq 576 p ∧ p < 576 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (576 ^ 2 + Int.natAbs ((576 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 576 ^ 2 + Int.natAbs ((576 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 330626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (576 ^ 2 + Int.natAbs ((576 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 576 ^ 2 + Int.natAbs ((576 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 220035 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (576 ^ 2 + Int.natAbs ((576 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 576 ^ 2 + Int.natAbs ((576 : ℤ) - (5 : ℤ)) ^ 2 = 557 * 1181 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (576 ^ 2 + Int.natAbs ((576 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 576 ^ 2 + Int.natAbs ((576 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 38561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (576 ^ 2 + Int.natAbs ((576 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 576 ^ 2 + Int.natAbs ((576 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 50077 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (576 ^ 2 + Int.natAbs ((576 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 576 ^ 2 + Int.natAbs ((576 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 129749 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_577 (h3 : 3 < 577) : ∃ p : ℕ, IsLeastPrimeSumSq 577 p ∧ p < 577 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 331777 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 132481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (5 : ℤ)) ^ 2 = 89 * 7417 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (7 : ℤ)) ^ 2 = 397 * 1657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 130657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 130205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 49733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 49561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 127969 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (29 : ℤ)) ^ 2 = 17 * 37249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 126209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (37 : ℤ)) ^ 2 = 17 * 36737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 124045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (577 ^ 2 + Int.natAbs ((577 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 577 ^ 2 + Int.natAbs ((577 : ℤ) - (43 : ℤ)) ^ 2 = 5 * 123617 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_578 (h3 : 3 < 578) : ∃ p : ℕ, IsLeastPrimeSumSq 578 p ∧ p < 578 := by
  refine ⟨53, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 332930 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 22921 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (5 : ℤ)) ^ 2 = 97 * 6829 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 132025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (11 : ℤ)) ^ 2 = 281 * 2333 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (13 : ℤ)) ^ 2 = 37 * 17657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 129761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 129313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 49393 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 127097 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (31 : ℤ)) ^ 2 = 673 * 941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 125353 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (41 : ℤ)) ^ 2 = 13 * 47881 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (43 : ℤ)) ^ 2 = 61 * 10169 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (578 ^ 2 + Int.natAbs ((578 : ℤ) - (47 : ℤ)) ^ 2) := by
      rw [show 578 ^ 2 + Int.natAbs ((578 : ℤ) - (47 : ℤ)) ^ 2 = 5 * 123209 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_579 (h3 : 3 < 579) : ∃ p : ℕ, IsLeastPrimeSumSq 579 p ∧ p < 579 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (579 ^ 2 + Int.natAbs ((579 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 579 ^ 2 + Int.natAbs ((579 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 334085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (579 ^ 2 + Int.natAbs ((579 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 579 ^ 2 + Int.natAbs ((579 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 222339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (579 ^ 2 + Int.natAbs ((579 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 579 ^ 2 + Int.natAbs ((579 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 39101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (579 ^ 2 + Int.natAbs ((579 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 579 ^ 2 + Int.natAbs ((579 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 132485 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (579 ^ 2 + Int.natAbs ((579 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 579 ^ 2 + Int.natAbs ((579 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 131573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_580 (h3 : 3 < 580) : ∃ p : ℕ, IsLeastPrimeSumSq 580 p ∧ p < 580 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (580 ^ 2 + Int.natAbs ((580 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 580 ^ 2 + Int.natAbs ((580 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 335242 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_581 (h3 : 3 < 581) : ∃ p : ℕ, IsLeastPrimeSumSq 581 p ∧ p < 581 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (581 ^ 2 + Int.natAbs ((581 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 581 ^ 2 + Int.natAbs ((581 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 336401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (581 ^ 2 + Int.natAbs ((581 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 581 ^ 2 + Int.natAbs ((581 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 134329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (581 ^ 2 + Int.natAbs ((581 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 581 ^ 2 + Int.natAbs ((581 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 12629 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (581 ^ 2 + Int.natAbs ((581 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 581 ^ 2 + Int.natAbs ((581 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 95291 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (581 ^ 2 + Int.natAbs ((581 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 581 ^ 2 + Int.natAbs ((581 : ℤ) - (11 : ℤ)) ^ 2 = 773 * 857 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (581 ^ 2 + Int.natAbs ((581 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 581 ^ 2 + Int.natAbs ((581 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 132037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_582 (h3 : 3 < 582) : ∃ p : ℕ, IsLeastPrimeSumSq 582 p ∧ p < 582 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (582 ^ 2 + Int.natAbs ((582 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 582 ^ 2 + Int.natAbs ((582 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 337562 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (582 ^ 2 + Int.natAbs ((582 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 582 ^ 2 + Int.natAbs ((582 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 224655 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (582 ^ 2 + Int.natAbs ((582 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 582 ^ 2 + Int.natAbs ((582 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 39509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (582 ^ 2 + Int.natAbs ((582 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 582 ^ 2 + Int.natAbs ((582 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 23081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (582 ^ 2 + Int.natAbs ((582 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 582 ^ 2 + Int.natAbs ((582 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 132953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (582 ^ 2 + Int.natAbs ((582 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 582 ^ 2 + Int.natAbs ((582 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 132497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (582 ^ 2 + Int.natAbs ((582 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 582 ^ 2 + Int.natAbs ((582 : ℤ) - (17 : ℤ)) ^ 2 = 73 * 9013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_583 (h3 : 3 < 583) : ∃ p : ℕ, IsLeastPrimeSumSq 583 p ∧ p < 583 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (583 ^ 2 + Int.natAbs ((583 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 583 ^ 2 + Int.natAbs ((583 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 338725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_584 (h3 : 3 < 584) : ∃ p : ℕ, IsLeastPrimeSumSq 584 p ∧ p < 584 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (584 ^ 2 + Int.natAbs ((584 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 584 ^ 2 + Int.natAbs ((584 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 339890 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (584 ^ 2 + Int.natAbs ((584 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 584 ^ 2 + Int.natAbs ((584 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 18341 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_585 (h3 : 3 < 585) : ∃ p : ℕ, IsLeastPrimeSumSq 585 p ∧ p < 585 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (585 ^ 2 + Int.natAbs ((585 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 585 ^ 2 + Int.natAbs ((585 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 341057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (585 ^ 2 + Int.natAbs ((585 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 585 ^ 2 + Int.natAbs ((585 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 226983 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (585 ^ 2 + Int.natAbs ((585 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 585 ^ 2 + Int.natAbs ((585 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 135725 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (585 ^ 2 + Int.natAbs ((585 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 585 ^ 2 + Int.natAbs ((585 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 23321 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_586 (h3 : 3 < 586) : ∃ p : ℕ, IsLeastPrimeSumSq 586 p ∧ p < 586 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (586 ^ 2 + Int.natAbs ((586 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 586 ^ 2 + Int.natAbs ((586 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 342226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (586 ^ 2 + Int.natAbs ((586 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 586 ^ 2 + Int.natAbs ((586 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 136657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (586 ^ 2 + Int.natAbs ((586 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 586 ^ 2 + Int.natAbs ((586 : ℤ) - (5 : ℤ)) ^ 2 = 733 * 929 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_587 (h3 : 3 < 587) : ∃ p : ℕ, IsLeastPrimeSumSq 587 p ∧ p < 587 := by
  refine ⟨37, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (587 ^ 2 + Int.natAbs ((587 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 587 ^ 2 + Int.natAbs ((587 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 343397 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (587 ^ 2 + Int.natAbs ((587 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 587 ^ 2 + Int.natAbs ((587 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 137125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (587 ^ 2 + Int.natAbs ((587 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 587 ^ 2 + Int.natAbs ((587 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 52561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (587 ^ 2 + Int.natAbs ((587 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 587 ^ 2 + Int.natAbs ((587 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 40057 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (587 ^ 2 + Int.natAbs ((587 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 587 ^ 2 + Int.natAbs ((587 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 135269 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (587 ^ 2 + Int.natAbs ((587 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 587 ^ 2 + Int.natAbs ((587 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 134809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (587 ^ 2 + Int.natAbs ((587 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 587 ^ 2 + Int.natAbs ((587 : ℤ) - (17 : ℤ)) ^ 2 = 389 * 1721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (587 ^ 2 + Int.natAbs ((587 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 587 ^ 2 + Int.natAbs ((587 : ℤ) - (19 : ℤ)) ^ 2 = 41 * 16273 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (587 ^ 2 + Int.natAbs ((587 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 587 ^ 2 + Int.natAbs ((587 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 132533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (587 ^ 2 + Int.natAbs ((587 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 587 ^ 2 + Int.natAbs ((587 : ℤ) - (29 : ℤ)) ^ 2 = 61 * 10753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (587 ^ 2 + Int.natAbs ((587 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 587 ^ 2 + Int.natAbs ((587 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 130741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_588 (h3 : 3 < 588) : ∃ p : ℕ, IsLeastPrimeSumSq 588 p ∧ p < 588 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (588 ^ 2 + Int.natAbs ((588 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 588 ^ 2 + Int.natAbs ((588 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 344570 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (588 ^ 2 + Int.natAbs ((588 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 588 ^ 2 + Int.natAbs ((588 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 229323 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (588 ^ 2 + Int.natAbs ((588 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 588 ^ 2 + Int.natAbs ((588 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 52741 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (588 ^ 2 + Int.natAbs ((588 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 588 ^ 2 + Int.natAbs ((588 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 136661 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (588 ^ 2 + Int.natAbs ((588 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 588 ^ 2 + Int.natAbs ((588 : ℤ) - (11 : ℤ)) ^ 2 = 41 * 16553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (588 ^ 2 + Int.natAbs ((588 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 588 ^ 2 + Int.natAbs ((588 : ℤ) - (13 : ℤ)) ^ 2 = 137 * 4937 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (588 ^ 2 + Int.natAbs ((588 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 588 ^ 2 + Int.natAbs ((588 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 134357 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (588 ^ 2 + Int.natAbs ((588 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 588 ^ 2 + Int.natAbs ((588 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 133901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (588 ^ 2 + Int.natAbs ((588 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 588 ^ 2 + Int.natAbs ((588 : ℤ) - (23 : ℤ)) ^ 2 = 449 * 1481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (588 ^ 2 + Int.natAbs ((588 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 588 ^ 2 + Int.natAbs ((588 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 131645 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (588 ^ 2 + Int.natAbs ((588 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 588 ^ 2 + Int.natAbs ((588 : ℤ) - (31 : ℤ)) ^ 2 = 13 * 50461 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (588 ^ 2 + Int.natAbs ((588 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 588 ^ 2 + Int.natAbs ((588 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 129869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (588 ^ 2 + Int.natAbs ((588 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 588 ^ 2 + Int.natAbs ((588 : ℤ) - (41 : ℤ)) ^ 2 = 61 * 10573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_589 (h3 : 3 < 589) : ∃ p : ℕ, IsLeastPrimeSumSq 589 p ∧ p < 589 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (589 ^ 2 + Int.natAbs ((589 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 589 ^ 2 + Int.natAbs ((589 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 345745 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (589 ^ 2 + Int.natAbs ((589 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 589 ^ 2 + Int.natAbs ((589 : ℤ) - (3 : ℤ)) ^ 2 = 41 * 16837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_590 (h3 : 3 < 590) : ∃ p : ℕ, IsLeastPrimeSumSq 590 p ∧ p < 590 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (590 ^ 2 + Int.natAbs ((590 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 590 ^ 2 + Int.natAbs ((590 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 346922 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (590 ^ 2 + Int.natAbs ((590 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 590 ^ 2 + Int.natAbs ((590 : ℤ) - (3 : ℤ)) ^ 2 = 313 * 2213 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (590 ^ 2 + Int.natAbs ((590 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 590 ^ 2 + Int.natAbs ((590 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 138065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (590 ^ 2 + Int.natAbs ((590 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 590 ^ 2 + Int.natAbs ((590 : ℤ) - (7 : ℤ)) ^ 2 = 257 * 2677 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_591 (h3 : 3 < 591) : ∃ p : ℕ, IsLeastPrimeSumSq 591 p ∧ p < 591 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (591 ^ 2 + Int.natAbs ((591 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 591 ^ 2 + Int.natAbs ((591 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 348101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (591 ^ 2 + Int.natAbs ((591 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 591 ^ 2 + Int.natAbs ((591 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 231675 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (591 ^ 2 + Int.natAbs ((591 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 591 ^ 2 + Int.natAbs ((591 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 18721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (591 ^ 2 + Int.natAbs ((591 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 591 ^ 2 + Int.natAbs ((591 : ℤ) - (7 : ℤ)) ^ 2 = 61 * 11317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (591 ^ 2 + Int.natAbs ((591 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 591 ^ 2 + Int.natAbs ((591 : ℤ) - (11 : ℤ)) ^ 2 = 269 * 2549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (591 ^ 2 + Int.natAbs ((591 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 591 ^ 2 + Int.natAbs ((591 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 136673 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_592 (h3 : 3 < 592) : ∃ p : ℕ, IsLeastPrimeSumSq 592 p ∧ p < 592 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (592 ^ 2 + Int.natAbs ((592 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 592 ^ 2 + Int.natAbs ((592 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 349282 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (592 ^ 2 + Int.natAbs ((592 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 592 ^ 2 + Int.natAbs ((592 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 139477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (592 ^ 2 + Int.natAbs ((592 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 592 ^ 2 + Int.natAbs ((592 : ℤ) - (5 : ℤ)) ^ 2 = 73 * 9521 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_593 (h3 : 3 < 593) : ∃ p : ℕ, IsLeastPrimeSumSq 593 p ∧ p < 593 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (593 ^ 2 + Int.natAbs ((593 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 593 ^ 2 + Int.natAbs ((593 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 350465 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (593 ^ 2 + Int.natAbs ((593 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 593 ^ 2 + Int.natAbs ((593 : ℤ) - (3 : ℤ)) ^ 2 = 157 * 4457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (593 ^ 2 + Int.natAbs ((593 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 593 ^ 2 + Int.natAbs ((593 : ℤ) - (5 : ℤ)) ^ 2 = 181 * 3853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (593 ^ 2 + Int.natAbs ((593 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 593 ^ 2 + Int.natAbs ((593 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 139009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (593 ^ 2 + Int.natAbs ((593 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 593 ^ 2 + Int.natAbs ((593 : ℤ) - (11 : ℤ)) ^ 2 = 89 * 7757 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (593 ^ 2 + Int.natAbs ((593 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 593 ^ 2 + Int.natAbs ((593 : ℤ) - (13 : ℤ)) ^ 2 = 233 * 2953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (593 ^ 2 + Int.natAbs ((593 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 593 ^ 2 + Int.natAbs ((593 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 136685 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (593 ^ 2 + Int.natAbs ((593 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 593 ^ 2 + Int.natAbs ((593 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 136225 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (593 ^ 2 + Int.natAbs ((593 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 593 ^ 2 + Int.natAbs ((593 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 39797 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (593 ^ 2 + Int.natAbs ((593 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 593 ^ 2 + Int.natAbs ((593 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 133949 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (593 ^ 2 + Int.natAbs ((593 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 593 ^ 2 + Int.natAbs ((593 : ℤ) - (31 : ℤ)) ^ 2 = 29 * 23017 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (593 ^ 2 + Int.natAbs ((593 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 593 ^ 2 + Int.natAbs ((593 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 132157 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (593 ^ 2 + Int.natAbs ((593 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 593 ^ 2 + Int.natAbs ((593 : ℤ) - (41 : ℤ)) ^ 2 = 17 * 38609 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_594 (h3 : 3 < 594) : ∃ p : ℕ, IsLeastPrimeSumSq 594 p ∧ p < 594 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (594 ^ 2 + Int.natAbs ((594 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 594 ^ 2 + Int.natAbs ((594 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 351650 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (594 ^ 2 + Int.natAbs ((594 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 594 ^ 2 + Int.natAbs ((594 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 234039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_595 (h3 : 3 < 595) : ∃ p : ℕ, IsLeastPrimeSumSq 595 p ∧ p < 595 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (595 ^ 2 + Int.natAbs ((595 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 595 ^ 2 + Int.natAbs ((595 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 352837 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (595 ^ 2 + Int.natAbs ((595 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 595 ^ 2 + Int.natAbs ((595 : ℤ) - (3 : ℤ)) ^ 2 = 61 * 11549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (595 ^ 2 + Int.natAbs ((595 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 595 ^ 2 + Int.natAbs ((595 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 140425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (595 ^ 2 + Int.natAbs ((595 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 595 ^ 2 + Int.natAbs ((595 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 99967 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_596 (h3 : 3 < 596) : ∃ p : ℕ, IsLeastPrimeSumSq 596 p ∧ p < 596 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (596 ^ 2 + Int.natAbs ((596 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 596 ^ 2 + Int.natAbs ((596 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 354026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (596 ^ 2 + Int.natAbs ((596 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 596 ^ 2 + Int.natAbs ((596 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 141373 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (596 ^ 2 + Int.natAbs ((596 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 596 ^ 2 + Int.natAbs ((596 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 41441 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_597 (h3 : 3 < 597) : ∃ p : ℕ, IsLeastPrimeSumSq 597 p ∧ p < 597 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (597 ^ 2 + Int.natAbs ((597 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 597 ^ 2 + Int.natAbs ((597 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 355217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (597 ^ 2 + Int.natAbs ((597 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 597 ^ 2 + Int.natAbs ((597 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 236415 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (597 ^ 2 + Int.natAbs ((597 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 597 ^ 2 + Int.natAbs ((597 : ℤ) - (5 : ℤ)) ^ 2 = 709 * 997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (597 ^ 2 + Int.natAbs ((597 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 597 ^ 2 + Int.natAbs ((597 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 54193 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (597 ^ 2 + Int.natAbs ((597 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 597 ^ 2 + Int.natAbs ((597 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 139961 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (597 ^ 2 + Int.natAbs ((597 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 597 ^ 2 + Int.natAbs ((597 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 139493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (597 ^ 2 + Int.natAbs ((597 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 597 ^ 2 + Int.natAbs ((597 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 53293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_598 (h3 : 3 < 598) : ∃ p : ℕ, IsLeastPrimeSumSq 598 p ∧ p < 598 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (598 ^ 2 + Int.natAbs ((598 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 598 ^ 2 + Int.natAbs ((598 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 356410 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_599 (h3 : 3 < 599) : ∃ p : ℕ, IsLeastPrimeSumSq 599 p ∧ p < 599 := by
  refine ⟨29, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (599 ^ 2 + Int.natAbs ((599 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 599 ^ 2 + Int.natAbs ((599 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 357605 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (599 ^ 2 + Int.natAbs ((599 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 599 ^ 2 + Int.natAbs ((599 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 42001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (599 ^ 2 + Int.natAbs ((599 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 599 ^ 2 + Int.natAbs ((599 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 41861 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (599 ^ 2 + Int.natAbs ((599 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 599 ^ 2 + Int.natAbs ((599 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 141853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (599 ^ 2 + Int.natAbs ((599 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 599 ^ 2 + Int.natAbs ((599 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 140909 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (599 ^ 2 + Int.natAbs ((599 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 599 ^ 2 + Int.natAbs ((599 : ℤ) - (13 : ℤ)) ^ 2 = 53 * 13249 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (599 ^ 2 + Int.natAbs ((599 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 599 ^ 2 + Int.natAbs ((599 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 139505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (599 ^ 2 + Int.natAbs ((599 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 599 ^ 2 + Int.natAbs ((599 : ℤ) - (19 : ℤ)) ^ 2 = 13 * 53477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (599 ^ 2 + Int.natAbs ((599 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 599 ^ 2 + Int.natAbs ((599 : ℤ) - (23 : ℤ)) ^ 2 = 29 * 23813 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_600 (h3 : 3 < 600) : ∃ p : ℕ, IsLeastPrimeSumSq 600 p ∧ p < 600 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (600 ^ 2 + Int.natAbs ((600 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 600 ^ 2 + Int.natAbs ((600 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 358802 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (600 ^ 2 + Int.natAbs ((600 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 600 ^ 2 + Int.natAbs ((600 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 238803 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (600 ^ 2 + Int.natAbs ((600 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 600 ^ 2 + Int.natAbs ((600 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 142805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_601 (h3 : 3 < 601) : ∃ p : ℕ, IsLeastPrimeSumSq 601 p ∧ p < 601 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (601 ^ 2 + Int.natAbs ((601 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 601 ^ 2 + Int.natAbs ((601 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 360001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (601 ^ 2 + Int.natAbs ((601 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 601 ^ 2 + Int.natAbs ((601 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 143761 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (601 ^ 2 + Int.natAbs ((601 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 601 ^ 2 + Int.natAbs ((601 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 55109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_602 (h3 : 3 < 602) : ∃ p : ℕ, IsLeastPrimeSumSq 602 p ∧ p < 602 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (602 ^ 2 + Int.natAbs ((602 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 602 ^ 2 + Int.natAbs ((602 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 361202 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (602 ^ 2 + Int.natAbs ((602 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 602 ^ 2 + Int.natAbs ((602 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 144241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_603 (h3 : 3 < 603) : ∃ p : ℕ, IsLeastPrimeSumSq 603 p ∧ p < 603 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (603 ^ 2 + Int.natAbs ((603 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 603 ^ 2 + Int.natAbs ((603 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 362405 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (603 ^ 2 + Int.natAbs ((603 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 603 ^ 2 + Int.natAbs ((603 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 241203 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_604 (h3 : 3 < 604) : ∃ p : ℕ, IsLeastPrimeSumSq 604 p ∧ p < 604 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (604 ^ 2 + Int.natAbs ((604 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 604 ^ 2 + Int.natAbs ((604 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 363610 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (604 ^ 2 + Int.natAbs ((604 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 604 ^ 2 + Int.natAbs ((604 : ℤ) - (3 : ℤ)) ^ 2 = 277 * 2621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_605 (h3 : 3 < 605) : ∃ p : ℕ, IsLeastPrimeSumSq 605 p ∧ p < 605 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (605 ^ 2 + Int.natAbs ((605 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 605 ^ 2 + Int.natAbs ((605 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 364817 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (605 ^ 2 + Int.natAbs ((605 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 605 ^ 2 + Int.natAbs ((605 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 56033 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (605 ^ 2 + Int.natAbs ((605 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 605 ^ 2 + Int.natAbs ((605 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 145205 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (605 ^ 2 + Int.natAbs ((605 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 605 ^ 2 + Int.natAbs ((605 : ℤ) - (7 : ℤ)) ^ 2 = 769 * 941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (605 ^ 2 + Int.natAbs ((605 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 605 ^ 2 + Int.natAbs ((605 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 65351 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (605 ^ 2 + Int.natAbs ((605 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 605 ^ 2 + Int.natAbs ((605 : ℤ) - (13 : ℤ)) ^ 2 = 197 * 3637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (605 ^ 2 + Int.natAbs ((605 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 605 ^ 2 + Int.natAbs ((605 : ℤ) - (17 : ℤ)) ^ 2 = 37 * 19237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_606 (h3 : 3 < 606) : ∃ p : ℕ, IsLeastPrimeSumSq 606 p ∧ p < 606 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (606 ^ 2 + Int.natAbs ((606 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 606 ^ 2 + Int.natAbs ((606 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 366026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (606 ^ 2 + Int.natAbs ((606 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 606 ^ 2 + Int.natAbs ((606 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 243615 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_607 (h3 : 3 < 607) : ∃ p : ℕ, IsLeastPrimeSumSq 607 p ∧ p < 607 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (607 ^ 2 + Int.natAbs ((607 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 607 ^ 2 + Int.natAbs ((607 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 367237 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (607 ^ 2 + Int.natAbs ((607 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 607 ^ 2 + Int.natAbs ((607 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 146653 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_608 (h3 : 3 < 608) : ∃ p : ℕ, IsLeastPrimeSumSq 608 p ∧ p < 608 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (608 ^ 2 + Int.natAbs ((608 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 608 ^ 2 + Int.natAbs ((608 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 368450 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_609 (h3 : 3 < 609) : ∃ p : ℕ, IsLeastPrimeSumSq 609 p ∧ p < 609 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (609 ^ 2 + Int.natAbs ((609 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 609 ^ 2 + Int.natAbs ((609 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 369665 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (609 ^ 2 + Int.natAbs ((609 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 609 ^ 2 + Int.natAbs ((609 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 246039 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_610 (h3 : 3 < 610) : ∃ p : ℕ, IsLeastPrimeSumSq 610 p ∧ p < 610 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (610 ^ 2 + Int.natAbs ((610 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 610 ^ 2 + Int.natAbs ((610 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 370882 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_611 (h3 : 3 < 611) : ∃ p : ℕ, IsLeastPrimeSumSq 611 p ∧ p < 611 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (611 ^ 2 + Int.natAbs ((611 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 611 ^ 2 + Int.natAbs ((611 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 372101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (611 ^ 2 + Int.natAbs ((611 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 611 ^ 2 + Int.natAbs ((611 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 148597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (611 ^ 2 + Int.natAbs ((611 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 611 ^ 2 + Int.natAbs ((611 : ℤ) - (5 : ℤ)) ^ 2 = 269 * 2753 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (611 ^ 2 + Int.natAbs ((611 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 611 ^ 2 + Int.natAbs ((611 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 25453 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_612 (h3 : 3 < 612) : ∃ p : ℕ, IsLeastPrimeSumSq 612 p ∧ p < 612 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (612 ^ 2 + Int.natAbs ((612 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 612 ^ 2 + Int.natAbs ((612 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 373322 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (612 ^ 2 + Int.natAbs ((612 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 612 ^ 2 + Int.natAbs ((612 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 248475 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_613 (h3 : 3 < 613) : ∃ p : ℕ, IsLeastPrimeSumSq 613 p ∧ p < 613 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (613 ^ 2 + Int.natAbs ((613 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 613 ^ 2 + Int.natAbs ((613 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 374545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_614 (h3 : 3 < 614) : ∃ p : ℕ, IsLeastPrimeSumSq 614 p ∧ p < 614 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (614 ^ 2 + Int.natAbs ((614 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 614 ^ 2 + Int.natAbs ((614 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 375770 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (614 ^ 2 + Int.natAbs ((614 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 614 ^ 2 + Int.natAbs ((614 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 25873 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (614 ^ 2 + Int.natAbs ((614 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 614 ^ 2 + Int.natAbs ((614 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 57529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (614 ^ 2 + Int.natAbs ((614 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 614 ^ 2 + Int.natAbs ((614 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 149089 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (614 ^ 2 + Int.natAbs ((614 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 614 ^ 2 + Int.natAbs ((614 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 148121 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_615 (h3 : 3 < 615) : ∃ p : ℕ, IsLeastPrimeSumSq 615 p ∧ p < 615 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (615 ^ 2 + Int.natAbs ((615 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 615 ^ 2 + Int.natAbs ((615 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 376997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (615 ^ 2 + Int.natAbs ((615 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 615 ^ 2 + Int.natAbs ((615 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 250923 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (615 ^ 2 + Int.natAbs ((615 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 615 ^ 2 + Int.natAbs ((615 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 150065 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_616 (h3 : 3 < 616) : ∃ p : ℕ, IsLeastPrimeSumSq 616 p ∧ p < 616 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (616 ^ 2 + Int.natAbs ((616 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 616 ^ 2 + Int.natAbs ((616 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 378226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (616 ^ 2 + Int.natAbs ((616 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 616 ^ 2 + Int.natAbs ((616 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 151045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (616 ^ 2 + Int.natAbs ((616 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 616 ^ 2 + Int.natAbs ((616 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 44281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (616 ^ 2 + Int.natAbs ((616 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 616 ^ 2 + Int.natAbs ((616 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 107191 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (616 ^ 2 + Int.natAbs ((616 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 616 ^ 2 + Int.natAbs ((616 : ℤ) - (11 : ℤ)) ^ 2 = 11 * 67771 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (616 ^ 2 + Int.natAbs ((616 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 616 ^ 2 + Int.natAbs ((616 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 148613 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (616 ^ 2 + Int.natAbs ((616 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 616 ^ 2 + Int.natAbs ((616 : ℤ) - (17 : ℤ)) ^ 2 = 13 * 56789 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (616 ^ 2 + Int.natAbs ((616 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 616 ^ 2 + Int.natAbs ((616 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 147173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (616 ^ 2 + Int.natAbs ((616 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 616 ^ 2 + Int.natAbs ((616 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 146221 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (616 ^ 2 + Int.natAbs ((616 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 616 ^ 2 + Int.natAbs ((616 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 144805 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (616 ^ 2 + Int.natAbs ((616 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 616 ^ 2 + Int.natAbs ((616 : ℤ) - (31 : ℤ)) ^ 2 = 593 * 1217 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (616 ^ 2 + Int.natAbs ((616 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 616 ^ 2 + Int.natAbs ((616 : ℤ) - (37 : ℤ)) ^ 2 = 17 * 42041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_617 (h3 : 3 < 617) : ∃ p : ℕ, IsLeastPrimeSumSq 617 p ∧ p < 617 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (617 ^ 2 + Int.natAbs ((617 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 617 ^ 2 + Int.natAbs ((617 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 379457 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (617 ^ 2 + Int.natAbs ((617 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 617 ^ 2 + Int.natAbs ((617 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 151537 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_618 (h3 : 3 < 618) : ∃ p : ℕ, IsLeastPrimeSumSq 618 p ∧ p < 618 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (618 ^ 2 + Int.natAbs ((618 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 618 ^ 2 + Int.natAbs ((618 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 380690 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (618 ^ 2 + Int.natAbs ((618 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 618 ^ 2 + Int.natAbs ((618 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 253383 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_619 (h3 : 3 < 619) : ∃ p : ℕ, IsLeastPrimeSumSq 619 p ∧ p < 619 := by
  refine ⟨19, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (619 ^ 2 + Int.natAbs ((619 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 619 ^ 2 + Int.natAbs ((619 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 381925 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (619 ^ 2 + Int.natAbs ((619 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 619 ^ 2 + Int.natAbs ((619 : ℤ) - (3 : ℤ)) ^ 2 = 53 * 14389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (619 ^ 2 + Int.natAbs ((619 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 619 ^ 2 + Int.natAbs ((619 : ℤ) - (5 : ℤ)) ^ 2 = 449 * 1693 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (619 ^ 2 + Int.natAbs ((619 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 619 ^ 2 + Int.natAbs ((619 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 151541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (619 ^ 2 + Int.natAbs ((619 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 619 ^ 2 + Int.natAbs ((619 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 150565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (619 ^ 2 + Int.natAbs ((619 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 619 ^ 2 + Int.natAbs ((619 : ℤ) - (13 : ℤ)) ^ 2 = 17 * 44141 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (619 ^ 2 + Int.natAbs ((619 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 619 ^ 2 + Int.natAbs ((619 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 149113 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_620 (h3 : 3 < 620) : ∃ p : ℕ, IsLeastPrimeSumSq 620 p ∧ p < 620 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (620 ^ 2 + Int.natAbs ((620 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 620 ^ 2 + Int.natAbs ((620 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 383162 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (620 ^ 2 + Int.natAbs ((620 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 620 ^ 2 + Int.natAbs ((620 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 58853 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (620 ^ 2 + Int.natAbs ((620 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 620 ^ 2 + Int.natAbs ((620 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 152525 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_621 (h3 : 3 < 621) : ∃ p : ℕ, IsLeastPrimeSumSq 621 p ∧ p < 621 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (621 ^ 2 + Int.natAbs ((621 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 621 ^ 2 + Int.natAbs ((621 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 384401 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (621 ^ 2 + Int.natAbs ((621 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 621 ^ 2 + Int.natAbs ((621 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 255855 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_622 (h3 : 3 < 622) : ∃ p : ℕ, IsLeastPrimeSumSq 622 p ∧ p < 622 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (622 ^ 2 + Int.natAbs ((622 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 622 ^ 2 + Int.natAbs ((622 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 385642 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (622 ^ 2 + Int.natAbs ((622 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 622 ^ 2 + Int.natAbs ((622 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 154009 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (622 ^ 2 + Int.natAbs ((622 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 622 ^ 2 + Int.natAbs ((622 : ℤ) - (5 : ℤ)) ^ 2 = 157 * 4889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_623 (h3 : 3 < 623) : ∃ p : ℕ, IsLeastPrimeSumSq 623 p ∧ p < 623 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (623 ^ 2 + Int.natAbs ((623 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 623 ^ 2 + Int.natAbs ((623 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 386885 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (623 ^ 2 + Int.natAbs ((623 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 623 ^ 2 + Int.natAbs ((623 : ℤ) - (3 : ℤ)) ^ 2 = 317 * 2437 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_624 (h3 : 3 < 624) : ∃ p : ℕ, IsLeastPrimeSumSq 624 p ∧ p < 624 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (624 ^ 2 + Int.natAbs ((624 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 624 ^ 2 + Int.natAbs ((624 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 388130 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (624 ^ 2 + Int.natAbs ((624 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 624 ^ 2 + Int.natAbs ((624 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 258339 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_625 (h3 : 3 < 625) : ∃ p : ℕ, IsLeastPrimeSumSq 625 p ∧ p < 625 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (625 ^ 2 + Int.natAbs ((625 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 625 ^ 2 + Int.natAbs ((625 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 389377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (625 ^ 2 + Int.natAbs ((625 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 625 ^ 2 + Int.natAbs ((625 : ℤ) - (3 : ℤ)) ^ 2 = 409 * 1901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (625 ^ 2 + Int.natAbs ((625 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 625 ^ 2 + Int.natAbs ((625 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 155005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (625 ^ 2 + Int.natAbs ((625 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 625 ^ 2 + Int.natAbs ((625 : ℤ) - (7 : ℤ)) ^ 2 = 101 * 7649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (625 ^ 2 + Int.natAbs ((625 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 625 ^ 2 + Int.natAbs ((625 : ℤ) - (11 : ℤ)) ^ 2 = 181 * 4241 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_626 (h3 : 3 < 626) : ∃ p : ℕ, IsLeastPrimeSumSq 626 p ∧ p < 626 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (626 ^ 2 + Int.natAbs ((626 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 626 ^ 2 + Int.natAbs ((626 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 390626 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (626 ^ 2 + Int.natAbs ((626 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 626 ^ 2 + Int.natAbs ((626 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 156001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (626 ^ 2 + Int.natAbs ((626 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 626 ^ 2 + Int.natAbs ((626 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 59809 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_627 (h3 : 3 < 627) : ∃ p : ℕ, IsLeastPrimeSumSq 627 p ∧ p < 627 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (627 ^ 2 + Int.natAbs ((627 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 627 ^ 2 + Int.natAbs ((627 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 391877 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (627 ^ 2 + Int.natAbs ((627 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 627 ^ 2 + Int.natAbs ((627 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 260835 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (627 ^ 2 + Int.natAbs ((627 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 627 ^ 2 + Int.natAbs ((627 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 60001 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (627 ^ 2 + Int.natAbs ((627 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 627 ^ 2 + Int.natAbs ((627 : ℤ) - (7 : ℤ)) ^ 2 = 17 * 45737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (627 ^ 2 + Int.natAbs ((627 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 627 ^ 2 + Int.natAbs ((627 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 154517 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (627 ^ 2 + Int.natAbs ((627 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 627 ^ 2 + Int.natAbs ((627 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 154025 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_628 (h3 : 3 < 628) : ∃ p : ℕ, IsLeastPrimeSumSq 628 p ∧ p < 628 := by
  refine ⟨41, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (628 ^ 2 + Int.natAbs ((628 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 628 ^ 2 + Int.natAbs ((628 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 393130 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (628 ^ 2 + Int.natAbs ((628 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 628 ^ 2 + Int.natAbs ((628 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 46177 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (628 ^ 2 + Int.natAbs ((628 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 628 ^ 2 + Int.natAbs ((628 : ℤ) - (5 : ℤ)) ^ 2 = 37 * 21149 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (628 ^ 2 + Int.natAbs ((628 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 628 ^ 2 + Int.natAbs ((628 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 156005 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (628 ^ 2 + Int.natAbs ((628 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 628 ^ 2 + Int.natAbs ((628 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 59621 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (628 ^ 2 + Int.natAbs ((628 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 628 ^ 2 + Int.natAbs ((628 : ℤ) - (13 : ℤ)) ^ 2 = 89 * 8681 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (628 ^ 2 + Int.natAbs ((628 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 628 ^ 2 + Int.natAbs ((628 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 153541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (628 ^ 2 + Int.natAbs ((628 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 628 ^ 2 + Int.natAbs ((628 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 153053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (628 ^ 2 + Int.natAbs ((628 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 628 ^ 2 + Int.natAbs ((628 : ℤ) - (23 : ℤ)) ^ 2 = 13 * 58493 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (628 ^ 2 + Int.natAbs ((628 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 628 ^ 2 + Int.natAbs ((628 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 150637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (628 ^ 2 + Int.natAbs ((628 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 628 ^ 2 + Int.natAbs ((628 : ℤ) - (31 : ℤ)) ^ 2 = 677 * 1109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (628 ^ 2 + Int.natAbs ((628 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 628 ^ 2 + Int.natAbs ((628 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 148733 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_629 (h3 : 3 < 629) : ∃ p : ℕ, IsLeastPrimeSumSq 629 p ∧ p < 629 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (629 ^ 2 + Int.natAbs ((629 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 629 ^ 2 + Int.natAbs ((629 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 394385 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_630 (h3 : 3 < 630) : ∃ p : ℕ, IsLeastPrimeSumSq 630 p ∧ p < 630 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (630 ^ 2 + Int.natAbs ((630 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 630 ^ 2 + Int.natAbs ((630 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 395642 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (630 ^ 2 + Int.natAbs ((630 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 630 ^ 2 + Int.natAbs ((630 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 263343 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (630 ^ 2 + Int.natAbs ((630 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 630 ^ 2 + Int.natAbs ((630 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 157505 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (630 ^ 2 + Int.natAbs ((630 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 630 ^ 2 + Int.natAbs ((630 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 112147 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_631 (h3 : 3 < 631) : ∃ p : ℕ, IsLeastPrimeSumSq 631 p ∧ p < 631 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (631 ^ 2 + Int.natAbs ((631 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 631 ^ 2 + Int.natAbs ((631 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 396901 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (631 ^ 2 + Int.natAbs ((631 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 631 ^ 2 + Int.natAbs ((631 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 158509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (631 ^ 2 + Int.natAbs ((631 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 631 ^ 2 + Int.natAbs ((631 : ℤ) - (5 : ℤ)) ^ 2 = 829 * 953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_632 (h3 : 3 < 632) : ∃ p : ℕ, IsLeastPrimeSumSq 632 p ∧ p < 632 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (632 ^ 2 + Int.natAbs ((632 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 632 ^ 2 + Int.natAbs ((632 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 398162 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (632 ^ 2 + Int.natAbs ((632 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 632 ^ 2 + Int.natAbs ((632 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 159013 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_633 (h3 : 3 < 633) : ∃ p : ℕ, IsLeastPrimeSumSq 633 p ∧ p < 633 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (633 ^ 2 + Int.natAbs ((633 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 633 ^ 2 + Int.natAbs ((633 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 399425 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (633 ^ 2 + Int.natAbs ((633 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 633 ^ 2 + Int.natAbs ((633 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 265863 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (633 ^ 2 + Int.natAbs ((633 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 633 ^ 2 + Int.natAbs ((633 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 46769 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (633 ^ 2 + Int.natAbs ((633 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 633 ^ 2 + Int.natAbs ((633 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 158513 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_634 (h3 : 3 < 634) : ∃ p : ℕ, IsLeastPrimeSumSq 634 p ∧ p < 634 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (634 ^ 2 + Int.natAbs ((634 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 634 ^ 2 + Int.natAbs ((634 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 400690 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_635 (h3 : 3 < 635) : ∃ p : ℕ, IsLeastPrimeSumSq 635 p ∧ p < 635 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (635 ^ 2 + Int.natAbs ((635 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 635 ^ 2 + Int.natAbs ((635 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 401957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_636 (h3 : 3 < 636) : ∃ p : ℕ, IsLeastPrimeSumSq 636 p ∧ p < 636 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (636 ^ 2 + Int.natAbs ((636 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 636 ^ 2 + Int.natAbs ((636 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 403226 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (636 ^ 2 + Int.natAbs ((636 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 636 ^ 2 + Int.natAbs ((636 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 268395 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (636 ^ 2 + Int.natAbs ((636 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 636 ^ 2 + Int.natAbs ((636 : ℤ) - (5 : ℤ)) ^ 2 = 41 * 19577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (636 ^ 2 + Int.natAbs ((636 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 636 ^ 2 + Int.natAbs ((636 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 61549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_637 (h3 : 3 < 637) : ∃ p : ℕ, IsLeastPrimeSumSq 637 p ∧ p < 637 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (637 ^ 2 + Int.natAbs ((637 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 637 ^ 2 + Int.natAbs ((637 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 404497 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (637 ^ 2 + Int.natAbs ((637 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 637 ^ 2 + Int.natAbs ((637 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 161545 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (637 ^ 2 + Int.natAbs ((637 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 637 ^ 2 + Int.natAbs ((637 : ℤ) - (5 : ℤ)) ^ 2 = 353 * 2281 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (637 ^ 2 + Int.natAbs ((637 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 637 ^ 2 + Int.natAbs ((637 : ℤ) - (7 : ℤ)) ^ 2 = 7 * 114667 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (637 ^ 2 + Int.natAbs ((637 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 637 ^ 2 + Int.natAbs ((637 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 159529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (637 ^ 2 + Int.natAbs ((637 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 637 ^ 2 + Int.natAbs ((637 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 159029 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_638 (h3 : 3 < 638) : ∃ p : ℕ, IsLeastPrimeSumSq 638 p ∧ p < 638 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (638 ^ 2 + Int.natAbs ((638 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 638 ^ 2 + Int.natAbs ((638 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 405770 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_639 (h3 : 3 < 639) : ∃ p : ℕ, IsLeastPrimeSumSq 639 p ∧ p < 639 := by
  refine ⟨23, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (639 ^ 2 + Int.natAbs ((639 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 639 ^ 2 + Int.natAbs ((639 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 407045 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (639 ^ 2 + Int.natAbs ((639 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 639 ^ 2 + Int.natAbs ((639 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 270939 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (639 ^ 2 + Int.natAbs ((639 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 639 ^ 2 + Int.natAbs ((639 : ℤ) - (5 : ℤ)) ^ 2 = 13 * 62329 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (639 ^ 2 + Int.natAbs ((639 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 639 ^ 2 + Int.natAbs ((639 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 161549 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (639 ^ 2 + Int.natAbs ((639 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 639 ^ 2 + Int.natAbs ((639 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 160541 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (639 ^ 2 + Int.natAbs ((639 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 639 ^ 2 + Int.natAbs ((639 : ℤ) - (13 : ℤ)) ^ 2 = 29 * 27593 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (639 ^ 2 + Int.natAbs ((639 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 639 ^ 2 + Int.natAbs ((639 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 159041 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (639 ^ 2 + Int.natAbs ((639 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 639 ^ 2 + Int.natAbs ((639 : ℤ) - (19 : ℤ)) ^ 2 = 53 * 14957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_640 (h3 : 3 < 640) : ∃ p : ℕ, IsLeastPrimeSumSq 640 p ∧ p < 640 := by
  refine ⟨11, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (640 ^ 2 + Int.natAbs ((640 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 640 ^ 2 + Int.natAbs ((640 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 408322 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (640 ^ 2 + Int.natAbs ((640 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 640 ^ 2 + Int.natAbs ((640 : ℤ) - (3 : ℤ)) ^ 2 = 37 * 22037 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (640 ^ 2 + Int.natAbs ((640 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 640 ^ 2 + Int.natAbs ((640 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 162565 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (640 ^ 2 + Int.natAbs ((640 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 640 ^ 2 + Int.natAbs ((640 : ℤ) - (7 : ℤ)) ^ 2 = 29 * 27941 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_641 (h3 : 3 < 641) : ∃ p : ℕ, IsLeastPrimeSumSq 641 p ∧ p < 641 := by
  refine ⟨31, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (641 ^ 2 + Int.natAbs ((641 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 641 ^ 2 + Int.natAbs ((641 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 409601 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (641 ^ 2 + Int.natAbs ((641 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 641 ^ 2 + Int.natAbs ((641 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 163585 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (641 ^ 2 + Int.natAbs ((641 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 641 ^ 2 + Int.natAbs ((641 : ℤ) - (5 : ℤ)) ^ 2 = 569 * 1433 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (641 ^ 2 + Int.natAbs ((641 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 641 ^ 2 + Int.natAbs ((641 : ℤ) - (7 : ℤ)) ^ 2 = 89 * 9133 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (641 ^ 2 + Int.natAbs ((641 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 641 ^ 2 + Int.natAbs ((641 : ℤ) - (11 : ℤ)) ^ 2 = 13 * 62137 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (641 ^ 2 + Int.natAbs ((641 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 641 ^ 2 + Int.natAbs ((641 : ℤ) - (13 : ℤ)) ^ 2 = 5 * 161053 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (641 ^ 2 + Int.natAbs ((641 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 641 ^ 2 + Int.natAbs ((641 : ℤ) - (17 : ℤ)) ^ 2 = 349 * 2293 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (641 ^ 2 + Int.natAbs ((641 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 641 ^ 2 + Int.natAbs ((641 : ℤ) - (19 : ℤ)) ^ 2 = 5 * 159553 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (641 ^ 2 + Int.natAbs ((641 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 641 ^ 2 + Int.natAbs ((641 : ℤ) - (23 : ℤ)) ^ 2 = 5 * 158561 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (641 ^ 2 + Int.natAbs ((641 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 641 ^ 2 + Int.natAbs ((641 : ℤ) - (29 : ℤ)) ^ 2 = 5 * 157085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_642 (h3 : 3 < 642) : ∃ p : ℕ, IsLeastPrimeSumSq 642 p ∧ p < 642 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (642 ^ 2 + Int.natAbs ((642 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 642 ^ 2 + Int.natAbs ((642 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 410882 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (642 ^ 2 + Int.natAbs ((642 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 642 ^ 2 + Int.natAbs ((642 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 273495 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_643 (h3 : 3 < 643) : ∃ p : ℕ, IsLeastPrimeSumSq 643 p ∧ p < 643 := by
  refine ⟨13, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (643 ^ 2 + Int.natAbs ((643 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 643 ^ 2 + Int.natAbs ((643 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 412165 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (643 ^ 2 + Int.natAbs ((643 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 643 ^ 2 + Int.natAbs ((643 : ℤ) - (3 : ℤ)) ^ 2 = 29 * 28381 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (643 ^ 2 + Int.natAbs ((643 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 643 ^ 2 + Int.natAbs ((643 : ℤ) - (5 : ℤ)) ^ 2 = 53 * 15481 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (643 ^ 2 + Int.natAbs ((643 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 643 ^ 2 + Int.natAbs ((643 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 163589 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (643 ^ 2 + Int.natAbs ((643 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 643 ^ 2 + Int.natAbs ((643 : ℤ) - (11 : ℤ)) ^ 2 = 509 * 1597 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_644 (h3 : 3 < 644) : ∃ p : ℕ, IsLeastPrimeSumSq 644 p ∧ p < 644 := by
  refine ⟨43, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (644 ^ 2 + Int.natAbs ((644 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 644 ^ 2 + Int.natAbs ((644 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 413450 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (644 ^ 2 + Int.natAbs ((644 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 644 ^ 2 + Int.natAbs ((644 : ℤ) - (3 : ℤ)) ^ 2 = 13 * 63509 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (644 ^ 2 + Int.natAbs ((644 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 644 ^ 2 + Int.natAbs ((644 : ℤ) - (5 : ℤ)) ^ 2 = 457 * 1801 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (644 ^ 2 + Int.natAbs ((644 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 644 ^ 2 + Int.natAbs ((644 : ℤ) - (7 : ℤ)) ^ 2 = 5 * 164101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (644 ^ 2 + Int.natAbs ((644 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 644 ^ 2 + Int.natAbs ((644 : ℤ) - (11 : ℤ)) ^ 2 = 5 * 163085 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (644 ^ 2 + Int.natAbs ((644 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 644 ^ 2 + Int.natAbs ((644 : ℤ) - (13 : ℤ)) ^ 2 = 733 * 1109 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (644 ^ 2 + Int.natAbs ((644 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 644 ^ 2 + Int.natAbs ((644 : ℤ) - (17 : ℤ)) ^ 2 = 5 * 161573 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (644 ^ 2 + Int.natAbs ((644 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 644 ^ 2 + Int.natAbs ((644 : ℤ) - (19 : ℤ)) ^ 2 = 89 * 9049 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (644 ^ 2 + Int.natAbs ((644 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 644 ^ 2 + Int.natAbs ((644 : ℤ) - (23 : ℤ)) ^ 2 = 17 * 47081 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (644 ^ 2 + Int.natAbs ((644 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 644 ^ 2 + Int.natAbs ((644 : ℤ) - (29 : ℤ)) ^ 2 = 13 * 60997 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (644 ^ 2 + Int.natAbs ((644 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 644 ^ 2 + Int.natAbs ((644 : ℤ) - (31 : ℤ)) ^ 2 = 5 * 158101 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (644 ^ 2 + Int.natAbs ((644 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 644 ^ 2 + Int.natAbs ((644 : ℤ) - (37 : ℤ)) ^ 2 = 5 * 156637 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (644 ^ 2 + Int.natAbs ((644 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 644 ^ 2 + Int.natAbs ((644 : ℤ) - (41 : ℤ)) ^ 2 = 5 * 155669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_645 (h3 : 3 < 645) : ∃ p : ℕ, IsLeastPrimeSumSq 645 p ∧ p < 645 := by
  refine ⟨17, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (645 ^ 2 + Int.natAbs ((645 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 645 ^ 2 + Int.natAbs ((645 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 414737 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (645 ^ 2 + Int.natAbs ((645 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 645 ^ 2 + Int.natAbs ((645 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 276063 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (645 ^ 2 + Int.natAbs ((645 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 645 ^ 2 + Int.natAbs ((645 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 165125 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (645 ^ 2 + Int.natAbs ((645 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 645 ^ 2 + Int.natAbs ((645 : ℤ) - (7 : ℤ)) ^ 2 = 13 * 63313 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (645 ^ 2 + Int.natAbs ((645 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 645 ^ 2 + Int.natAbs ((645 : ℤ) - (11 : ℤ)) ^ 2 = 277 * 2953 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (645 ^ 2 + Int.natAbs ((645 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 645 ^ 2 + Int.natAbs ((645 : ℤ) - (13 : ℤ)) ^ 2 = 41 * 19889 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
private theorem exists_646 (h3 : 3 < 646) : ∃ p : ℕ, IsLeastPrimeSumSq 646 p ∧ p < 646 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (646 ^ 2 + Int.natAbs ((646 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 646 ^ 2 + Int.natAbs ((646 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 416026 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (646 ^ 2 + Int.natAbs ((646 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 646 ^ 2 + Int.natAbs ((646 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 166153 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (646 ^ 2 + Int.natAbs ((646 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 646 ^ 2 + Int.natAbs ((646 : ℤ) - (5 : ℤ)) ^ 2 = 61 * 13577 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_647 (h3 : 3 < 647) : ∃ p : ℕ, IsLeastPrimeSumSq 647 p ∧ p < 647 := by
  refine ⟨7, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (647 ^ 2 + Int.natAbs ((647 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 647 ^ 2 + Int.natAbs ((647 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 417317 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (647 ^ 2 + Int.natAbs ((647 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 647 ^ 2 + Int.natAbs ((647 : ℤ) - (3 : ℤ)) ^ 2 = 5 * 166669 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (647 ^ 2 + Int.natAbs ((647 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 647 ^ 2 + Int.natAbs ((647 : ℤ) - (5 : ℤ)) ^ 2 = 17 * 48869 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_648 (h3 : 3 < 648) : ∃ p : ℕ, IsLeastPrimeSumSq 648 p ∧ p < 648 := by
  refine ⟨5, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (648 ^ 2 + Int.natAbs ((648 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 648 ^ 2 + Int.natAbs ((648 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 418610 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (648 ^ 2 + Int.natAbs ((648 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 648 ^ 2 + Int.natAbs ((648 : ℤ) - (3 : ℤ)) ^ 2 = 3 * 278643 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
private theorem exists_649 (h3 : 3 < 649) : ∃ p : ℕ, IsLeastPrimeSumSq 649 p ∧ p < 649 := by
  refine ⟨3, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (649 ^ 2 + Int.natAbs ((649 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 649 ^ 2 + Int.natAbs ((649 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 419905 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
private theorem exists_650 (h3 : 3 < 650) : ∃ p : ℕ, IsLeastPrimeSumSq 650 p ∧ p < 650 := by
  refine ⟨47, ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨hqp, hqs⟩ := hq
  interval_cases q
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (2 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (2 : ℤ)) ^ 2 = 2 * 421202 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (3 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (3 : ℤ)) ^ 2 = 17 * 49477 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (5 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (5 : ℤ)) ^ 2 = 5 * 167705 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (7 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (7 : ℤ)) ^ 2 = 41 * 20389 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (11 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (11 : ℤ)) ^ 2 = 29 * 28649 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (13 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (13 : ℤ)) ^ 2 = 13 * 63713 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (17 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (17 : ℤ)) ^ 2 = 233 * 3533 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (19 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (19 : ℤ)) ^ 2 = 109 * 7529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (23 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (23 : ℤ)) ^ 2 = 73 * 11173 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (29 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (29 : ℤ)) ^ 2 = 229 * 3529 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (31 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (31 : ℤ)) ^ 2 = 173 * 4657 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (37 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (37 : ℤ)) ^ 2 = 17 * 46957 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (41 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (41 : ℤ)) ^ 2 = 461 * 1721 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · have hbad : ¬ Nat.Prime (650 ^ 2 + Int.natAbs ((650 : ℤ) - (43 : ℤ)) ^ 2) := by
      rw [show 650 ^ 2 + Int.natAbs ((650 : ℤ) - (43 : ℤ)) ^ 2 = 37 * 21377 by decide]
      exact Nat.not_prime_mul (by norm_num) (by norm_num)
    exact hbad hqs
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)
  · exact absurd hqp (by norm_num)

private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_501 h0
  · exact exists_502 h0
  · exact exists_503 h0
  · exact exists_504 h0
  · exact exists_505 h0
  · exact exists_506 h0
  · exact exists_507 h0
  · exact exists_508 h0
  · exact exists_509 h0
  · exact exists_510 h0
  · exact exists_511 h0
  · exact exists_512 h0
  · exact exists_513 h0
  · exact exists_514 h0
  · exact exists_515 h0
  · exact exists_516 h0
  · exact exists_517 h0
  · exact exists_518 h0
  · exact exists_519 h0
  · exact exists_520 h0
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_526 h0
  · exact exists_527 h0
  · exact exists_528 h0
  · exact exists_529 h0
  · exact exists_530 h0
  · exact exists_531 h0
  · exact exists_532 h0
  · exact exists_533 h0
  · exact exists_534 h0
  · exact exists_535 h0
  · exact exists_536 h0
  · exact exists_537 h0
  · exact exists_538 h0
  · exact exists_539 h0
  · exact exists_540 h0
  · exact exists_541 h0
  · exact exists_542 h0
  · exact exists_543 h0
  · exact exists_544 h0
  · exact exists_545 h0
  · exact exists_546 h0
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_551 h0
  · exact exists_552 h0
  · exact exists_553 h0
  · exact exists_554 h0
  · exact exists_555 h0
  · exact exists_556 h0
  · exact exists_557 h0
  · exact exists_558 h0
  · exact exists_559 h0
  · exact exists_560 h0
  · exact exists_561 h0
  · exact exists_562 h0
  · exact exists_563 h0
  · exact exists_564 h0
  · exact exists_565 h0
  · exact exists_566 h0
  · exact exists_567 h0
  · exact exists_568 h0
  · exact exists_569 h0
  · exact exists_570 h0
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
  · exact exists_579 h0
  · exact exists_580 h0
  · exact exists_581 h0
  · exact exists_582 h0
  · exact exists_583 h0
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
  · exact exists_588 h0
  · exact exists_589 h0
  · exact exists_590 h0
  · exact exists_591 h0
  · exact exists_592 h0
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  interval_cases n
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0

private theorem of_range (n : ℕ) (hlo : 501 ≤ n) (hN : n ≤ 650) (h0 : 3 < n) :
    ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n := by
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n hlo (Nat.lt_succ_iff.mp h526) h0
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601) h0
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626) h0
  exact block_626_650 n h626 hN h0

def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 650 → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

def H2 : Prop := ∀ n : ℕ, 650 < n → 3 < n → ∃ p : ℕ, IsLeastPrimeSumSq n p ∧ p < n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 501 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a281158_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a281158_R1_H2_R1_H2_R1_H2_R1
