import OMAReductions.R_oeis_a236481_R1_H2_R1
import Mathlib

open OMA.S_oeis_a236481

private lemma prime_two_eq : prime 2 = 3 := by
  unfold prime
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  change Nat.nth Nat.Prime 1 = 3
  rw [← hc]
  exact Nat.nth_count (by norm_num : Nat.Prime 3)

private lemma prime_three_eq : prime 3 = 5 := by
  unfold prime
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  change Nat.nth Nat.Prime 2 = 5
  rw [← hc]
  exact Nat.nth_count (by norm_num : Nat.Prime 5)

private lemma prime_four_eq : prime 4 = 7 := by
  unfold prime
  have hc : Nat.count Nat.Prime 7 = 3 := by decide
  change Nat.nth Nat.Prime 3 = 7
  rw [← hc]
  exact Nat.nth_count (by norm_num : Nat.Prime 7)

theorem OMA.solution : OMA.R_oeis_a236481_R1_H2_R1.H1 := by
  refine ⟨2, le_rfl, ?_⟩
  change prime (prime (4 - 1) - 1) < prime (prime 2) + 2 + 2 ^ 1
  rw [show (4 - 1 : ℕ) = 3 from rfl, prime_two_eq, prime_three_eq,
    show (5 - 1 : ℕ) = 4 from rfl, prime_four_eq]
  omega
