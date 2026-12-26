import OMAReductions.R_oeis_a201560_R1_H2_R1_H1_R1
import Mathlib

-- The common modulus 2 forces at least six prime factors, each at least 3.
theorem OMA.solution : OMA.R_oeis_a201560_R1_H2_R1_H1_R1.H1 := by
  intro n _ hmax hsq _ htwo _ _ hmod
  have hne : ∀ p ∈ n.primeFactors, p ≠ 2 := by
    rintro p hp rfl
    exact htwo hp
  have hodd : ∀ p ∈ n.primeFactors, p % 2 = 1 := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_left (hne p hp)
  have hcard : 6 ≤ n.primeFactors.card := (hmod 2 hodd).2
  have hmin : 3 ^ 6 ≤ n := by
    calc
      3 ^ 6 ≤ 3 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) hcard
      _ = ∏ _p ∈ n.primeFactors, 3 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have := (Nat.prime_of_mem_primeFactors hp).two_le
        exact Nat.succ_le_of_lt (lt_of_le_of_ne this (hne p hp).symm)
      _ = n := Nat.prod_primeFactors_of_squarefree hsq
  exact (by decide : ¬ (3 : ℕ) ^ 6 ≤ 301) (hmin.trans hmax) |>.elim
