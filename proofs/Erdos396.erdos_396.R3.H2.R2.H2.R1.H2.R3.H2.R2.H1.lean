import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R2
-- Credit: @weed1231
-- For k < n the factors n - i (i ≤ k) are nonzero, the falling factorial is their product, and
-- the exponent of a prime in a product of nonzero numbers is the sum of the exponents.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2.H1 := by
  intro p n k hp hkn
  rw [Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod (by
      intro i hi
      have := Finset.mem_range.mp hi
      omega),
    Finsupp.finset_sum_apply]
  exact Finset.sum_congr rfl (by
    intro i _
    exact (Nat.factorization_def _ hp).symm)
