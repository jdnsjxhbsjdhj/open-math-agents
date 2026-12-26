import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R3
-- Credit: @futurum-dev

/-! (k+1)! C(n, k+1) is the falling factorial n (n-1) ... (n-k), a product of nonzero factors since k + 1 <= n;
take p-adic valuations of both sides. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3.H1 := by
  intro p k n hp hkn
  rw [← Finsupp.add_apply,
    ← Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hkn).ne',
    ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod (fun i hi => by
      have := Finset.mem_range.mp hi
      omega), Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => Nat.factorization_def _ hp
