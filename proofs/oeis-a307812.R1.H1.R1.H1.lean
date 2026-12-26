import OMAReductions.R_oeis_a307812_R1_H1_R1
import Mathlib

-- The 25th triangular number is already 325.
theorem OMA.solution : OMA.R_oeis_a307812_R1_H1_R1.H1 := by
  rintro t ht ⟨n, hn, htri, _, hprod⟩
  have hn' : n < 25 := by
    by_contra! h
    have : 25 * 26 ≤ n * (n + 1) := Nat.mul_le_mul h (by omega)
    omega
  have check : ∀ i : Fin 25, 0 < i.val →
      let u := i.val * (i.val + 1) / 2
      (Nat.digits 10 u).prod = i.val → u = 1 ∨ u = 15 := by
    decide +kernel
  subst t
  exact check ⟨n, hn'⟩ hn hprod
