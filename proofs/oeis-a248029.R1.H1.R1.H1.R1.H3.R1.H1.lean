import OMAReductions.R_oeis_a248029_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- The abundance condition at exponent zero fails for every odd square in range.
theorem OMA.solution : OMA.R_oeis_a248029_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro n _ hn hodd _ hsq _ h
  have abundant := h.2.1 0 n (by simp) hodd
  obtain ⟨r, rfl⟩ := hsq
  have hr : r < 18 := by
    by_contra! hle
    have := Nat.mul_le_mul hle hle
    omega
  have check : ∀ i : Fin 18, let m := i.val * i.val
      m % 2 = 1 → (∑ d ∈ m.divisors, d) ≤ 2 * m := by
    decide +kernel
  exact (not_lt_of_ge (check ⟨r, hr⟩ (Nat.odd_iff.mp hodd)) abundant).elim
