import OMAStatements.S_mo_121022

open OMA.S_mo_121022

theorem OMA.solution : type_of% @OMA.S_mo_121022.main := by
  intro K _ m a b c d
  constructor
  · intro h
    by_cases hz : a*c = 0
    · have e := h (m+1) 0 0 (m+1) (by omega) (by omega)
      simp only [pow_zero, mul_one, one_mul, ← mul_pow] at e
      rcases mul_eq_zero.mp hz with ha | hc
      · rw [ha, zero_mul] at e ⊢
        rw [zero_pow (by omega : m+1 ≠ 0)] at e
        symm
        by_contra hn
        exact pow_ne_zero (m+1) hn e.symm
      · rw [hc, zero_mul] at e ⊢
        rw [zero_pow (by omega : m+1 ≠ 0)] at e
        by_contra hn
        exact pow_ne_zero (m+1) hn e
    · have e := h (m+1) 0 m 1 (by omega) rfl
      simp only [pow_zero, mul_one, pow_succ] at e
      apply mul_left_cancel₀ (pow_ne_zero m hz)
      rw [mul_pow]
      linear_combination e
  · intro h i j k l hij hkl
    have aux : ∀ r s t u : ℕ, r+s = t+u → t ≤ r →
        a^r*b^s * (c^t*d^u) = c^r*d^s * (a^t*b^u) := by
      intro r s t u he ht
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
      have hu : u = s+n := by omega
      rw [hu, pow_add, pow_add, pow_add, pow_add]
      have hp := congrArg (fun z : K => z^n) h
      simp only [mul_pow] at hp
      linear_combination (a^t*b^s*c^t*d^s) * hp
    rcases le_total k i with hk | hi
    · exact aux i j k l (hij.trans hkl.symm) hk
    · rw [mul_comm (a^i*b^j), mul_comm (c^i*d^j)]
      exact (aux k l i j (hkl.trans hij.symm) hi).symm
