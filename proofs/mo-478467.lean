import OMAStatements.S_mo_478467
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_478467.main := by
  constructor
  · intro G₁ G₂ M _ _ _ e hL hR
    have h0L : ∀ q, e 0 q = 1 := fun q ↦ by
      have h := hL 0 0 q; rw [zero_add] at h
      exact mul_left_cancel (a := e 0 q) (by simpa using h.symm)
    have h0R : ∀ p, e p 0 = 1 := fun p ↦ by
      have h := hR p 0 0; rw [zero_add] at h
      exact mul_left_cancel (a := e p 0) (by simpa using h.symm)
    have hmL : ∀ (m : ℕ) p q, e (m • p) q = e p q ^ m := by
      intro m p q; induction m with
      | zero => simp [h0L]
      | succ k ih => rw [succ_nsmul, hL, ih, pow_succ]
    have hmR : ∀ (n : ℕ) p q, e p (n • q) = e p q ^ n := by
      intro n p q; induction n with
      | zero => simp [h0R]
      | succ k ih => rw [succ_nsmul, hR, ih, pow_succ]
    refine ⟨h0L, h0R, ?_, ?_, ?_⟩
    · intro m n p q
      rw [hmL, hmR, ← pow_mul, mul_comm]
    · intro r p q hr
      rw [← hmL, hr, h0L]
    · intro c d a b O P
      constructor
      · intro h; exact eq_inv_of_mul_eq_one_right h
      · intro h; rw [h, mul_inv_cancel]
  · intro p r hr
    have hfac : p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) := by ring
    refine ⟨hfac, fun h12 h6 h4 ↦ ?_⟩
    rw [hfac] at h12
    rcases hr.dvd_mul.mp h12 with h12' | hphi
    · rcases hr.dvd_mul.mp h12' with h6' | h2
      · exact absurd h6' h6
      · have h4' : r ∣ p ^ 4 - 1 := by
          rw [show p ^ 4 - 1 = (p ^ 2 - 1) * (p ^ 2 + 1) by ring]
          exact dvd_mul_of_dvd_right h2 _
        exact absurd h4' h4
    · exact hphi
