import OMAStatements.S_mo_335877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335877.main := by
  intro p hp R _ _ _
  have hpe : ∀ e : ℕ, p ^ e ≠ 0 := fun e => pow_ne_zero e hp.out.ne_zero
  have hd : ∀ (e : ℕ) (g : Polynomial R), 1 ≤ e → Polynomial.derivative (g ^ (p ^ e)) = 0 := by
    intro e g he
    have h : ((p ^ e : ℕ) : R) = 0 := by
      rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega)]
    rw [Polynomial.derivative_pow, h]
    simp
  have hn : ∀ (e : ℕ) (g : Polynomial R), (g ^ (p ^ e)).natDegree = p ^ e * g.natDegree := by
    intro e g
    by_cases hg : g = 0
    · rw [hg, zero_pow (hpe e)]
      simp
    · apply Polynomial.natDegree_pow'
      intro h
      exact hg (Polynomial.leadingCoeff_eq_zero.mp ((pow_eq_zero_iff (hpe e)).mp h))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e x
    rw [← iterateFrobenius_eq_pow, iterateFrobenius_def]
  · intro e he
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [pow_succ', Nat.add_sub_cancel]
    rfl
  · intro e g
    exact ⟨hn e g, hd e g⟩
  · rintro e g h rfl
    exact ⟨by rw [hn]; exact dvd_mul_right _ _, hd e h⟩
