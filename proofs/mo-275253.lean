import OMAStatements.S_mo_275253

theorem OMA.solution : type_of% @OMA.S_mo_275253.main := by
  intro a ha P
  have e : ∀ x : ℂ, P x = 1 - (a+1+a⁻¹)*x + (a+1+a⁻¹)*x^2 - x^3 := by
    intro x
    dsimp [P]
    field_simp
    ring
  refine ⟨e, ?_, ?_, ?_⟩
  · intro x hx
    rw [e,e]
    field_simp
    ring
  · intro h
    constructor
    · have h' : a⁻¹ = star a := by
        apply inv_eq_of_mul_eq_one_right
        change a * (starRingEnd ℂ) a = 1
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
        simp
      rw [h']
      apply Complex.ext <;> simp <;> ring
    · exact (norm_add_le _ _).trans (by
        have b := norm_add_le a 1
        rw [norm_inv,h]
        simp [h] at b
        linarith)
  · intro x
    dsimp [P]
    rw [← inv_pow]
    ring
