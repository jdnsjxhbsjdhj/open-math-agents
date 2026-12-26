import OMAStatements.S_mo_226163

open OMA.S_mo_226163

theorem OMA.solution : type_of% @OMA.S_mo_226163.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G inst c
    constructor
    · rintro ⟨b,h⟩
      exact ⟨b, fun g k => by rw [← h g k]; abel⟩
    · rintro ⟨b,h⟩
      exact ⟨b, fun g k => by rw [h]; abel⟩
  · intros
    ring
  · rintro ⟨b,h⟩
    have e : ∀ a : ZMod 2, a+a = 0 := by decide
    have h0 := h 0 0
    have h1 := h 1 1
    simp only [e, zero_mul, one_mul, zero_add] at h0 h1
    exact one_ne_zero (h1.trans h0.symm)
