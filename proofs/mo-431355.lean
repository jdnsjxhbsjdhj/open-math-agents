import OMAStatements.S_mo_431355
open Complex Finset

theorem OMA.solution : type_of% @OMA.S_mo_431355.main := by
  intro N ω hω f hf t
  refine ⟨fun z => f z + (t - f (I * ω)) * ∏ x ∈ N, (z - x) / (I * ω - x), by fun_prop, fun x hx => ?_, ?_⟩ <;> beta_reduce
  · rw [prod_eq_zero hx] <;> simp
  · rw [prod_eq_one] <;> simp [Complex.ext_iff, hω]
