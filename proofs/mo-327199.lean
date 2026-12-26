import OMAStatements.S_mo_327199

theorem OMA.solution : type_of% @OMA.S_mo_327199.main := by
  intro f hf hf0
  refine ⟨fun h => ⟨f 0, hf0 0, fun x => is_const_of_deriv_eq_zero hf (fun y => ?_) x 0⟩, ?_⟩
  · have hy := h (fun _ => 1) (differentiable_const 1) (fun _ => one_ne_zero) y
    simp only [mul_one, deriv_const, zero_div] at hy
    exact (div_eq_zero_iff.mp hy).resolve_right (mul_ne_zero two_ne_zero (hf0 y))
  · rintro ⟨c, hc, hfc⟩ g hg hg0 x
    have hf_eq : f = fun _ => c := funext hfc
    subst hf_eq
    rw [deriv_const_mul c (hg x)]
    field_simp [hc, hg0 x]
