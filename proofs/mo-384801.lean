import OMAStatements.S_mo_384801

open OMA.S_mo_384801

theorem OMA.solution : type_of% @OMA.S_mo_384801.main := by
  intro G U _ _ ρ a b ha hb T
  have norm : ∀ c : G → U, (∀ g h, c (g*h) = c g * ρ g (c h)) → c 1 = 1 := by
    intro c hc
    have e := hc 1 1
    simp at e
    simpa using e
  refine ⟨?_, ?_, ?_⟩
  · intro u
    simp [T, norm a ha, norm b hb]
  · intro g h u
    simp [T, ha, hb, mul_assoc]
  · apply exists_congr
    intro u
    apply forall_congr'
    intro g
    dsimp [T]
    rw [mul_inv_eq_iff_eq_mul, mul_assoc u⁻¹, eq_inv_mul_iff_mul_eq]
    exact eq_comm
