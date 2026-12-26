import OMAStatements.S_mo_501111

open OMA.S_mo_501111

theorem OMA.solution : type_of% @OMA.S_mo_501111.main := by
  intro G Y _ _ _ χ
  let e : weight Y χ ≃ₗ[ℂ] (Y → ℂ) :=
    { toFun := fun f y => f.val (1, y)
      invFun := fun h => ⟨fun p => χ p.1 * h p.2, by
        intro g x y
        simp [map_mul, mul_assoc]⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      left_inv := by
        intro f
        apply Subtype.ext
        funext ⟨x, y⟩
        change χ x * f.val (1, y) = f.val (x, y)
        simpa using (f.property x 1 y).symm
      right_inv := by
        intro h
        funext y
        change χ 1 * h y = h y
        simp }
  exact ⟨⟨e, fun _ _ => rfl⟩, e.finrank_eq.trans (Module.finrank_pi ℂ)⟩
