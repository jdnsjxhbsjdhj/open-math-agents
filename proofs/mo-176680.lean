import OMAStatements.S_mo_176680

-- Credit: @pankajarm

-- Credit: @bigdegenenergy

theorem OMA.solution : type_of% @OMA.S_mo_176680.main := by
  intro n x
  have e : {c : Fin n → Fin x // ∀ i j : Fin n, i ≠ j → c i ≠ c j} ≃ (Fin n ↪ Fin x) :=
    { toFun := fun c => ⟨c.1, fun i j h => by_contra fun hij => c.2 i j hij h⟩
      invFun := fun f => ⟨f, fun i j hij h => hij (f.injective h)⟩
      left_inv := fun c => rfl
      right_inv := fun f => rfl }
  unfold OMA.S_mo_176680.properCliqueColourings
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]
