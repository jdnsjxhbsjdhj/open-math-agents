import OMAStatements.S_mo_408448

open CategoryTheory OMA.S_mo_408448

theorem OMA.solution : type_of% @OMA.S_mo_408448.main := by
  intro C _ A B e nat
  let u := e A (𝟙 A)
  let v := (e B).symm (𝟙 B)
  have act (X : C) (f : X ⟶ A) : e X f = f ≫ u := by
    simpa [u] using nat X A f (𝟙 A)
  have ev : e B v = 𝟙 B := (e B).apply_symm_apply _
  have vu : v ≫ u = 𝟙 B := (act B v).symm.trans ev
  have uv : u ≫ v = 𝟙 A := by
    apply (e A).injective
    rw [nat, ev, Category.comp_id]
  exact ⟨⟨u, v, uv, vu⟩, act⟩
