import OMAStatements.S_mo_218036

open CategoryTheory groupHomology in
-- Functoriality: the composite of the two induced maps is induced by the identity, so the first map has a left inverse.
theorem OMA.solution : type_of% @OMA.S_mo_218036.main := fun {G H} _ _ ι ρ h n =>
  have e := (map_comp (B := .trivial ℚ H ℚ) (C := .trivial ℚ G ℚ) ι ρ (𝟙 _) (𝟙 _) n).symm.trans ((map_congr h rfl n).trans (map_id n))
  ⟨e, Function.LeftInverse.injective fun v => congr($e v)⟩
