import OMAStatements.S_mo_37765

-- Closedness: fbar composed with the quotient map is (orbit quotient map, closed by
-- MulAction.isClosedMap_quotient for compact G₂) composed with the closed map f.
theorem OMA.solution : type_of% @OMA.S_mo_37765.main := fun ρ f hf he ho =>
  ⟨Quotient.lift (fun x => Quotient.mk _ (f x)) fun _ b ⟨g, h⟩ => Quotient.sound ⟨ρ g, h ▸ (he g b).symm⟩, fun _ => rfl,
    .of_continuous_injective_isClosedMap ((continuous_quot_mk.comp hf.continuous).quotient_lift _)
      (fun x y => Quotient.inductionOn₂ x y fun x y h => Quotient.sound (ho y x (Quotient.exact h)))
      (.of_comp_surjective Quotient.mk_surjective continuous_quot_mk (MulAction.isClosedMap_quotient.comp hf.isClosedMap))⟩
