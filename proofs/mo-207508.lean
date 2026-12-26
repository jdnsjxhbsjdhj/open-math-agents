import OMAStatements.S_mo_207508
-- The functor X ↦ ((X → Bool) → Bool) does not preserve the pullback of Bool → Unit along Empty → Unit.
theorem OMA.solution : type_of% @OMA.S_mo_207508.main :=
  ⟨⟨fun X => (X → Bool) → Bool, fun f S U => S (U ∘ f), fun _ => rfl, fun _ _ _ => rfl⟩,
   fun _ h => ⟨h.1.surjective_comp_right.injective_comp_right, h.2.injective_comp_right.surjective_comp_right⟩,
   fun _ h => h.injective_comp_right.surjective_comp_right,
   Empty, Bool, Empty, Unit, nofun, id, fun _ => (), nofun,
   (fun k : ¬_ => ⟨⟨nofun, nofun⟩, fun h => k fun x y z => (h.2 x y z).exists,
   ⟨nofun, fun _ => ⟨true, rfl⟩, nofun⟩, fun h => k h.2.2⟩)
   fun h => let ⟨_, i, j⟩ := h (fun U => U true != U false) (fun _ => false) (by decide); nomatch (congrFun i id).symm.trans (congrFun j nofun)⟩
