import OMAStatements.S_mo_439157

-- Subsingleton quotients give F1 = top and F1 le F2; mkQ is injective as ker mkQ = range d2 = bot.
theorem OMA.solution : type_of% @OMA.S_mo_439157.main := by
  refine ⟨fun F _ I => I.eq_bot_or_top.resolve_left, fun H _ _ _ _ _ _ _ _ _ F₁ F₂ _ d e₀ e₁ e₂ _ _ _ => ?_⟩
  have h1 := Submodule.Quotient.subsingleton_iff.1 e₀.toEquiv.subsingleton
  have h2 := Submodule.comap_subtype_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 e₁.toEquiv.subsingleton)
  rw [LinearMap.coe_comp, LinearMap.coe_comp]
  refine (Function.Bijective.comp ⟨Subtype.val_injective, fun x => ⟨⟨x, h2 (h1 ▸ trivial)⟩, rfl⟩⟩
    (e₂.bijective.comp ⟨LinearMap.ker_eq_bot.1 ?_, Submodule.mkQ_surjective _⟩))
  rw [Submodule.ker_mkQ, LinearMap.range_eq_bot]
  ext x; simp [Subsingleton.elim x 0]
