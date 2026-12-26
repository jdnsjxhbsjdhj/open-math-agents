import OMAReductions.R_Green97_green_97_variants_eberhard_manners_mrazovic_R1

-- Step Green97.green_97.variants.eberhard_manners_mrazovic.R1.H2
-- Credit: @caa1982

open Green97

theorem OMA.solution : OMA.R_Green97_green_97_variants_eberhard_manners_mrazovic_R1.H2 := by
  intro n hn
  haveI : NeZero n := ⟨hn.ne'⟩
  unfold numAdditiveTriples
  let e : {π : (Fin n ≃ ZMod n) × (Fin n ≃ ZMod n) //
      Function.Bijective fun i ↦ π.1 i + π.2 i} ≃
      (Fin n ≃ ZMod n) × {σ : Equiv.Perm (ZMod n) //
        Function.Bijective fun x ↦ x + σ x} :=
    { toFun := fun ⟨⟨π₁, π₂⟩, h⟩ =>
        (π₁, ⟨π₁.symm.trans π₂, by
          convert h.comp π₁.symm.bijective using 1
          ext x
          simp⟩)
      invFun := fun ⟨π₁, ⟨σ, h⟩⟩ =>
        ⟨(π₁, π₁.trans σ), by
          convert h.comp π₁.bijective using 1
          ext i
          simp⟩
      left_inv := fun ⟨⟨π₁, π₂⟩, _⟩ => by ext i <;> simp
      right_inv := fun ⟨π₁, ⟨σ, _⟩⟩ => by ext x <;> simp }
  rw [Nat.card_congr e, Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n)) (ZMod.finEquiv n).toEquiv.symm),
    Fintype.card_perm, Fintype.card_fin]
