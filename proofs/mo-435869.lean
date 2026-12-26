import OMAStatements.S_mo_435869

open OMA.S_mo_435869

theorem OMA.solution : type_of% @OMA.S_mo_435869.main := by
  constructor
  · intro K V G _ _ _ _ _ ρ W hinv hbot htop
    let f : G → (V ⧸ W) →ₗ[K] (V ⧸ W) :=
      fun g => W.liftQ (W.mkQ.comp (ρ g)) (by
        intro v hv
        exact (Submodule.Quotient.mk_eq_zero W).mpr (hinv g v hv))
    have hmk (g : G) (v : V) :
        f g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ g v) := rfl
    have hone : f 1 = 1 := by
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W x
      change f 1 (Submodule.Quotient.mk v) = Submodule.Quotient.mk v
      rw [hmk, map_one] <;> rfl
    have hmul (g h : G) : f (g * h) = f g * f h := by
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W x
      change f (g * h) (Submodule.Quotient.mk v) =
        f g (f h (Submodule.Quotient.mk v))
      rw [hmk, hmk, hmk, map_mul] <;> rfl
    let ρq : G →* ((V ⧸ W) →ₗ[K] (V ⧸ W)) :=
      { toFun := f, map_one' := hone, map_mul' := hmul }
    exact ⟨⟨ρq, hmk⟩, by simpa only [add_comm] using W.finrank_quotient_add_finrank,
      by
        letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hbot
        exact Module.finrank_pos,
      Submodule.finrank_lt htop⟩
  · intro R _ p q A B D
    exact Matrix.charpoly_fromBlocks_zero₂₁ A B D
