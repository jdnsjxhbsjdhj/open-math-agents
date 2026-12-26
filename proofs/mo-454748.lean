import OMAStatements.S_mo_454748

theorem OMA.solution : type_of% @OMA.S_mo_454748.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ L₁ L₂ h
    let f := QuotientAddGroup.map L₁ L₂ (AddMonoidHom.id A) h
    refine ⟨f, ?_, fun _ => rfl, ?_⟩
    · intro y
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨QuotientAddGroup.mk x, rfl⟩
    · let g : L₂ →+ f.ker :=
        ((QuotientAddGroup.mk' L₁).comp L₂.subtype).codRestrict f.ker (by
          intro x
          change (QuotientAddGroup.mk (x : A) : A ⧸ L₂) = 0
          exact (QuotientAddGroup.eq_zero_iff _).mpr x.property)
      have hg : Function.Surjective g := by
        intro y
        obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (y : A ⧸ L₁)
        have hy := y.property
        change f (y : A ⧸ L₁) = 0 at hy
        rw [← hx] at hy
        change (QuotientAddGroup.mk x : A ⧸ L₂) = 0 at hy
        exact ⟨⟨x, (QuotientAddGroup.eq_zero_iff _).mp hy⟩, Subtype.ext hx⟩
      have hk : g.ker = L₁.addSubgroupOf L₂ := by
        ext x
        change g x = 0 ↔ (x : A) ∈ L₁
        rw [← QuotientAddGroup.eq_zero_iff]
        exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
      exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective g hg)).symm⟩
  · intro D a b c d
    constructor
    · ring
    · constructor <;> ring
  · intro p hp pL
    letI : NeZero p := ⟨by omega⟩
    let f : ℤ × ℤ →+ ZMod p × ZMod p :=
      ((Int.castAddHom (ZMod p)).comp (AddMonoidHom.fst ℤ ℤ)).prod
        ((Int.castAddHom (ZMod p)).comp (AddMonoidHom.snd ℤ ℤ))
    have hf : Function.Surjective f := by
      rintro ⟨x, y⟩
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective x
      obtain ⟨b, hb⟩ := ZMod.intCast_surjective y
      exact ⟨(a, b), Prod.ext ha hb⟩
    have hk : f.ker = pL := by
      ext x
      change ((x.1 : ZMod p), (x.2 : ZMod p)) = (0, 0) ↔ _
      rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      rfl
    let e := (QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hf)
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card,
      ZMod.card, pow_two]
