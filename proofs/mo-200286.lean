import OMAStatements.S_mo_200286

open OMA.S_mo_200286

theorem OMA.solution : type_of% @OMA.S_mo_200286.main := by
  intro G F _ _ x P
  constructor
  · rintro ⟨f, hf, _, h⟩
    ext g
    change g ∈ P ↔ g • x = x
    have e : (↑(1 : G) : G ⧸ P) = ↑g ↔ g ∈ P := by
      rw [QuotientGroup.eq]
      simp
    rw [← e, ← hf.eq_iff, h, h, one_smul, eq_comm]
  · intro h
    subst P
    let e := MulAction.orbitEquivQuotientStabilizer G x
    refine ⟨fun q => (e.symm q).val, Subtype.val_injective.comp e.symm.injective, ?_, ?_⟩
    · ext y
      constructor
      · rintro ⟨q, rfl⟩
        exact (e.symm q).property
      · intro hy
        exact ⟨e ⟨y, hy⟩, by simp⟩
    · intro g
      rfl
