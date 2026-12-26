import OMAStatements.S_mo_236486

/-!
Source: https://mathoverflow.net/questions/236486
Credit: @Kay0k1

Strict two-vertex Segal comparison for a fixed grafting profile. For bijective Segal maps onto matching pairs, a color-compatible map on corollas extends uniquely to trees commuting with the inner face exactly when it preserves substitution. This is a local set-level criterion, without a Quillen equivalence.
-/

open OMA.S_mo_236486

theorem OMA.solution : type_of% @OMA.S_mo_236486.main := by
  intro A B C D T U outA inA outB inB s r face other f g ho hi
  constructor
  · intro h
    let m : T → {p : B × B // outB p.1 = inB p.2} := fun t =>
      ⟨(f (s t).val.1, f (s t).val.2),
        (ho _).trans ((congrArg g (s t).property).trans (hi _).symm)⟩
    refine ⟨fun t => r.symm (m t), ?_, ?_⟩
    · intro t
      constructor
      · rw [r.apply_symm_apply]
      · have ht := h _ _ (s t).property
        change f (face (s.symm (s t))) = other (r.symm (m t)) at ht
        rwa [s.symm_apply_apply] at ht
    · intro F hF
      funext t
      apply r.injective
      rw [r.apply_symm_apply]
      exact Subtype.ext (hF t).1
  · rintro ⟨F,hF,_⟩ a b h
    rw [(hF _).2]
    apply congrArg other
    apply r.injective
    rw [r.apply_symm_apply]
    apply Subtype.ext
    rw [(hF _).1,s.apply_symm_apply]
