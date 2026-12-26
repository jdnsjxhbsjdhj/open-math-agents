import OMAStatements.S_mo_255776
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255776.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y F _ _ _ f hf hlt
    have hfib : ∀ y : Y, Nonempty ({ x : X // f x = y } ≃ₜ F) := by
      intro y
      obtain ⟨U, _, hyU, φ, hφ⟩ := hlt.triv y
      have key : ∀ p : U × F, f (φ.symm p).1 = p.1.1 := by
        intro p
        have h := hφ (φ.symm p)
        rw [φ.apply_symm_apply] at h
        exact h.symm
      have hmem : ∀ x : { x : X // f x = y }, f x.1 ∈ U := fun x => by
        rw [x.2]; exact hyU
      refine ⟨{
        toFun := fun x => (φ ⟨x.1, hmem x⟩).2
        invFun := fun z => ⟨(φ.symm (⟨y, hyU⟩, z)).1, key _⟩
        left_inv := ?_
        right_inv := ?_
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }⟩
      · intro x
        apply Subtype.ext
        have h : ((⟨y, hyU⟩ : U), (φ ⟨x.1, hmem x⟩).2) = φ ⟨x.1, hmem x⟩ :=
          Prod.ext (Subtype.ext ((hφ ⟨x.1, hmem x⟩).trans x.2).symm) rfl
        change (φ.symm ((⟨y, hyU⟩ : U), (φ ⟨x.1, hmem x⟩).2)).1 = x.1
        rw [h, φ.symm_apply_apply]
      · intro z
        change (φ (φ.symm ((⟨y, hyU⟩ : U), z))).2 = z
        rw [φ.apply_symm_apply]
    refine ⟨hfib, ?_, ?_, ?_⟩
    · intro V hV
      rw [isOpen_iff_forall_mem_open]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨U, hU, hyU, φ, hφ⟩ := hlt.triv (f x)
      have ho : IsOpenMap (fun x : { x : X // f x ∈ U } => (φ x).1.1) :=
        hU.isOpenMap_subtype_val.comp (isOpenMap_fst.comp φ.isOpenMap)
      refine ⟨_, ?_, ho _ (hV.preimage continuous_subtype_val), ⟨⟨x, hyU⟩, hx, hφ _⟩⟩
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z.1, hz, (hφ z).symm⟩
    · rintro ⟨z⟩ y
      obtain ⟨e⟩ := hfib y
      exact ⟨(e.symm z).1, (e.symm z).2⟩
    · intro W _
      refine ⟨fun y => ?_⟩
      obtain ⟨U, hU, hyU, φ, hφ⟩ := hlt.triv y.1
      have key : ∀ p : U × F, f (φ.symm p).1 = p.1.1 := by
        intro p
        have h := hφ (φ.symm p)
        rw [φ.apply_symm_apply] at h
        exact h.symm
      refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hyU, {
        toFun := fun x => (⟨⟨f x.1.1, x.1.2⟩, x.2⟩, (φ ⟨x.1.1, x.2⟩).2)
        invFun := fun p => ⟨⟨(φ.symm (⟨p.1.1.1, p.1.2⟩, p.2)).1, by
          rw [key]; exact p.1.1.2⟩, by
          change f (φ.symm (⟨p.1.1.1, p.1.2⟩, p.2)).1 ∈ U
          rw [key]; exact p.1.2⟩
        left_inv := ?_
        right_inv := ?_
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }, fun x => rfl⟩
      · intro x
        apply Subtype.ext
        apply Subtype.ext
        have h : ((⟨f x.1.1, x.2⟩ : U), (φ ⟨x.1.1, x.2⟩).2) = φ ⟨x.1.1, x.2⟩ :=
          Prod.ext (Subtype.ext (hφ ⟨x.1.1, x.2⟩).symm) rfl
        change (φ.symm ((⟨f x.1.1, x.2⟩ : U), (φ ⟨x.1.1, x.2⟩).2)).1 = x.1.1
        rw [h, φ.symm_apply_apply]
      · intro p
        refine Prod.ext (Subtype.ext (Subtype.ext (key _))) ?_
        change (φ (φ.symm ((⟨p.1.1.1, p.1.2⟩ : U), p.2))).2 = p.2
        rw [φ.apply_symm_apply]
  · intro X Y _ _ f hf
    exact ⟨hf.isClosedMap.isClosed_range, hf.isClosedMap.isClosed_range.isOpen_compl⟩
  · intro X Y _ _ _ _ f hf ho
    exact Set.range_eq_univ.mp
      (IsClopen.eq_univ ⟨hf.isClosedMap.isClosed_range, ho.isOpen_range⟩ (Set.range_nonempty f))
