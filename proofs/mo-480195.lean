import OMAStatements.S_mo_480195

open OMA.S_mo_480195
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
universe w v u

theorem OMA.solution : type_of% @OMA.S_mo_480195.main := by
  refine ⟨?_, ?_⟩
  · intro C _ _ _ _ _ _ X
    have gen : ∀ T ∈ distTriang C, FreeAbelianGroup.of T.obj₂ - FreeAbelianGroup.of T.obj₁
        - FreeAbelianGroup.of T.obj₃ ∈ k0Rel C :=
      fun T hT => AddSubgroup.subset_closure ⟨T, hT, rfl⟩
    have h0 : FreeAbelianGroup.of (0 : C) ∈ k0Rel C := by
      have h := gen _ (contractible_distinguished (0 : C))
      simpa using neg_mem h
    have hrot : ∀ Y : C, FreeAbelianGroup.of (0 : C) - FreeAbelianGroup.of Y
        - FreeAbelianGroup.of (Y⟦(1 : ℤ)⟧) ∈ k0Rel C := by
      intro Y
      have h := gen _ (rot_of_distTriang _ (contractible_distinguished Y))
      dsimp only [Triangle.rotate, contractibleTriangle, Triangle.mk] at h
      exact h
    have h11 : FreeAbelianGroup.of ((X⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) - FreeAbelianGroup.of X ∈ k0Rel C := by
      have h := sub_mem (hrot X) (hrot (X⟦(1 : ℤ)⟧))
      convert h using 1
      abel
    have hiso : ∀ {Y Z : C}, (Y ≅ Z) → FreeAbelianGroup.of Z - FreeAbelianGroup.of Y ∈ k0Rel C := by
      intro Y Z e
      have hT : Triangle.mk e.hom (0 : Z ⟶ 0) 0 ∈ distTriang C :=
        isomorphic_distinguished _ (contractible_distinguished Y) _
          (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _)
            (by simp [Triangle.mk, contractibleTriangle]) (by simp [Triangle.mk, contractibleTriangle])
            (by simp [Triangle.mk, contractibleTriangle]))
      have h := add_mem (gen _ hT) h0
      convert h using 1
      simp [Triangle.mk]
    have e : (X⟦(2 : ℤ)⟧) ≅ (X⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
      (shiftFunctorAdd' C (1 : ℤ) 1 2 (by norm_num)).app X
    rw [QuotientAddGroup.eq_iff_sub_mem]
    have h := sub_mem h11 (hiso e)
    convert h using 1
    abel
  · intro A _ _ _
    refine ⟨(shiftEquiv (DerivedCategory A) (2 : ℤ)).isEquivalence_functor, fun M hM => ?_⟩
    have main : IsEmpty (((DerivedCategory.singleFunctor A 0).obj M)⟦(2 : ℤ)⟧
        ≅ (DerivedCategory.singleFunctor A 0).obj M) := by
      refine ⟨fun e => hM ?_⟩
      set X := (DerivedCategory.singleFunctor A 0).obj M with hX
      have hge : X.IsGE 0 := by
        rw [hX]
        infer_instance
      have hle : X.IsLE 0 := by
        rw [hX]
        infer_instance
      have h2 : (X⟦(2 : ℤ)⟧).IsLE (-2) :=
        DerivedCategory.TStructure.t.isLE_shift X 0 2 (-2) (by norm_num)
      have h3 : X.IsLE (-2) := DerivedCategory.TStructure.t.isLE_of_iso e (-2)
      have h4 : IsZero X := DerivedCategory.TStructure.t.isZero X (-2) 0 (by norm_num)
      have h5 := (DerivedCategory.homologyFunctor A 0).map_isZero h4
      exact h5.of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).app M).symm
    exact ⟨main, ⟨fun e => main.elim (e.app _)⟩⟩
