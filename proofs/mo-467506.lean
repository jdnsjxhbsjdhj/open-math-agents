import OMAStatements.S_mo_467506

open OMA.S_mo_467506

private theorem fg_of_ker_fg {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) (hB : AddGroup.FG B) (hk : f.ker.FG) : AddGroup.FG A := by
  letI := Module.Finite.iff_addGroup_fg.mpr hB
  apply Module.Finite.iff_addGroup_fg.mp
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker f ?_ ?_⟩
  · simpa only [Submodule.map_top] using IsNoetherian.noetherian f.range
  · simpa only [top_inf_eq] using hk

private theorem fg_of_injective_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f) (hB : AddGroup.FG B) : AddGroup.FG A := by
  letI := Module.Finite.iff_addGroup_fg.mpr hB
  exact Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_injective f.toIntLinearMap hf)

theorem OMA.solution : type_of% @OMA.S_mo_467506.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B C _ _ _ f g h
    refine ⟨?_, ?_, ?_⟩
    · intro hA hC
      letI := Module.Finite.iff_addGroup_fg.mpr hA
      apply fg_of_ker_fg g.toIntLinearMap hC
      rw [g.coe_toIntLinearMap_ker, h, ← f.coe_toIntLinearMap_range]
      exact Submodule.fg_range f.toIntLinearMap
    · intro hB hg
      exact AddGroup.fg_of_surjective hg
    · intro hB hf
      exact fg_of_injective_map f hf hB
  · intro A B _ _ f g d hd
    refine ⟨?_, ?_⟩
    · rintro hB ⟨S, hS⟩
      apply fg_of_ker_fg f.toIntLinearMap hB
      let T := (AddSubgroup.closure (S : Set A)).toIntSubmodule
      have hT : T.FG := by
        apply (Submodule.fg_iff_addSubgroup_fg T).mpr
        rw [AddSubgroup.toIntSubmodule_toAddSubgroup]
        exact ⟨S, rfl⟩
      letI := isNoetherian_of_fg_of_noetherian T hT
      have hle : f.toIntLinearMap.ker ≤ T := by
        intro x hx
        change f x = 0 at hx
        exact (hS x).mp (by rw [← hd, hx, map_zero])
      exact Module.Finite.iff_fg.mp
        (Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))
    · intro hB ht
      have hf : Function.Injective f := by
        intro x y hxy
        apply sub_eq_zero.mp
        apply ht
        rw [← hd, map_sub, hxy, sub_self, map_zero]
      exact ⟨hf, fg_of_injective_map f hf hB⟩
  · intro h
    have ht : IsAddTorsion (ℕ → ZMod 2) := IsAddTorsion.module_of_finite (ZMod 2) (ℕ → ZMod 2)
    exact (AddCommGroup.finite_of_fg_isAddTorsion (ℕ → ZMod 2) ht).false
  · intro K Pic _ _ incl rank det sec hrs hds hri hdi hk
    let F : K →+ ℤ × Pic := rank.prod det
    have hinj : Function.Injective F := by
      intro x y hxy
      have hr : rank x = rank y := congrArg Prod.fst hxy
      have hd : det x = det y := congrArg Prod.snd hxy
      have hm : x - y ∈ rank.ker := by
        change rank (x - y) = 0
        rw [map_sub, hr, sub_self]
      rw [hk] at hm
      obtain ⟨p, hp⟩ := hm
      have hp0 : p = 0 := by rw [← hdi p, hp, map_sub, hd, sub_self]
      apply sub_eq_zero.mp
      rw [← hp, hp0, map_zero]
    have hsurj : Function.Surjective F := by
      rintro ⟨n, p⟩
      refine ⟨sec n + incl p, Prod.ext ?_ ?_⟩
      · change rank (sec n + incl p) = n
        rw [map_add, hrs, hri, add_zero]
      · change det (sec n + incl p) = p
        rw [map_add, hds, hdi, zero_add]
    let E := AddEquiv.ofBijective F ⟨hinj, hsurj⟩
    have hfg : AddGroup.FG K ↔ AddGroup.FG Pic := by
      constructor
      · intro hK
        exact AddGroup.fg_of_surjective (f := det) (fun p => ⟨incl p, hdi p⟩)
      · intro hPic
        exact AddGroup.fg_of_surjective (f := E.symm.toAddMonoidHom) E.symm.surjective
    exact ⟨⟨E⟩, hfg, fun _ => hfg.mpr (by infer_instance)⟩
  · intro P Q _ _ _ _ _ _
    constructor
    · constructor
      · rintro ⟨e⟩
        exact e.finrank_eq
      · exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    · intro M _ _ _ i p hi hp he
      have hex := LinearMap.exact_iff.mpr he
      obtain ⟨sec, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
      let e := hex.splitSurjectiveEquiv hi ⟨sec, hs⟩
      exact e.val.finrank_eq.trans Module.finrank_prod
