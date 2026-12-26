import OMAStatements.S_mo_254001

open OMA.S_mo_254001 unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_254001.main := by
  intro E S X0 _ _ _ p i r hlift hS hri _hir b x
  have hfib : Function.Surjective (FundamentalGroup.map (fibreIncl p b) x) := by
    intro g
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
    have hx : p x.1 = b := x.2
    let δ : Path b b := (γ.map p.continuous).cast hx.symm hx.symm
    have hn : Path.Homotopic δ (Path.refl b) := SimplyConnectedSpace.paths_homotopic δ (Path.refl b)
    obtain ⟨H⟩ := hn
    obtain ⟨G, hG, hbot, hleft, hright⟩ := hlift H.toHomotopy.toContinuousMap γ.toContinuousMap
      (ContinuousMap.const I x.1) (ContinuousMap.const I x.1)
      (fun s => by
        change p (γ s) = H (0, s)
        rw [H.apply_zero]; rfl)
      (fun t => by
        change p x.1 = H (t, 0)
        rw [H.source, hx])
      (fun t => by
        change p x.1 = H (t, 1)
        rw [H.target, hx])
      γ.source.symm
      γ.target.symm
    have htop : ∀ s : I, G (1, s) ∈ p ⁻¹' {b} := by
      intro s
      change p (G (1, s)) = b
      rw [hG]
      change H (1, s) = b
      rw [H.apply_one]; rfl
    let β : Path x x :=
      { toFun := fun s => ⟨G (1, s), htop s⟩
        continuous_toFun := (G.continuous.comp (by fun_prop)).subtype_mk _
        source' := Subtype.ext (hleft 1)
        target' := Subtype.ext (hright 1) }
    have hhom : Path.Homotopic γ (β.map (fibreIncl p b).continuous) := by
      refine ⟨{ toContinuousMap := G, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
      · intro s; exact hbot s
      · intro s; rfl
      · intro t s hs
        rcases hs with rfl | hs
        · exact (hleft t).trans γ.source.symm
        · rw [Set.mem_singleton_iff] at hs
          subst hs
          exact (hright t).trans γ.target.symm
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β), ?_⟩
    have : FundamentalGroup.toPath g = Path.Homotopic.Quotient.mk (β.map (fibreIncl p b).continuous) := by
      rw [← hγ]
      exact Quotient.sound hhom
    exact (congrArg FundamentalGroup.fromPath this).symm
  refine ⟨hfib, ?_⟩
  have hr : Function.Surjective (FundamentalGroup.map r x.1) := by
    intro g
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
    have hri' : ∀ y, r (i y) = y := fun y => by
      have := DFunLike.congr_fun hri y
      simpa using this
    obtain ⟨H⟩ := _hir
    let α : Path (i (r x.1)) x.1 :=
      { toFun := fun t => H (t, x.1)
        continuous_toFun := H.continuous.comp (by fun_prop)
        source' := by simp
        target' := by simp }
    let β : Path (r x.1) (r x.1) := (α.map r.continuous).cast (hri' _).symm rfl
    let δ : Path (r x.1) (r x.1) := (β.trans γ).trans β.symm
    let ε : Path x.1 x.1 := (α.symm.trans (δ.map i.continuous)).trans α
    have e : ε.map r.continuous = (β.symm.trans δ).trans β := by
      ext t
      simp only [ε, Path.map_coe, Function.comp, Path.trans_apply]
      split_ifs
      · rfl
      · simp only [Path.map_coe, Function.comp, hri']
      · rfl
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ε), ?_⟩
    have : Path.Homotopic.Quotient.mk (ε.map r.continuous) = FundamentalGroup.toPath g := by
      rw [e, ← hγ]
      change _ = Path.Homotopic.Quotient.mk γ
      simp only [δ, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    exact congrArg FundamentalGroup.fromPath this
  exact hr.comp hfib
