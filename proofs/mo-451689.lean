import OMAStatements.S_mo_451689
theorem partA (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (hc : Continuous f) (hs : Function.Surjective f) (hcl : IsClosedMap f)
    (hY : ConnectedSpace Y) (hfib : ∀ y : Y, IsConnected (f ⁻¹' {y})) : ConnectedSpace X := by
  obtain ⟨y⟩ := hY.toNonempty
  obtain ⟨x, -⟩ := hs y
  have hq := hcl.isQuotientMap hc hs
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨x, ?_⟩
  rw [← hq.isCoinducing.preimage_connectedComponent hfib x,
    Set.eq_univ_of_univ_subset (isPreconnected_univ.subset_connectedComponent (Set.mem_univ (f x))),
    Set.preimage_univ]
theorem partB (G H : Type) [Group G] [Group H] (φ : G →* H) :
    Function.Surjective φ ↔
      ∀ (Ω : Type) [MulAction H Ω], (∀ x y : Ω, ∃ h : H, h • x = y) →
        ∀ x y : Ω, ∃ g : G, φ g • x = y := by
  constructor
  · intro hs Ω _ htr x y
    obtain ⟨h, hh⟩ := htr x y
    obtain ⟨g, rfl⟩ := hs h
    exact ⟨g, hh⟩
  · intro hall h
    have htr : ∀ x y : H ⧸ φ.range, ∃ k : H, k • x = y := by
      intro x y
      induction x using QuotientGroup.induction_on with
      | H a =>
        induction y using QuotientGroup.induction_on with
        | H b =>
          refine ⟨b * a⁻¹, ?_⟩
          rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right]
    obtain ⟨g, hg⟩ := hall (H ⧸ φ.range) htr ((1 : H) : H ⧸ φ.range) (h : H ⧸ φ.range)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq] at hg
    obtain ⟨g', hg'⟩ := hg
    refine ⟨g * g', ?_⟩
    rw [map_mul, hg', mul_inv_cancel_left]
theorem OMA.solution : type_of% @OMA.S_mo_451689.main :=
  ⟨fun X Y _ _ f hc hs hcl hY hfib => partA X Y f hc hs hcl hY hfib,
    fun G H _ _ φ => partB G H φ⟩
