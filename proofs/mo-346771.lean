import OMAStatements.S_mo_346771

open OMA.S_mo_346771 Bundle Topology Set

namespace Work346771

section
variable {M : Type} [TopologicalSpace M] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E]

theorem openImage (V : Set (DualTot F E)) (hV : IsOpen V) : IsOpen (TotalSpace.proj '' V) :=
  FiberBundle.isOpenMap_proj (F →L[ℝ] ℝ) (fun x => E x →L[ℝ] Bundle.Trivial M ℝ x) V hV

/-- A point of the closure of the polar set lying over `tau V` is in the polar set: extend the
covector to a continuous local section of the dual bundle, which stays in `V`. -/
theorem relClosed (V : Set (DualTot F E)) (hV : IsOpen V) (p : TotalSpace F E)
    (hp : p ∈ closure (polar F E V)) (hτ : p.proj ∈ TotalSpace.proj '' V) :
    p ∈ polar F E V := by
  refine ⟨by obtain ⟨x, hx, h⟩ := hτ; exact ⟨x, hx, h⟩, fun ξ hξ => ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  let e := trivializationAt (F →L[ℝ] ℝ) (fun x => E x →L[ℝ] Bundle.Trivial M ℝ x) p.proj
  have hb : p.proj ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  let c : F →L[ℝ] ℝ := (e ⟨p.proj, ξ⟩).2
  let s : ∀ b : M, E b →L[ℝ] Bundle.Trivial M ℝ b := fun b => e.symm b c
  have hs0 : s p.proj = ξ := e.symm_apply_apply_mk hb ξ
  have hnear : ∀ᶠ q : TotalSpace F E in 𝓝 p, q.proj ∈ e.baseSet :=
    (FiberBundle.continuous_proj F E).continuousAt.eventually (e.open_baseSet.mem_nhds hb)
  have hs : ContinuousAt (fun q : TotalSpace F E =>
      (TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x => E x →L[ℝ] Bundle.Trivial M ℝ x)
        q.proj (s q.proj))) p := by
    have h1 : ContinuousAt (fun q : TotalSpace F E =>
        e.toOpenPartialHomeomorph.symm (q.proj, c)) p := by
      refine ContinuousAt.comp (f := fun q : TotalSpace F E => (q.proj, c))
        (e.toOpenPartialHomeomorph.continuousAt_symm ?_) ?_
      · exact e.mem_target.2 hb
      · exact (FiberBundle.continuous_proj F E).continuousAt.prodMk continuousAt_const
    refine h1.congr ?_
    filter_upwards [hnear] with q hq
    exact (e.mk_symm hq c).symm
  have hV' : ∀ᶠ q : TotalSpace F E in 𝓝 p, (⟨q.proj, s q.proj⟩ : DualTot F E) ∈ V := by
    refine hs.eventually (hV.mem_nhds ?_)
    change (⟨p.proj, s p.proj⟩ : DualTot F E) ∈ V
    rw [hs0]; exact hξ
  have hev : ContinuousAt (fun q : TotalSpace F E =>
      (TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.proj (s q.proj q.snd))) p :=
    ContinuousAt.clm_bundle_apply (F₁ := F) (F₂ := ℝ) (E₁ := E) (E₂ := Bundle.Trivial M ℝ)
      hs (continuousAt_id (x := p))
  have hev2 : ContinuousAt (fun q : TotalSpace F E => (s q.proj q.snd : ℝ)) p :=
    ((Bundle.Trivial.homeomorphProd M ℝ).continuous.continuousAt.comp hev).snd
  have hlt : ∀ᶠ q : TotalSpace F E in 𝓝 p, (s q.proj q.snd : ℝ) < 0 := by
    refine hev2.eventually (isOpen_Iio.mem_nhds ?_)
    change (s p.proj p.snd : ℝ) < 0
    rw [hs0]; exact hneg
  obtain ⟨q, hq, hq2⟩ := ((mem_closure_iff_frequently.1 hp).and_eventually (hV'.and hlt)).exists
  exact absurd (hq.2 _ hq2.1) (not_le.2 hq2.2)

theorem closedIff (V : Set (DualTot F E)) (hV : IsOpen V) :
    IsClosed (polar F E V) ↔ IsClosed (TotalSpace.proj '' V) := by
  constructor
  · intro h
    have h0 : Continuous (zeroSection F E) := by
      exact Bundle.Trivialization.continuous_zeroSection ℝ
    have : TotalSpace.proj '' V = zeroSection F E ⁻¹' polar F E V := by
      ext m
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun ξ _ => by
          change (0 : ℝ) ≤ ξ 0
          rw [map_zero]⟩
      · rintro ⟨⟨x, hx, h⟩, -⟩
        exact ⟨x, hx, h⟩
    rw [this]
    exact h.preimage h0
  · intro h
    refine isClosed_of_closure_subset fun p hp => relClosed V hV p hp ?_
    have h2 : IsClosed (TotalSpace.proj ⁻¹' (TotalSpace.proj '' V) : Set (TotalSpace F E)) :=
      h.preimage (FiberBundle.continuous_proj F E)
    refine closure_minimal ?_ h2 hp
    rintro q ⟨⟨x, hx, hq⟩, -⟩
    exact ⟨x, hx, hq⟩

end

end Work346771

open Work346771

theorem OMA.solution : type_of% @OMA.S_mo_346771.main := by
  refine ⟨?_, ?_⟩
  · intro M _ F _ _ E _ _ _ _ _ _ V hV
    refine ⟨openImage V hV, ⟨closure (polar F E V), isClosed_closure, ?_⟩, closedIff V hV, ?_⟩
    · ext p
      constructor
      · intro hp
        obtain ⟨x, hx, h⟩ := hp.1
        exact ⟨subset_closure hp, ⟨x, hx, h⟩⟩
      · rintro ⟨h1, h2⟩
        exact relClosed V hV p h1 h2
    · intro _
      rw [closedIff V hV]
      constructor
      · intro h
        rcases isClopen_iff.1 ⟨h, openImage V hV⟩ with h | h
        · exact Or.inl (image_eq_empty.1 h)
        · exact Or.inr h
      · rintro (h | h)
        · rw [h, image_empty]; exact isClosed_empty
        · rw [h]; exact isClosed_univ
  · let Φ : DualTot ℝ (Bundle.Trivial ℝ ℝ) → ℝ × ℝ := fun x => (x.proj, x.snd (1 : ℝ))
    have hΦ : Continuous Φ := by
      have h1 : Continuous (fun x : DualTot ℝ (Bundle.Trivial ℝ ℝ) => x.proj) :=
        FiberBundle.continuous_proj _ _
      refine h1.prodMk ?_
      have h2 : Continuous (fun x : DualTot ℝ (Bundle.Trivial ℝ ℝ) =>
          TotalSpace.mk' ℝ (E := Bundle.Trivial ℝ ℝ) x.proj (1 : ℝ)) :=
        (Bundle.Trivial.homeomorphProd ℝ ℝ).symm.continuous.comp (h1.prodMk continuous_const)
      have h3 := Continuous.clm_bundle_apply (F₁ := ℝ) (F₂ := ℝ) (E₁ := Bundle.Trivial ℝ ℝ)
        (E₂ := Bundle.Trivial ℝ ℝ) (b := fun x : DualTot ℝ (Bundle.Trivial ℝ ℝ) => x.proj)
        (ϕ := fun x => x.snd) continuous_id h2
      exact ((Bundle.Trivial.homeomorphProd ℝ ℝ).continuous.comp h3).snd
    let V : Set (DualTot ℝ (Bundle.Trivial ℝ ℝ)) := Φ ⁻¹' (Ioi 0 ×ˢ Ioi 0)
    have hV : IsOpen V := (isOpen_Ioi.prod isOpen_Ioi).preimage hΦ
    have mem : ∀ (m : ℝ) (ξ : ℝ →L[ℝ] ℝ), (⟨m, ξ⟩ : DualTot ℝ (Bundle.Trivial ℝ ℝ)) ∈ V ↔
        0 < m ∧ 0 < ξ 1 := fun m ξ => Iff.rfl
    refine ⟨V, hV, ⟨⟨1, ContinuousLinearMap.id ℝ ℝ⟩, (mem _ _).2 ⟨one_pos, one_pos⟩⟩, ?_, ?_⟩
    · intro m
      refine ⟨?_, ?_⟩
      · intro x hx y hy a b ha hb hab
        have hx' := (mem _ _).1 hx
        have hy' := (mem _ _).1 hy
        refine (mem _ _).2 ⟨hx'.1, ?_⟩
        have h1 := hx'.2
        have h2 := hy'.2
        change 0 < a * x 1 + b * y 1
        rcases ha.eq_or_lt with h | h
        · have : b = 1 := by linarith
          rw [← h, this]; linarith
        · have := mul_pos h h1
          have := mul_nonneg hb h2.le
          linarith
      · intro ξ c hc h
        have h' := (mem _ _).1 h
        exact (mem _ _).2 ⟨h'.1, mul_pos hc h'.2⟩
    · rw [closedIff V hV]
      have : TotalSpace.proj '' V = Ioi (0 : ℝ) := by
        ext m
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx.1
        · intro hm
          exact ⟨⟨m, ContinuousLinearMap.id ℝ ℝ⟩, (mem _ _).2 ⟨hm, one_pos⟩, rfl⟩
      rw [this]
      intro h
      have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact self_mem_Ici
      rw [h.closure_eq] at h0
      exact lt_irrefl (0 : ℝ) h0
