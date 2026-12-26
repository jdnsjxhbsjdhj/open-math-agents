import OMAStatements.S_mo_254560

open OMA.S_mo_254560 Filter Topology

namespace OMA.P_mo_254560

section Splitting

variable {X Z Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A surjection whose restriction to the first factor is Fredholm has a bounded right inverse,
hence a complemented kernel. -/
theorem ker_compl (T : X × Z →L[ℝ] Y)
    (hD : (T.comp (ContinuousLinearMap.inl ℝ X Z)).IsFredholm)
    (hT : Function.Surjective T) : T.ker.ClosedComplemented := by
  obtain ⟨pkg⟩ := hD.nonempty_fredholmPackage
  let P := pkg.decCodom.proj
  let S : Y →L[ℝ] X := (pkg.decDom.X₁.subtypeL.comp
    (pkg.equiv.symm : pkg.decCodom.X₁ →L[ℝ] pkg.decDom.X₁)).comp P
  have hS : ∀ y, T (S y, 0) = (P y : Y) := by
    intro y
    have h1 := congrArg (fun L : X →L[ℝ] Y => L (S y)) pkg.eq_equiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h1
    rw [h1]
    have h2 : pkg.decDom.proj (S y) = pkg.equiv.symm (P y) :=
      Submodule.projectionOntoL_apply_left _ _
    rw [h2]
    simp
  have hG : ∀ y : Y, y - (P y : Y) ∈ pkg.decCodom.X₀ := by
    intro y
    rw [← Submodule.projectionOntoL_apply_eq_zero_iff pkg.decCodom.isTopCompl, map_sub]
    rw [Submodule.projectionOntoL_apply_left]
    exact sub_self _
  let G : Y →L[ℝ] pkg.decCodom.X₀ :=
    (ContinuousLinearMap.id ℝ Y - pkg.decCodom.X₁.subtypeL.comp P).codRestrict _ hG
  obtain ⟨g, hg⟩ := (T : X × Z →ₗ[ℝ] Y).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hT)
  have hfin := pkg.decCodom.finite_X₀
  let s : pkg.decCodom.X₀ →L[ℝ] X × Z :=
    LinearMap.toContinuousLinearMap (g.comp pkg.decCodom.X₀.subtype)
  have hs : ∀ y, T (s y) = (y : Y) := fun y => LinearMap.congr_fun hg (y : Y)
  let R : Y →L[ℝ] X × Z := (ContinuousLinearMap.inl ℝ X Z).comp S + s.comp G
  have hR : ∀ y, T (R y) = y := by
    intro y
    have h1 : R y = (S y, 0) + s (G y) := rfl
    have h2 : ((G y : pkg.decCodom.X₀) : Y) = y - (P y : Y) := rfl
    rw [h1, map_add, hS, hs, h2]
    abel
  have hker : ∀ x, (ContinuousLinearMap.id ℝ (X × Z) - R.comp T) x ∈ T.ker := by
    intro x
    change T (x - R (T x)) = 0
    rw [map_sub, hR, sub_self]
  refine ⟨(ContinuousLinearMap.id ℝ (X × Z) - R.comp T).codRestrict _ hker, ?_⟩
  intro x
  apply Subtype.ext
  change (x : X × Z) - R (T x) = x
  have : T (x : X × Z) = 0 := x.2
  rw [this, map_zero, sub_zero]

theorem decomp (T : X × Z →L[ℝ] Y) (x : X) (z : Z) : T (x, z) = T (x, 0) + T (0, z) := by
  rw [← map_add]
  simp

theorem equiv_ker (F : X × Z → Y) (p : X × Z) :
    Nonempty ((LinearMap.ker (paramProj F p)) ≃ₗ[ℝ] (derivX F p).ker) := by
  have hmem : ∀ a : LinearMap.ker (paramProj F p), (a : (fderiv ℝ F p).ker).1.1
      ∈ (derivX F p).ker := by
    intro a
    have h1 : (a : (fderiv ℝ F p).ker).1.2 = 0 := a.2
    have h2 : fderiv ℝ F p (a : (fderiv ℝ F p).ker).1 = 0 := (a : (fderiv ℝ F p).ker).2
    change fderiv ℝ F p ((a : (fderiv ℝ F p).ker).1.1, 0) = 0
    rw [← h1]
    exact h2
  let f : LinearMap.ker (paramProj F p) →ₗ[ℝ] (derivX F p).ker :=
    LinearMap.codRestrict _ ((LinearMap.fst ℝ X Z).comp
      ((fderiv ℝ F p).ker.subtype.comp (LinearMap.ker (paramProj F p)).subtype)) hmem
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro a b hab
    have h : (a : (fderiv ℝ F p).ker).1.1 = (b : (fderiv ℝ F p).ker).1.1 :=
      congrArg Subtype.val hab
    have h1 : (a : (fderiv ℝ F p).ker).1.2 = 0 := a.2
    have h2 : (b : (fderiv ℝ F p).ker).1.2 = 0 := b.2
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext h (h1.trans h2.symm)
  · intro x
    exact ⟨⟨⟨(x.1, 0), x.2⟩, rfl⟩, rfl⟩

theorem equiv_coker (F : X × Z → Y) (p : X × Z) (hT : Function.Surjective (fderiv ℝ F p)) :
    Nonempty ((Z ⧸ LinearMap.range (paramProj F p)) ≃ₗ[ℝ] (Y ⧸ (derivX F p).range)) := by
  let f : Z →ₗ[ℝ] (Y ⧸ (derivX F p).range) :=
    (Submodule.mkQ _).comp ((fderiv ℝ F p : X × Z →ₗ[ℝ] Y).comp (LinearMap.inr ℝ X Z))
  have hf : ∀ z, f z = Submodule.Quotient.mk (fderiv ℝ F p (0, z)) := fun z => rfl
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨⟨x, z⟩, hxz⟩ := hT y
    refine ⟨z, ?_⟩
    rw [hf, Submodule.Quotient.eq, ← hxz, decomp (fderiv ℝ F p) x z]
    refine ⟨-x, ?_⟩
    change fderiv ℝ F p (-x, 0) = _
    have : ((-x, 0) : X × Z) = -(x, 0) := by simp
    rw [this, map_neg]
    abel
  have hker : LinearMap.ker f = LinearMap.range (paramProj F p) := by
    ext z
    rw [LinearMap.mem_ker, hf, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x, hx⟩
      have hx' : fderiv ℝ F p (x, 0) = fderiv ℝ F p (0, z) := hx
      refine ⟨⟨(-x, z), ?_⟩, rfl⟩
      change fderiv ℝ F p (-x, z) = 0
      rw [decomp]
      have : ((-x, 0) : X × Z) = -(x, 0) := by simp
      rw [this, map_neg, hx']
      abel
    · rintro ⟨⟨⟨x, z'⟩, hx⟩, rfl⟩
      have hx' : fderiv ℝ F p (x, z') = 0 := hx
      rw [decomp] at hx'
      refine ⟨-x, ?_⟩
      change fderiv ℝ F p (-x, 0) = fderiv ℝ F p (0, z')
      have : ((-x, 0) : X × Z) = -(x, 0) := by simp
      rw [this, map_neg]
      exact neg_eq_of_add_eq_zero_right hx'
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)⟩

end Splitting

section Chart

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem chart (n : WithTop ℕ∞) (U : Set W) (F : W → Y) (p : W) (hn : 1 ≤ n) (hU : IsOpen U)
    (hF : ContDiffOn ℝ n F U) (hp : p ∈ U) (h0 : F p = 0)
    (hT : Function.Surjective (fderiv ℝ F p)) (hker : (fderiv ℝ F p).ker.ClosedComplemented) :
    ∃ Φ : OpenPartialHomeomorph W (Y × (fderiv ℝ F p).ker),
        p ∈ Φ.source ∧ Φ.source ⊆ U ∧ Φ p = 0 ∧
        ContDiffOn ℝ n Φ Φ.source ∧ ContDiffOn ℝ n Φ.symm Φ.target ∧
        (∀ q ∈ Φ.source, (Φ q).1 = F q) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hs : HasStrictFDerivAt F (fderiv ℝ F p) p :=
    (hF.contDiffAt (hU.mem_nhds hp)).hasStrictFDerivAt hn0
  have hr : (fderiv ℝ F p).range = ⊤ := LinearMap.range_eq_top.2 hT
  let Φ₀ := hs.implicitToOpenPartialHomeomorphOfComplemented F (fderiv ℝ F p) hr hker
  have hΦ₀ : ∀ q, Φ₀ q = (F q, Classical.choose hker (q - p)) := fun q =>
    hs.implicitToOpenPartialHomeomorphOfComplemented_apply hr hker q
  have hsmooth : ContDiffOn ℝ n Φ₀ U := by
    have : ContDiffOn ℝ n (fun q => (F q, Classical.choose hker (q - p))) U :=
      hF.prodMk (((Classical.choose hker).contDiff.comp
        (contDiff_id.sub contDiff_const)).contDiffOn)
    exact this.congr fun q _ => hΦ₀ q
  let N : Set (W →L[ℝ] Y × (fderiv ℝ F p).ker) :=
    Set.range ((↑) : (W ≃L[ℝ] Y × (fderiv ℝ F p).ker) → W →L[ℝ] Y × (fderiv ℝ F p).ker)
  have hN : IsOpen N := ContinuousLinearEquiv.isOpen
  have hO : IsOpen (U ∩ (fderiv ℝ Φ₀) ⁻¹' N) :=
    (hsmooth.continuousOn_fderiv_of_isOpen hU hn).isOpen_inter_preimage hU hN
  have hpO : p ∈ U ∩ (fderiv ℝ Φ₀) ⁻¹' N := by
    refine ⟨hp, ?_⟩
    have h := (HasStrictFDerivAt.implicitFunctionDataOfComplemented F (fderiv ℝ F p) hs hr
      hker).hasStrictFDerivAt
    exact ⟨_, (HasStrictFDerivAt.hasFDerivAt h).fderiv.symm⟩
  let Φ := Φ₀.restrOpen _ hO
  have hsrc : Φ.source = Φ₀.source ∩ (U ∩ (fderiv ℝ Φ₀) ⁻¹' N) := Φ₀.restrOpen_source _ hO
  have hfun : ∀ q, Φ q = Φ₀ q := fun q => rfl
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsrc]
    exact ⟨hs.mem_implicitToOpenPartialHomeomorphOfComplemented_source hr hker, hpO⟩
  · rw [hsrc]
    exact fun q hq => hq.2.1
  · rw [hfun, hΦ₀, h0, sub_self, map_zero]
    rfl
  · rw [hsrc]
    exact hsmooth.mono fun q hq => hq.2.1
  · intro y hy
    apply ContDiffAt.contDiffWithinAt
    have hq : Φ.symm y ∈ Φ₀.source ∩ (U ∩ (fderiv ℝ Φ₀) ⁻¹' N) := by
      rw [← hsrc]
      exact Φ.map_target hy
    obtain ⟨e, he⟩ := hq.2.2
    have hc : ContDiffAt ℝ n Φ₀ (Φ.symm y) := hsmooth.contDiffAt (hU.mem_nhds hq.2.1)
    refine Φ.contDiffAt_symm (f₀' := e) hy ?_ hc
    rw [he]
    exact (hc.differentiableAt hn0).hasFDerivAt
  · intro q _
    rw [hfun, hΦ₀]

end Chart

section Formula

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasDerivAt_smul_cont {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (g : ℝ → W)
    (hg : ContinuousAt g 0) : HasDerivAt (fun t : ℝ => t • g t) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [slope_def_module]
  simp [smul_smul, ht']

theorem formula (j : E →L[ℝ] E) (J Y : V → V →L[ℝ] V) (u ξ : E → V) (z : E)
    (hu : DifferentiableAt ℝ u z) (hξ : DifferentiableAt ℝ ξ z)
    (hJ : DifferentiableAt ℝ J (u z)) (hY : ContinuousAt Y (u z)) :
    HasDerivAt (fun t : ℝ => dbar j (fun v => J v + t • Y v) (fun w => u w + t • ξ w) z)
        (linD j J u ξ z + (1 / 2 : ℝ) • (Y (u z)).comp ((fderiv ℝ u z).comp j)) 0 := by
  have hd : ∀ t : ℝ, fderiv ℝ (fun w => u w + t • ξ w) z = fderiv ℝ u z + t • fderiv ℝ ξ z := by
    intro t
    exact (hu.hasFDerivAt.add (hξ.hasFDerivAt.const_smul t)).fderiv
  have hpath : HasDerivAt (fun t : ℝ => u z + t • ξ z) (ξ z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ξ z)).const_add (u z)
  have h00 : u z + (0 : ℝ) • ξ z = u z := by simp
  have hdu : HasDerivAt (fun t : ℝ => fderiv ℝ u z + t • fderiv ℝ ξ z) (fderiv ℝ ξ z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ ξ z)).const_add (fderiv ℝ u z)
  have hduj : HasDerivAt (fun t : ℝ => (fderiv ℝ u z + t • fderiv ℝ ξ z).comp j)
      ((fderiv ℝ ξ z).comp j) 0 := by
    have h := hdu.clm_comp (hasDerivAt_const (0 : ℝ) j)
    simpa using h
  have hJt : HasDerivAt (fun t : ℝ => J (u z + t • ξ z)) (fderiv ℝ J (u z) (ξ z)) 0 := by
    have h1 : HasFDerivAt J (fderiv ℝ J (u z)) (u z + (0 : ℝ) • ξ z) := by
      rw [h00]
      exact hJ.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hpath
  have hYt : HasDerivAt (fun t : ℝ => t • Y (u z + t • ξ z)) (Y (u z)) 0 := by
    have h1 : ContinuousAt (fun t : ℝ => Y (u z + t • ξ z)) 0 := by
      apply ContinuousAt.comp (g := Y) (f := fun t : ℝ => u z + t • ξ z)
      · rw [h00]
        exact hY
      · exact hpath.continuousAt
    have h2 := hasDerivAt_smul_cont _ h1
    rwa [h00] at h2
  have hmain := ((hdu.add ((hJt.add hYt).clm_comp hduj)).const_smul (1 / 2 : ℝ))
  have hfun : (fun t : ℝ => dbar j (fun v => J v + t • Y v) (fun w => u w + t • ξ w) z)
      = fun t : ℝ => (1 / 2 : ℝ) • ((fderiv ℝ u z + t • fderiv ℝ ξ z)
        + (J (u z + t • ξ z) + t • Y (u z + t • ξ z)).comp
          ((fderiv ℝ u z + t • fderiv ℝ ξ z).comp j)) := by
    funext t
    rw [dbar, hd]
  rw [hfun]
  refine HasDerivAt.congr_deriv hmain ?_
  unfold linD
  ext x
  simp
  module

theorem antilinear (j : E →L[ℝ] E) (J Y : V → V →L[ℝ] V) (u : E → V) (z : E)
    (hj : j.comp j = -ContinuousLinearMap.id ℝ E)
    (hJY : (J (u z)).comp (Y (u z)) = -(Y (u z)).comp (J (u z))) (hu : dbar j J u z = 0) :
    (J (u z)).comp ((Y (u z)).comp ((fderiv ℝ u z).comp j))
          = -((Y (u z)).comp ((fderiv ℝ u z).comp j)).comp j := by
  have h1 : ∀ x, fderiv ℝ u z x + J (u z) (fderiv ℝ u z (j x)) = 0 := by
    intro x
    have h := congrArg (fun L : E →L[ℝ] V => (2 : ℝ) • L x) hu
    simpa [dbar, smul_smul] using h
  ext x
  have h2 : J (u z) (Y (u z) (fderiv ℝ u z (j x))) = -Y (u z) (J (u z) (fderiv ℝ u z (j x))) :=
    congrArg (fun L : V →L[ℝ] V => L (fderiv ℝ u z (j x))) hJY
  have h3 : j (j x) = -x := congrArg (fun L : E →L[ℝ] E => L x) hj
  have h4 : J (u z) (fderiv ℝ u z (j x)) = -fderiv ℝ u z x :=
    eq_neg_of_add_eq_zero_right (h1 x)
  change J (u z) (Y (u z) (fderiv ℝ u z (j x))) = -Y (u z) (fderiv ℝ u z (j (j x)))
  rw [h2, h3, h4, map_neg, map_neg, map_neg]

end Formula

end OMA.P_mo_254560

theorem OMA.solution : type_of% @OMA.S_mo_254560.main := by
  refine ⟨?_, ?_⟩
  · intro X Z Y _ _ _ _ _ _ _ _ _ n U F p hn hU hF hp h0 hD hT
    exact ⟨OMA.P_mo_254560.chart n U F p hn hU hF hp h0 hT
      (OMA.P_mo_254560.ker_compl _ hD hT), OMA.P_mo_254560.equiv_ker F p,
      OMA.P_mo_254560.equiv_coker F p hT⟩
  · intro E V _ _ _ _ j J Y u ξ z hu hξ hJ hY
    exact ⟨OMA.P_mo_254560.formula j J Y u ξ z hu hξ hJ hY,
      OMA.P_mo_254560.antilinear j J Y u z⟩
