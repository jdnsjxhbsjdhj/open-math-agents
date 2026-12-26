import OMAStatements.S_mo_122556
open OMA.S_mo_122556

namespace OMA.H4

open AlgebraicGeometry CategoryTheory

universe u

theorem regularScheme_spec (R : CommRingCat.{u}) [IsRegularRing R] :
    RegularScheme (Spec R) := fun (x : PrimeSpectrum R) =>
  have : IsRegularLocalRing (Localization.AtPrime x.asIdeal) :=
    IsRegularRing.isRegularLocalRing_localization x.asIdeal
  IsRegularLocalRing.of_ringEquiv (Spec.stalkIso R x).symm.commRingCatIsoToRingEquiv

theorem regularScheme_of_isOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (hX : RegularScheme X) : RegularScheme U := fun x =>
  have : IsRegularLocalRing (X.presheaf.stalk (j x)) := hX (j x)
  IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv

theorem isRegularLocalRing_of_regularScheme_spec (R : CommRingCat.{u})
    (h : RegularScheme (Spec R)) (p : PrimeSpectrum R) :
    IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
  have : IsRegularLocalRing ((Spec R).presheaf.stalk p) := h p
  IsRegularLocalRing.of_ringEquiv (Spec.stalkIso R p).commRingCatIsoToRingEquiv

theorem isRegularLocalRing_of_isAffineOpen {X : Scheme.{u}} (hX : RegularScheme X)
    {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) :
    IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
  isRegularLocalRing_of_regularScheme_spec _
    (regularScheme_of_isOpenImmersion hU.fromSpec hX) p

/-- Regularity at a point in the image of an open immersion from a regular scheme. -/
theorem isRegularLocalRing_stalk_of_isOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (hU : RegularScheme U) (x : U) :
    IsRegularLocalRing (X.presheaf.stalk (j x)) :=
  have : IsRegularLocalRing (U.presheaf.stalk x) := hU x
  IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap x)).symm.commRingCatIsoToRingEquiv

theorem isRegularRing_of_isAffineOpen {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : RegularScheme X) {U : X.Opens} (hU : IsAffineOpen U) : IsRegularRing Γ(X, U) :=
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  isRegularRing_iff.mpr fun p hp => isRegularLocalRing_of_isAffineOpen hX hU ⟨p, hp⟩

theorem regularScheme_affineSpace_spec (n : Type u) [Finite n] (R : CommRingCat.{u})
    [IsRegularRing R] : RegularScheme 𝔸(n; Spec R) :=
  have : IsRegularRing (CommRingCat.of (MvPolynomial n R)) :=
    MvPolynomial.isRegularRing_of_isRegularRing R
  regularScheme_of_isOpenImmersion (AffineSpace.SpecIso n R).hom (regularScheme_spec _)

theorem regularScheme_affineSpace (n : Type) [Finite n] {Y : Scheme.{0}}
    [IsLocallyNoetherian Y] (hY : RegularScheme Y) : RegularScheme 𝔸(n; Y) := by
  intro z
  obtain ⟨U, hU, hzU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((𝔸(n; Y) ↘ Y) z)) isOpen_univ
  obtain ⟨U, hU, rfl⟩ := hU
  have hU : IsAffineOpen U := hU
  have := isRegularRing_of_isAffineOpen hY hU
  have hz : (𝔸(n; Y) ↘ Y) z ∈ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]; exact hzU
  obtain ⟨y, hy⟩ := hz
  have hp := AffineSpace.isPullback_map (n := n) hU.fromSpec
  have : IsOpenImmersion (AffineSpace.map n hU.fromSpec) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hp.flip inferInstance
  obtain ⟨w, rfl, -⟩ := Scheme.exists_preimage_of_isPullback hp z y hy.symm
  exact isRegularLocalRing_stalk_of_isOpenImmersion _ (regularScheme_affineSpace_spec n _) w

theorem isLocallyNoetherian_of_locallyOfFiniteType {Y S : Scheme.{u}} (g : Y ⟶ S)
    [LocallyOfFiniteType g] [AlgebraicGeometry.IsNoetherian S] : IsLocallyNoetherian Y :=
  LocallyOfFiniteType.isLocallyNoetherian g

end OMA.H4


namespace OMA.H5

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem main_of_embedding {S X Y : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    [LocallyOfFiniteType g] [QuasiCompact g] (n : ℕ) (j : X ⟶ 𝔸(Fin n; S))
    [IsClosedImmersion j] (hj : j ≫ 𝔸(Fin n; S) ↘ S = f)
    (hreg : RegularScheme 𝔸(Fin n; Y)) :
    ∃ (T : Scheme.{0}) (h : T ⟶ S) (i : pullback f g ⟶ T),
      RegularScheme T ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧
      IsClosedImmersion i ∧ i ≫ h = pullback.fst f g ≫ f := by
  subst hj
  have t := AffineSpace.isPullback_map (n := Fin n) g
  have s := IsPullback.of_hasPullback (j ≫ 𝔸(Fin n; S) ↘ S) g
  have sq := IsPullback.of_bot' s t
  refine ⟨𝔸(Fin n; Y), 𝔸(Fin n; Y) ↘ Y ≫ g, _, hreg, inferInstance, inferInstance,
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq inferInstance, ?_⟩
  rw [IsPullback.lift_snd_assoc, pullback.condition]

theorem embedding_of_affine {S X : Scheme.{0}} [IsAffine S] [IsAffine X] (f : X ⟶ S)
    [LocallyOfFiniteType f] :
    ∃ (n : ℕ) (j : X ⟶ 𝔸(Fin n; S)), IsClosedImmersion j ∧ j ≫ 𝔸(Fin n; S) ↘ S = f := by
  have hf : f.appTop.hom.FiniteType :=
    HasRingHomProperty.appTop @LocallyOfFiniteType f inferInstance
  let : Algebra Γ(S, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hf
  let j : X ⟶ 𝔸(Fin n; S) := AffineSpace.homOfVector f (fun i => φ (MvPolynomial.X i))
  have hj : j ≫ 𝔸(Fin n; S) ↘ S = f := AffineSpace.homOfVector_over _ _
  refine ⟨n, j, IsClosedImmersion.of_surjective_of_isAffine j ?_, hj⟩
  have key : j.appTop.hom.comp (MvPolynomial.eval₂Hom (𝔸(Fin n; S) ↘ S).appTop.hom
      (AffineSpace.coord S)) = φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1 : j.appTop.hom ((𝔸(Fin n; S) ↘ S).appTop.hom r) = f.appTop.hom r := by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, hj]
      rw [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, h1]
      exact (φ.commutes r).symm
    · intro i
      rw [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      exact AffineSpace.homOfVector_appTop_coord _ _ i
  intro x
  obtain ⟨p, rfl⟩ := hφ x
  exact ⟨_, DFunLike.congr_fun key p⟩

theorem main_of_affine {S X Y : Scheme.{0}} [IsAffine S] [IsAffine X] (f : X ⟶ S) (g : Y ⟶ S)
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] [QuasiCompact g]
    (hreg : ∀ n : ℕ, RegularScheme 𝔸(Fin n; Y)) :
    ∃ (T : Scheme.{0}) (h : T ⟶ S) (i : pullback f g ⟶ T),
      RegularScheme T ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧
      IsClosedImmersion i ∧ i ≫ h = pullback.fst f g ≫ f := by
  obtain ⟨n, j, hc, hj⟩ := embedding_of_affine f
  exact main_of_embedding f g n j hj (hreg n)

end OMA.H5


namespace OMA.H6

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- In a pushout square of commutative rings the two legs generate. -/
theorem closure_eq_top_of_isPushout {R A B P : CommRingCat.{0}} {φ : R ⟶ A} {ψ : R ⟶ B}
    {a : A ⟶ P} {b : B ⟶ P} (h : IsPushout φ ψ a b) :
    Subring.closure (Set.range a.hom ∪ Set.range b.hom) = ⊤ := by
  set T := Subring.closure (Set.range a.hom ∪ Set.range b.hom) with hT
  have ha : ∀ x, a.hom x ∈ T := fun x => Subring.subset_closure (Or.inl ⟨x, rfl⟩)
  have hb : ∀ x, b.hom x ∈ T := fun x => Subring.subset_closure (Or.inr ⟨x, rfl⟩)
  let a' : A ⟶ CommRingCat.of T := CommRingCat.ofHom (a.hom.codRestrict T ha)
  let b' : B ⟶ CommRingCat.of T := CommRingCat.ofHom (b.hom.codRestrict T hb)
  let i : CommRingCat.of T ⟶ P := CommRingCat.ofHom T.subtype
  have hai : a' ≫ i = a := by ext x; rfl
  have hbi : b' ≫ i = b := by ext x; rfl
  have w : φ ≫ a' = ψ ≫ b' := by
    ext x
    exact congrArg (fun k => k.hom x) h.w
  have hr : h.desc a' b' w ≫ i = 𝟙 P := by
    apply h.hom_ext
    · rw [IsPushout.inl_desc_assoc, hai, Category.comp_id]
    · rw [IsPushout.inr_desc_assoc, hbi, Category.comp_id]
  rw [eq_top_iff]
  intro x _
  have hx : i.hom ((h.desc a' b' w).hom x) = x := congrArg (fun k => k.hom x) hr
  rw [← hx]
  exact ((h.desc a' b' w).hom x).2

/-- Global functions on a fibre product of affine schemes over a separated scheme are generated
by functions on the two factors. -/
theorem closure_eq_top_of_isPullback {P X Y S : Scheme.{0}} [S.IsSeparated] [IsAffine X]
    [IsAffine Y] {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback fst snd f g) :
    Subring.closure (Set.range fst.appTop.hom ∪ Set.range snd.appTop.hom) = ⊤ := by
  let i := terminal.from S
  let d : P ⟶ pullback (f ≫ i) (g ≫ i) := h.isoPullback.hom ≫ pullback.mapDesc f g i
  have hm1 : pullback.mapDesc f g i ≫ pullback.fst _ _ = pullback.fst f g :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hm2 : pullback.mapDesc f g i ≫ pullback.snd _ _ = pullback.snd f g :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hd1 : d ≫ pullback.fst _ _ = fst := by
    rw [Category.assoc, hm1, IsPullback.isoPullback_hom_fst]
  have hd2 : d ≫ pullback.snd _ _ = snd := by
    rw [Category.assoc, hm2, IsPullback.isoPullback_hom_snd]
  have : IsClosedImmersion d := inferInstance
  have hs := (IsClosedImmersion.isAffine_surjective_of_isAffine d).2
  have hg := closure_eq_top_of_isPushout
    (isPushout_appTop_of_isPullback (IsPullback.of_hasPullback (f ≫ i) (g ≫ i)))
  have hm := congrArg (Subring.map d.appTop.hom) hg
  rw [RingHom.map_closure, Set.image_union, ← Set.range_comp, ← Set.range_comp,
    ← RingHom.range_eq_map, RingHom.range_eq_top.mpr hs, ← RingHom.coe_comp, ← RingHom.coe_comp,
    ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, hd1, hd2] at hm
  exact hm

/-- Finitely many elements of `A` suffice when `B` is of finite type over `C`. -/
theorem exists_finset_closure_eq_top {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (ρ : A →+* B) (σ : C →+* B) (hσ : σ.FiniteType)
    (h : Subring.closure (Set.range ρ ∪ Set.range σ) = ⊤) :
    ∃ t : Finset A, Subring.closure (ρ '' (t : Set A) ∪ Set.range σ) = ⊤ := by
  classical
  have mono : ∀ {t t' : Finset A}, t ⊆ t' →
      Subring.closure (ρ '' (t : Set A) ∪ Set.range σ) ≤
        Subring.closure (ρ '' (t' : Set A) ∪ Set.range σ) := fun htt =>
    Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono (by exact_mod_cast htt)))
  have key : ∀ b : B, ∃ t : Finset A, b ∈ Subring.closure (ρ '' (t : Set A) ∪ Set.range σ) := by
    intro b
    have hb : b ∈ Subring.closure (Set.range ρ ∪ Set.range σ) := by rw [h]; trivial
    induction hb using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a, rfl⟩ | hx
      · exact ⟨{a}, Subring.subset_closure (Or.inl ⟨a, by simp, rfl⟩)⟩
      · exact ⟨∅, Subring.subset_closure (Or.inr hx)⟩
    | zero => exact ⟨∅, zero_mem _⟩
    | one => exact ⟨∅, one_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      exact ⟨s ∪ t, add_mem (mono Finset.subset_union_left hs)
        (mono Finset.subset_union_right ht)⟩
    | neg x _ hx =>
      obtain ⟨s, hs⟩ := hx
      exact ⟨s, neg_mem hs⟩
    | mul x y _ _ hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      exact ⟨s ∪ t, mul_mem (mono Finset.subset_union_left hs)
        (mono Finset.subset_union_right ht)⟩
  choose t ht using key
  let _ := σ.toAlgebra
  have hfg : Algebra.FiniteType C B := hσ
  obtain ⟨s, hs⟩ := hfg.out
  refine ⟨s.biUnion t, ?_⟩
  rw [eq_top_iff]
  intro b _
  have hb : b ∈ Algebra.adjoin C (s : Set B) := by rw [hs]; trivial
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact mono (Finset.subset_biUnion_of_mem t hx) (ht x)
  | algebraMap r => exact Subring.subset_closure (Or.inr ⟨r, rfl⟩)
  | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
  | mul x y _ _ hx hy => exact mul_mem (hx trivial) (hy trivial)

/-- The restriction of `j` over `V` is surjective on functions as soon as functions on `X` in the
image of `j`, together with functions on `V`, generate. -/
theorem surjective_restrict {X A S : Scheme.{0}} (j : X ⟶ A) (p : A ⟶ S) (f : X ⟶ S)
    (hf : j ≫ p = f) (V : S.Opens) (t : Set Γ(X, ⊤)) (ht : t ⊆ Set.range j.appTop.hom)
    (h : Subring.closure ((f ⁻¹ᵁ V).ι.appTop.hom '' t ∪ Set.range (f ∣_ V).appTop.hom) = ⊤) :
    Function.Surjective (j ∣_ (p ⁻¹ᵁ V)).appTop.hom := by
  subst hf
  let φ : Γ((p ⁻¹ᵁ V).toScheme, ⊤) →+* Γ(((j ≫ p) ⁻¹ᵁ V).toScheme, ⊤) :=
    (j ∣_ (p ⁻¹ᵁ V)).appTop.hom
  change Function.Surjective φ
  rw [← RingHom.range_eq_top, eq_top_iff]
  refine h.ge.trans ?_
  rw [Subring.closure_le]
  rintro _ (⟨a, ha, rfl⟩ | ⟨c, rfl⟩)
  · obtain ⟨c, rfl⟩ := ht ha
    refine ⟨(p ⁻¹ᵁ V).ι.appTop.hom c, ?_⟩
    have := congrArg (fun k => k.appTop.hom c) (morphismRestrict_ι j (p ⁻¹ᵁ V))
    simp only [Scheme.Hom.comp_appTop] at this
    exact this
  · refine ⟨(p ∣_ V).appTop.hom c, ?_⟩
    have := congrArg (fun k => k.appTop.hom c) (morphismRestrict_comp j p V)
    simp only [Scheme.Hom.comp_appTop] at this
    exact this.symm

theorem isAffineHom_of_separated {S X : Scheme.{0}} [S.IsSeparated] [IsAffine X] (f : X ⟶ S) :
    IsAffineHom f := by
  have : IsAffineHom (f ≫ terminal.from S) := inferInstance
  exact IsAffineHom.of_comp f (terminal.from S)

/-- Over an affine open finitely many global functions generate. -/
theorem exists_finset_of_isAffineOpen {S X : Scheme.{0}} [S.IsSeparated] [IsAffine X]
    (f : X ⟶ S) [LocallyOfFiniteType f] (V : S.Opens) (hV : IsAffineOpen V) :
    ∃ t : Finset Γ(X, ⊤), Subring.closure ((f ⁻¹ᵁ V).ι.appTop.hom '' (t : Set Γ(X, ⊤)) ∪
      Set.range (f ∣_ V).appTop.hom) = ⊤ := by
  have := isAffineHom_of_separated f
  have : IsAffine V := hV
  have : IsAffine (f ⁻¹ᵁ V) := hV.preimage f
  have h := closure_eq_top_of_isPullback (isPullback_morphismRestrict f V)
  rw [Set.union_comm] at h
  exact exists_finset_closure_eq_top _ _
    (HasRingHomProperty.appTop @LocallyOfFiniteType (f ∣_ V) inferInstance) h

theorem embedding_of_isAffine_of_separated {S X : Scheme.{0}} [S.IsSeparated] [CompactSpace S]
    [IsAffine X] (f : X ⟶ S) [LocallyOfFiniteType f] :
    ∃ (n : ℕ) (j : X ⟶ 𝔸(Fin n; S)), IsClosedImmersion j ∧ j ≫ 𝔸(Fin n; S) ↘ S = f := by
  classical
  have hfa := isAffineHom_of_separated f
  have hcov : ∀ x : S, ∃ V : S.Opens, IsAffineOpen V ∧ x ∈ V := fun x => by
    obtain ⟨W, hW, hx, _⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    exact ⟨W, hW, hx⟩
  choose V hV hxV using hcov
  obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover (fun x => (V x : Set S))
    (fun x => (V x).isOpen.mem_nhds (hxV x))
  choose t ht using fun x => exists_finset_of_isAffineOpen f (V x) (hV x)
  let T : Finset Γ(X, ⊤) := F.biUnion t
  let v : Fin T.card → Γ(X, ⊤) := fun i => (T.equivFin.symm i).1
  let j : X ⟶ 𝔸(Fin T.card; S) := AffineSpace.homOfVector f v
  have hj : j ≫ 𝔸(Fin T.card; S) ↘ S = f := AffineSpace.homOfVector_over f v
  refine ⟨T.card, j, ?_, hj⟩
  let U : F → (𝔸(Fin T.card; S)).affineOpens := fun x =>
    ⟨(𝔸(Fin T.card; S) ↘ S) ⁻¹ᵁ V x.1, (hV x.1).preimage _⟩
  have hU : ⨆ x, (U x : (𝔸(Fin T.card; S)).Opens) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : (𝔸(Fin T.card; S) ↘ S) y ∈ ⋃ x ∈ F, (V x : Set S) := by rw [hF]; trivial
    simp only [Set.mem_iUnion] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hy⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun x => (U x : (𝔸(Fin T.card; S)).Opens)) hU fun x => ?_
  have h1 : IsAffineOpen (f ⁻¹ᵁ V x.1) := (hV x.1).preimage f
  rw [← hj] at h1
  have h2 : IsAffine (j ⁻¹ᵁ (U x : (𝔸(Fin T.card; S)).Opens)) := h1
  have h3 : IsAffine (U x : (𝔸(Fin T.card; S)).Opens) := (U x).2
  refine IsClosedImmersion.of_surjective_of_isAffine _ ?_
  · refine surjective_restrict j _ f hj (V x.1) (t x.1) ?_ (ht x.1)
    intro a ha
    have haT : a ∈ T := Finset.mem_biUnion.mpr ⟨x.1, x.2, ha⟩
    refine ⟨AffineSpace.coord S (T.equivFin ⟨a, haT⟩), ?_⟩
    refine (AffineSpace.homOfVector_appTop_coord f v _).trans ?_
    simp [v]

end OMA.H6

namespace OMA.Partial

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- `main` under the extra hypothesis that `X` is affine: `X` embeds closed in affine space
over `S`, so the fibre product embeds closed in affine space over the regular `Y`. -/
theorem main_of_isAffine :
    ∀ (S : Scheme.{0}), S.IsSeparated → AlgebraicGeometry.IsNoetherian S →
    (∃ d : ℕ, topologicalKrullDim S ≤ (d : WithBot ℕ∞)) →
    (∀ (R : CommRingCat) (i : Spec R ⟶ S), IsOpenImmersion i → ExcellentRing R) →
    ∀ (X Y : Scheme) (f : X ⟶ S) (g : Y ⟶ S),
      RegularScheme X → RegularScheme Y →
      LocallyOfFiniteType f → QuasiCompact f → LocallyOfFiniteType g → QuasiCompact g →
      IsAffine X →
      ∃ (T : Scheme) (h : T ⟶ S) (i : pullback f g ⟶ T),
        RegularScheme T ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧
        IsClosedImmersion i ∧ i ≫ h = pullback.fst f g ≫ f := by
  intro S hsep hnoeth _ _ X Y f g _ hY hf _ hg hgq hX
  obtain ⟨n, j, hj, hjf⟩ := OMA.H6.embedding_of_isAffine_of_separated f
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  exact OMA.H5.main_of_embedding f g n j hjf (OMA.H4.regularScheme_affineSpace (Fin n) hY)

end OMA.Partial


namespace OMA.H7

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- Opens `O k` of `M` with an equivalence relation on the indices at every point,
given by opens `G k l`. -/
structure OpenGlue {M : Scheme.{0}} {J : Type} (O : J → M.Opens) where
  G : J → J → M.Opens
  le : ∀ k l, G k l ≤ O k
  symm : ∀ k l, G k l ≤ G l k
  refl : ∀ k, O k ≤ G k k
  trans : ∀ k l m x, x ∈ G k l → x ∈ G k m → x ∈ G l m

theorem isIso_homOfLE {M : Scheme.{0}} {U V : M.Opens} (h : U ≤ V) (h' : V ≤ U) :
    IsIso (M.homOfLE h) :=
  ⟨M.homOfLE h', by simp, by simp⟩

theorem comm_apply {A B B' C : Scheme.{0}} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C}
    (h : f ≫ g = f' ≫ g') (x : A) : g (f x) = g' (f' x) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]

namespace OpenGlue

variable {M : Scheme.{0}} {J : Type} {O : J → M.Opens} (D : OpenGlue O)

theorem range_aux (i j k : J) :
    Set.range (pullback.fst (M.homOfLE (D.le i j)) (M.homOfLE (D.le i k)) ≫ (D.G i j).ι) ⊆
      Set.range (D.G j k).ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  refine D.trans i j k _ ?_ ?_
  · rw [Scheme.Hom.comp_apply]
    exact (pullback.fst (M.homOfLE (D.le i j)) (M.homOfLE (D.le i k)) x).2
  · have h : pullback.fst (M.homOfLE (D.le i j)) (M.homOfLE (D.le i k)) ≫ (D.G i j).ι =
        pullback.snd (M.homOfLE (D.le i j)) (M.homOfLE (D.le i k)) ≫ (D.G i k).ι := by
      simpa using pullback.condition (f := M.homOfLE (D.le i j))
        (g := M.homOfLE (D.le i k)) =≫ (O i).ι
    rw [h, Scheme.Hom.comp_apply]
    exact (pullback.snd (M.homOfLE (D.le i j)) (M.homOfLE (D.le i k)) x).2

noncomputable def t' (i j k : J) :
    pullback (M.homOfLE (D.le i j)) (M.homOfLE (D.le i k)) ⟶
      pullback (M.homOfLE (D.le j k)) (M.homOfLE (D.le j i)) :=
  pullback.lift (IsOpenImmersion.lift (D.G j k).ι (pullback.fst _ _ ≫ (D.G i j).ι)
      (D.range_aux i j k))
    (pullback.fst _ _ ≫ M.homOfLE (D.symm i j))
    (by simp [← cancel_mono (Scheme.Opens.ι _)])

theorem t'_fst (i j k : J) :
    D.t' i j k ≫ pullback.fst _ _ ≫ (D.G j k).ι = pullback.fst _ _ ≫ (D.G i j).ι :=
  (pullback.lift_fst_assoc _ _ _ _).trans (IsOpenImmersion.lift_fac _ _ _)

noncomputable def glueData : Scheme.GlueData.{0} where
  J := J
  U k := (O k).toScheme
  V p := (D.G p.1 p.2).toScheme
  f k l := M.homOfLE (D.le k l)
  f_mono _ _ := inferInstance
  f_hasPullback _ _ _ := inferInstance
  f_id k := isIso_homOfLE _ (D.refl k)
  t k l := M.homOfLE (D.symm k l)
  t_id k := by simp
  t' := D.t'
  t_fac i j k := pullback.lift_snd _ _ _
  cocycle i j k := by
    rw [← cancel_mono (pullback.fst _ _ ≫ (D.G i j).ι)]
    simp only [Category.assoc, Category.id_comp]
    rw [D.t'_fst, D.t'_fst, D.t'_fst]
  f_open _ _ := inferInstance

noncomputable def W : Scheme.{0} := D.glueData.glued

noncomputable def j (k : J) : (O k).toScheme ⟶ D.W := D.glueData.ι k

instance (k : J) : IsOpenImmersion (D.j k) := D.glueData.ι_isOpenImmersion k

theorem glue (k l : J) :
    M.homOfLE (D.symm k l) ≫ M.homOfLE (D.le l k) ≫ D.j l = M.homOfLE (D.le k l) ≫ D.j k :=
  D.glueData.glue_condition k l

theorem j_surj (w : D.W) : ∃ (k : J) (y : (O k).toScheme), D.j k y = w :=
  D.glueData.ι_jointly_surjective w

theorem mem_of_j_eq {k l : J} {x : (O k).toScheme} {y : (O l).toScheme}
    (h : D.j k x = D.j l y) : x.1 ∈ D.G k l := by
  obtain ⟨z, hz, -⟩ := (D.glueData.ι_eq_iff k l x y).mp h
  change M.homOfLE (D.le k l) z = x at hz
  have h1 := comm_apply ((M.homOfLE_ι (D.le k l)).trans (Category.id_comp _).symm) z
  rw [hz] at h1
  change (O k).ι x ∈ D.G k l
  rw [h1]
  exact Subtype.property (p := fun y => y ∈ D.G k l) z

noncomputable def cover : D.W.OpenCover := D.glueData.openCover

/-- The canonical map to `M`. -/
noncomputable def c : D.W ⟶ M :=
  Multicoequalizer.desc _ _ (fun k => (O k).ι) (by
    rintro ⟨k, l⟩
    change M.homOfLE (D.le k l) ≫ (O k).ι =
      (M.homOfLE (D.symm k l) ≫ M.homOfLE (D.le l k)) ≫ (O l).ι
    simp)

theorem j_c (k : J) : D.j k ≫ D.c = (O k).ι :=
  Multicoequalizer.π_desc _ _ _ _ _

theorem locallyOfFiniteType_c : LocallyOfFiniteType D.c :=
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) D.cover fun (k : J) => by
    change LocallyOfFiniteType (D.j k ≫ D.c)
    rw [D.j_c]
    infer_instance

theorem isNoetherian [Finite J] [AlgebraicGeometry.IsNoetherian M] :
    AlgebraicGeometry.IsNoetherian D.W := by
  have := D.locallyOfFiniteType_c
  have := LocallyOfFiniteType.isLocallyNoetherian D.c
  have : Finite D.cover.I₀ := inferInstanceAs (Finite J)
  have : ∀ k, CompactSpace (D.cover.X k) := fun k =>
    isCompact_iff_compactSpace.mp
      (TopologicalSpace.NoetherianSpace.isCompact ((O k : M.Opens) : Set M))
  have : CompactSpace D.W := D.cover.compactSpace
  exact {}

theorem regularScheme (hM : RegularScheme M) : RegularScheme D.W := by
  intro w
  obtain ⟨k, y, rfl⟩ := D.j_surj w
  have : IsRegularLocalRing (M.presheaf.stalk ((O k).ι y)) := hM _
  have : IsRegularLocalRing ((O k).toScheme.presheaf.stalk y) :=
    IsRegularLocalRing.of_ringEquiv
      (asIso ((O k).ι.stalkMap y)).commRingCatIsoToRingEquiv
  exact IsRegularLocalRing.of_ringEquiv
    (asIso ((D.j k).stalkMap y)).symm.commRingCatIsoToRingEquiv

end OpenGlue

section Closed

variable {Z M : Scheme.{0}} {J : Type} (V : J → Z.Opens) (O : J → M.Opens) (e : Z ⟶ M)
  (hO : ∀ k, V k ≤ e ⁻¹ᵁ O k)

theorem isOpen_aux (k : J) (h : IsClosedImmersion (e.resLE (O k) (V k) (hO k))) (T : Z.Opens) :
    IsOpen {x : M | x ∈ O k ∧ ∀ z ∈ V k, e z = x → z ∈ T} := by
  have h1 : IsClosed ((e.resLE (O k) (V k) (hO k)) '' ((V k).ι ⁻¹' (T : Set Z))ᶜ) :=
    (e.resLE (O k) (V k) (hO k)).isClosedEmbedding.isClosedMap _
      (T.isOpen.preimage (V k).ι.continuous).isClosed_compl
  convert (O k).ι.isOpenEmbedding.isOpenMap _ h1.isOpen_compl using 1
  ext x
  constructor
  · rintro ⟨hx, hz⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rintro ⟨w, hw, hwx⟩
    refine hw (hz w.1 w.2 ?_)
    rw [← Scheme.Hom.coe_resLE_apply e (hO k) w, hwx]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, fun z hz hzx => ?_⟩
    by_contra hT
    exact hy ⟨⟨z, hz⟩, hT, Subtype.ext ((Scheme.Hom.coe_resLE_apply e (hO k) ⟨z, hz⟩).trans hzx)⟩

theorem inj_aux (k : J) (h : IsClosedImmersion (e.resLE (O k) (V k) (hO k))) {z z' : Z}
    (hz : z ∈ V k) (hz' : z' ∈ V k) (hzz : e z = e z') : z = z' := by
  have := (e.resLE (O k) (V k) (hO k)).isClosedEmbedding.injective
    (a₁ := ⟨z, hz⟩) (a₂ := ⟨z', hz'⟩) (Subtype.ext (by
      rw [Scheme.Hom.coe_resLE_apply, Scheme.Hom.coe_resLE_apply]; exact hzz))
  exact congrArg Subtype.val this

/-- Glue `O k` and `O l` at the points whose fibre does not distinguish `V k` from `V l`. -/
def openGlue (h : ∀ k, IsClosedImmersion (e.resLE (O k) (V k) (hO k))) : OpenGlue O where
  G k l := ⟨{x | x ∈ O k ∧ x ∈ O l ∧ ∀ z, e z = x → (z ∈ V k ↔ z ∈ V l)}, by
    convert (isOpen_aux V O e hO k (h k) (V l)).inter (isOpen_aux V O e hO l (h l) (V k)) using 1
    ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, fun z hz hx => (h3 z hx).mp hz⟩, ⟨h2, fun z hz hx => (h3 z hx).mpr hz⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨h1, h2, fun z hx => ⟨fun hz => h3 z hz hx, fun hz => h4 z hz hx⟩⟩⟩
  le _ _ _ hx := hx.1
  symm _ _ _ hx := ⟨hx.2.1, hx.1, fun z hz => (hx.2.2 z hz).symm⟩
  refl _ _ hx := ⟨hx, hx, fun _ _ => Iff.rfl⟩
  trans _ _ _ _ hx hy := ⟨hx.2.1, hy.2.1, fun z hz => (hx.2.2 z hz).symm.trans (hy.2.2 z hz)⟩

theorem exists_lift (hV : ⨆ k, V k = ⊤)
    (h : ∀ k, IsClosedImmersion (e.resLE (O k) (V k) (hO k))) :
    ∃ i : Z ⟶ (openGlue V O e hO h).W,
      ∀ k, (V k).ι ≫ i = e.resLE (O k) (V k) (hO k) ≫ (openGlue V O e hO h).j k := by
  let D := openGlue V O e hO h
  let U : Z.OpenCover := Z.openCoverOfIsOpenCover V hV
  have hcomp : ∀ k l, pullback.fst (V k).ι (V l).ι ≫ e.resLE (O k) (V k) (hO k) ≫ D.j k =
      pullback.snd (V k).ι (V l).ι ≫ e.resLE (O l) (V l) (hO l) ≫ D.j l := by
    intro k l
    have hr : Set.range (pullback.fst (V k).ι (V l).ι ≫ (V k).ι ≫ e) ⊆
        Set.range (D.G k l).ι := by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι]
      have h1 : (pullback.fst (V k).ι (V l).ι ≫ (V k).ι) p ∈ V k := by
        rw [Scheme.Hom.comp_apply]
        exact (pullback.fst (V k).ι (V l).ι p).2
      have h2 : (pullback.fst (V k).ι (V l).ι ≫ (V k).ι) p ∈ V l := by
        rw [pullback.condition, Scheme.Hom.comp_apply]
        exact (pullback.snd (V k).ι (V l).ι p).2
      rw [← Category.assoc, Scheme.Hom.comp_apply]
      generalize (pullback.fst (V k).ι (V l).ι ≫ (V k).ι) p = z at h1 h2
      refine ⟨hO k h1, hO l h2, fun z' hz' => ⟨fun hk => ?_, fun hl => ?_⟩⟩
      · rwa [inj_aux V O e hO k (h k) hk h1 hz']
      · rwa [inj_aux V O e hO l (h l) hl h2 hz']
    let q := IsOpenImmersion.lift (D.G k l).ι _ hr
    have hq : q ≫ (D.G k l).ι = pullback.fst (V k).ι (V l).ι ≫ (V k).ι ≫ e :=
      IsOpenImmersion.lift_fac _ _ hr
    have h1 : q ≫ M.homOfLE (D.le k l) =
        pullback.fst (V k).ι (V l).ι ≫ e.resLE (O k) (V k) (hO k) := by
      rw [← cancel_mono (O k).ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι, ← hq]
      congr 1
      exact M.homOfLE_ι _
    have h2 : q ≫ M.homOfLE (D.symm k l) ≫ M.homOfLE (D.le l k) =
        pullback.snd (V k).ι (V l).ι ≫ e.resLE (O l) (V l) (hO l) := by
      rw [← cancel_mono (O l).ι, Category.assoc, Category.assoc, Category.assoc,
        Scheme.Hom.resLE_comp_ι, ← pullback.condition_assoc, ← hq]
      congr 1
      exact (congrArg _ (M.homOfLE_ι _)).trans (M.homOfLE_ι _)
    rw [← Category.assoc, ← h1, ← Category.assoc, ← h2, Category.assoc, Category.assoc,
      Category.assoc, D.glue k l]
  exact ⟨U.glueMorphisms (fun k => e.resLE (O k) (V k) (hO k) ≫ D.j k) hcomp,
    fun k => U.ι_glueMorphisms _ hcomp k⟩

theorem isClosedImmersion_lift (hV : ⨆ k, V k = ⊤)
    (h : ∀ k, IsClosedImmersion (e.resLE (O k) (V k) (hO k)))
    (i : Z ⟶ (openGlue V O e hO h).W)
    (hi : ∀ k, (V k).ι ≫ i = e.resLE (O k) (V k) (hO k) ≫ (openGlue V O e hO h).j k) :
    IsClosedImmersion i := by
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (openGlue V O e hO h).cover fun (k : J) => ?_
  have hp : IsPullback (e.resLE (O k) (V k) (hO k)) (V k).ι ((openGlue V O e hO h).j k) i := by
    refine IsOpenImmersion.isPullback _ _ _ _ (hi k) ?_
    ext z
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp (hV ▸ trivial : z ∈ ⨆ k, V k)
      have h1 := comm_apply (hi l) ⟨z, hl⟩
      have h2 := (openGlue V O e hO h).mem_of_j_eq (h1.symm.trans hy.symm)
      have h3 : z ∈ V k :=
        (h2.2.2 z (Scheme.Hom.coe_resLE_apply e (hO l) ⟨z, hl⟩).symm).mp hl
      simpa using h3
    · intro hz
      have hz : z ∈ V k := by simpa using hz
      exact ⟨_, (comm_apply (hi k) ⟨z, hz⟩).symm⟩
  have := h k
  exact (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (Arrow.isoMk hp.flip.isoPullback (Iso.refl _) (by
      simp [Scheme.Cover.pullbackHom, OpenGlue.cover, OpenGlue.j, Scheme.GlueData.openCover]
      exact hp.flip.isoPullback_hom_snd))).mp this

/-- A map that is a closed immersion `V k ⟶ O k` on every piece of an open cover factors as a
closed immersion followed by a map that is locally an open immersion. -/
theorem glue_closed (hV : ⨆ k, V k = ⊤)
    (h : ∀ k, IsClosedImmersion (e.resLE (O k) (V k) (hO k))) :
    ∃ (W : Scheme.{0}) (c : W ⟶ M) (i : Z ⟶ W), IsClosedImmersion i ∧ i ≫ c = e ∧
      (∀ w : W, ∃ (U : Scheme.{0}) (u : U ⟶ W) (v : U ⟶ M), IsOpenImmersion u ∧
        IsOpenImmersion v ∧ w ∈ Set.range u ∧ u ≫ c = v) ∧
      LocallyOfFiniteType c ∧ (RegularScheme M → RegularScheme W) ∧
      (Finite J → AlgebraicGeometry.IsNoetherian M → AlgebraicGeometry.IsNoetherian W) := by
  obtain ⟨i, hi⟩ := exists_lift V O e hO hV h
  let D := openGlue V O e hO h
  refine ⟨D.W, D.c, i, isClosedImmersion_lift V O e hO hV h i hi, ?_, fun w => ?_,
    D.locallyOfFiniteType_c, D.regularScheme, fun _ _ => D.isNoetherian⟩
  · refine (Z.openCoverOfIsOpenCover V hV).hom_ext _ _ fun (k : J) => ?_
    change (V k).ι ≫ i ≫ D.c = (V k).ι ≫ e
    rw [← Category.assoc, hi k, Category.assoc, D.j_c]
    exact Scheme.Hom.resLE_comp_ι _ _
  · obtain ⟨k, y, rfl⟩ := D.j_surj w
    exact ⟨_, D.j k, (O k).ι, inferInstance, inferInstance, ⟨y, rfl⟩, D.j_c k⟩

end Closed

/-- `main` for `X, Y` follows once `pullback f g` maps to a regular noetherian scheme `M` of
finite type over `S` by a map that is locally on a finite cover a closed immersion into an open. -/
theorem main_of_local {S X Y M : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (p : M ⟶ S)
    [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian M] (hM : RegularScheme M)
    (e : pullback f g ⟶ M) (hp : e ≫ p = pullback.fst f g ≫ f)
    {J : Type} [Finite J] (V : J → (pullback f g).Opens) (hV : ⨆ k, V k = ⊤) (O : J → M.Opens)
    (hO : ∀ k, V k ≤ e ⁻¹ᵁ O k) (h : ∀ k, IsClosedImmersion (e.resLE (O k) (V k) (hO k))) :
    ∃ (T : Scheme.{0}) (h : T ⟶ S) (i : pullback f g ⟶ T),
      RegularScheme T ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧
      IsClosedImmersion i ∧ i ≫ h = pullback.fst f g ≫ f := by
  obtain ⟨W, c, i, hi, hic, -, hc, hW, hN⟩ := glue_closed V O e hO hV h
  have := hN inferInstance inferInstance
  exact ⟨W, c ≫ p, i, hW hM, inferInstance, inferInstance, hi, by rw [← Category.assoc, hic, hp]⟩

/-- An immersion on `V` is a closed immersion into some open of the target. -/
theorem exists_open_of_isImmersion {Z M : Scheme.{0}} (e : Z ⟶ M) (V : Z.Opens)
    (h : IsImmersion (V.ι ≫ e)) :
    ∃ (O : M.Opens) (hO : V ≤ e ⁻¹ᵁ O), IsClosedImmersion (e.resLE O V hO) := by
  have hO : V ≤ e ⁻¹ᵁ (V.ι ≫ e).coborderRange := fun z hz =>
    subset_coborder ⟨⟨z, hz⟩, Scheme.Hom.comp_apply _ _ _⟩
  refine ⟨_, hO, ?_⟩
  have h1 : e.resLE _ V hO = (V.ι ≫ e).liftCoborder := by
    rw [← cancel_mono (V.ι ≫ e).coborderRange.ι, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.liftCoborder_ι]
  rw [h1]
  infer_instance

/-- `main_of_local` with the hypothesis that `e` is an immersion on every piece. -/
theorem main_of_local_immersion {S X Y M : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (p : M ⟶ S)
    [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian M] (hM : RegularScheme M)
    (e : pullback f g ⟶ M) (hp : e ≫ p = pullback.fst f g ≫ f)
    {J : Type} [Finite J] (V : J → (pullback f g).Opens) (hV : ⨆ k, V k = ⊤)
    (h : ∀ k, IsImmersion ((V k).ι ≫ e)) :
    ∃ (T : Scheme.{0}) (h : T ⟶ S) (i : pullback f g ⟶ T),
      RegularScheme T ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧
      IsClosedImmersion i ∧ i ≫ h = pullback.fst f g ≫ f := by
  choose O hO hc using fun k => exists_open_of_isImmersion e (V k) (h k)
  exact main_of_local f g p hM e hp V hV O hO hc

end OMA.H7


namespace OMA.H9

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

theorem regularScheme_spec (R : CommRingCat.{u}) [IsRegularRing R] :
    RegularScheme (Spec R) := fun (x : PrimeSpectrum R) =>
  have : IsRegularLocalRing (Localization.AtPrime x.asIdeal) :=
    IsRegularRing.isRegularLocalRing_localization x.asIdeal
  IsRegularLocalRing.of_ringEquiv (Spec.stalkIso R x).symm.commRingCatIsoToRingEquiv

theorem regularScheme_of_isOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (hX : RegularScheme X) : RegularScheme U := fun x =>
  have : IsRegularLocalRing (X.presheaf.stalk (j x)) := hX (j x)
  IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv

theorem isRegularLocalRing_of_regularScheme_spec (R : CommRingCat.{u})
    (h : RegularScheme (Spec R)) (p : PrimeSpectrum R) :
    IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
  have : IsRegularLocalRing ((Spec R).presheaf.stalk p) := h p
  IsRegularLocalRing.of_ringEquiv (Spec.stalkIso R p).commRingCatIsoToRingEquiv

theorem isRegularLocalRing_of_isAffineOpen {X : Scheme.{u}} (hX : RegularScheme X)
    {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) :
    IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
  isRegularLocalRing_of_regularScheme_spec _
    (regularScheme_of_isOpenImmersion hU.fromSpec hX) p

/-- Regularity at a point in the image of an open immersion from a regular scheme. -/
theorem isRegularLocalRing_stalk_of_isOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (hU : RegularScheme U) (x : U) :
    IsRegularLocalRing (X.presheaf.stalk (j x)) :=
  have : IsRegularLocalRing (U.presheaf.stalk x) := hU x
  IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap x)).symm.commRingCatIsoToRingEquiv

theorem isRegularRing_of_isAffineOpen {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : RegularScheme X) {U : X.Opens} (hU : IsAffineOpen U) : IsRegularRing Γ(X, U) :=
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  isRegularRing_iff.mpr fun p hp => isRegularLocalRing_of_isAffineOpen hX hU ⟨p, hp⟩

theorem regularScheme_affineSpace_spec (n : Type u) [Finite n] (R : CommRingCat.{u})
    [IsRegularRing R] : RegularScheme 𝔸(n; Spec R) :=
  have : IsRegularRing (CommRingCat.of (MvPolynomial n R)) :=
    MvPolynomial.isRegularRing_of_isRegularRing R
  regularScheme_of_isOpenImmersion (AffineSpace.SpecIso n R).hom (regularScheme_spec _)

theorem regularScheme_affineSpace (n : Type) [Finite n] {Y : Scheme.{0}}
    [IsLocallyNoetherian Y] (hY : RegularScheme Y) : RegularScheme 𝔸(n; Y) := by
  intro z
  obtain ⟨U, hU, hzU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((𝔸(n; Y) ↘ Y) z)) isOpen_univ
  obtain ⟨U, hU, rfl⟩ := hU
  have hU : IsAffineOpen U := hU
  have := isRegularRing_of_isAffineOpen hY hU
  have hz : (𝔸(n; Y) ↘ Y) z ∈ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]; exact hzU
  obtain ⟨y, hy⟩ := hz
  have hp := AffineSpace.isPullback_map (n := n) hU.fromSpec
  have : IsOpenImmersion (AffineSpace.map n hU.fromSpec) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hp.flip inferInstance
  obtain ⟨w, rfl, -⟩ := Scheme.exists_preimage_of_isPullback hp z y hy.symm
  exact isRegularLocalRing_stalk_of_isOpenImmersion _ (regularScheme_affineSpace_spec n _) w

/-- If `W` is locally open in affine space over `S`, the base change of `W` to a regular locally
noetherian `X` is regular. -/
theorem regularScheme_pullback_of_local_affine {S X W : Scheme.{0}} (f : X ⟶ S)
    [IsLocallyNoetherian X] (hX : RegularScheme X) (q : W ⟶ S)
    (hloc : ∀ w : W, ∃ (U : Scheme.{0}) (u : U ⟶ W) (_ : IsOpenImmersion u) (n : ℕ)
      (v : U ⟶ 𝔸(Fin n; S)) (_ : IsOpenImmersion v),
      w ∈ Set.range u.base ∧ v ≫ 𝔸(Fin n; S) ↘ S = u ≫ q) :
    RegularScheme (pullback f q) := by
  intro t
  obtain ⟨U, u, hu, n, v, hv, ⟨z, hz⟩, hvu⟩ := hloc (pullback.snd f q t)
  have a := IsPullback.of_hasPullback (pullback.snd f q) u
  have s := a.paste_horiz (IsPullback.of_hasPullback f q)
  rw [← hvu] at s
  have sq := IsPullback.of_right' s (AffineSpace.isPullback_map (n := Fin n) f).flip
  have ho := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip hv
  have hP := @regularScheme_of_isOpenImmersion _ _ _ ho (regularScheme_affineSpace (Fin n) hX)
  obtain ⟨p, rfl, -⟩ := Scheme.exists_preimage_of_isPullback a t z hz.symm
  exact isRegularLocalRing_stalk_of_isOpenImmersion (pullback.fst (pullback.snd f q) u) hP p

theorem main_of_local_affine_embedding {S X Y W : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsLocallyNoetherian X] (hX : RegularScheme X)
    (q : W ⟶ S) [LocallyOfFiniteType q] [QuasiCompact q] (j : Y ⟶ W) [IsClosedImmersion j]
    (hj : j ≫ q = g)
    (hloc : ∀ w : W, ∃ (U : Scheme.{0}) (u : U ⟶ W) (_ : IsOpenImmersion u) (n : ℕ)
      (v : U ⟶ 𝔸(Fin n; S)) (_ : IsOpenImmersion v),
      w ∈ Set.range u.base ∧ v ≫ 𝔸(Fin n; S) ↘ S = u ≫ q) :
    ∃ (T : Scheme.{0}) (h : T ⟶ S) (i : pullback f g ⟶ T),
      RegularScheme T ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧
      IsClosedImmersion i ∧ i ≫ h = pullback.fst f g ≫ f := by
  subst hj
  have sq := IsPullback.of_right' (IsPullback.of_hasPullback f (j ≫ q))
    (IsPullback.of_hasPullback f q)
  refine ⟨pullback f q, pullback.fst f q ≫ f, _,
    regularScheme_pullback_of_local_affine f hX q hloc, inferInstance, inferInstance,
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip inferInstance, ?_⟩
  rw [IsPullback.lift_fst_assoc]

end OMA.H9

namespace OMA.Partial

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- `main` under the extra hypothesis that `Y` is affine: `Y` embeds closed in affine space
over `S`, so the fibre product embeds closed in affine space over the regular `X`. -/
theorem main_of_isAffine_right :
    ∀ (S : Scheme.{0}), S.IsSeparated → AlgebraicGeometry.IsNoetherian S →
    (∃ d : ℕ, topologicalKrullDim S ≤ (d : WithBot ℕ∞)) →
    (∀ (R : CommRingCat) (i : Spec R ⟶ S), IsOpenImmersion i → ExcellentRing R) →
    ∀ (X Y : Scheme) (f : X ⟶ S) (g : Y ⟶ S),
      RegularScheme X → RegularScheme Y →
      LocallyOfFiniteType f → QuasiCompact f → LocallyOfFiniteType g → QuasiCompact g →
      IsAffine Y →
      ∃ (T : Scheme) (h : T ⟶ S) (i : pullback f g ⟶ T),
        RegularScheme T ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧
        IsClosedImmersion i ∧ i ≫ h = pullback.fst f g ≫ f := by
  intro S hsep hnoeth _ _ X Y f g hX _ hf hfq hg _ hY
  obtain ⟨n, j, hj, hjg⟩ := OMA.H6.embedding_of_isAffine_of_separated g
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact OMA.H9.main_of_local_affine_embedding f g hX (𝔸(Fin n; S) ↘ S) j hjg
    (fun w => ⟨_, 𝟙 _, inferInstance, n, 𝟙 _, inferInstance, ⟨w, rfl⟩, rfl⟩)

end OMA.Partial



namespace OMA.H12

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- `W` is Zariski-locally over `S` an open of a finite-dimensional affine space over `S`. -/
def LocallyAffineSpace {S W : Scheme.{0}} (q : W ⟶ S) : Prop :=
  ∀ w : W, ∃ (U : Scheme.{0}) (u : U ⟶ W) (_ : IsOpenImmersion u) (n : ℕ)
    (v : U ⟶ 𝔸(Fin n; S)) (_ : IsOpenImmersion v),
    w ∈ Set.range u.base ∧ v ≫ 𝔸(Fin n; S) ↘ S = u ≫ q

/-- `𝔸(m; S) x_S 𝔸(n; S)` is `𝔸(m + n; S)` over `S`. -/
theorem exists_iso_affineSpace_add (S : Scheme.{0}) (m n : ℕ) :
    ∃ σ : pullback (𝔸(Fin m; S) ↘ S) (𝔸(Fin n; S) ↘ S) ⟶ 𝔸(Fin (m + n); S),
      IsIso σ ∧ σ ≫ 𝔸(Fin (m + n); S) ↘ S = pullback.fst _ _ ≫ 𝔸(Fin m; S) ↘ S := by
  let a := pullback.fst (𝔸(Fin m; S) ↘ S) (𝔸(Fin n; S) ↘ S)
  let b := pullback.snd (𝔸(Fin m; S) ↘ S) (𝔸(Fin n; S) ↘ S)
  let σ : pullback (𝔸(Fin m; S) ↘ S) (𝔸(Fin n; S) ↘ S) ⟶ 𝔸(Fin (m + n); S) :=
    AffineSpace.homOfVector (a ≫ 𝔸(Fin m; S) ↘ S)
      (Fin.append (fun i => a.appTop (AffineSpace.coord S i))
        (fun i => b.appTop (AffineSpace.coord S i)))
  let α : 𝔸(Fin (m + n); S) ⟶ 𝔸(Fin m; S) :=
    AffineSpace.homOfVector (𝔸(Fin (m + n); S) ↘ S)
      (fun i => AffineSpace.coord S (Fin.castAdd n i))
  let β : 𝔸(Fin (m + n); S) ⟶ 𝔸(Fin n; S) :=
    AffineSpace.homOfVector (𝔸(Fin (m + n); S) ↘ S)
      (fun i => AffineSpace.coord S (Fin.natAdd m i))
  have hσ : σ ≫ 𝔸(Fin (m + n); S) ↘ S = a ≫ 𝔸(Fin m; S) ↘ S :=
    AffineSpace.homOfVector_over _ _
  have hα : α ≫ 𝔸(Fin m; S) ↘ S = 𝔸(Fin (m + n); S) ↘ S := AffineSpace.homOfVector_over _ _
  have hβ : β ≫ 𝔸(Fin n; S) ↘ S = 𝔸(Fin (m + n); S) ↘ S := AffineSpace.homOfVector_over _ _
  have hαc : ∀ i, α.appTop (AffineSpace.coord S i) = AffineSpace.coord S (Fin.castAdd n i) :=
    fun i => AffineSpace.homOfVector_appTop_coord _ _ i
  have hβc : ∀ i, β.appTop (AffineSpace.coord S i) = AffineSpace.coord S (Fin.natAdd m i) :=
    fun i => AffineSpace.homOfVector_appTop_coord _ _ i
  have hσl : ∀ i, σ.appTop (AffineSpace.coord S (Fin.castAdd n i)) =
      a.appTop (AffineSpace.coord S i) := fun i =>
    (AffineSpace.homOfVector_appTop_coord _ _ _).trans (Fin.append_left _ _ i)
  have hσr : ∀ i, σ.appTop (AffineSpace.coord S (Fin.natAdd m i)) =
      b.appTop (AffineSpace.coord S i) := fun i =>
    (AffineSpace.homOfVector_appTop_coord _ _ _).trans (Fin.append_right _ _ i)
  have app : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (z : Γ(Z, ⊤)),
      (f ≫ g).appTop z = f.appTop (g.appTop z) := fun f g z => by
    rw [Scheme.Hom.comp_appTop]; rfl
  let τ : 𝔸(Fin (m + n); S) ⟶ pullback (𝔸(Fin m; S) ↘ S) (𝔸(Fin n; S) ↘ S) :=
    pullback.lift α β (hα.trans hβ.symm)
  have hτa : τ ≫ a = α := pullback.lift_fst _ _ _
  have hτb : τ ≫ b = β := pullback.lift_snd _ _ _
  refine ⟨σ, ⟨τ, ?_, ?_⟩, hσ⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      change σ ≫ τ ≫ a = a
      rw [hτa]
      apply AffineSpace.hom_ext
      · rw [Category.assoc, hα, hσ]
      · intro i
        rw [app, hαc, hσl]
    · rw [Category.assoc, Category.id_comp]
      change σ ≫ τ ≫ b = b
      rw [hτb]
      apply AffineSpace.hom_ext
      · rw [Category.assoc, hβ, hσ]
        exact pullback.condition
      · intro i
        rw [app, hβc, hσr]
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, hσ, ← Category.assoc, hτa, hα, Category.id_comp]
    · intro i
      rw [app]
      have hid : (𝟙 𝔸(Fin (m + n); S)).appTop (AffineSpace.coord S i) = AffineSpace.coord S i := by
        rw [Scheme.Hom.id_appTop]; rfl
      rw [hid]
      induction i using Fin.addCases with
      | left i => rw [hσl, ← app, hτa, hαc]
      | right i => rw [hσr, ← app, hτb, hβc]

/-- The fibre product of two schemes locally open in affine space is again one. -/
theorem LocallyAffineSpace.pullback {S N₁ N₂ : Scheme.{0}} {q₁ : N₁ ⟶ S} {q₂ : N₂ ⟶ S}
    (h₁ : LocallyAffineSpace q₁) (h₂ : LocallyAffineSpace q₂) :
    LocallyAffineSpace (pullback.fst q₁ q₂ ≫ q₁) := by
  intro w
  obtain ⟨U₁, u₁, hu₁, m, v₁, hv₁, ⟨x₁, hx₁⟩, e₁⟩ := h₁ (pullback.fst q₁ q₂ w)
  obtain ⟨U₂, u₂, hu₂, n, v₂, hv₂, ⟨x₂, hx₂⟩, e₂⟩ := h₂ (pullback.snd q₁ q₂ w)
  obtain ⟨σ, hσ, hσS⟩ := exists_iso_affineSpace_add S m n
  let u := pullback.map (u₁ ≫ q₁) (u₂ ≫ q₂) q₁ q₂ u₁ u₂ (𝟙 S) (by simp) (by simp)
  let v := pullback.map (u₁ ≫ q₁) (u₂ ≫ q₂) (𝔸(Fin m; S) ↘ S) (𝔸(Fin n; S) ↘ S) v₁ v₂ (𝟙 S)
    (by rw [Category.comp_id, e₁]) (by rw [Category.comp_id, e₂])
  have hu : IsOpenImmersion u := inferInstance
  have hv : IsOpenImmersion v := inferInstance
  refine ⟨_, u, hu, m + n, v ≫ σ, inferInstance, ?_, ?_⟩
  · have hr := Scheme.Pullback.range_map (u₁ ≫ q₁) (u₂ ≫ q₂) q₁ q₂ u₁ u₂ (𝟙 S)
      (by simp) (by simp)
    change w ∈ Set.range u
    rw [hr]
    exact ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
  · rw [Category.assoc, hσS, ← Category.assoc, ← Category.assoc]
    have h1 : v ≫ pullback.fst _ _ = pullback.fst _ _ ≫ v₁ := pullback.lift_fst _ _ _
    have h2 : u ≫ pullback.fst _ _ = pullback.fst _ _ ≫ u₁ := pullback.lift_fst _ _ _
    rw [h1, h2, Category.assoc, Category.assoc, e₁]

/-- The map to a fibre product is an immersion on every open where the first component is one. -/
theorem isImmersion_lift_left {S Y N₁ N₂ : Scheme.{0}} {q₁ : N₁ ⟶ S} {q₂ : N₂ ⟶ S}
    (φ₁ : Y ⟶ N₁) (φ₂ : Y ⟶ N₂) (h : φ₁ ≫ q₁ = φ₂ ≫ q₂) (V : Y.Opens)
    (hV : IsImmersion (V.ι ≫ φ₁)) : IsImmersion (V.ι ≫ pullback.lift φ₁ φ₂ h) := by
  have : IsImmersion ((V.ι ≫ pullback.lift φ₁ φ₂ h) ≫ pullback.fst q₁ q₂) := by
    rwa [Category.assoc, pullback.lift_fst]
  exact IsImmersion.of_comp _ (pullback.fst q₁ q₂)

/-- The same for the second component. -/
theorem isImmersion_lift_right {S Y N₁ N₂ : Scheme.{0}} {q₁ : N₁ ⟶ S} {q₂ : N₂ ⟶ S}
    (φ₁ : Y ⟶ N₁) (φ₂ : Y ⟶ N₂) (h : φ₁ ≫ q₁ = φ₂ ≫ q₂) (V : Y.Opens)
    (hV : IsImmersion (V.ι ≫ φ₂)) : IsImmersion (V.ι ≫ pullback.lift φ₁ φ₂ h) := by
  have : IsImmersion ((V.ι ≫ pullback.lift φ₁ φ₂ h) ≫ pullback.snd q₁ q₂) := by
    rwa [Category.assoc, pullback.lift_snd]
  exact IsImmersion.of_comp _ (pullback.snd q₁ q₂)

/-- If `φ : Y ⟶ N` is an immersion on `V`, then `X x_S Y ⟶ X x_S N` is one over `V`. -/
theorem isImmersion_baseChange {S X Y N : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (q : N ⟶ S)
    (φ : Y ⟶ N) (hφ : φ ≫ q = g) (V : Y.Opens) (hV : IsImmersion (V.ι ≫ φ))
    (e : pullback f g ⟶ pullback f q) (he₁ : e ≫ pullback.fst f q = pullback.fst f g)
    (he₂ : e ≫ pullback.snd f q = pullback.snd f g ≫ φ) :
    IsImmersion ((pullback.snd f g ⁻¹ᵁ V).ι ≫ e) := by
  subst hφ
  have r := isPullback_morphismRestrict (pullback.snd f (φ ≫ q)) V
  have sq : IsPullback (pullback.snd f (φ ≫ q) ∣_ V) ((pullback.snd f (φ ≫ q) ⁻¹ᵁ V).ι ≫ e)
      (V.ι ≫ φ) (pullback.snd f q) := by
    refine IsPullback.of_bot (h₃₁ := f) (v₂₁ := pullback.fst f q) (v₂₂ := q) ?_ ?_
      (IsPullback.of_hasPullback f q).flip
    · have h1 : ((pullback.snd f (φ ≫ q) ⁻¹ᵁ V).ι ≫ e) ≫ pullback.fst f q =
          (pullback.snd f (φ ≫ q) ⁻¹ᵁ V).ι ≫ pullback.fst f (φ ≫ q) := by
        rw [Category.assoc, he₁]
      rw [h1, Category.assoc]
      exact r.paste_vert (IsPullback.of_hasPullback f (φ ≫ q)).flip
    · rw [Category.assoc, he₂, ← Category.assoc, ← Category.assoc, r.w]
  exact MorphismProperty.of_isPullback (P := @IsImmersion) sq hV

/-- `main` from finitely many charts: `S`-maps `φ k : Y ⟶ N k` to schemes locally open in affine
space over `S`, with `φ k` an immersion on `V k`, where the `V k` cover `Y`. -/
theorem main_of_charts {S X Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S]
    (f : X ⟶ S) (g : Y ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] (hX : RegularScheme X)
    {J : Type} [Finite J] (V : J → Y.Opens) (hV : ⨆ k, V k = ⊤) (N : J → Scheme.{0})
    (q : ∀ k, N k ⟶ S) (hq : ∀ k, LocallyOfFiniteType (q k)) (hq' : ∀ k, QuasiCompact (q k))
    (hloc : ∀ k, LocallyAffineSpace (q k)) (φ : ∀ k, Y ⟶ N k) (hφ : ∀ k, φ k ≫ q k = g)
    (hi : ∀ k, IsImmersion ((V k).ι ≫ φ k)) :
    ∃ (T : Scheme.{0}) (h : T ⟶ S) (i : pullback f g ⟶ T),
      RegularScheme T ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧
      IsClosedImmersion i ∧ i ≫ h = pullback.fst f g ≫ f := by
  classical
  have := Fintype.ofFinite J
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have key : ∀ s : Finset J, ∃ (M : Scheme.{0}) (p : M ⟶ X) (e : pullback f g ⟶ M),
      LocallyOfFiniteType p ∧ QuasiCompact p ∧ RegularScheme M ∧ e ≫ p = pullback.fst f g ∧
      ∀ k ∈ s, IsImmersion ((pullback.snd f g ⁻¹ᵁ V k).ι ≫ e) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨X, 𝟙 X, pullback.fst f g, inferInstance, inferInstance, hX, Category.comp_id _,
        fun k hk => absurd hk (Finset.notMem_empty k)⟩
    | insert l s _ ih =>
      obtain ⟨M, p, e, hp, hp', hM, hep, he⟩ := ih
      have := hq l
      have := hq' l
      have : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian p
      have hw : e ≫ p ≫ f = (pullback.snd f g ≫ φ l) ≫ q l := by
        rw [← Category.assoc, hep, Category.assoc, hφ, pullback.condition]
      refine ⟨pullback (p ≫ f) (q l), pullback.fst _ _ ≫ p, pullback.lift e _ hw,
        inferInstance, inferInstance,
        OMA.H9.regularScheme_pullback_of_local_affine (p ≫ f) hM (q l) (hloc l), ?_, ?_⟩
      · rw [pullback.lift_fst_assoc, hep]
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · let c : pullback (p ≫ f) (q k) ⟶ pullback f (q k) :=
            pullback.lift (pullback.fst _ _ ≫ p) (pullback.snd _ _)
              (by rw [Category.assoc, pullback.condition])
          have hc := isImmersion_baseChange f g (q k) (φ k) (hφ k) (V k) (hi k)
            (pullback.lift e _ hw ≫ c)
            (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hep])
            (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd])
          rw [← Category.assoc] at hc
          exact IsImmersion.of_comp _ c
        · exact isImmersion_lift_left e _ hw _ (he k hk)
  obtain ⟨M, p, e, hp, hp', hM, hep, he⟩ := key Finset.univ
  have : AlgebraicGeometry.IsNoetherian M := by
    have : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian p
    have : CompactSpace M := QuasiCompact.compactSpace_of_compactSpace (p ≫ f)
    exact {}
  refine OMA.H7.main_of_local_immersion f g (p ≫ f) hM e (by rw [← Category.assoc, hep])
    (fun k => pullback.snd f g ⁻¹ᵁ V k) ?_ fun k => he k (Finset.mem_univ k)
  rw [← Scheme.Hom.preimage_iSup, hV, Scheme.Hom.preimage_top]

/-- Pointwise form of `main_of_charts`: it is enough to find a chart around every point of `Y`. -/
theorem main_of_pointwise_charts {S X Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S]
    (f : X ⟶ S) (g : Y ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] [QuasiCompact g]
    (hX : RegularScheme X)
    (h : ∀ y : Y, ∃ (V : Y.Opens) (N : Scheme.{0}) (q : N ⟶ S) (φ : Y ⟶ N), y ∈ V ∧
      LocallyOfFiniteType q ∧ QuasiCompact q ∧ LocallyAffineSpace q ∧ φ ≫ q = g ∧
      IsImmersion (V.ι ≫ φ)) :
    ∃ (T : Scheme.{0}) (h : T ⟶ S) (i : pullback f g ⟶ T),
      RegularScheme T ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧
      IsClosedImmersion i ∧ i ≫ h = pullback.fst f g ≫ f := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  choose V N q φ hy hq hq' hloc hφ hi using h
  obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover (fun y => (V y : Set Y))
    (fun y => (V y).isOpen.mem_nhds (hy y))
  refine main_of_charts f g hX (J := F) (fun k => V k.1) ?_ (fun k => N k.1) (fun k => q k.1)
    (fun k => hq k.1) (fun k => hq' k.1) (fun k => hloc k.1) (fun k => φ k.1)
    (fun k => hφ k.1) (fun k => hi k.1)
  rw [eq_top_iff]
  intro y _
  have hyF : y ∈ ⋃ x ∈ F, (V x : Set Y) := by rw [hF]; trivial
  simp only [Set.mem_iUnion] at hyF
  obtain ⟨x, hx, hyx⟩ := hyF
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hyx⟩

end OMA.H12


namespace OMA.H13

universe u

open IsLocalRing Pointwise

theorem ringKrullDim_quotient_add_one {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hx : x ∈ maximalIdeal R)
    (hmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  have hann : Module.annihilator R R = ⊥ :=
    Module.annihilator_eq_bot.mpr
      ((faithfulSMul_iff_algebraMap_injective R R).mpr fun _ _ a ↦ a)
  have h : Ideal.span {x} = x • (⊤ : Ideal R) := by
    simp [← Submodule.ideal_span_singleton_smul]
  have key := Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
    (R := R) (M := R) (x := x) (by rw [hann]; exact hmin) hx
  rw [Module.supportDim_self_eq_ringKrullDim] at key
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquivAlgOfEq R h).toRingEquiv, ← key]
  congr 1
  exact (Module.supportDim_quotient_eq_ringKrullDim (R := R) (x • (⊤ : Ideal R))).symm

theorem spanFinrank_quotient_add_one_le {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 ≤ (maximalIdeal R).spanFinrank := by
  classical
  let v : maximalIdeal R → CotangentSpace R := (maximalIdeal R).toCotangent
  let x' : maximalIdeal R := ⟨x, hx⟩
  have hv : v x' ≠ 0 := fun h ↦ hx2 (((maximalIdeal R).toCotangent_eq_zero x').mp h)
  obtain ⟨b, -, hxb, hspan, hb⟩ := exists_linearIndepOn_extension
    (K := ResidueField R) (v := v) (s := {x'}) (t := Set.univ)
    (LinearIndepOn.singleton hv) (Set.subset_univ _)
  have hxb' : x' ∈ b := hxb rfl
  have htop : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' b) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨z, rfl⟩ := (maximalIdeal R).toCotangent_surjective y
    exact hspan ⟨z, trivial, rfl⟩
  have hbtop : Submodule.span R b = ⊤ := CotangentSpace.span_image_eq_top_iff.mp htop
  have hfin : Finite b := LinearIndependent.finite_of_isNoetherian hb
  have hbfin : b.Finite := Set.toFinite b
  have hcard : b.ncard ≤ (maximalIdeal R).spanFinrank := by
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, ← Nat.card_coe_set_eq]
    have := Fintype.ofFinite b
    rw [Nat.card_eq_fintype_card]
    exact LinearIndependent.fintype_card_le_finrank hb
  have hm : maximalIdeal R = Ideal.span (Subtype.val '' b) := by
    have h := congrArg (Submodule.map (maximalIdeal R).subtype) hbtop
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h
    exact h.symm
  let g : maximalIdeal R → R ⧸ Ideal.span {x} := fun y ↦ Ideal.Quotient.mk _ y.1
  have hm' : maximalIdeal (R ⧸ Ideal.span {x}) = Ideal.span (g '' (b \ {x'})) := by
    have h1 : maximalIdeal (R ⧸ Ideal.span {x}) =
        (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x})) :=
      (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
    rw [h1]
    conv_lhs => rw [hm]
    rw [Ideal.map_span, Set.image_image]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      by_cases hyx : y = x'
      · subst hyx
        have h0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
        change Ideal.Quotient.mk (Ideal.span {x}) x ∈ _
        rw [h0]
        exact Ideal.zero_mem _
      · exact Ideal.subset_span ⟨y, ⟨hy, hyx⟩, rfl⟩
    · exact Ideal.span_mono (Set.image_mono Set.sdiff_subset)
  have hle : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ (b \ {x'}).ncard := by
    rw [hm']
    exact (Submodule.spanFinrank_span_le_ncard_of_finite ((hbfin.sdiff).image g)).trans
      (Set.ncard_image_le hbfin.sdiff)
  have hdiff := Set.ncard_sdiff_singleton_add_one hxb' hbfin
  omega

theorem isRegularLocalRing_quotient {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R) (hx2 : x ∉ (IsLocalRing.maximalIdeal R) ^ 2)
    (hmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  have hdim := ringKrullDim_quotient_add_one hx hmin
  refine ⟨?_, hdim⟩
  have hne : Ideal.span {x} ≠ ⊤ := fun h ↦
    (maximalIdeal.isMaximal R).ne_top
      (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hx))
  have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (R ⧸ Ideal.span {x}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have h1 := spanFinrank_quotient_add_one_le hx hx2
  have h2 : (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : ℕ) : WithBot ℕ∞) + 1 ≤
      ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by
    rw [hdim, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)]
    exact_mod_cast h1
  exact ENat.WithBot.add_le_add_one_right_iff.mp h2

end OMA.H13


namespace OMA.H14

universe u

open IsLocalRing in
/-- A nonzero maximal ideal in a regular local ring has an element outside its square and
outside every minimal prime. -/
theorem exists_good_element (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (hm : maximalIdeal R ≠ ⊥) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R) ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
  have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian _
  have hsq : ¬ maximalIdeal R ≤ (maximalIdeal R) ^ 2 := by
    intro h
    refine hm (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _ hfg ?_
      (maximalIdeal_le_jacobson ⊥))
    rwa [smul_eq_mul, ← pow_two]
  have hmin : ∀ p ∈ minimalPrimes R, ¬ maximalIdeal R ≤ p := by
    intro p hp h
    have hprime : p.IsPrime := hp.isPrime
    have hpm : maximalIdeal R = p := le_antisymm h (le_maximalIdeal hprime.ne_top)
    have h0 : (maximalIdeal R).height = 0 := Ideal.height_eq_zero_iff.mpr (hpm ▸ hp)
    have hd : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = 0 := by
      rw [IsRegularLocalRing.spanFinrank_maximalIdeal,
        ← maximalIdeal_height_eq_ringKrullDim, h0]
      rfl
    exact hm ((Submodule.spanFinrank_eq_zero_iff_eq_bot hfg).mp (by exact_mod_cast hd))
  have hav : ¬ ((maximalIdeal R : Set R) ⊆
      ⋃ i ∈ insert ((maximalIdeal R) ^ 2) (minimalPrimes R), (i : Set R)) := by
    rw [Ideal.subset_union_prime_finite
      ((minimalPrimes.finite_of_isNoetherianRing R).insert _)
      ((maximalIdeal R) ^ 2) ((maximalIdeal R) ^ 2)
      (fun i hi hne _ => ((Set.mem_insert_iff.mp hi).resolve_left hne).isPrime)]
    rintro ⟨i, hi, hle⟩
    rcases Set.mem_insert_iff.mp hi with rfl | hi
    · exact hsq hle
    · exact hmin i hi hle
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hav
  refine ⟨x, hx, fun h => hx' ?_, fun p hp h => hx' ?_⟩
  · exact Set.mem_biUnion (Set.mem_insert _ _) h
  · exact Set.mem_biUnion (Set.mem_insert_of_mem _ hp) h

open IsLocalRing in
/-- If `(x)` is prime, and `x` is in the maximal ideal but in no minimal prime, then the
noetherian local ring is a domain. -/
theorem isDomain_of_span_isPrime (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (x : R) (hx : x ∈ maximalIdeal R) (hmin : ∀ p ∈ minimalPrimes R, x ∉ p)
    (hp : (Ideal.span {x}).IsPrime) : IsDomain R := by
  obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := Ideal.span {x}))
  have hqp : q.IsPrime := hq.isPrime
  have hle : q ≤ maximalIdeal R • q := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp (hqx ha)
    have hb : b ∈ q := (hqp.mem_or_mem ha).resolve_right (hmin q hq)
    rw [mul_comm]
    exact Submodule.smul_mem_smul hx hb
  have hbot : q = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) q
    (IsNoetherian.noetherian _) hle (maximalIdeal_le_jacobson ⊥)
  subst hbot
  have : NoZeroDivisors R := ⟨fun {a b} hab => by
    simpa using hqp.mem_or_mem (x := a) (y := b) (by simp [hab])⟩
  exact NoZeroDivisors.to_isDomain R

theorem isDomain_of_isRegularLocalRing
    (hq : ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A] (x : A),
      x ∈ IsLocalRing.maximalIdeal A → x ∉ (IsLocalRing.maximalIdeal A) ^ 2 →
      (∀ p ∈ minimalPrimes A, x ∉ p) →
      IsRegularLocalRing (A ⧸ Ideal.span {x}) ∧
        ringKrullDim (A ⧸ Ideal.span {x}) + 1 = ringKrullDim A)
    (R : Type u) [CommRing R] [IsRegularLocalRing R] : IsDomain R := by
  suffices H : ∀ (n : ℕ) (A : Type u) [CommRing A] [IsRegularLocalRing A],
      (IsLocalRing.maximalIdeal A).spanFinrank = n → IsDomain A from H _ R rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A _ _ hn
    by_cases hm : IsLocalRing.maximalIdeal A = ⊥
    · exact (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm).isDomain
    · obtain ⟨x, hx, hx2, hxp⟩ := exists_good_element A hm
      obtain ⟨hreg, hdim⟩ := hq A x hx hx2 hxp
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A),
        ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A ⧸ Ideal.span {x}), hn] at hdim
      have hlt : (IsLocalRing.maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank + 1 = n := by
        exact_mod_cast hdim
      have hdom : IsDomain (A ⧸ Ideal.span {x}) := ih _ (by omega) _ rfl
      exact isDomain_of_span_isPrime A x hx hxp ((Ideal.Quotient.isDomain_iff_prime _).mp hdom)

end OMA.H14

namespace OMA.H16

universe u

/-- A regular local ring is a domain. -/
theorem isDomain_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  OMA.H14.isDomain_of_isRegularLocalRing
    (fun _ _ _ _ hx hx2 hmin => OMA.H13.isRegularLocalRing_quotient hx hx2 hmin) R

end OMA.H16


namespace OMA.H15

/-- Core form, one prime element at a time (no noetherian hypothesis). -/
theorem mem_of_forall_prime {A K : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Field K] [Algebra A K] [IsFractionRing A K] (z : K)
    (h : ∀ q : A, Prime q → ∃ a s : A, ¬ q ∣ s ∧ z * algebraMap A K s = algebraMap A K a) :
    ∃ a : A, algebraMap A K a = z := by
  by_cases hu : IsUnit (IsFractionRing.den A z : A)
  · exact IsFractionRing.isInteger_of_isUnit_den hu
  exfalso
  have hd0 : (IsFractionRing.den A z : A) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  obtain ⟨q, hqi, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
  have hq : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi
  obtain ⟨a, s, hs, hz⟩ := h q hq
  have hnd : z * algebraMap A K (IsFractionRing.den A z) =
      algebraMap A K (IsFractionRing.num A z) :=
    IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl
  have key : IsFractionRing.num A z * s = a * (IsFractionRing.den A z : A) := by
    apply IsFractionRing.injective A K
    rw [map_mul, map_mul, ← hnd, ← hz]
    ring
  have hdvd : q ∣ IsFractionRing.num A z * s := key ▸ hqd.mul_left a
  exact hqi.not_isUnit
    (IsFractionRing.num_den_reduced A z ((hq.dvd_or_dvd hdvd).resolve_right hs) hqd)

/-- Algebraic Hartogs for a noetherian UFD. -/
theorem hartogs {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A] [Field K] [Algebra A K] [IsFractionRing A K] (z : K)
    (h : ∀ p : Ideal A, p.IsPrime → p.height = 1 →
      ∃ a s : A, s ∉ p ∧ z * algebraMap A K s = algebraMap A K a) :
    ∃ a : A, algebraMap A K a = z := by
  refine mem_of_forall_prime z fun q hq => ?_
  obtain ⟨a, s, hs, hz⟩ := h (Ideal.span {q})
    ((Ideal.span_singleton_prime hq.ne_zero).mpr hq)
    (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hq.ne_zero) hq.not_isUnit)
  exact ⟨a, s, fun hd => hs (Ideal.mem_span_singleton.mpr hd), hz⟩

/-- Variant: `z` is a section on `D(f)`, and lies in `A_p` for height-one `p` containing `f`. -/
theorem hartogs_away {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A] [Field K] [Algebra A K] [IsFractionRing A K] (z : K) (f : A)
    (hf : ∃ (a : A) (n : ℕ), z * algebraMap A K (f ^ n) = algebraMap A K a)
    (h : ∀ p : Ideal A, p.IsPrime → p.height = 1 → f ∈ p →
      ∃ a s : A, s ∉ p ∧ z * algebraMap A K s = algebraMap A K a) :
    ∃ a : A, algebraMap A K a = z := by
  refine hartogs z fun p hp hp1 => ?_
  by_cases hfp : f ∈ p
  · exact h p hp hp1 hfp
  · obtain ⟨a, n, hz⟩ := hf
    exact ⟨a, f ^ n, fun hn => hfp (hp.mem_of_pow_mem n hn), hz⟩

/-- Bridge: membership in the image of any model `B` of `A_p` gives the concrete form. -/
theorem concrete_of_atPrime {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    (p : Ideal A) [p.IsPrime] (B : Type*) [CommRing B] [Algebra A B] [Algebra B K]
    [IsScalarTower A B K] [IsLocalization.AtPrime B p] (z : K)
    (hz : ∃ b : B, algebraMap B K b = z) :
    ∃ a s : A, s ∉ p ∧ z * algebraMap A K s = algebraMap A K a := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.primeCompl b
  refine ⟨a, s, s.2, ?_⟩
  rw [IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A B K, ← map_mul, hs]

end OMA.H15


namespace OMA.H17

universe u

/-- `M` has a resolution of length at most `n` by finite free `R`-modules. -/
def FFR (R : Type u) [CommRing R] : ℕ → (M : Type u) → [AddCommGroup M] → [Module R M] → Prop
  | 0, M, _, _ => Module.Finite R M ∧ Module.Free R M
  | n + 1, M, _, _ => ∃ (k : ℕ) (π : (Fin k → R) →ₗ[R] M), Function.Surjective π ∧
      FFR R n (LinearMap.ker π)

theorem ffr_zero (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] :
    FFR R 0 M ↔ Module.Finite R M ∧ Module.Free R M := Iff.rfl

theorem ffr_succ (R : Type u) [CommRing R] (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] :
    FFR R (n + 1) M ↔ ∃ (k : ℕ) (π : (Fin k → R) →ₗ[R] M), Function.Surjective π ∧
      FFR R n (LinearMap.ker π) := Iff.rfl

/-- `FFR` is invariant under linear equivalence. -/
theorem FFR.of_equiv {R : Type u} [CommRing R] (n : ℕ) {M M' : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') (h : FFR R n M) : FFR R n M' := by
  cases n with
  | zero =>
    obtain ⟨h1, h2⟩ := (ffr_zero R M).mp h
    exact (ffr_zero R M').mpr ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  | succ n =>
    obtain ⟨k, π, hs, hk⟩ := (ffr_succ R n M).mp h
    refine (ffr_succ R n M').mpr ⟨k, e.toLinearMap ∘ₗ π, e.surjective.comp hs, ?_⟩
    rw [LinearEquiv.ker_comp]
    exact hk

/-- Lift a map from `(R/x)^k` to `N/xN` to a map from `R^k` to `N`. -/
theorem exists_lift {R : Type u} [CommRing R] (x : R) {N : Type u} [AddCommGroup N] [Module R N]
    {k : ℕ} (πb : (Fin k → R ⧸ Ideal.span {x}) →ₗ[R ⧸ Ideal.span {x}] QuotSMulTop x N) :
    ∃ π : (Fin k → R) →ₗ[R] N, ∀ f : Fin k → R,
      (Submodule.Quotient.mk (π f) : QuotSMulTop x N) =
        πb (fun i => Ideal.Quotient.mk (Ideal.span {x}) (f i)) := by
  have hv : ∀ i : Fin k, ∃ m : N, (Submodule.Quotient.mk m : QuotSMulTop x N) =
      πb (fun j => if i = j then 1 else 0) := fun i => Submodule.Quotient.mk_surjective _ _
  choose v hv using hv
  refine ⟨Fintype.linearCombination R v, fun f => ?_⟩
  rw [Fintype.linearCombination_apply, LinearMap.pi_apply_eq_sum_univ πb,
    ← Submodule.mkQ_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Submodule.mkQ_apply, hv]
  exact (algebraMap_smul (R ⧸ Ideal.span {x}) (f i) _).symm

/-- Nakayama: a lift of a surjection modulo `x` is surjective. -/
theorem lift_surjective {R : Type u} [CommRing R] {x : R} (mem : x ∈ (⊥ : Ideal R).jacobson)
    {N : Type u} [AddCommGroup N] [Module R N] [Module.Finite R N] {k : ℕ}
    (πb : (Fin k → R ⧸ Ideal.span {x}) →ₗ[R ⧸ Ideal.span {x}] QuotSMulTop x N)
    (hs : Function.Surjective πb) (π : (Fin k → R) →ₗ[R] N)
    (hπ : ∀ f : Fin k → R, (Submodule.Quotient.mk (π f) : QuotSMulTop x N) =
        πb (fun i => Ideal.Quotient.mk (Ideal.span {x}) (f i))) :
    Function.Surjective π := by
  have lejac : Ideal.span {x} ≤ (⊥ : Ideal R).jacobson := by
    rw [Ideal.span_singleton_le_iff_mem]; exact mem
  apply π.surjective_of_surjective_comp_mkQ (Ideal.span {x}) lejac
  rw [Submodule.ideal_span_singleton_smul x ⊤]
  intro y
  obtain ⟨g, hg⟩ := hs y
  choose f hf using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {x}) (g i)
  refine ⟨f, ?_⟩
  have h1 := hπ f
  rw [funext hf, hg] at h1
  exact h1

open scoped Pointwise in
/-- The kernel of the lift, modulo `x`, is the kernel of the original map. -/
theorem ker_equiv {R : Type u} [CommRing R] {x : R}
    {N : Type u} [AddCommGroup N] [Module R N] (hN : IsSMulRegular N x) {k : ℕ}
    (πb : (Fin k → R ⧸ Ideal.span {x}) →ₗ[R ⧸ Ideal.span {x}] QuotSMulTop x N)
    (π : (Fin k → R) →ₗ[R] N) (hsurj : Function.Surjective π)
    (hπ : ∀ f : Fin k → R, (Submodule.Quotient.mk (π f) : QuotSMulTop x N) =
        πb (fun i => Ideal.Quotient.mk (Ideal.span {x}) (f i))) :
    Nonempty (QuotSMulTop x (LinearMap.ker π) ≃ₗ[R ⧸ Ideal.span {x}] LinearMap.ker πb) := by
  have hx0 : ∀ r : R, Ideal.Quotient.mk (Ideal.span {x}) (x * r) = 0 := fun r =>
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x))
  let ρ : LinearMap.ker π →ₗ[R] LinearMap.ker πb :=
    { toFun := fun a => ⟨fun i => Ideal.Quotient.mk (Ideal.span {x}) (a.1 i), by
        rw [LinearMap.mem_ker, ← hπ, LinearMap.mem_ker.mp a.2, Submodule.Quotient.mk_zero]⟩
      map_add' := fun a b => Subtype.ext (funext fun i => map_add _ _ _)
      map_smul' := fun r a => Subtype.ext (funext fun i => rfl) }
  have hρ : ∀ (a : LinearMap.ker π) (i : Fin k),
      (ρ a).1 i = Ideal.Quotient.mk (Ideal.span {x}) (a.1 i) := fun _ _ => rfl
  have hker : x • (⊤ : Submodule R (LinearMap.ker π)) = LinearMap.ker ρ := by
    ext a
    rw [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_ker]
    constructor
    · rintro ⟨b, -, rfl⟩
      exact Subtype.ext (funext fun i => hx0 (b.1 i))
    · intro ha
      have h1 : ∀ i, ∃ c : R, c * x = a.1 i := fun i => by
        have h2 : Ideal.Quotient.mk (Ideal.span {x}) (a.1 i) = 0 := by
          rw [← hρ, ha]; rfl
        exact Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp h2)
      choose c hc using h1
      have h3 : x • c = a.1 := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, mul_comm]; exact hc i
      have h4 : x • π c = 0 := by
        rw [← map_smul, h3]; exact LinearMap.mem_ker.mp a.2
      exact ⟨⟨c, LinearMap.mem_ker.mpr (IsSMulRegular.right_eq_zero_of_smul hN h4)⟩,
        Submodule.mem_top, Subtype.ext h3⟩
  have hρs : Function.Surjective ρ := by
    rintro ⟨g, hg⟩
    choose f hf using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {x}) (g i)
    have h1 := hπ f
    rw [funext hf, LinearMap.mem_ker.mp hg, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists] at h1
    obtain ⟨m, -, hm⟩ := h1
    obtain ⟨h, rfl⟩ := hsurj m
    refine ⟨⟨f - x • h, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, map_smul, hm, sub_self]
    · refine Subtype.ext (funext fun i => ?_)
      rw [hρ]
      change Ideal.Quotient.mk (Ideal.span {x}) (f i - x * h i) = g i
      rw [map_sub, hx0, sub_zero, hf]
  let e : QuotSMulTop x (LinearMap.ker π) ≃ₗ[R] LinearMap.ker πb :=
    (Submodule.quotEquivOfEq _ _ hker).trans (ρ.quotKerEquivOfSurjective hρs)
  exact ⟨e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective⟩

/-- Finite free resolutions lift along a regular element. -/
theorem FFR.lift {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hxR : IsSMulRegular R x) (n : ℕ) :
    ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], IsSMulRegular N x →
      FFR (R ⧸ Ideal.span {x}) n (QuotSMulTop x N) → FFR R n N := by
  have mem : x ∈ (⊥ : Ideal R).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]; exact hx
  induction n with
  | zero =>
    intro N _ _ _ hN h
    have : Module.FinitePresentation R N := Module.finitePresentation_of_finite R N
    exact (ffr_zero R N).mpr ⟨inferInstance,
      (Module.free_quotSMulTop_iff_free R N mem hN).mp ((ffr_zero _ _).mp h).2⟩
  | succ n ih =>
    intro N _ _ _ hN h
    obtain ⟨k, πb, hs, hk⟩ := (ffr_succ _ _ _).mp h
    obtain ⟨π, hπ⟩ := exists_lift x πb
    have hsurj := lift_surjective mem πb hs π hπ
    obtain ⟨e⟩ := ker_equiv hN πb π hsurj hπ
    have hxK : IsSMulRegular (LinearMap.ker π) x := fun a b hab =>
      Subtype.ext (funext fun i => hxR (congrFun (congrArg Subtype.val hab) i))
    exact (ffr_succ R n N).mpr ⟨k, π, hsurj, ih _ hxK (FFR.of_equiv n e.symm hk)⟩

end OMA.H17

namespace OMA.H17

universe u

theorem FFR.of_equiv_h18 {R : Type u} [CommRing R] {n : ℕ} {M M' : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (h : FFR R n M) (e : M ≃ₗ[R] M') : FFR R n M' := by
  cases n with
  | zero =>
    obtain ⟨h1, h2⟩ : Module.Finite R M ∧ Module.Free R M := h
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  | succ n =>
    obtain ⟨k, π, hπ, hk⟩ : ∃ (k : ℕ) (π : (Fin k → R) →ₗ[R] M), Function.Surjective π ∧
      FFR R n (LinearMap.ker π) := h
    refine ⟨k, e.toLinearMap ∘ₗ π, e.surjective.comp hπ, ?_⟩
    have hker : LinearMap.ker (e.toLinearMap ∘ₗ π) = LinearMap.ker π := by
      ext x
      simp
    rw [hker]
    exact hk

theorem isStablyFree_of_projective_h18 {R : Type u} [CommRing R] {n : ℕ} {M : Type u}
    [AddCommGroup M] [Module R M] [Module.Projective R M] (h : FFR R n M) :
    Module.IsStablyFree R M := by
  induction n generalizing M with
  | zero =>
    obtain ⟨h1, h2⟩ : Module.Finite R M ∧ Module.Free R M := h
    infer_instance
  | succ n ih =>
    obtain ⟨k, π, hπ, hk⟩ : ∃ (k : ℕ) (π : (Fin k → R) →ₗ[R] M), Function.Surjective π ∧
      FFR R n (LinearMap.ker π) := h
    obtain ⟨l, hl⟩ := Module.projective_lifting_property π LinearMap.id hπ
    have hex : Function.Exact (LinearMap.ker π).subtype π := by
      intro x
      simp
    let e : (Fin k → R) ≃ₗ[R] LinearMap.ker π × M :=
      (hex.splitSurjectiveEquiv (LinearMap.ker π).injective_subtype ⟨l, hl⟩).1
    have hproj : Module.Projective R (LinearMap.ker π) :=
      Module.Projective.of_split (M := Fin k → R)
        (e.symm.toLinearMap ∘ₗ LinearMap.inl R (LinearMap.ker π) M)
        (LinearMap.fst R (LinearMap.ker π) M ∘ₗ e.toLinearMap)
        (LinearMap.ext fun x => by simp)
    have hfin : Module.Finite R (LinearMap.ker π) :=
      Module.Finite.of_surjective (LinearMap.fst R (LinearMap.ker π) M ∘ₗ e.toLinearMap)
        (Prod.fst_surjective.comp e.surjective)
    have hsf : Module.IsStablyFree R (LinearMap.ker π) := ih hk
    obtain ⟨N, _, _, _, _, hfree⟩ := Module.IsStablyFree.exist_free_prod R (LinearMap.ker π)
    let E : ((Fin k → R) × N) ≃ₗ[R] M × (LinearMap.ker π × N) :=
      ((e ≪≫ₗ LinearEquiv.prodComm R (LinearMap.ker π) M).prodCongr (LinearEquiv.refl R N)) ≪≫ₗ
        LinearEquiv.prodAssoc R M (LinearMap.ker π) N
    have hE : Module.Free R (M × (LinearMap.ker π × N)) := Module.Free.of_equiv E
    exact Module.IsStablyFree.of_free_prod R M (LinearMap.ker π × N)

theorem invertible_ideal_h18 {R : Type u} [CommRing R] [IsDomain R] (I : Ideal R) (hI : I ≠ ⊥)
    [Module.Projective R I] : Module.Invertible R I := by
  have swap : ∀ (f : Module.Dual R I) (a b : I), f a • b = f b • a := by
    intro f a b
    have h : (b : R) • a = (a : R) • b := Subtype.ext (mul_comm _ _)
    have h2 := congrArg f h
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
    apply Subtype.ext
    change f a * (b : R) = f b * (a : R)
    linear_combination h2
  have key : ∀ x y : TensorProduct R (Module.Dual R I) I,
      contractLeft R I y • x = contractLeft R I x • y := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h1 h2 => rw [smul_add, h1, h2, map_add, add_smul]
    | tmul f a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ h1 h2 => rw [map_add, add_smul, h1, h2, smul_add]
      | tmul g b =>
        have h3 : g a • f = f a • g := by
          refine LinearMap.ext fun c => ?_
          have h4 := congrArg f (swap g a c)
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h4
          change g a * f c = f a * g c
          rw [h4, mul_comm]
        rw [contractLeft_apply, contractLeft_apply, ← TensorProduct.tmul_smul, swap g b a,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', h3, ← TensorProduct.smul_tmul']
  obtain ⟨x0, hx0, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective R I)
  let x : I := ⟨x0, hx0⟩
  have e1 : ∑ i ∈ (s x).support, (s x i) • i = x := hs x
  let t : TensorProduct R (Module.Dual R I) I :=
    ∑ i ∈ (s x).support, TensorProduct.tmul R (Finsupp.lapply i ∘ₗ s) i
  have ht : contractLeft R I t = 1 := by
    have h1 : contractLeft R I t = ∑ i ∈ (s x).support, s i i := by
      simp only [t, map_sum, contractLeft_apply]
      rfl
    have h2 : (∑ i ∈ (s x).support, s i i) • x = x :=
      calc (∑ i ∈ (s x).support, s i i) • x = ∑ i ∈ (s x).support, s i i • x := Finset.sum_smul
        _ = ∑ i ∈ (s x).support, (s x i) • i :=
          Finset.sum_congr rfl fun i _ => swap (Finsupp.lapply i ∘ₗ s) i x
        _ = x := e1
    have h3 : (∑ i ∈ (s x).support, s i i) * x0 = x0 := congrArg Subtype.val h2
    rw [h1]
    exact mul_right_cancel₀ hx (h3.trans (one_mul x0).symm)
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun r => ⟨r • t, ?_⟩⟩
  · have h := key y t
    rwa [ht, hy, one_smul, zero_smul] at h
  · rw [map_smul, ht, smul_eq_mul, mul_one]

theorem isPrincipal_of_free_h18 {R : Type u} [CommRing R] (I : Ideal R)
    [Module.Invertible R I] [Module.Free R I] : I.IsPrincipal := by
  obtain ⟨e⟩ := (Module.Invertible.free_iff_linearEquiv (R := R) (M := I)).mp inferInstance
  refine ⟨((e.symm 1 : I) : R), le_antisymm (fun y hy => ?_) ?_⟩
  · refine Submodule.mem_span_singleton.mpr ⟨e ⟨y, hy⟩, ?_⟩
    have h : e ⟨y, hy⟩ • e.symm 1 = (⟨y, hy⟩ : I) := by
      rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
    exact congrArg Subtype.val h
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (e.symm 1).2

/-- A stably free ideal of a domain is principal. -/
theorem isPrincipal_of_isStablyFree_h18 {R : Type u} [CommRing R] [IsDomain R] (I : Ideal R)
    [Module.IsStablyFree R I] : I.IsPrincipal := by
  by_cases hI : I = ⊥
  · subst hI
    exact bot_isPrincipal
  haveI := invertible_ideal_h18 I hI
  haveI := Module.free_of_isStablyFree_of_invertible R I
  exact isPrincipal_of_free_h18 I

/-- A projective ideal of a domain with a finite free resolution is principal. -/
theorem isPrincipal_of_FFR_h18 {R : Type u} [CommRing R] [IsDomain R] (I : Ideal R)
    [Module.Projective R I] {n : ℕ} (h : FFR R n I) : I.IsPrincipal := by
  haveI := isStablyFree_of_projective_h18 h
  exact isPrincipal_of_isStablyFree_h18 I

end OMA.H17

namespace OMA.H17

universe u

theorem FFR.of_isLocalizedModule_h19 {R : Type u} [CommRing R] (S : Submonoid R)
    (Rs : Type u) [CommRing Rs] [Algebra R Rs] [IsLocalization S Rs] (n : ℕ) :
    ∀ (M Ms : Type u) [AddCommGroup M] [Module R M] [AddCommGroup Ms] [Module R Ms]
      [Module Rs Ms] [IsScalarTower R Rs Ms] (f : M →ₗ[R] Ms) [IsLocalizedModule S f],
      FFR R n M → FFR Rs n Ms := by
  induction n with
  | zero =>
    intro M Ms _ _ _ _ _ _ f _ h
    obtain ⟨h1, h2⟩ := h
    exact ⟨Module.Finite.of_isLocalizedModule S f,
      Module.Free.of_basis ((Module.Free.chooseBasis R M).ofIsLocalizedModule Rs S f)⟩
  | succ n ih =>
    intro M Ms _ _ _ _ _ _ f _ h
    obtain ⟨k, π, hπ, hk⟩ := h
    let g : (Fin k → R) →ₗ[R] (Fin k → Rs) :=
      LinearMap.pi fun i => Algebra.linearMap R Rs ∘ₗ LinearMap.proj i
    have hg : IsLocalizedModule S g :=
      IsLocalizedModule.pi S fun _ : Fin k => Algebra.linearMap R Rs
    refine ⟨k, (IsLocalizedModule.map S g f π).extendScalarsOfIsLocalization S Rs,
      IsLocalizedModule.map_surjective S g f π hπ, ?_⟩
    rw [← LinearMap.localized'_ker_eq_ker_localizedMap Rs S g f π]
    exact ih _ _ (Submodule.toLocalized' Rs S g (LinearMap.ker π)) hk

theorem FFR.localizedModule_h19 {R : Type u} [CommRing R] (S : Submonoid R) (n : ℕ)
    (M : Type u) [AddCommGroup M] [Module R M] (h : FFR R n M) :
    FFR (Localization S) n (LocalizedModule S M) :=
  FFR.of_isLocalizedModule_h19 S (Localization S) n M _ (LocalizedModule.mkLinearMap S M) h

theorem FFR.of_equiv_h19 {R : Type u} [CommRing R] (n : ℕ) {M M' : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M')
    (h : FFR R n M) : FFR R n M' := by
  cases n with
  | zero =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  | succ n =>
    obtain ⟨k, π, hπ, hk⟩ := h
    refine ⟨k, e.toLinearMap ∘ₗ π, e.surjective.comp hπ, ?_⟩
    rw [LinearEquiv.ker_comp]
    exact hk

end OMA.H17

namespace OMA.H20

universe u

theorem free_of_isField (R : Type u) [CommRing R] (h : IsField R)
    (M : Type u) [AddCommGroup M] [Module R M] : Module.Free R M :=
  letI := h.toField
  Module.Free.of_divisionRing R M

/-- Every finite module over a regular local ring has a finite free resolution. -/
theorem exists_ffr (d : ℕ) : ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
    (IsLocalRing.maximalIdeal R).spanFinrank = d →
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      ∃ n, OMA.H17.FFR R n M := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro R _ _ hd M _ _ _
    by_cases hm : IsLocalRing.maximalIdeal R = ⊥
    · exact ⟨0, (OMA.H17.ffr_zero R M).mpr ⟨inferInstance,
        free_of_isField R (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm) M⟩⟩
    · obtain ⟨x, hx, hx2, hmin⟩ := OMA.H14.exists_good_element R hm
      have hdom : IsDomain R := OMA.H16.isDomain_of_isRegularLocalRing R
      have hx0 : x ≠ 0 := fun h => hx2 (h ▸ Submodule.zero_mem _)
      have hxR : IsSMulRegular R x := mul_right_injective₀ hx0
      obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' R M
      have hxN : IsSMulRegular (LinearMap.ker π) x := fun a b hab =>
        Subtype.ext (funext fun i => hxR (congrFun (congrArg Subtype.val hab) i))
      have hQ : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
        (OMA.H13.isRegularLocalRing_quotient hx hx2 hmin).1
      have hlt : (IsLocalRing.maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank < d := by
        have h := OMA.H13.spanFinrank_quotient_add_one_le hx hx2
        omega
      have hfin : Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x (LinearMap.ker π)) :=
        Module.Finite.of_restrictScalars_finite R _ _
      obtain ⟨n, hn⟩ := ih _ hlt (R ⧸ Ideal.span {x}) rfl (QuotSMulTop x (LinearMap.ker π))
      exact ⟨n + 1, (OMA.H17.ffr_succ R n M).mpr
        ⟨k, π, hπ, OMA.H17.FFR.lift hx hxR n _ hxN hn⟩⟩

theorem exists_ffr' (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ n, OMA.H17.FFR R n M :=
  exists_ffr _ R rfl M

end OMA.H20


namespace OMA.H21

universe u

/-- A localization of a regular ring is a regular ring. -/
theorem isRegularRing_of_isLocalization {R : Type u} [CommRing R] [IsRegularRing R]
    (S : Submonoid R) (A : Type u) [CommRing A] [Algebra R A] [IsLocalization S A] :
    IsRegularRing A := by
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing S A inferInstance
  rw [isRegularRing_iff]
  intro p hp
  haveI := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization S
    (Localization.AtPrime p) p
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (p.comap (algebraMap R A)).primeCompl
      (Localization.AtPrime (p.comap (algebraMap R A))) (Localization.AtPrime p)).toRingEquiv

/-- A principal ideal of a domain is projective. -/
theorem projective_of_isPrincipal {A : Type u} [CommRing A] [IsDomain A] (J : Ideal A)
    (h : J.IsPrincipal) : Module.Projective A J := by
  obtain ⟨g, rfl⟩ := h
  by_cases hg : g = 0
  · subst hg
    haveI : Subsingleton (Submodule.span A {(0 : A)}) := by
      rw [Submodule.span_zero_singleton]
      infer_instance
    haveI := Module.Free.of_subsingleton A (Submodule.span A {(0 : A)})
    infer_instance
  · haveI := Module.Free.of_equiv (LinearEquiv.toSpanNonzeroSingleton A A g hg)
    infer_instance

/-- The localization of `R_x` at a prime has smaller embedding dimension than `R`. -/
theorem spanFinrank_lt {R : Type u} [CommRing R] [IsLocalRing R] [IsRegularRing R]
    {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R)
    (Rx : Type u) [CommRing Rx] [Algebra R Rx] [IsLocalization.Away x Rx]
    (Q : Ideal Rx) [hQ : Q.IsPrime] [IsRegularLocalRing (Localization.AtPrime Q)] :
    (IsLocalRing.maximalIdeal (Localization.AtPrime Q)).spanFinrank <
      (IsLocalRing.maximalIdeal R).spanFinrank := by
  haveI : IsRegularLocalRing R := IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
  have h1 : (((IsLocalRing.maximalIdeal (Localization.AtPrime Q)).spanFinrank : ℕ∞) :
      WithBot ℕ∞) = (Q.height : WithBot ℕ∞) := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal
  have h2 : (((IsLocalRing.maximalIdeal R).spanFinrank : ℕ∞) : WithBot ℕ∞) =
      ((IsLocalRing.maximalIdeal R).height : WithBot ℕ∞) := by
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal
  obtain ⟨hp, hd⟩ := (IsLocalization.isPrime_iff_isPrime_disjoint (Submonoid.powers x) Rx Q).mp hQ
  have hlt : Q.under R < IsLocalRing.maximalIdeal R := by
    refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) fun h => ?_
    refine Set.disjoint_left.mp hd (Submonoid.mem_powers x) ?_
    change x ∈ Q.under R
    rw [h]
    exact hx
  have h3 : Q.height < (IsLocalRing.maximalIdeal R).height := by
    rw [← IsLocalization.height_under (Submonoid.powers x) Q]
    exact Ideal.height_strict_mono_of_isPrime hlt
  rw [← WithBot.coe_eq_coe.mp h1, ← WithBot.coe_eq_coe.mp h2] at h3
  exact Nat.cast_lt.mp h3

/-- The localization of a height one prime at a prime is principal, over a UFD. -/
theorem isPrincipal_map {B : Type u} [CommRing B] (P : Ideal B) [hP : P.IsPrime]
    (h1 : P.height = 1) (Q : Ideal B) [Q.IsPrime] [IsDomain (Localization.AtPrime Q)]
    [UniqueFactorizationMonoid (Localization.AtPrime Q)] :
    (P.map (algebraMap B (Localization.AtPrime Q))).IsPrincipal := by
  by_cases h : P ≤ Q
  · have hd : Disjoint (Q.primeCompl : Set B) (P : Set B) :=
      Set.disjoint_left.mpr fun a ha hb => ha (h hb)
    haveI := IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl (Localization.AtPrime Q)
      P hP hd
    refine UniqueFactorizationMonoid.isPrincipal_of_height_eq_one ?_
    rw [IsLocalization.height_map_of_disjoint Q.primeCompl P hd, h1]
  · obtain ⟨a, ha, haQ⟩ := Set.not_subset.mp h
    have ht : P.map (algebraMap B (Localization.AtPrime Q)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha)
        (IsLocalization.map_units (Localization.AtPrime Q) (⟨a, haQ⟩ : Q.primeCompl))
    rw [ht]
    exact ⟨1, Ideal.span_singleton_one.symm⟩

/-- Part (b): height one primes of `R_x` are projective, given the induction hypothesis. -/
theorem projective_of_height_eq_one {R : Type u} [CommRing R] [IsLocalRing R] [IsRegularRing R]
    (ih : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsRegularRing A],
      (IsLocalRing.maximalIdeal A).spanFinrank < (IsLocalRing.maximalIdeal R).spanFinrank →
      UniqueFactorizationMonoid A)
    {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R)
    (Rx : Type u) [CommRing Rx] [Algebra R Rx] [IsLocalization.Away x Rx]
    (P : Ideal Rx) [P.IsPrime] (h1 : P.height = 1) : Module.Projective Rx P := by
  haveI : IsRegularRing Rx := isRegularRing_of_isLocalization (Submonoid.powers x) Rx
  haveI : Module.FinitePresentation Rx P := Module.finitePresentation_of_finite Rx P
  refine Module.projective_of_localization_maximal'
    (fun Q _ => Localization.AtPrime Q)
    (fun Q _ => P.map (algebraMap Rx (Localization.AtPrime Q)))
    (fun Q _ => Algebra.idealMap P (S := Localization.AtPrime Q)) ?_
  intro Q hQ
  haveI : IsRegularRing (Localization.AtPrime Q) :=
    isRegularRing_of_isLocalization Q.primeCompl (Localization.AtPrime Q)
  haveI : IsDomain (Localization.AtPrime Q) := OMA.H16.isDomain_of_isRegularLocalRing _
  haveI : UniqueFactorizationMonoid (Localization.AtPrime Q) :=
    ih _ (spanFinrank_lt hx Rx Q)
  exact projective_of_isPrincipal _ (isPrincipal_map P h1 Q)

/-- Part (a): every ideal of `R_x` has a finite free resolution. -/
theorem exists_ffr_ideal {R : Type u} [CommRing R] [IsRegularLocalRing R] (x : R)
    (Rx : Type u) [CommRing Rx] [Algebra R Rx] [IsLocalization.Away x Rx] (P : Ideal Rx) :
    ∃ n, OMA.H17.FFR Rx n P := by
  obtain ⟨n, hn⟩ := OMA.H20.exists_ffr' R (P.under R)
  refine ⟨n, ?_⟩
  have key : ∀ J : Ideal Rx, (P.under R).map (algebraMap R Rx) = J → OMA.H17.FFR Rx n J := by
    rintro _ rfl
    haveI := Algebra.idealMap_isLocalizedModule Rx (Submonoid.powers x) (P.under R)
    exact OMA.H17.FFR.of_isLocalizedModule_h19 (Submonoid.powers x) Rx n (P.under R) _
      (Algebra.idealMap (P.under R) (S := Rx)) hn
  exact key P (IsLocalization.map_under (Submonoid.powers x) Rx P)

/-- Auslander-Buchsbaum: a regular local ring is a unique factorization domain. -/
theorem ufd (d : ℕ) : ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsRegularRing R],
    (IsLocalRing.maximalIdeal R).spanFinrank = d → UniqueFactorizationMonoid R := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro R _ _ _ hd
    haveI : IsRegularLocalRing R := IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
    haveI : IsDomain R := OMA.H16.isDomain_of_isRegularLocalRing R
    by_cases hm : IsLocalRing.maximalIdeal R = ⊥
    · refine UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one fun p hp _ => ?_
      have hp0 : p = ⊥ := le_bot_iff.mp (hm ▸ IsLocalRing.le_maximalIdeal hp.ne_top)
      rw [hp0]
      exact bot_isPrincipal
    · obtain ⟨x, hx, hx2, hmin⟩ := OMA.H14.exists_good_element R hm
      haveI := (OMA.H13.isRegularLocalRing_quotient hx hx2 hmin).1
      haveI : IsDomain (R ⧸ Ideal.span {x}) := OMA.H16.isDomain_of_isRegularLocalRing _
      have hx0 : x ≠ 0 := fun h => hx2 (h ▸ Ideal.zero_mem _)
      have hxp : Prime x := (Ideal.span_singleton_prime hx0).mp
        ((Ideal.Quotient.isDomain_iff_prime _).mp inferInstance)
      rw [UniqueFactorizationMonoid.iff_localizationAway_of_prime hxp]
      haveI : IsDomain (Localization.Away x) := IsLocalization.Away.isDomain _ hx0
      haveI : IsRegularRing (Localization.Away x) :=
        isRegularRing_of_isLocalization (Submonoid.powers x) _
      refine UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one fun P hP h1 => ?_
      haveI : Module.Projective (Localization.Away x) P :=
        projective_of_height_eq_one
          (fun A _ _ _ hA => ih _ (hd ▸ hA) A rfl) hx (Localization.Away x) P h1
      obtain ⟨n, hn⟩ := exists_ffr_ideal x (Localization.Away x) P
      exact OMA.H17.isPrincipal_of_FFR_h18 P hn

end OMA.H21


namespace OMA.H22

open AlgebraicGeometry

universe u

/-- The stalks of a regular locally Noetherian scheme are regular rings. -/
theorem isRegularRing_stalk {X : Scheme.{u}} [IsLocallyNoetherian X] (hX : RegularScheme X)
    (x : X) : IsRegularRing (X.presheaf.stalk x) := by
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (TopologicalSpace.Opens.mem_top x)
  haveI : IsRegularRing Γ(X, U) := OMA.H4.isRegularRing_of_isAffineOpen hX hU
  letI : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxU⟩ : U)
  haveI : IsLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  exact OMA.H21.isRegularRing_of_isLocalization
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (X.presheaf.stalk x)

/-- The stalks of a regular locally Noetherian scheme are unique factorization domains. -/
theorem ufd_stalk {X : Scheme.{u}} [IsLocallyNoetherian X] (hX : RegularScheme X)
    (x : X) : UniqueFactorizationMonoid (X.presheaf.stalk x) :=
  haveI := isRegularRing_stalk hX x
  OMA.H21.ufd _ (X.presheaf.stalk x) rfl

end OMA.H22


namespace OMA.H23

/-- Ideal of denominators: an element with a denominator outside every maximal ideal is integral. -/
theorem mem_of_forall_maximal {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (z : K)
    (h : ∀ m : Ideal A, m.IsMaximal →
      ∃ a s : A, s ∉ m ∧ z * algebraMap A K s = algebraMap A K a) :
    ∃ a : A, algebraMap A K a = z := by
  let I : Ideal A :=
    { carrier := {s | ∃ a : A, z * algebraMap A K s = algebraMap A K a}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro s t ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by rw [map_add, map_add, mul_add, ha, hb]⟩
      smul_mem' := by
        rintro c s ⟨a, ha⟩
        exact ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, ← ha]; ring⟩ }
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨a, s, hs, hz⟩ := h m hm
    exact hs (hIm ⟨a, hz⟩)
  have h1 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := h1
  exact ⟨a, by rw [← ha, map_one, mul_one]⟩

/-- The local step, for any model `B` of the localization `A_m`. -/
theorem local_step {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] (m : Ideal A) [m.IsPrime]
    (B : Type*) [CommRing B] [Algebra A B] [Algebra B K] [IsScalarTower A B K]
    [IsLocalization.AtPrime B m] [IsDomain B] [UniqueFactorizationMonoid B] (z : K)
    (h : ∀ p : Ideal A, p.IsPrime → p.height = 1 →
      ∃ a s : A, s ∉ p ∧ z * algebraMap A K s = algebraMap A K a) :
    ∃ a s : A, s ∉ m ∧ z * algebraMap A K s = algebraMap A K a := by
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing m.primeCompl B inferInstance
  have : IsFractionRing B K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization m.primeCompl B K
  refine OMA.H15.concrete_of_atPrime m B z (OMA.H15.hartogs z fun P hP hP1 => ?_)
  obtain ⟨a, s, hs, hz⟩ := h (P.under A) (Ideal.IsPrime.under A P)
    ((IsLocalization.height_under m.primeCompl P).trans hP1)
  refine ⟨algebraMap A B a, algebraMap A B s, fun hsP => hs (Ideal.mem_comap.mpr hsP), ?_⟩
  rw [← IsScalarTower.algebraMap_apply A B K, ← IsScalarTower.algebraMap_apply A B K, hz]

/-- Algebraic Hartogs for a locally factorial noetherian domain. -/
theorem hartogs {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (hloc : ∀ (m : Ideal A) [m.IsMaximal], UniqueFactorizationMonoid (Localization.AtPrime m))
    (z : K)
    (h : ∀ p : Ideal A, p.IsPrime → p.height = 1 →
      ∃ a s : A, s ∉ p ∧ z * algebraMap A K s = algebraMap A K a) :
    ∃ a : A, algebraMap A K a = z := by
  refine mem_of_forall_maximal z fun m hm => ?_
  have := hloc m
  have : IsDomain (Localization.AtPrime m) :=
    IsLocalization.isDomain_of_atPrime (Localization.AtPrime m) m
  letI : Algebra (Localization.AtPrime m) K :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime m) K m.primeCompl
      (nonZeroDivisors A) m.primeCompl_le_nonZeroDivisors
  have : IsScalarTower A (Localization.AtPrime m) K :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime m) K
      m.primeCompl (nonZeroDivisors A) m.primeCompl_le_nonZeroDivisors
  exact local_step m (Localization.AtPrime m) z h

end OMA.H23


namespace OMA.H24

/-- A fraction that is locally in `A` on a set containing all primes of height at most one
lies in `A`. (Openness of `U` is not needed; an `Opens` coerces.) -/
theorem section_mem {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A] [Field K] [Algebra A K] [IsFractionRing A K]
    (U : Set (PrimeSpectrum A)) (hU : ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 → p ∈ U)
    (z : K) (hz : ∀ p ∈ U, ∃ a s : A, s ∉ p.asIdeal ∧
      z * algebraMap A K s = algebraMap A K a) :
    ∃ a : A, algebraMap A K a = z :=
  OMA.H15.hartogs z fun p hp hp1 => hz ⟨p, hp⟩ (hU ⟨p, hp⟩ hp1.le)

/-- In dimension at least two, a prime of height at most one is not the maximal ideal. -/
theorem ne_maximalIdeal_of_height_le_one {A : Type*} [CommRing A] [IsLocalRing A]
    (hd : 2 ≤ ringKrullDim A) (p : Ideal A) (hp : p.height ≤ 1) :
    p ≠ IsLocalRing.maximalIdeal A := by
  rintro rfl
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at hd
  have h2 : (2 : ℕ∞) ≤ (IsLocalRing.maximalIdeal A).height := WithBot.coe_le_coe.mp hd
  exact absurd (h2.trans hp) (by norm_num)

/-- Every section of the punctured spectrum lies in `A`. -/
theorem punctured_section_mem {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsLocalRing A] [UniqueFactorizationMonoid A] [Field K] [Algebra A K] [IsFractionRing A K]
    (hd : 2 ≤ ringKrullDim A) (z : K)
    (hz : ∀ p : PrimeSpectrum A, p.asIdeal ≠ IsLocalRing.maximalIdeal A →
      ∃ a s : A, s ∉ p.asIdeal ∧ z * algebraMap A K s = algebraMap A K a) :
    ∃ a : A, algebraMap A K a = z :=
  section_mem {p | p.asIdeal ≠ IsLocalRing.maximalIdeal A}
    (fun p hp => ne_maximalIdeal_of_height_le_one hd p.asIdeal hp) z hz

/-- A surjection from a local ring onto a nonzero ring hits the closed point. -/
theorem exists_comap_eq_maximalIdeal {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [Nontrivial B] (φ : A →+* B) (hφ : Function.Surjective φ) :
    ∃ q : Ideal B, q.IsPrime ∧ q.comap φ = IsLocalRing.maximalIdeal A := by
  obtain ⟨q, hq⟩ := Ideal.exists_maximal B
  have := hq
  exact ⟨q, hq.isPrime, IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective φ hφ)⟩

/-- Non-affineness in ring form: no ring `B` of sections of the punctured spectrum
(an `A`-subalgebra of `K` whose elements are locally in `A` off the closed point)
has all its primes lying over non-maximal primes of `A`. -/
theorem no_affine_punctured {A B K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsLocalRing A] [UniqueFactorizationMonoid A] [Field K] [Algebra A K] [IsFractionRing A K]
    [CommRing B] [Algebra A B] [Algebra B K] [IsScalarTower A B K]
    (hd : 2 ≤ ringKrullDim A) (hinj : Function.Injective (algebraMap B K))
    (hB : ∀ b : B, ∀ p : PrimeSpectrum A, p.asIdeal ≠ IsLocalRing.maximalIdeal A →
      ∃ a s : A, s ∉ p.asIdeal ∧ algebraMap B K b * algebraMap A K s = algebraMap A K a)
    (hq : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap A B) ≠ IsLocalRing.maximalIdeal A) :
    False := by
  have : Nontrivial B := (algebraMap B K).domain_nontrivial
  have hs : Function.Surjective (algebraMap A B) := fun b => by
    obtain ⟨a, ha⟩ := punctured_section_mem hd (algebraMap B K b) (hB b)
    exact ⟨a, hinj (by rw [← ha, ← IsScalarTower.algebraMap_apply A B K])⟩
  obtain ⟨q, hqp, hqm⟩ := exists_comap_eq_maximalIdeal (algebraMap A B) hs
  exact hq q hqp hqm

universe u

open AlgebraicGeometry CategoryTheory

/-- The map from `R` to the sections of `Spec R` over `U`. -/
noncomputable def resHom (R : CommRingCat.{u}) (U : (Spec R).Opens) : R →+* Γ(Spec R, U) :=
  ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op).hom

theorem germ_resHom (R : CommRingCat.{u}) (U : (Spec R).Opens) (x : Spec R) (hx : x ∈ U)
    (r : R) : (Spec R).presheaf.germ U x hx (resHom R U r) = StructureSheaf.toStalk R x r :=
  StructureSheaf.algebraMap_germ_apply U x hx r

theorem specMap_resHom (R : CommRingCat.{u}) (U : (Spec R).Opens) (hU : IsAffineOpen U) :
    Spec.map (CommRingCat.ofHom (resHom R U)) = hU.fromSpec := by
  change Spec.map ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op) = _
  rw [Spec.map_comp, ← hU.fromSpec_toSpecΓ, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

/-- A section over `U` is a fraction near each point of `U`, as an identity of sections. -/
theorem exists_mul_resHom (R : CommRingCat.{u}) [IsDomain R] (U : (Spec R).Opens)
    (t : Γ(Spec R, U)) (x : Spec R) (hx : x ∈ U) :
    ∃ a s : R, s ∉ PrimeSpectrum.asIdeal (R := R) x ∧ t * resHom R U s = resHom R U a := by
  letI : Algebra R ((Spec R).presheaf.stalk x) := (StructureSheaf.toStalk R x).hom.toAlgebra
  have hp : (PrimeSpectrum.asIdeal (R := R) x).IsPrime := PrimeSpectrum.isPrime (R := R) x
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) (PrimeSpectrum.asIdeal (R := R) x) :=
    StructureSheaf.IsLocalization.to_stalk R x
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (PrimeSpectrum.asIdeal (R := R) x).primeCompl
    ((Spec R).presheaf.germ U x hx t)
  refine ⟨a, s, s.2, germ_injective_of_isIntegral (Spec R) x hx ?_⟩
  rw [map_mul, germ_resHom, germ_resHom]
  exact h

/-- Sections over an open set containing the punctured spectrum come from `R`. -/
theorem resHom_surjective (R : CommRingCat.{u}) [IsDomain R] [IsNoetherianRing R]
    [IsLocalRing R] [UniqueFactorizationMonoid R] (hd : 2 ≤ ringKrullDim R)
    (U : (Spec R).Opens) [Nonempty U]
    (hU : ∀ x : Spec R, PrimeSpectrum.asIdeal (R := R) x ≠ IsLocalRing.maximalIdeal R → x ∈ U) :
    Function.Surjective (resHom R U) := by
  intro t
  have hg : ∀ r : R, (Spec R).germToFunctionField U (resHom R U r) =
      algebraMap R (Spec R).functionField r := fun r => germ_resHom R U _ _ r
  obtain ⟨a, ha⟩ := punctured_section_mem (K := (Spec R).functionField) hd
    ((Spec R).germToFunctionField U t) fun p hp => by
      obtain ⟨a, s, hs, h⟩ := exists_mul_resHom R U t p (hU p hp)
      refine ⟨a, s, hs, ?_⟩
      rw [← hg, ← hg, ← map_mul, h]
  exact ⟨a, Scheme.germToFunctionField_injective (Spec R) U ((hg a).trans ha)⟩

/-- The punctured spectrum of a noetherian local UFD of dimension at least two is not affine. -/
theorem not_isAffineOpen_punctured (R : CommRingCat.{u}) [IsDomain R] [IsNoetherianRing R]
    [IsLocalRing R] [UniqueFactorizationMonoid R] (hd : 2 ≤ ringKrullDim R)
    (U : (Spec R).Opens)
    (hU : ∀ x : Spec R, x ∈ U ↔
      PrimeSpectrum.asIdeal (R := R) x ≠ IsLocalRing.maximalIdeal R) :
    ¬ IsAffineOpen U := by
  intro hA
  have hbot : (⊥ : Ideal R) ≠ IsLocalRing.maximalIdeal R :=
    ne_maximalIdeal_of_height_le_one hd ⊥ (by simp)
  have : Nonempty U := ⟨⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R), (hU _).mpr hbot⟩⟩
  have : Nontrivial Γ(Spec R, U) := ((Spec R).germToFunctionField U).hom.domain_nontrivial
  obtain ⟨q, hq, hc⟩ := exists_comap_eq_maximalIdeal (resHom R U)
    (resHom_surjective R hd U fun x hx => (hU x).mpr hx)
  let y : Spec Γ(Spec R, U) := (⟨q, hq⟩ : PrimeSpectrum Γ(Spec R, U))
  have h1 : hA.fromSpec y ∈ Set.range hA.fromSpec := ⟨y, rfl⟩
  rw [hA.range_fromSpec, ← specMap_resHom R U hA] at h1
  exact (hU _).mp h1 hc

end OMA.H24

namespace OMA.H25
open AlgebraicGeometry

universe u

/-- An open which is locally (on a spanning family of basic opens of an affine scheme)
a basic open is affine. -/
theorem isAffineOpen_of_locally_basicOpen {X : Scheme.{u}} [IsAffine X] (U : X.Opens)
    (s : Set Γ(X, ⊤)) (hs : Ideal.span s = ⊤)
    (h : ∀ f ∈ s, ∃ g : Γ(X, X.basicOpen f), U ⊓ X.basicOpen f = X.basicOpen g) :
    IsAffineOpen U := by
  let r : Γ(X, ⊤) ⟶ Γ(X, U) := X.presheaf.map (CategoryTheory.homOfLE le_top).op
  refine isAffineOpen_of_isAffineOpen_basicOpen U (r.hom '' s) ?_ ?_
  · rw [← Ideal.map_span r.hom, hs, Ideal.map_top]
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg⟩ := h f hf
    have e : X.basicOpen (r.hom f) = X.basicOpen g :=
      (X.basicOpen_res f (CategoryTheory.homOfLE le_top).op).trans hg
    rw [e]
    exact ((isAffineOpen_top X).basicOpen f).basicOpen g

/-- Indexed version. -/
theorem isAffineOpen_of_locally_basicOpen' {X : Scheme.{u}} [IsAffine X] (U : X.Opens)
    {ι : Type*} (f : ι → Γ(X, ⊤)) (hf : Ideal.span (Set.range f) = ⊤)
    (h : ∀ i, ∃ g : Γ(X, X.basicOpen (f i)), U ⊓ X.basicOpen (f i) = X.basicOpen g) :
    IsAffineOpen U :=
  isAffineOpen_of_locally_basicOpen U (Set.range f) hf (by rintro _ ⟨i, rfl⟩; exact h i)

end OMA.H25

namespace OMA.H26

universe u

open AlgebraicGeometry

/-- The preimage of `V` in the spectrum of the local ring `A = R_p` consists of the
nonmaximal primes. -/
theorem mem_preimage_iff (R A : CommRingCat.{u}) [Algebra R A] (p : Ideal R) [p.IsPrime]
    [IsLocalization.AtPrime A p] [IsLocalRing A] (V : (Spec R).Opens)
    (hp : ∀ x : Spec R, PrimeSpectrum.asIdeal (R := R) x = p → x ∉ V)
    (hlt : ∀ x : Spec R, PrimeSpectrum.asIdeal (R := R) x < p → x ∈ V) (x : Spec A) :
    x ∈ (Spec.map (CommRingCat.ofHom (algebraMap R A)) ⁻¹ᵁ V) ↔
      PrimeSpectrum.asIdeal (R := A) x ≠ IsLocalRing.maximalIdeal A := by
  let y : Spec R := Spec.map (CommRingCat.ofHom (algebraMap R A)) x
  have hy : PrimeSpectrum.asIdeal (R := R) y =
      (PrimeSpectrum.asIdeal (R := A) x).comap (algebraMap R A) := rfl
  have hmax : (IsLocalRing.maximalIdeal A).comap (algebraMap R A) = p :=
    IsLocalization.AtPrime.under_maximalIdeal A p
  have hx : (PrimeSpectrum.asIdeal (R := A) x).IsPrime := PrimeSpectrum.isPrime (R := A) x
  change y ∈ V ↔ _
  constructor
  · intro h he
    exact hp y (by rw [hy, he, hmax]) h
  · intro hne
    refine hlt y (lt_of_le_of_ne ?_ fun he => hne ?_)
    · rw [hy, ← hmax]
      exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal hx.ne_top)
    · refine le_antisymm (IsLocalRing.le_maximalIdeal hx.ne_top) ?_
      have hm : p.map (algebraMap R A) = IsLocalRing.maximalIdeal A :=
        IsLocalization.AtPrime.map_eq_maximalIdeal p A
      rw [← hm, Ideal.map_le_iff_le_comap, ← hy, he]

/-- Affine-local purity, for any model `A` of the local ring at `p`. -/
theorem height_le_one_of_model (R A : CommRingCat.{u}) [IsDomain R] [IsNoetherianRing R]
    [Algebra R A] (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime A p]
    [UniqueFactorizationMonoid A] (V : (Spec R).Opens) (hV : IsAffineOpen V)
    (hp : ∀ x : Spec R, PrimeSpectrum.asIdeal (R := R) x = p → x ∉ V)
    (hlt : ∀ x : Spec R, PrimeSpectrum.asIdeal (R := R) x < p → x ∈ V) :
    p.height ≤ 1 := by
  by_contra hc
  have h2 : 2 ≤ p.height := by
    have h := Order.add_one_le_of_lt (not_le.mp hc)
    rwa [one_add_one_eq_two] at h
  have : IsLocalRing A := IsLocalization.AtPrime.isLocalRing A p
  have : IsDomain A :=
    IsLocalization.isDomain_of_le_nonZeroDivisors A p.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A inferInstance
  have hd : 2 ≤ ringKrullDim A := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p A]
    exact WithBot.coe_le_coe.mpr h2
  exact OMA.H24.not_isAffineOpen_punctured A hd _ (mem_preimage_iff R A p V hp hlt)
    (hV.preimage (Spec.map (CommRingCat.ofHom (algebraMap R A))))

/-- Affine-local purity: a prime minimal outside an affine open, with factorial local ring,
has height at most one. -/
theorem height_le_one (R : CommRingCat.{u}) [IsDomain R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] [UniqueFactorizationMonoid (Localization.AtPrime p)]
    (V : (Spec R).Opens) (hV : IsAffineOpen V)
    (hp : ∀ x : Spec R, PrimeSpectrum.asIdeal (R := R) x = p → x ∉ V)
    (hlt : ∀ x : Spec R, PrimeSpectrum.asIdeal (R := R) x < p → x ∈ V) :
    p.height ≤ 1 := by
  let A : CommRingCat.{u} := CommRingCat.of (Localization.AtPrime p)
  let : Algebra R A := inferInstanceAs (Algebra R (Localization.AtPrime p))
  have : IsLocalization.AtPrime A p :=
    inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime p) p)
  have : UniqueFactorizationMonoid A :=
    inferInstanceAs (UniqueFactorizationMonoid (Localization.AtPrime p))
  exact height_le_one_of_model R A p V hV hp hlt

theorem ringKrullDim_le_one (R : CommRingCat.{u}) [IsDomain R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] [UniqueFactorizationMonoid (Localization.AtPrime p)]
    (V : (Spec R).Opens) (hV : IsAffineOpen V)
    (hp : ∀ x : Spec R, PrimeSpectrum.asIdeal (R := R) x = p → x ∉ V)
    (hlt : ∀ x : Spec R, PrimeSpectrum.asIdeal (R := R) x < p → x ∈ V) :
    ringKrullDim (Localization.AtPrime p) ≤ 1 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
  exact_mod_cast height_le_one R p V hV hp hlt

end OMA.H26

namespace OMA.H27

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The preimage of `V` in the spectrum of the local ring at `η` is the punctured spectrum. -/
theorem mem_fromSpecStalk_preimage_iff {X : Scheme.{u}} (V : X.Opens) (η : X) (hη : η ∉ V)
    (hgen : ∀ x : X, x ⤳ η → x ≠ η → x ∈ V) (x : Spec (X.presheaf.stalk η)) :
    x ∈ (X.fromSpecStalk η ⁻¹ᵁ V) ↔
      PrimeSpectrum.asIdeal (R := X.presheaf.stalk η) x ≠
        IsLocalRing.maximalIdeal (X.presheaf.stalk η) := by
  have hc : X.fromSpecStalk η (IsLocalRing.closedPoint (X.presheaf.stalk η)) = η :=
    Scheme.fromSpecStalk_closedPoint
  change X.fromSpecStalk η x ∈ V ↔ _
  constructor
  · intro h he
    have hx : x = IsLocalRing.closedPoint (X.presheaf.stalk η) := PrimeSpectrum.ext he
    rw [hx, hc] at h
    exact hη h
  · intro hne
    refine hgen _ ?_ fun he => hne ?_
    · have h : X.fromSpecStalk η x ∈ Set.range (X.fromSpecStalk η) := ⟨x, rfl⟩
      rw [Scheme.range_fromSpecStalk] at h
      exact h
    · have hx : x = IsLocalRing.closedPoint (X.presheaf.stalk η) :=
        (X.fromSpecStalk η).isEmbedding.injective (he.trans hc.symm)
      rw [hx]
      rfl

/-- Purity, when the canonical map from the spectrum of the local ring is affine. -/
theorem ringKrullDim_stalk_le_one_of_isAffineHom {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : RegularScheme X) (V : X.Opens) (hV : IsAffineOpen V) (η : X)
    [IsAffineHom (X.fromSpecStalk η)] (hη : η ∉ V)
    (hgen : ∀ x : X, x ⤳ η → x ≠ η → x ∈ V) :
    ringKrullDim (X.presheaf.stalk η) ≤ 1 := by
  have : IsRegularLocalRing (X.presheaf.stalk η) := hX η
  have : IsDomain (X.presheaf.stalk η) := OMA.H16.isDomain_of_isRegularLocalRing _
  have : UniqueFactorizationMonoid (X.presheaf.stalk η) := OMA.H22.ufd_stalk hX η
  by_contra hc
  refine OMA.H24.not_isAffineOpen_punctured (X.presheaf.stalk η) ?_ _
    (mem_fromSpecStalk_preimage_iff V η hη hgen) (hV.preimage (X.fromSpecStalk η))
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at hc ⊢
  have h1 : 1 < (IsLocalRing.maximalIdeal (X.presheaf.stalk η)).height := by
    by_contra h
    exact hc (WithBot.coe_le_coe.mpr (not_lt.mp h))
  have h2 := Order.add_one_le_of_lt h1
  rw [one_add_one_eq_two] at h2
  exact WithBot.coe_le_coe.mpr h2

/-- Global purity: on a separated regular locally noetherian scheme, a point minimal outside
an affine open has codimension at most one. -/
theorem ringKrullDim_stalk_le_one {X : Scheme.{u}} [IsLocallyNoetherian X] [X.IsSeparated]
    (hX : RegularScheme X) (V : X.Opens) (hV : IsAffineOpen V) (η : X) (hη : η ∉ V)
    (hgen : ∀ x : X, x ⤳ η → x ≠ η → x ∈ V) :
    ringKrullDim (X.presheaf.stalk η) ≤ 1 := by
  have : IsAffineHom (X.fromSpecStalk η ≫ terminal.from X) := inferInstance
  have : IsAffineHom (X.fromSpecStalk η) := IsAffineHom.of_comp _ (terminal.from X)
  exact ringKrullDim_stalk_le_one_of_isAffineHom hX V hV η hη hgen

end OMA.H27

namespace OMA.H28

universe u

open AlgebraicGeometry CategoryTheory

/-- The map from `R` to the sections of `Spec R` over `U`. -/
noncomputable def resHom (R : CommRingCat.{u}) (U : (Spec R).Opens) : R →+* Γ(Spec R, U) :=
  ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op).hom

theorem germ_resHom (R : CommRingCat.{u}) (U : (Spec R).Opens) (x : Spec R) (hx : x ∈ U)
    (r : R) : (Spec R).presheaf.germ U x hx (resHom R U r) = StructureSheaf.toStalk R x r :=
  StructureSheaf.algebraMap_germ_apply U x hx r

/-- A section over `U` is a fraction near each point of `U`, as an identity of sections. -/
theorem exists_mul_resHom (R : CommRingCat.{u}) [IsDomain R] (U : (Spec R).Opens)
    (t : Γ(Spec R, U)) (x : Spec R) (hx : x ∈ U) :
    ∃ a s : R, s ∉ PrimeSpectrum.asIdeal (R := R) x ∧ t * resHom R U s = resHom R U a := by
  letI : Algebra R ((Spec R).presheaf.stalk x) := (StructureSheaf.toStalk R x).hom.toAlgebra
  have hp : (PrimeSpectrum.asIdeal (R := R) x).IsPrime := PrimeSpectrum.isPrime (R := R) x
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) (PrimeSpectrum.asIdeal (R := R) x) :=
    StructureSheaf.IsLocalization.to_stalk R x
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (PrimeSpectrum.asIdeal (R := R) x).primeCompl
    ((Spec R).presheaf.germ U x hx t)
  refine ⟨a, s, s.2, germ_injective_of_isIntegral (Spec R) x hx ?_⟩
  rw [map_mul, germ_resHom, germ_resHom]
  exact h

/-- An open set containing all primes of height at most one is nonempty. -/
theorem nonempty_of_height (R : CommRingCat.{u}) [IsDomain R] (U : (Spec R).Opens)
    (hU : ∀ x : Spec R, (PrimeSpectrum.asIdeal (R := R) x).height ≤ 1 → x ∈ U) : Nonempty U :=
  ⟨⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R), hU _ (by
    change (⊥ : Ideal R).height ≤ 1
    simp)⟩⟩

/-- Sections over an open set containing all primes of height at most one come from `R`. -/
theorem resHom_surjective (R : CommRingCat.{u}) [IsDomain R] [IsNoetherianRing R]
    (hloc : ∀ (m : Ideal R) [m.IsMaximal], UniqueFactorizationMonoid (Localization.AtPrime m))
    (U : (Spec R).Opens)
    (hU : ∀ x : Spec R, (PrimeSpectrum.asIdeal (R := R) x).height ≤ 1 → x ∈ U) :
    Function.Surjective (resHom R U) := by
  intro t
  have := nonempty_of_height R U hU
  have hg : ∀ r : R, (Spec R).germToFunctionField U (resHom R U r) =
      algebraMap R (Spec R).functionField r := fun r => germ_resHom R U _ _ r
  obtain ⟨a, ha⟩ := OMA.H23.hartogs (K := (Spec R).functionField) hloc
    ((Spec R).germToFunctionField U t) fun p hp hp1 => by
      obtain ⟨a, s, hs, h⟩ := exists_mul_resHom R U t (⟨p, hp⟩ : PrimeSpectrum R)
        (hU (⟨p, hp⟩ : PrimeSpectrum R) hp1.le)
      refine ⟨a, s, hs, ?_⟩
      rw [← hg, ← hg, ← map_mul, h]
  exact ⟨a, Scheme.germToFunctionField_injective (Spec R) U ((hg a).trans ha)⟩

/-- Affine scheme Hartogs: restriction of global sections is surjective. -/
theorem restriction_surjective (R : CommRingCat.{u}) [IsDomain R] [IsNoetherianRing R]
    (hloc : ∀ (m : Ideal R) [m.IsMaximal], UniqueFactorizationMonoid (Localization.AtPrime m))
    (U : (Spec R).Opens)
    (hU : ∀ x : Spec R, (PrimeSpectrum.asIdeal (R := R) x).height ≤ 1 → x ∈ U) :
    Function.Surjective ((Spec R).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := fun t => by
  obtain ⟨a, ha⟩ := resHom_surjective R hloc U hU t
  exact ⟨(Scheme.ΓSpecIso R).inv a, ha⟩

/-- Restriction to a nonempty open of the spectrum of a domain is injective. -/
theorem restriction_injective (R : CommRingCat.{u}) [IsDomain R] (U : (Spec R).Opens)
    [hne : Nonempty U] :
    Function.Injective ((Spec R).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  obtain ⟨x, hx⟩ := hne
  intro s t h
  refine germ_injective_of_isIntegral (Spec R) (U := ⊤) x trivial ?_
  have h2 := congrArg ((Spec R).presheaf.germ U x hx) h
  rwa [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at h2

/-- Affine scheme Hartogs: restriction of global sections is bijective. -/
theorem restriction_bijective (R : CommRingCat.{u}) [IsDomain R] [IsNoetherianRing R]
    (hloc : ∀ (m : Ideal R) [m.IsMaximal], UniqueFactorizationMonoid (Localization.AtPrime m))
    (U : (Spec R).Opens)
    (hU : ∀ x : Spec R, (PrimeSpectrum.asIdeal (R := R) x).height ≤ 1 → x ∈ U) :
    Function.Bijective ((Spec R).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) :=
  have := nonempty_of_height R U hU
  ⟨restriction_injective R U, restriction_surjective R hloc U hU⟩

end OMA.H28

namespace OMA.H29

/-- One prime: `f ∈ q` and `s • q ⊆ (f)` for some `s ∉ p`. -/
theorem local_eq_one {A : Type*} [CommRing A] [IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] [IsDomain (Localization.AtPrime p)]
    [UniqueFactorizationMonoid (Localization.AtPrime p)]
    (q : Ideal A) (hq : q.IsPrime) (hqp : q ≤ p) (hq1 : q.height = 1) :
    ∃ f s : A, s ∉ p ∧ f ∈ q ∧ ∀ a ∈ q, s * a ∈ Ideal.span {f} := by
  have hd : Disjoint (p.primeCompl : Set A) (q : Set A) :=
    Set.disjoint_left.mpr fun a ha hq => ha (hqp hq)
  have hJp : (q.map (algebraMap A (Localization.AtPrime p))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl _ q hq hd
  have hJ1 : (q.map (algebraMap A (Localization.AtPrime p))).height = 1 := by
    rw [IsLocalization.height_map_of_disjoint p.primeCompl q hd, hq1]
  have hu := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl
    (Localization.AtPrime p) hq hd
  obtain ⟨⟨x, hx⟩⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hJ1
  obtain ⟨⟨f, u⟩, hf⟩ := IsLocalization.surj p.primeCompl x
  have hfq : f ∈ q := by
    rw [← hu]
    change algebraMap A (Localization.AtPrime p) f ∈ q.map _
    rw [← hf, hx]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x)
  have key : ∀ a : A, ∃ t : A, t ∉ p ∧ (a ∈ q → t * a ∈ Ideal.span {f}) := by
    intro a
    by_cases ha : a ∈ q
    · have h1 : algebraMap A (Localization.AtPrime p) a ∈ Ideal.span {x} := by
        have h2 := Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime p)) ha
        rw [hx] at h2
        exact h2
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h1
      obtain ⟨⟨b, v⟩, hb⟩ := IsLocalization.surj p.primeCompl y
      have h3 : algebraMap A (Localization.AtPrime p) (a * u * v)
          = algebraMap A (Localization.AtPrime p) (b * f) := by
        simp only [map_mul]
        rw [← hy, ← hf, ← hb]
        ring
      obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := p.primeCompl) h3
      refine ⟨c * u * v, (c * u * v).2, fun _ => ?_⟩
      refine Ideal.mem_span_singleton'.mpr ⟨c * b, ?_⟩
      linear_combination -hc
    · exact ⟨1, fun h => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one p).mpr h),
        fun h => absurd h ha⟩
  choose t ht1 ht2 using key
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian q
  refine ⟨f, ∏ a ∈ S, t a, ?_, hfq, ?_⟩
  · intro h
    obtain ⟨a, -, ha⟩ := (Ideal.IsPrime.prod_mem_iff (p := p)).mp h
    exact ht1 a ha
  · have hle : q ≤ Submodule.comap (LinearMap.mulLeft A (∏ a ∈ S, t a)) (Ideal.span {f}) := by
      conv_lhs => rw [← hS]
      refine Submodule.span_le.mpr fun a ha => ?_
      change (∏ a ∈ S, t a) * a ∈ Ideal.span {f}
      have haq : a ∈ q := by
        rw [← hS]
        exact Submodule.subset_span ha
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem t (Finset.mem_coe.mp ha)
      rw [hd, mul_comm (t a) d, mul_assoc]
      exact Ideal.mul_mem_left _ _ (ht2 a haq)
    exact fun a ha => hle ha

/-- Full neighbourhood version: on all of `D(s)`, the zero set of `f` is the union of `V(q i)`. -/
theorem local_eq_nhds {A ι : Type*} [CommRing A] [IsNoetherianRing A] [Fintype ι]
    (p : Ideal A) [p.IsPrime] [IsDomain (Localization.AtPrime p)]
    [UniqueFactorizationMonoid (Localization.AtPrime p)]
    (q : ι → Ideal A) (hq : ∀ i, (q i).IsPrime) (hqp : ∀ i, q i ≤ p)
    (hq1 : ∀ i, (q i).height = 1) :
    ∃ f s : A, s ∉ p ∧ ∀ P : Ideal A, P.IsPrime → s ∉ P → (f ∈ P ↔ ∃ i, q i ≤ P) := by
  choose f s hs hf hsf using fun i => local_eq_one p (q i) (hq i) (hqp i) (hq1 i)
  refine ⟨∏ i, f i, ∏ i, s i, ?_, ?_⟩
  · intro h
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (p := p)).mp h
    exact hs i hi
  · intro P hP hsP
    constructor
    · intro h
      obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (p := P)).mp h
      refine ⟨i, fun a ha => ?_⟩
      have h1 : s i * a ∈ P :=
        (Ideal.span_singleton_le_iff_mem P).mpr hi (hsf i a ha)
      refine (hP.mem_or_mem h1).resolve_left fun h2 => hsP ?_
      exact (Ideal.IsPrime.prod_mem_iff (p := P)).mpr ⟨i, Finset.mem_univ i, h2⟩
    · rintro ⟨i, hi⟩
      exact (Ideal.IsPrime.prod_mem_iff (p := P)).mpr ⟨i, Finset.mem_univ i, hi (hf i)⟩

/-- The requested statement. -/
theorem local_eq {A ι : Type*} [CommRing A] [IsNoetherianRing A] [Fintype ι]
    (p : Ideal A) [p.IsPrime] [IsDomain (Localization.AtPrime p)]
    [UniqueFactorizationMonoid (Localization.AtPrime p)]
    (q : ι → Ideal A) (hq : ∀ i, (q i).IsPrime) (hqp : ∀ i, q i ≤ p)
    (hq1 : ∀ i, (q i).height = 1) :
    ∃ f : A, ∃ s : A, s ∉ p ∧ ∀ P : Ideal A, P.IsPrime → P ≤ p → s ∉ P →
      (f ∈ P ↔ ∃ i, q i ≤ P) := by
  obtain ⟨f, s, hs, h⟩ := local_eq_nhds p q hq hqp hq1
  exact ⟨f, s, hs, fun P hP _ hsP => h P hP hsP⟩

/-- Finite-set-of-primes version, on all of `D(s)`. -/
theorem local_eq_nhds_set {A : Type*} [CommRing A] [IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] [IsDomain (Localization.AtPrime p)]
    [UniqueFactorizationMonoid (Localization.AtPrime p)]
    (Q : Set (Ideal A)) (hQ : Q.Finite)
    (h : ∀ q ∈ Q, q.IsPrime ∧ q ≤ p ∧ q.height = 1) :
    ∃ f s : A, s ∉ p ∧ ∀ P : Ideal A, P.IsPrime → s ∉ P → (f ∈ P ↔ ∃ q ∈ Q, q ≤ P) := by
  have := hQ.fintype
  obtain ⟨f, s, hs, H⟩ := local_eq_nhds p (fun q : Q => (q : Ideal A))
    (fun q => (h q q.2).1) (fun q => (h q q.2).2.1) (fun q => (h q q.2).2.2)
  exact ⟨f, s, hs, fun P hP hsP => by simpa using H P hP hsP⟩

end OMA.H29

namespace OMA.H30

/-- Ideal version: near `p`, `V(I)` is cut out by one equation as soon as every minimal prime
of `I` contained in `p` has height one. -/
theorem zeroLocus_local_eq {A : Type*} [CommRing A] [IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] [IsDomain (Localization.AtPrime p)]
    [UniqueFactorizationMonoid (Localization.AtPrime p)]
    (I : Ideal A) (h1 : ∀ q ∈ I.minimalPrimes, q ≤ p → q.height = 1) :
    ∃ f s : A, s ∉ p ∧ ∀ P : Ideal A, P.IsPrime → s ∉ P → (I ≤ P ↔ f ∈ P) := by
  have hfin : I.minimalPrimes.Finite := I.finite_minimalPrimes_of_isNoetherianRing
  obtain ⟨f, s, hs, H⟩ := OMA.H29.local_eq_nhds_set p {q | q ∈ I.minimalPrimes ∧ q ≤ p}
    (hfin.subset fun q hq => hq.1) (fun q hq => ⟨hq.1.1.1, hq.2, h1 q hq.1 hq.2⟩)
  have key : ∀ r : Ideal A, ∃ t : A, t ∉ p ∧ (¬ r ≤ p → t ∈ r) := by
    intro r
    by_cases hr : r ≤ p
    · exact ⟨1, fun h => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one p).mpr h),
        fun h => absurd hr h⟩
    · obtain ⟨t, htr, htp⟩ := Set.not_subset.mp hr
      exact ⟨t, htp, fun _ => htr⟩
  choose t ht1 ht2 using key
  refine ⟨f, s * ∏ r ∈ hfin.toFinset, t r, ?_, ?_⟩
  · intro h
    rcases Ideal.IsPrime.mem_or_mem ‹p.IsPrime› h with h | h
    · exact hs h
    · obtain ⟨r, -, hr⟩ := (Ideal.IsPrime.prod_mem_iff (p := p)).mp h
      exact ht1 r hr
  · intro P hP hsP
    rw [H P hP fun h => hsP (Ideal.mul_mem_right _ _ h)]
    constructor
    · intro hIP
      obtain ⟨q, hq, hqP⟩ := Ideal.exists_minimalPrimes_le hIP
      refine ⟨q, ⟨hq, ?_⟩, hqP⟩
      by_contra hqp
      exact hsP (Ideal.mul_mem_left _ _ ((Ideal.IsPrime.prod_mem_iff (p := P)).mpr
        ⟨q, hfin.mem_toFinset.mpr hq, hqP (ht2 q hqp)⟩))
    · rintro ⟨q, hq, hqP⟩
      exact hq.1.1.2.trans hqP

/-- Closed-set version: if every minimal point of `Z` generizing `p` has height one, then `Z`
is the zero locus of one element on some `D(s)` containing `p`. -/
theorem closed_local_eq {A : Type*} [CommRing A] [IsNoetherianRing A]
    (p : PrimeSpectrum A) [IsDomain (Localization.AtPrime p.asIdeal)]
    [UniqueFactorizationMonoid (Localization.AtPrime p.asIdeal)]
    (Z : Set (PrimeSpectrum A)) (hZ : IsClosed Z)
    (h1 : ∀ q ∈ Z, (∀ r ∈ Z, r.asIdeal ≤ q.asIdeal → r = q) → q.asIdeal ≤ p.asIdeal →
      q.asIdeal.height = 1) :
    ∃ f s : A, s ∉ p.asIdeal ∧ ∀ P : PrimeSpectrum A, s ∉ P.asIdeal →
      (P ∈ Z ↔ f ∈ P.asIdeal) := by
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
  obtain ⟨f, s, hs, H⟩ := zeroLocus_local_eq p.asIdeal I (fun q hq hqp =>
    h1 ⟨q, hq.1.1⟩ hq.1.2 (fun r hr hrq =>
      PrimeSpectrum.ext (le_antisymm hrq (hq.2 ⟨r.isPrime, hr⟩ hrq))) hqp)
  exact ⟨f, s, hs, fun P hsP => H P.asIdeal P.isPrime hsP⟩

end OMA.H30



namespace OMA.H31

universe u

open AlgebraicGeometry CategoryTheory

/-- The point of the affine open given by a prime has that prime. -/
theorem primeIdealOf_fromSpec {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W)
    (y : Spec Γ(X, W)) (hy : hW.fromSpec y ∈ W) :
    hW.primeIdealOf ⟨hW.fromSpec y, hy⟩ = y :=
  hW.fromSpec.isOpenEmbedding.injective (hW.fromSpec_primeIdealOf ⟨hW.fromSpec y, hy⟩)

/-- The preimage of `U` in the spectrum contains every prime of height at most one. -/
theorem mem_preimage_of_height {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W)
    (U : X.Opens)
    (hU : ∀ (x : X) (hx : x ∈ W), (hW.primeIdealOf ⟨x, hx⟩).asIdeal.height ≤ 1 → x ∈ U)
    (y : Spec Γ(X, W)) (h : (PrimeSpectrum.asIdeal (R := Γ(X, W)) y).height ≤ 1) :
    y ∈ hW.fromSpec ⁻¹ᵁ U := by
  have hy : hW.fromSpec y ∈ W := by
    have h1 : y ∈ hW.fromSpec ⁻¹ᵁ W := by
      rw [hW.fromSpec_preimage_self]
      trivial
    exact h1
  refine hU (hW.fromSpec y) hy ?_
  rw [primeIdealOf_fromSpec hW y hy]
  exact h

/-- `OMA.H28.restriction_bijective` from any open set equal to the whole spectrum. -/
theorem restriction_bijective_of_eq_top (R : CommRingCat.{u}) [IsDomain R] [IsNoetherianRing R]
    (hloc : ∀ (m : Ideal R) [m.IsMaximal], UniqueFactorizationMonoid (Localization.AtPrime m))
    (U V : (Spec R).Opens) (hV : V = ⊤) (i : U ⟶ V)
    (hU : ∀ x : Spec R, (PrimeSpectrum.asIdeal (R := R) x).height ≤ 1 → x ∈ U) :
    Function.Bijective ((Spec R).presheaf.map i.op) := by
  subst hV
  exact OMA.H28.restriction_bijective R hloc U hU

/-- Hartogs on an affine open of a scheme: restriction to an open subset containing all points of
height at most one is bijective. -/
theorem restriction_bijective {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W)
    [IsDomain Γ(X, W)] [IsNoetherianRing Γ(X, W)]
    (hloc : ∀ (m : Ideal Γ(X, W)) [m.IsMaximal],
      UniqueFactorizationMonoid (Localization.AtPrime m))
    (U : X.Opens) (hUW : U ≤ W)
    (hU : ∀ (x : X) (hx : x ∈ W), (hW.primeIdealOf ⟨x, hx⟩).asIdeal.height ≤ 1 → x ∈ U) :
    Function.Bijective (X.presheaf.map (homOfLE hUW).op) := by
  have hisoU : IsIso (hW.fromSpec.app U) :=
    hW.fromSpec.isIso_app U (hUW.trans hW.opensRange_fromSpec.ge)
  have hisoW : IsIso (hW.fromSpec.app W) :=
    hW.fromSpec.isIso_app W hW.opensRange_fromSpec.ge
  have h1 := restriction_bijective_of_eq_top Γ(X, W) hloc (hW.fromSpec ⁻¹ᵁ U)
    (hW.fromSpec ⁻¹ᵁ W) hW.fromSpec_preimage_self
    ((TopologicalSpace.Opens.map hW.fromSpec.base).map (homOfLE hUW))
    (mem_preimage_of_height hW U hU)
  have h2 : Function.Bijective (X.presheaf.map (homOfLE hUW).op ≫ hW.fromSpec.app U) := by
    rw [hW.fromSpec.naturality (homOfLE hUW).op]
    exact h1.comp (ConcreteCategory.bijective_of_isIso (hW.fromSpec.app W))
  exact (Function.Bijective.of_comp_iff'
    (ConcreteCategory.bijective_of_isIso (hW.fromSpec.app U)) _).mp h2

end OMA.H31


namespace OMA.H32

open AlgebraicGeometry

universe u

/-- The kernel of `R → R_p` is the unique minimal prime below `p` when `R_p` is a domain. -/
theorem ker_spec {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    [IsDomain (Localization.AtPrime p)] :
    ∃ K : Ideal R, K.IsPrime ∧ K ≤ p ∧ (∀ q : Ideal R, q.IsPrime → q ≤ p → K ≤ q) ∧
      ∀ x ∈ K, ∃ s, s ∉ p ∧ s * x = 0 := by
  have key : ∀ x ∈ RingHom.ker (algebraMap R (Localization.AtPrime p)),
      ∃ s, s ∉ p ∧ s * x = 0 := by
    intro x hx
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl
      (Localization.AtPrime p) x).mp ((RingHom.mem_ker).mp hx)
    exact ⟨m, m.2, hm⟩
  have low : ∀ q : Ideal R, q.IsPrime → q ≤ p →
      RingHom.ker (algebraMap R (Localization.AtPrime p)) ≤ q := by
    intro q hq hqp x hx
    obtain ⟨s, hs, h0⟩ := key x hx
    exact (hq.mem_or_mem (h0 ▸ q.zero_mem : s * x ∈ q)).resolve_left fun h => hs (hqp h)
  exact ⟨_, RingHom.ker_isPrime _, low p inferInstance le_rfl, low, key⟩

theorem existsUnique_minimalPrimes_le {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    [IsDomain (Localization.AtPrime p)] : ∃! q, q ∈ minimalPrimes R ∧ q ≤ p := by
  obtain ⟨K, hK, hKp, low, -⟩ := ker_spec p
  refine ⟨K, ⟨⟨⟨hK, bot_le⟩, fun q hq hqK => low q hq.1 (hqK.trans hKp)⟩, hKp⟩, ?_⟩
  rintro q ⟨hq, hqp⟩
  have h := low q hq.1.1 hqp
  exact le_antisymm (hq.2 ⟨hK, bot_le⟩ h) h

/-- A noetherian ring whose localization at `p` is a domain is a domain on some `D(s) ∋ p`. -/
theorem exists_away_isDomain {R : Type u} [CommRing R] [IsNoetherianRing R] (p : Ideal R)
    [p.IsPrime] [IsDomain (Localization.AtPrime p)] :
    ∃ s, s ∉ p ∧ ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away s S],
      IsDomain S := by
  obtain ⟨K, hK, hKp, -, key⟩ := ker_spec p
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian K
  choose! g hg h0 using key
  have hTK : ∀ x ∈ T, x ∈ K := fun x hx => hT ▸ Submodule.subset_span hx
  have hs : ∏ x ∈ T, g x ∉ p := fun h => by
    obtain ⟨x, hx, hxp⟩ := (Ideal.IsPrime.prod_mem_iff).mp h
    exact hg x (hTK x hx) hxp
  have hsK : K ≤ LinearMap.ker (LinearMap.mulLeft R (∏ x ∈ T, g x)) := by
    rw [← hT, Submodule.span_le]
    intro x hx
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem g (Finset.mem_coe.mp hx)
    change (∏ x ∈ T, g x) * x = 0
    rw [hc, mul_right_comm, h0 x (hTK x hx), zero_mul]
  generalize ∏ x ∈ T, g x = s at hs hsK
  refine ⟨s, hs, fun S _ _ _ => ?_⟩
  have hsK' : ∀ n : ℕ, s ^ n ∉ K := fun n h => hs (hKp (hK.mem_of_pow_mem n h))
  have van : ∀ r : R, algebraMap R S r = 0 ↔ r ∈ K := by
    intro r
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers s) S r]
    constructor
    · rintro ⟨⟨_, n, rfl⟩, hn⟩
      exact (hK.mem_or_mem (hn ▸ K.zero_mem : s ^ n * r ∈ K)).resolve_left (hsK' n)
    · exact fun hr => ⟨⟨s, Submonoid.mem_powers s⟩, hsK hr⟩
  have zero_of : ∀ (a : S) (r : R) (m : Submonoid.powers s),
      a * algebraMap R S m = algebraMap R S r → r ∈ K → a = 0 := by
    intro a r m h hr
    rw [(van r).mpr hr] at h
    exact ((IsLocalization.map_units S m).mul_left_eq_zero).mp h
  have : Nontrivial S := by
    refine ⟨⟨1, 0, fun h => hsK' 0 ?_⟩⟩
    rw [pow_zero, ← van, map_one, h]
  have : NoZeroDivisors S := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨⟨a', m⟩, ha⟩ := IsLocalization.surj (Submonoid.powers s) a
    obtain ⟨⟨b', n⟩, hb⟩ := IsLocalization.surj (Submonoid.powers s) b
    have h : a' * b' ∈ K := by
      rw [← van, map_mul, ← ha, ← hb, mul_mul_mul_comm, hab, zero_mul]
    exact (hK.mem_or_mem h).imp (zero_of a a' m ha) (zero_of b b' n hb)
  exact NoZeroDivisors.to_isDomain S

/-- (1) A regular scheme is reduced. -/
theorem isReduced_of_regularScheme {X : Scheme.{u}} (hX : RegularScheme X) :
    AlgebraicGeometry.IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    have : IsRegularLocalRing (X.presheaf.stalk x) := hX x
    have := OMA.H16.isDomain_of_isRegularLocalRing (X.presheaf.stalk x)
    infer_instance
  exact isReduced_of_isReduced_stalk X

/-- (2a) Localizations of affine sections at primes are domains. -/
theorem isDomain_localization {X : Scheme.{u}} (hX : RegularScheme X) {W : X.Opens}
    (hW : IsAffineOpen W) (p : Ideal Γ(X, W)) [hp : p.IsPrime] :
    IsDomain (Localization.AtPrime p) :=
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    OMA.H4.isRegularLocalRing_of_isAffineOpen hX hW ⟨p, hp⟩
  OMA.H16.isDomain_of_isRegularLocalRing _

/-- (2b) Each prime of `Γ(X, W)` contains a unique minimal prime. -/
theorem existsUnique_minimalPrime {X : Scheme.{u}} (hX : RegularScheme X) {W : X.Opens}
    (hW : IsAffineOpen W) :
    ∀ p : Ideal Γ(X, W), p.IsPrime → ∃! q, q ∈ minimalPrimes Γ(X, W) ∧ q ≤ p := fun p _ =>
  have := isDomain_localization hX hW p
  existsUnique_minimalPrimes_le p

/-- (3) Every point has an affine open neighbourhood, inside any given open, whose ring of
sections is a domain. -/
theorem exists_affineOpen_isDomain {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : RegularScheme X) (x : X) (V : X.Opens) (hxV : x ∈ V) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ V ∧ IsDomain Γ(X, W) := by
  obtain ⟨U, hU, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  obtain ⟨U, hU, rfl⟩ := hU
  have hU : IsAffineOpen U := hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := isDomain_localization hX hU (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  obtain ⟨s, hs, H⟩ := exists_away_isDomain (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  have := hU.isLocalization_basicOpen s
  refine ⟨X.basicOpen s, hU.basicOpen s, ?_, (X.basicOpen_le s).trans hUV, H _⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxU⟩ : U)
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  rw [X.mem_basicOpen s x hxU]
  exact IsLocalization.map_units (M := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
    (X.presheaf.stalk x) ⟨s, hs⟩

end OMA.H32

namespace OMA.H33

universe u

open AlgebraicGeometry

/-- Membership in a basic open of `Spec R`, for a global section coming from `R`. -/
theorem mem_basicOpen_inv (R : CommRingCat.{u}) (f : R) (x : PrimeSpectrum R) :
    (x : Spec R) ∈ (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv.hom f) ↔ f ∉ x.asIdeal :=
  (SetLike.ext_iff.mp (basicOpen_eq_of_affine f) x).trans (PrimeSpectrum.mem_basicOpen f x)

/-- An open of `Spec R` whose complement is locally cut out by one element is affine. -/
theorem isAffineOpen_of_local_eq (R : CommRingCat.{u}) (U : (Spec R).Opens)
    (H : ∀ p : PrimeSpectrum R, ∃ f s : R, s ∉ p.asIdeal ∧ ∀ P : PrimeSpectrum R,
      s ∉ P.asIdeal → ((P : Spec R) ∉ U ↔ f ∈ P.asIdeal)) :
    IsAffineOpen U := by
  choose f s hs H using H
  have hspan : Ideal.span (Set.range s) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hs ⟨M, hM.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  refine OMA.H25.isAffineOpen_of_locally_basicOpen U
    ((Scheme.ΓSpecIso R).inv.hom '' Set.range s) ?_ ?_
  · rw [← Ideal.map_span, hspan, Ideal.map_top]
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    refine ⟨(Spec R).presheaf.map (CategoryTheory.homOfLE le_top).op
      ((Scheme.ΓSpecIso R).inv.hom (f p)), ?_⟩
    refine Eq.trans ?_ ((Spec R).basicOpen_res _ _).symm
    refine SetLike.ext fun x => ?_
    have h1 := mem_basicOpen_inv R (s p) x
    have h2 := mem_basicOpen_inv R (f p) x
    constructor
    · rintro ⟨hU, hx⟩
      exact ⟨hx, h2.mpr fun hf => (H p x (h1.mp hx)).mpr hf hU⟩
    · rintro ⟨hx, hf⟩
      exact ⟨by_contra fun hU => h2.mp hf ((H p x (h1.mp hx)).mp hU), hx⟩

/-- If all local rings of the noetherian ring `R` are factorial domains, an open of `Spec R`
whose complement has only minimal points of height one is affine. -/
theorem isAffineOpen_of_height_one (R : CommRingCat.{u}) [IsNoetherianRing R]
    (hdom : ∀ (p : Ideal R) [p.IsPrime], IsDomain (Localization.AtPrime p))
    (hufd : ∀ (p : Ideal R) [p.IsPrime], UniqueFactorizationMonoid (Localization.AtPrime p))
    (U : (Spec R).Opens)
    (h1 : ∀ q : PrimeSpectrum R, (q : Spec R) ∉ U →
      (∀ r : PrimeSpectrum R, (r : Spec R) ∉ U → r.asIdeal ≤ q.asIdeal → r = q) →
      q.asIdeal.height = 1) :
    IsAffineOpen U := by
  refine isAffineOpen_of_local_eq R U fun p => ?_
  haveI := hdom p.asIdeal
  haveI := hufd p.asIdeal
  exact OMA.H30.closed_local_eq p {x : PrimeSpectrum R | (x : Spec R) ∉ U}
    U.isOpen.isClosed_compl (fun q hq hmin _ => h1 q hq hmin)

end OMA.H33


universe u

open AlgebraicGeometry CategoryTheory

namespace OMA.H34

/-- An affine open contained in an affine open with the same sections is equal to it. -/
theorem affineOpen_eq_of_isIso {X : Scheme.{u}} {A B : X.Opens}
    (hA : IsAffineOpen A) (hB : IsAffineOpen B) (h : A ≤ B)
    (hi : IsIso (X.presheaf.map (homOfLE h).op)) : A = B := by
  have e := hB.map_fromSpec hA (homOfLE h).op
  haveI := hi
  refine le_antisymm h fun x hx => ?_
  have hx' : x ∈ Set.range hB.fromSpec := by
    rw [hB.range_fromSpec]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  obtain ⟨z, rfl⟩ := (Spec.map (X.presheaf.map (homOfLE h).op)).surjective y
  have hz : hA.fromSpec z ∈ (A : Set X) := by
    rw [← hA.range_fromSpec]
    exact ⟨z, rfl⟩
  rw [← e] at hz
  simpa using hz

theorem affineOpen_eq_of_bijective {X : Scheme.{u}} {A B : X.Opens}
    (hA : IsAffineOpen A) (hB : IsAffineOpen B) (h : A ≤ B)
    (hb : Function.Bijective (X.presheaf.map (homOfLE h).op)) : A = B :=
  affineOpen_eq_of_isIso hA hB h
    ((ConcreteCategory.isIso_iff_bijective (X.presheaf.map (homOfLE h).op)).mpr hb)

end OMA.H34


namespace OMA.H35

open AlgebraicGeometry CategoryTheory


/-- Core form, one prime element at a time (no noetherian hypothesis). -/
theorem mem_of_forall_prime {A K : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Field K] [Algebra A K] [IsFractionRing A K] (z : K)
    (h : ∀ q : A, Prime q → ∃ a s : A, ¬ q ∣ s ∧ z * algebraMap A K s = algebraMap A K a) :
    ∃ a : A, algebraMap A K a = z := by
  by_cases hu : IsUnit (IsFractionRing.den A z : A)
  · exact IsFractionRing.isInteger_of_isUnit_den hu
  exfalso
  have hd0 : (IsFractionRing.den A z : A) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  obtain ⟨q, hqi, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
  have hq : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi
  obtain ⟨a, s, hs, hz⟩ := h q hq
  have hnd : z * algebraMap A K (IsFractionRing.den A z) =
      algebraMap A K (IsFractionRing.num A z) :=
    IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl
  have key : IsFractionRing.num A z * s = a * (IsFractionRing.den A z : A) := by
    apply IsFractionRing.injective A K
    rw [map_mul, map_mul, ← hnd, ← hz]
    ring
  have hdvd : q ∣ IsFractionRing.num A z * s := key ▸ hqd.mul_left a
  exact hqi.not_isUnit
    (IsFractionRing.num_den_reduced A z ((hq.dvd_or_dvd hdvd).resolve_right hs) hqd)

/-- Algebraic Hartogs for a noetherian UFD. -/
theorem hartogs_ufd {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A] [Field K] [Algebra A K] [IsFractionRing A K] (z : K)
    (h : ∀ p : Ideal A, p.IsPrime → p.height = 1 →
      ∃ a s : A, s ∉ p ∧ z * algebraMap A K s = algebraMap A K a) :
    ∃ a : A, algebraMap A K a = z := by
  refine mem_of_forall_prime z fun q hq => ?_
  obtain ⟨a, s, hs, hz⟩ := h (Ideal.span {q})
    ((Ideal.span_singleton_prime hq.ne_zero).mpr hq)
    (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hq.ne_zero) hq.not_isUnit)
  exact ⟨a, s, fun hd => hs (Ideal.mem_span_singleton.mpr hd), hz⟩

/-- Bridge: membership in the image of any model `B` of `A_p` gives the concrete form. -/
theorem concrete_of_atPrime {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    (p : Ideal A) [p.IsPrime] (B : Type*) [CommRing B] [Algebra A B] [Algebra B K]
    [IsScalarTower A B K] [IsLocalization.AtPrime B p] (z : K)
    (hz : ∃ b : B, algebraMap B K b = z) :
    ∃ a s : A, s ∉ p ∧ z * algebraMap A K s = algebraMap A K a := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.primeCompl b
  refine ⟨a, s, s.2, ?_⟩
  rw [IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A B K, ← map_mul, hs]

/-- Ideal of denominators: an element with a denominator outside every maximal ideal is integral. -/
theorem mem_of_forall_maximal {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (z : K)
    (h : ∀ m : Ideal A, m.IsMaximal →
      ∃ a s : A, s ∉ m ∧ z * algebraMap A K s = algebraMap A K a) :
    ∃ a : A, algebraMap A K a = z := by
  let I : Ideal A :=
    { carrier := {s | ∃ a : A, z * algebraMap A K s = algebraMap A K a}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro s t ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by rw [map_add, map_add, mul_add, ha, hb]⟩
      smul_mem' := by
        rintro c s ⟨a, ha⟩
        exact ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, ← ha]; ring⟩ }
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨a, s, hs, hz⟩ := h m hm
    exact hs (hIm ⟨a, hz⟩)
  have h1 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := h1
  exact ⟨a, by rw [← ha, map_one, mul_one]⟩

/-- The local step, for any model `B` of the localization `A_m`. -/
theorem local_step {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] (m : Ideal A) [m.IsPrime]
    (B : Type*) [CommRing B] [Algebra A B] [Algebra B K] [IsScalarTower A B K]
    [IsLocalization.AtPrime B m] [IsDomain B] [UniqueFactorizationMonoid B] (z : K)
    (h : ∀ p : Ideal A, p.IsPrime → p.height = 1 →
      ∃ a s : A, s ∉ p ∧ z * algebraMap A K s = algebraMap A K a) :
    ∃ a s : A, s ∉ m ∧ z * algebraMap A K s = algebraMap A K a := by
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing m.primeCompl B inferInstance
  have : IsFractionRing B K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization m.primeCompl B K
  refine concrete_of_atPrime m B z (hartogs_ufd z fun P hP hP1 => ?_)
  obtain ⟨a, s, hs, hz⟩ := h (P.under A) (Ideal.IsPrime.under A P)
    ((IsLocalization.height_under m.primeCompl P).trans hP1)
  refine ⟨algebraMap A B a, algebraMap A B s, fun hsP => hs (Ideal.mem_comap.mpr hsP), ?_⟩
  rw [← IsScalarTower.algebraMap_apply A B K, ← IsScalarTower.algebraMap_apply A B K, hz]

/-- A one-dimensional noetherian local factorial domain is a discrete valuation ring. -/
theorem isDVR {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] (h : ringKrullDim R = 1) : IsDiscreteValuationRing R := by
  have hle : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by simp [h])
  have hnf : ¬ IsField R := fun hF => by
    have h0 := ringKrullDim_eq_zero_of_isField hF
    rw [h] at h0
    exact one_ne_zero h0
  have hm : IsLocalRing.maximalIdeal R ≠ ⊥ :=
    fun hb => hnf (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hb)
  obtain ⟨x, hx, hxp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot
    (inferInstance : (IsLocalRing.maximalIdeal R).IsPrime) hm
  have hmax : (Ideal.span {x}).IsMaximal :=
    Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hle _
      (fun hb => hxp.ne_zero (Ideal.span_singleton_eq_bot.mp hb))
      ((Ideal.span_singleton_prime hxp.ne_zero).mpr hxp)
  have hpr : (IsLocalRing.maximalIdeal R).IsPrincipal :=
    ⟨⟨x, (IsLocalRing.eq_maximalIdeal hmax).symm⟩⟩
  exact ((IsDiscreteValuationRing.TFAE R hnf).out 4 0).mp hpr

/-- No pole at a codimension one point: the function lies in the stalk. -/
theorem mem_stalk {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (z : X)
    (hz : Order.coheight z = 1) (hufd : UniqueFactorizationMonoid (X.presheaf.stalk z))
    (f : X.functionField) (h : 0 ≤ Scheme.ord f z) :
    ∃ b : X.presheaf.stalk z, algebraMap (X.presheaf.stalk z) X.functionField b = f := by
  by_cases hf0 : f = 0
  · exact ⟨0, by rw [map_zero, hf0]⟩
  have hD : IsDiscreteValuationRing (X.presheaf.stalk z) :=
    isDVR (by rw [ringKrullDim_stalk_eq_coheight, hz]; rfl)
  have h1 := (Scheme.le_ord_iff hz hf0).mp h
  have h2 : (1 : WithZero (Multiplicative ℤ)) ≤ Ring.ordFrac (X.presheaf.stalk z) f := h1
  rw [Ring.ordFrac_eq_valuation_inv] at h2
  exact IsDiscreteValuationRing.exists_lift_of_le_one
    ((one_le_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf0))).mp h2)

/-- Every prime of the coordinate ring is the prime of a point of the affine open. -/
theorem exists_point {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W)
    (P : Ideal Γ(X, W)) (hP : P.IsPrime) : ∃ x : W, (hW.primeIdealOf x).asIdeal = P := by
  let y : Spec Γ(X, W) := (⟨P, hP⟩ : PrimeSpectrum Γ(X, W))
  have hy : hW.fromSpec y ∈ W := by
    have h1 : y ∈ hW.fromSpec ⁻¹ᵁ W := by
      rw [hW.fromSpec_preimage_self]
      trivial
    exact h1
  have h2 : hW.primeIdealOf ⟨hW.fromSpec y, hy⟩ = y :=
    hW.fromSpec.isOpenEmbedding.injective (hW.fromSpec_primeIdealOf ⟨hW.fromSpec y, hy⟩)
  exact ⟨⟨hW.fromSpec y, hy⟩, congrArg PrimeSpectrum.asIdeal h2⟩

/-- The affine case. -/
theorem exists_section_of_affine {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (W : X.Opens) (hW : IsAffineOpen W) [Nonempty W] (f : X.functionField)
    (hf : ∀ z ∈ W, Order.coheight z = 1 → 0 ≤ Scheme.ord f z) :
    ∃ a : Γ(X, W), X.germToFunctionField W a = f := by
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have : IsFractionRing Γ(X, W) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X W hW
  refine mem_of_forall_maximal (A := Γ(X, W)) (K := X.functionField) f fun m hm => ?_
  obtain ⟨x, rfl⟩ := exists_point hW m hm.isPrime
  have := hW.isLocalization_stalk x
  have := functionField_isScalarTower X W x
  have := hufd x.1
  refine local_step (hW.primeIdealOf x).asIdeal (X.presheaf.stalk x.1) f fun p hp h1 => ?_
  obtain ⟨z, rfl⟩ := exists_point hW p hp
  have := hW.isLocalization_stalk z
  have := functionField_isScalarTower X W z
  have hz : Order.coheight z.1 = 1 := by
    have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height (hW.primeIdealOf z).asIdeal
      (X.presheaf.stalk z.1)
    rw [ringKrullDim_stalk_eq_coheight, h1] at h2
    exact WithBot.coe_injective h2
  exact concrete_of_atPrime (hW.primeIdealOf z).asIdeal (X.presheaf.stalk z.1) f
    (mem_stalk z.1 hz (hufd z.1) f (hf z.1 z.2 hz))

theorem mem_range_of_ord_nonneg {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (U : X.Opens) [Nonempty U] (f : X.functionField)
    (hf : ∀ z ∈ U, Order.coheight z = 1 → 0 ≤ Scheme.ord f z) :
    f ∈ Set.range (X.germToFunctionField U) := by
  have hη : ∀ V : X.Opens, Nonempty V → genericPoint X ∈ V := fun V hV =>
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using hV)
  have hex : ∀ i : U, ∃ W : X.Opens, IsAffineOpen W ∧ i.1 ∈ W ∧ W ≤ U := fun i => by
    obtain ⟨W, h1, h2, h3⟩ := exists_isAffineOpen_mem_and_subset i.2
    exact ⟨W, h1, h2, h3⟩
  choose W hWa hxW hWU using hex
  have hne : ∀ i, Nonempty (W i) := fun i => ⟨⟨i.1, hxW i⟩⟩
  have hsec : ∀ i, ∃ a : Γ(X, W i), X.germToFunctionField (W i) a = f := fun i =>
    exists_section_of_affine hufd (W i) (hWa i) f fun z hz => hf z (hWU i hz)
  choose s hs using hsec
  have hcomp : ∀ i j : U,
      X.presheaf.map (TopologicalSpace.Opens.infLELeft (W i) (W j)).op (s i) =
        X.presheaf.map (TopologicalSpace.Opens.infLERight (W i) (W j)).op (s j) := fun i j => by
    have hij : genericPoint X ∈ W i ⊓ W j := ⟨hη _ (hne i), hη _ (hne j)⟩
    apply germ_injective_of_isIntegral X (genericPoint X) hij
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact (hs i).trans (hs j).symm
  obtain ⟨t, ht, -⟩ := X.sheaf.existsUnique_gluing' W U (fun i => homOfLE (hWU i))
    (fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) s hcomp
  obtain ⟨i⟩ := (inferInstance : Nonempty U)
  have h1 : X.presheaf.map (homOfLE (hWU i)).op t = s i := ht i
  refine ⟨t, ?_⟩
  rw [← hs i, ← h1]
  exact (X.presheaf.germ_res_apply (homOfLE (hWU i)) (genericPoint X) (hη _ (hne i)) t).symm

/-- The converse: a regular function has no poles. -/
theorem ord_germ_nonneg {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (U : X.Opens) [Nonempty U] (s : Γ(X, U)) (z : X) (hz : z ∈ U) :
    0 ≤ Scheme.ord (X.germToFunctionField U s) z := by
  by_cases hs : s = 0
  · rw [hs, map_zero, Scheme.ord_zero]
    exact le_rfl
  have h1 := Scheme.ord_of_isUnit (U := U) (f := 1) isUnit_one hz
  rw [map_one] at h1
  have h2 := Scheme.ord_le_smul hz hs (1 : X.functionField)
  rw [h1, Algebra.smul_def, mul_one] at h2
  exact h2

end OMA.H35


namespace OMA.H36

open AlgebraicGeometry CategoryTheory

section Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] (φ : R →+* S)

omit [IsDomain S] in
theorem prime_map (hinj : Function.Injective φ)
    (hden : ∀ s : S, ∃ a b : R, IsUnit (φ b) ∧ s * φ b = φ a)
    {p : R} (hp : Prime p) (hnu : ¬ IsUnit (φ p)) : Prime (φ p) := by
  refine ⟨(map_ne_zero_iff φ hinj).mpr hp.ne_zero, hnu, fun s t hst => ?_⟩
  obtain ⟨a, b, hb, e1⟩ := hden s
  obtain ⟨c, d, hd, e2⟩ := hden t
  obtain ⟨r, hr⟩ := hst
  obtain ⟨k, l, hl, e3⟩ := hden r
  have key : a * c * l = p * (k * (b * d)) := by
    apply hinj
    simp only [map_mul]
    rw [← e1, ← e2, ← e3]
    linear_combination (φ b * φ d * φ l) * hr
  have hl' : ¬ p ∣ l := fun h => hnu (isUnit_of_dvd_unit (map_dvd φ h) hl)
  have h1 : p ∣ a * c := (hp.dvd_or_dvd (Dvd.intro _ key.symm)).resolve_right hl'
  rcases hp.dvd_or_dvd h1 with h | h
  · left
    have h2 := map_dvd φ h
    rw [← e1] at h2
    exact hb.dvd_mul_right.mp h2
  · right
    have h2 := map_dvd φ h
    rw [← e2] at h2
    exact hd.dvd_mul_right.mp h2

theorem dvd_of_not_isUnit [IsDiscreteValuationRing S] (hinj : Function.Injective φ)
    (hden : ∀ s : S, ∃ a b : R, IsUnit (φ b) ∧ s * φ b = φ a)
    {p : R} (hp : Prime p) (hnu : ¬ IsUnit (φ p)) {a : R} (ha : ¬ IsUnit (φ a)) : p ∣ a := by
  have h1 : φ a ∈ IsLocalRing.maximalIdeal S := (IsLocalRing.mem_maximalIdeal _).mpr ha
  rw [(prime_map φ hinj hden hp hnu).irreducible.maximalIdeal_eq,
    Ideal.mem_span_singleton] at h1
  obtain ⟨r, hr⟩ := h1
  obtain ⟨k, l, hl, e3⟩ := hden r
  have key : a * l = p * k := by
    apply hinj
    simp only [map_mul]
    rw [← e3]
    linear_combination (φ l) * hr
  exact (hp.dvd_or_dvd (Dvd.intro _ key.symm)).resolve_right
    fun h => hnu (isUnit_of_dvd_unit (map_dvd φ h) hl)

theorem dvr_of_ufd [IsLocalRing S] [IsNoetherianRing S] [UniqueFactorizationMonoid S]
    [Ring.KrullDimLE 1 S] (hnf : ¬ IsField S) : IsDiscreteValuationRing S := by
  have h : IsDedekindDomain S :=
    { maximalOfPrime := fun hp h => h.isMaximal_of_ne_bot hp }
  exact ((IsDiscreteValuationRing.TFAE S hnf).out 2 0).mp h

end Algebra

section Stalks

variable {X : Scheme.{0}}

theorem fromSpecStalk_point {η z : X} (h : η ⤳ z) :
    X.fromSpecStalk z (Spec.map (X.presheaf.stalkSpecializes h)
      (IsLocalRing.closedPoint (X.presheaf.stalk η))) = η := by
  have h1 := congrArg (fun f : Spec (X.presheaf.stalk η) ⟶ X =>
    f (IsLocalRing.closedPoint (X.presheaf.stalk η)))
    (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)
  exact h1.trans Scheme.fromSpecStalk_closedPoint

theorem mem_point {η z : X} (h : η ⤳ z) (a : X.presheaf.stalk z) :
    a ∈ PrimeSpectrum.asIdeal (R := X.presheaf.stalk z)
      (Spec.map (X.presheaf.stalkSpecializes h)
        (IsLocalRing.closedPoint (X.presheaf.stalk η))) ↔
      ¬ IsUnit ((X.presheaf.stalkSpecializes h).hom a) :=
  IsLocalRing.mem_maximalIdeal ((X.presheaf.stalkSpecializes h).hom a)

theorem eq_of_isUnit_iff {η e z : X} (h : η ⤳ z) (h' : e ⤳ z)
    (H : ∀ a : X.presheaf.stalk z, ¬ IsUnit ((X.presheaf.stalkSpecializes h).hom a) ↔
      ¬ IsUnit ((X.presheaf.stalkSpecializes h').hom a)) : η = e := by
  rw [← fromSpecStalk_point h, ← fromSpecStalk_point h']
  congr 1
  apply PrimeSpectrum.ext
  ext a
  exact (mem_point h a).trans ((H a).trans (mem_point h' a).symm)

theorem exists_fraction {η z : X} (h : η ⤳ z) (s : X.presheaf.stalk η) :
    ∃ a b : X.presheaf.stalk z, IsUnit ((X.presheaf.stalkSpecializes h).hom b) ∧
      s * (X.presheaf.stalkSpecializes h).hom b = (X.presheaf.stalkSpecializes h).hom a := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have hηU : η ∈ U := h.mem_open U.2 hzU
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨η, hηU⟩ : U)
  have := hU.isLocalization_stalk ⟨η, hηU⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj
    (hU.primeIdealOf ⟨η, hηU⟩).asIdeal.primeCompl s
  have hb := IsLocalization.map_units (X.presheaf.stalk η) b
  have e : ∀ c : Γ(X, U), (X.presheaf.stalkSpecializes h).hom (X.presheaf.germ U z hzU c) =
      X.presheaf.germ U η hηU c := fun c => by
    have := X.presheaf.germ_stalkSpecializes hzU h
    exact congrArg (fun f => f.hom c) this
  refine ⟨X.presheaf.germ U z hzU a, X.presheaf.germ U z hzU b, ?_, ?_⟩
  · rw [e]
    exact hb
  · rw [e, e]
    exact hab

variable [IsIntegral X]

theorem algebraMap_specializes {η z : X} (h : η ⤳ z) (a : X.presheaf.stalk z) :
    algebraMap (X.presheaf.stalk η) X.functionField
      ((X.presheaf.stalkSpecializes h).hom a) =
    algebraMap (X.presheaf.stalk z) X.functionField a := by
  have := X.presheaf.stalkSpecializes_comp ((genericPoint_spec X).specializes trivial) h
  exact congrArg (fun f => f.hom a) this

theorem specializes_injective {η z : X} (h : η ⤳ z) :
    Function.Injective (X.presheaf.stalkSpecializes h).hom := fun a b hab => by
  apply IsFractionRing.injective (X.presheaf.stalk z) X.functionField
  rw [← algebraMap_specializes h, ← algebraMap_specializes h, hab]

variable [IsLocallyNoetherian X]

theorem dvr_stalk {η : X} (hufd : UniqueFactorizationMonoid (X.presheaf.stalk η))
    (hη : Order.coheight η = 1) : IsDiscreteValuationRing (X.presheaf.stalk η) := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk η) := krullDimLE_of_coheight_le hη.le
  refine dvr_of_ufd fun hf => ?_
  have h1 := ringKrullDim_stalk_eq_coheight η
  rw [ringKrullDim_eq_zero_of_isField hf, hη] at h1
  exact zero_ne_one h1

theorem ord_of_isUnit {η : X} (hη : Order.coheight η = 1) {s : X.presheaf.stalk η}
    (hs : IsUnit s) :
    Scheme.ord (algebraMap (X.presheaf.stalk η) X.functionField s) η = 0 := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk η) := krullDimLE_of_coheight_le hη.le
  rw [Scheme.ord_eq_iff hη (hs.map (algebraMap (X.presheaf.stalk η) X.functionField)).ne_zero]
  exact Ring.ordFrac_of_isUnit (R := X.presheaf.stalk η) (K := X.functionField) hs

theorem ord_of_irreducible {η : X} [IsDiscreteValuationRing (X.presheaf.stalk η)]
    (hη : Order.coheight η = 1) {s : X.presheaf.stalk η} (hs : Irreducible s) :
    Scheme.ord (algebraMap (X.presheaf.stalk η) X.functionField s) η = 1 := by
  rw [Scheme.ord_eq_iff hη ((map_ne_zero_iff _ (IsFractionRing.injective
    (X.presheaf.stalk η) X.functionField)).mpr hs.ne_zero)]
  exact Ring.ordFrac_irreducible (R := X.presheaf.stalk η) (K := X.functionField) hs

theorem isUnit_of_ord {η : X} [IsDiscreteValuationRing (X.presheaf.stalk η)]
    (hη : Order.coheight η = 1) {s : X.presheaf.stalk η} (hs : s ≠ 0)
    (h : Scheme.ord (algebraMap (X.presheaf.stalk η) X.functionField s) η = 0) : IsUnit s := by
  rw [Scheme.ord_eq_iff hη ((map_ne_zero_iff _ (IsFractionRing.injective
    (X.presheaf.stalk η) X.functionField)).mpr hs)] at h
  exact (Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing
    (R := X.presheaf.stalk η) (K := X.functionField)).mpr h

/-- Every codimension-one point through `z` comes from a prime element of the stalk at `z`. -/
theorem exists_prime_at (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {η z : X} (h : η ⤳ z) (hη : Order.coheight η = 1) :
    ∃ p : X.presheaf.stalk z, Prime p ∧
      (∀ a, ¬ IsUnit ((X.presheaf.stalkSpecializes h).hom a) ↔ p ∣ a) ∧
      Scheme.ord (algebraMap (X.presheaf.stalk z) X.functionField p) η = 1 := by
  have := hufd z
  have := dvr_stalk (hufd η) hη
  have hinj := specializes_injective h
  have hden := exists_fraction h
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk η)
  obtain ⟨a, b, hb, e⟩ := hden s
  have ha : a ∈ (IsLocalRing.maximalIdeal (X.presheaf.stalk η)).comap
      (X.presheaf.stalkSpecializes h).hom := by
    rw [Ideal.mem_comap, ← e]
    exact Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).mpr hs.not_isUnit)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at e
    exact mul_ne_zero hs.ne_zero hb.ne_zero e
  obtain ⟨p, hpm, hp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot
    (Ideal.IsPrime.comap (X.presheaf.stalkSpecializes h).hom
      (K := IsLocalRing.maximalIdeal (X.presheaf.stalk η)))
    (fun h0 => ha0 (by rw [h0] at ha; exact ha))
  have hnu : ¬ IsUnit ((X.presheaf.stalkSpecializes h).hom p) :=
    (IsLocalRing.mem_maximalIdeal _).mp hpm
  refine ⟨p, hp, fun a => ⟨dvd_of_not_isUnit _ hinj hden hp hnu, fun hd hu =>
    hnu (isUnit_of_dvd_unit (map_dvd _ hd) hu)⟩, ?_⟩
  rw [← algebraMap_specializes h]
  exact ord_of_irreducible hη (prime_map _ hinj hden hp hnu).irreducible

/-- Every prime element of the stalk at `z` gives a codimension-one point through `z`. -/
theorem exists_point_of_prime {z : X} {p : X.presheaf.stalk z} (hp : Prime p) :
    ∃ (η : X) (h : η ⤳ z), Order.coheight η = 1 ∧
      ∀ a, ¬ IsUnit ((X.presheaf.stalkSpecializes h).hom a) ↔ p ∣ a := by
  let P : Spec (X.presheaf.stalk z) :=
    (⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩ :
      PrimeSpectrum (X.presheaf.stalk z))
  obtain ⟨η, hηP⟩ : ∃ η, X.fromSpecStalk z P = η := ⟨_, rfl⟩
  have h : η ⤳ z := by
    have h1 : η ∈ Set.range (X.fromSpecStalk z) := ⟨P, hηP⟩
    rw [Scheme.range_fromSpecStalk] at h1
    exact h1
  have hP := (X.fromSpecStalk z).isEmbedding.injective ((fromSpecStalk_point h).trans hηP.symm)
  have H : ∀ a, ¬ IsUnit ((X.presheaf.stalkSpecializes h).hom a) ↔ p ∣ a := fun a => by
    rw [← mem_point h a, hP]
    exact Ideal.mem_span_singleton
  refine ⟨η, h, ?_, H⟩
  have hinj := specializes_injective h
  have hnu := (H p).mpr dvd_rfl
  have hnf : ¬ IsField (X.presheaf.stalk η) := fun hf => by
    obtain ⟨y, hy⟩ := hf.mul_inv_cancel ((map_ne_zero_iff _ hinj).mpr hp.ne_zero)
    exact hnu (IsUnit.of_mul_eq_one _ hy)
  have hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk η) =
      Ideal.span {(X.presheaf.stalkSpecializes h).hom p} := by
    apply le_antisymm
    · intro s hs
      obtain ⟨a, b, hb, e⟩ := exists_fraction h s
      have h1 : ¬ IsUnit ((X.presheaf.stalkSpecializes h).hom a) := by
        rw [← e]
        exact fun hu => (IsLocalRing.mem_maximalIdeal _).mp hs (isUnit_of_mul_isUnit_left hu)
      have h2 := map_dvd (X.presheaf.stalkSpecializes h).hom ((H a).mp h1)
      rw [← e] at h2
      exact Ideal.mem_span_singleton.mpr (hb.dvd_mul_right.mp h2)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (IsLocalRing.mem_maximalIdeal _).mpr hnu
  have hpr : (IsLocalRing.maximalIdeal (X.presheaf.stalk η)).IsPrincipal := ⟨⟨_, hmax⟩⟩
  have : IsDiscreteValuationRing (X.presheaf.stalk η) :=
    ((IsDiscreteValuationRing.TFAE (X.presheaf.stalk η) hnf).out 4 0).mp hpr
  have h1 := ringKrullDim_stalk_eq_coheight η
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h1
  exact_mod_cast h1.symm

end Stalks

/-- A rational function of order zero at every codimension-one point through `z` is a unit of
the stalk at `z`. -/
theorem isUnit_of_ord_eq_zero {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) (z : X)
    (f : X.functionField) (hf : f ≠ 0)
    (h : ∀ η : X, Order.coheight η = 1 → η ⤳ z → Scheme.ord f η = 0) :
    ∃ u : X.presheaf.stalk z, IsUnit u ∧
      algebraMap (X.presheaf.stalk z) X.functionField u = f := by
  have := hufd z
  have hinj := IsFractionRing.injective (X.presheaf.stalk z) X.functionField
  obtain ⟨a, b, hrel, hab⟩ := IsFractionRing.exists_reduced_fraction
    (A := X.presheaf.stalk z) (K := X.functionField) f
  have hb0 : (b : X.presheaf.stalk z) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have e : f * algebraMap (X.presheaf.stalk z) X.functionField b =
      algebraMap (X.presheaf.stalk z) X.functionField a := by
    rw [← hab]
    exact IsLocalization.mk'_spec _ _ _
  have hb1 := (map_ne_zero_iff _ hinj).mpr hb0
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at e
    exact mul_ne_zero hf hb1 e
  -- the orders of numerator and denominator agree
  have hord : ∀ η : X, Order.coheight η = 1 → η ⤳ z →
      Scheme.ord (algebraMap (X.presheaf.stalk z) X.functionField a) η =
      Scheme.ord (algebraMap (X.presheaf.stalk z) X.functionField b) η := fun η h1 h2 => by
    rw [← e, Scheme.ord_mul hf hb1, h η h1 h2, zero_add]
  -- two elements with equal orders have the same prime divisors
  have key : ∀ c d : X.presheaf.stalk z, c ≠ 0 → IsRelPrime c d →
      (∀ η : X, Order.coheight η = 1 → η ⤳ z →
        Scheme.ord (algebraMap (X.presheaf.stalk z) X.functionField c) η =
        Scheme.ord (algebraMap (X.presheaf.stalk z) X.functionField d) η) → IsUnit c := by
    intro c d hc hcd hcdo
    by_contra hcu
    obtain ⟨p, hpi, hpc⟩ := WfDvdMonoid.exists_irreducible_factor hcu hc
    have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpi
    obtain ⟨η, hz, hη, H⟩ := exists_point_of_prime hp
    have := dvr_stalk (hufd η) hη
    have hd : IsUnit ((X.presheaf.stalkSpecializes hz).hom d) := by
      by_contra hd
      exact hp.not_isUnit (hcd hpc ((H d).mp hd))
    have h1 := hcdo η hη hz
    rw [← algebraMap_specializes hz, ← algebraMap_specializes hz d, ord_of_isUnit hη hd] at h1
    exact (H c).mpr hpc (isUnit_of_ord hη
      ((map_ne_zero_iff _ (specializes_injective hz)).mpr hc) h1)
  obtain ⟨u, hu⟩ := key a b ha0 hrel hord
  obtain ⟨v, hv⟩ := key b a hb0 hrel.symm fun η h1 h2 => (hord η h1 h2).symm
  refine ⟨a * ↑v⁻¹, ?_, ?_⟩
  · rw [← hu]
    exact u.isUnit.mul v⁻¹.isUnit
  · apply mul_right_cancel₀ hb1
    rw [e, ← map_mul, ← hv, mul_assoc, Units.inv_mul, mul_one]

open scoped Classical in
/-- Local equation at `z` of the reduced divisor supported on `E`. -/
theorem exists_local_equation {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) (z : X) (E : Finset X) :
    ∃ g : X.functionField, g ≠ 0 ∧ ∀ η : X, Order.coheight η = 1 → η ⤳ z →
      Scheme.ord g η = if η ∈ E then 1 else 0 := by
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, fun η hη _ => ?_⟩
    have := ord_of_isUnit hη (isUnit_one (M := X.presheaf.stalk η))
    rw [map_one] at this
    simpa using this
  | insert e E he ih =>
    obtain ⟨g, hg, H⟩ := ih
    by_cases hgood : Order.coheight e = 1 ∧ e ⤳ z
    · obtain ⟨hec, hez⟩ := hgood
      obtain ⟨p, hp, hpe, hpo⟩ := exists_prime_at hufd hez hec
      have hp0 := (map_ne_zero_iff _
        (IsFractionRing.injective (X.presheaf.stalk z) X.functionField)).mpr hp.ne_zero
      refine ⟨_, mul_ne_zero hp0 hg, fun η hη hz => ?_⟩
      rw [Scheme.ord_mul hp0 hg, H η hη hz]
      by_cases hηe : η = e
      · subst hηe
        rw [hpo]
        simp [he]
      · have hu : IsUnit ((X.presheaf.stalkSpecializes hz).hom p) := by
          by_contra hnu
          obtain ⟨q, hq, hqη, -⟩ := exists_prime_at hufd hz hη
          have hass := hq.associated_of_dvd hp ((hqη p).mp hnu)
          exact hηe (eq_of_isUnit_iff hz hez fun a =>
            (hqη a).trans (hass.dvd_iff_dvd_left.trans (hpe a).symm))
        rw [← algebraMap_specializes hz, ord_of_isUnit hη hu]
        simp [hηe]
    · refine ⟨g, hg, fun η hη hz => ?_⟩
      have hηe : η ≠ e := by
        rintro rfl
        exact hgood ⟨hη, hz⟩
      rw [H η hη hz]
      simp [hηe]

end OMA.H36


namespace OMA.H37

open AlgebraicGeometry CategoryTheory

theorem ord_germ_nonneg {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (U : X.Opens) [Nonempty U] (s : Γ(X, U)) (z : X) (hz : z ∈ U) :
    0 ≤ Scheme.ord (X.germToFunctionField U s) z := by
  by_cases hs : s = 0
  · subst hs
    rw [map_zero, Scheme.ord_zero]
    exact le_rfl
  have h1 : Scheme.ord (X.germToFunctionField U 1) z = 0 :=
    Scheme.ord_of_isUnit isUnit_one hz
  have h := Scheme.ord_le_smul hz hs (X.germToFunctionField U 1)
  rw [h1, map_one, Algebra.smul_def, mul_one] at h
  exact h

theorem ord_of_isUnit_germ {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (U : X.Opens) [Nonempty U] (s : Γ(X, U)) (z : X) (hz : z ∈ U)
    (hs : IsUnit (X.presheaf.germ U z hz s)) :
    Scheme.ord (X.germToFunctionField U s) z = 0 := by
  by_cases hx : Order.coheight z = 1
  · have : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hx.le
    have h : Scheme.ordHom z hx (X.germToFunctionField U s) = 1 := by
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField _ hz]
      exact Ring.ordFrac_of_isUnit hs
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hx, h]
    rfl
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hx _

theorem mem_minimalPrimes_of_ord_ne_zero {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (a : Γ(X, U)) (ha : a ≠ 0) (z : X)
    (hz : z ∈ U) (h : Scheme.ord (X.germToFunctionField U a) z ≠ 0) :
    (hU.primeIdealOf ⟨z, hz⟩).asIdeal ∈ (Ideal.span {a}).minimalPrimes := by
  have hx : Order.coheight z = 1 := by
    by_contra hx
    exact h (Scheme.ord_eq_zero_of_coheight_neq_one hx _)
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hdim : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hx.le
  let _ : Algebra Γ(X, U) (X.presheaf.stalk z) := (X.presheaf.germ U z hz).hom.toAlgebra
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk z)
      (hU.primeIdealOf ⟨z, hz⟩).asIdeal := hU.isLocalization_stalk ⟨z, hz⟩
  have hmem : a ∈ (hU.primeIdealOf ⟨z, hz⟩).asIdeal := by
    by_contra hn
    exact h (ord_of_isUnit_germ U a z hz
      (IsLocalization.map_units (X.presheaf.stalk z)
        (⟨a, hn⟩ : (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl)))
  have hht : (hU.primeIdealOf ⟨z, hz⟩).asIdeal.height ≤ 1 := by
    have h2 := (Ring.krullDimLE_iff).mp hdim
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height
      (hU.primeIdealOf ⟨z, hz⟩).asIdeal (X.presheaf.stalk z)] at h2
    exact_mod_cast h2
  exact Ideal.mem_minimalPrimes_of_height_le
    ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    (hht.trans (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ha)))

theorem finite_ord_germ_ne_zero {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (a : Γ(X, U)) (ha : a ≠ 0) :
    {z : X | z ∈ U ∧ Scheme.ord (X.germToFunctionField U a) z ≠ 0}.Finite := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hfin : {p : PrimeSpectrum Γ(X, U) | p.asIdeal ∈ (Ideal.span {a}).minimalPrimes}.Finite :=
    ((Ideal.span {a}).finite_minimalPrimes_of_isNoetherianRing).preimage
      (fun p _ q _ hpq => PrimeSpectrum.ext hpq)
  refine (hfin.image (fun p : PrimeSpectrum Γ(X, U) => hU.fromSpec p)).subset ?_
  rintro z ⟨hz, h⟩
  exact ⟨hU.primeIdealOf ⟨z, hz⟩, mem_minimalPrimes_of_ord_ne_zero U hU a ha z hz h,
    hU.fromSpec_primeIdealOf ⟨z, hz⟩⟩

theorem finite_ord_ne_zero_affine {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (f : X.functionField) (hf : f ≠ 0) (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    {z : X | z ∈ U ∧ Scheme.ord f z ≠ 0}.Finite := by
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hB : X.germToFunctionField U b ≠ 0 := fun h =>
    hb0 (X.germToFunctionField_injective U (h.trans (map_zero _).symm))
  have hfb : f * X.germToFunctionField U b = X.germToFunctionField U a := by
    rw [← hab]
    exact div_mul_cancel₀ _ hB
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hfb
    exact mul_ne_zero hf hB hfb
  refine ((finite_ord_germ_ne_zero U hU a ha0).union
    (finite_ord_germ_ne_zero U hU b hb0)).subset ?_
  rintro z ⟨hz, h⟩
  have hadd := Scheme.ord_mul (x := z) hf hB
  rw [hfb] at hadd
  by_cases h2 : Scheme.ord (X.germToFunctionField U b) z = 0
  · left
    refine ⟨hz, ?_⟩
    rw [hadd, h2, add_zero]
    exact h
  · exact Or.inr ⟨hz, h2⟩

theorem finite_ord_ne_zero {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (f : X.functionField) : {η : X | Scheme.ord f η ≠ 0}.Finite := by
  by_cases hf : f = 0
  · subst hf
    simp
  have key : {η : X | η ∈ (Set.univ : Set X) ∧ Scheme.ord f η ≠ 0}.Finite := by
    refine (isCompact_univ (X := X)).induction_on
      (p := fun s => {η : X | η ∈ s ∧ Scheme.ord f η ≠ 0}.Finite) ?_ ?_ ?_ ?_
    · simp
    · exact fun s t hst ht => ht.subset fun η h => ⟨hst h.1, h.2⟩
    · exact fun s t hs ht => (hs.union ht).subset fun η h =>
        h.1.elim (fun h1 => Or.inl ⟨h1, h.2⟩) (fun h1 => Or.inr ⟨h1, h.2⟩)
    · intro x _
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      have : Nonempty U := ⟨⟨x, hxU⟩⟩
      exact ⟨U, mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hxU),
        finite_ord_ne_zero_affine f hf U hU⟩
  exact key.subset fun η h => ⟨Set.mem_univ η, h⟩

end OMA.H37

namespace OMA.H38

open AlgebraicGeometry CategoryTheory

theorem exists_nat_bound {α : Type*} (F : α → ℤ) (h : {a | F a < 0}.Finite) :
    ∃ m : ℕ, ∀ a, 0 ≤ F a + m := by
  refine ⟨h.toFinset.sup fun a => (-F a).toNat, fun a => ?_⟩
  by_cases ha : F a < 0
  · have h1 : (-F a).toNat ≤ h.toFinset.sup fun a => (-F a).toNat :=
      Finset.le_sup (f := fun a => (-F a).toNat) (h.mem_toFinset.mpr ha)
    omega
  · omega

/-- Poles off `V` are bounded: any nonzero rational function is a section of `O(m (X minus V))`
once `m` is large. -/
theorem exists_bound {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (f : X.functionField) (B : X → ℤ) (hB : {η : X | B η ≠ 0}.Finite) :
    ∃ m : ℕ, ∀ η : X, 0 ≤ Scheme.ord f η + B η + m := by
  refine exists_nat_bound (fun η => Scheme.ord f η + B η)
    (((OMA.H37.finite_ord_ne_zero f).union hB).subset fun η hη => ?_)
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn hη
  omega

theorem isUnit_germ_iff {X : Scheme.{0}} (V : X.Opens) (hV : IsAffineOpen V) (x : V)
    (s : Γ(X, V)) :
    IsUnit (X.presheaf.germ V x.1 x.2 s) ↔ s ∉ (hV.primeIdealOf x).asIdeal := by
  let _ : Algebra Γ(X, V) (X.presheaf.stalk x.1) := (X.presheaf.germ V x.1 x.2).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x.1) (hV.primeIdealOf x).asIdeal :=
    hV.isLocalization_stalk x
  exact IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x.1)
    (hV.primeIdealOf x).asIdeal s

/-- Prime avoidance on an affine open: a section vanishing at finitely many points, none of
which specializes to `z`, and not vanishing at `z`. -/
theorem exists_section {X : Scheme.{0}} (V : X.Opens) (hV : IsAffineOpen V) (z : V)
    (T : Finset V) (hT : ∀ η ∈ T, ¬ η.1 ⤳ z.1) :
    ∃ s : Γ(X, V), (∀ η ∈ T, ¬ IsUnit (X.presheaf.germ V η.1 η.2 s)) ∧
      IsUnit (X.presheaf.germ V z.1 z.2 s) := by
  have h1 : ¬ T.inf (fun η => (hV.primeIdealOf η).asIdeal) ≤ (hV.primeIdealOf z).asIdeal := by
    rw [Ideal.IsPrime.inf_le' (hV.primeIdealOf z).isPrime]
    rintro ⟨η, hη, hle⟩
    refine hT η hη ?_
    have h2 := ((PrimeSpectrum.le_iff_specializes (hV.primeIdealOf η)
      (hV.primeIdealOf z)).mp hle).map hV.fromSpec.continuous
    exact (specializes_of_eq (hV.fromSpec_primeIdealOf η).symm).trans
      (h2.trans (specializes_of_eq (hV.fromSpec_primeIdealOf z)))
  obtain ⟨s, hs, hsz⟩ := SetLike.not_le_iff_exists.mp h1
  refine ⟨s, fun η hη hu => ?_, (isUnit_germ_iff V hV z s).mpr hsz⟩
  exact (isUnit_germ_iff V hV η s).mp hu
    (Finset.inf_le (f := fun η => (hV.primeIdealOf η).asIdeal) hη hs)

section Ord

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

theorem ord_one (η : X) : Scheme.ord (1 : X.functionField) η = 0 := by
  have h := Scheme.ord_mul (x := η) (one_ne_zero (α := X.functionField)) one_ne_zero
  rw [mul_one] at h
  omega

theorem ord_inv {g : X.functionField} (hg : g ≠ 0) (η : X) :
    Scheme.ord g⁻¹ η = - Scheme.ord g η := by
  have h := Scheme.ord_mul (x := η) hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, ord_one] at h
  omega

theorem ord_pow {g : X.functionField} (hg : g ≠ 0) (η : X) (n : ℕ) :
    Scheme.ord (g ^ n) η = n * Scheme.ord g η := by
  induction n with
  | zero => rw [pow_zero, ord_one]; simp
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero n hg) hg, ih]
    push_cast
    ring

theorem one_le_ord_germ (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (V : X.Opens) [Nonempty V] (s : Γ(X, V)) (hs : s ≠ 0) (η : X) (hηV : η ∈ V)
    (hη : Order.coheight η = 1) (hu : ¬ IsUnit (X.presheaf.germ V η hηV s)) :
    1 ≤ Scheme.ord (X.germToFunctionField V s) η := by
  have h0 := OMA.H37.ord_germ_nonneg V s η hηV
  have := OMA.H36.dvr_stalk (hufd η) hη
  have h1 : Scheme.ord (X.germToFunctionField V s) η ≠ 0 := fun h => by
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField _ hηV] at h
    refine hu (OMA.H36.isUnit_of_ord hη (fun h2 => hs ?_) h)
    exact germ_injective_of_isIntegral X η hηV (h2.trans (map_zero _).symm)
  omega

end Ord

open scoped Classical in
/-- A rational section of `O(E)` on the affine open `V` that generates `O(E)` at `z`. -/
theorem exists_generator {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (V : X.Opens) (hV : IsAffineOpen V) (z : X) (hz : z ∈ V) (E : Finset X) :
    ∃ f : X.functionField, f ≠ 0 ∧
      (∀ η ∈ V, Order.coheight η = 1 → 0 ≤ Scheme.ord f η + if η ∈ E then 1 else 0) ∧
      (∀ η : X, Order.coheight η = 1 → η ⤳ z →
        Scheme.ord f η + (if η ∈ E then 1 else 0) = 0) := by
  have : Nonempty V := ⟨⟨z, hz⟩⟩
  obtain ⟨g, hg, hgE⟩ := OMA.H36.exists_local_equation hufd z E
  obtain ⟨F, hF⟩ : ∃ F : X → ℤ, ∀ η, F η = Scheme.ord g⁻¹ η + if η ∈ E then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hFz : ∀ η : X, Order.coheight η = 1 → η ⤳ z → F η = 0 := fun η hη h => by
    rw [hF, ord_inv hg, hgE η hη h, neg_add_cancel]
  have hfin : {η : X | F η < 0}.Finite :=
    (OMA.H37.finite_ord_ne_zero g⁻¹).subset fun η (hη : F η < 0) (h0 : Scheme.ord g⁻¹ η = 0) => by
      rw [hF, h0] at hη
      split_ifs at hη <;> omega
  obtain ⟨K, hK⟩ := exists_nat_bound F hfin
  have hT : {η : V | F η.1 < 0 ∧ Order.coheight η.1 = 1}.Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun η hη => hη.1
  obtain ⟨s, hsT, hsz⟩ := exists_section V hV ⟨z, hz⟩ hT.toFinset fun η hη h => by
    have h1 := hT.mem_toFinset.mp hη
    exact h1.1.ne (hFz η.1 h1.2 h)
  have hs : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hsz
    exact not_isUnit_zero hsz
  have hS : X.germToFunctionField V s ≠ 0 := fun h =>
    hs (X.germToFunctionField_injective V (h.trans (map_zero _).symm))
  have hord : ∀ η, Scheme.ord (X.germToFunctionField V s ^ K * g⁻¹) η +
      (if η ∈ E then 1 else 0) = K * Scheme.ord (X.germToFunctionField V s) η + F η := fun η => by
    rw [Scheme.ord_mul (pow_ne_zero K hS) (inv_ne_zero hg), ord_pow hS, hF, add_assoc]
  refine ⟨X.germToFunctionField V s ^ K * g⁻¹,
    mul_ne_zero (pow_ne_zero K hS) (inv_ne_zero hg), fun η hηV hη => ?_, fun η hη h => ?_⟩
  · rw [hord]
    by_cases hneg : F η < 0
    · have h1 := one_le_ord_germ hufd V s hs η hηV hη
        (hsT ⟨η, hηV⟩ (hT.mem_toFinset.mpr ⟨hneg, hη⟩))
      have h2 := hK η
      nlinarith [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg K)]
    · have h1 := mul_nonneg (Int.natCast_nonneg K) (OMA.H37.ord_germ_nonneg V s η hηV)
      omega
  · have hηV : η ∈ V := h.mem_open V.2 hz
    have hu : IsUnit (X.presheaf.germ V η hηV s) := by
      have h1 := hsz.map (X.presheaf.stalkSpecializes h).hom
      have h2 : (X.presheaf.stalkSpecializes h).hom (X.presheaf.germ V z hz s) =
          X.presheaf.germ V η hηV s :=
        congrArg (fun f => f.hom s) (X.presheaf.germ_stalkSpecializes hz h)
      rw [← h2]
      exact h1
    rw [hord, OMA.H37.ord_of_isUnit_germ V s η hηV hu, hFz η hη h, mul_zero, add_zero]

end OMA.H38

namespace OMA.H39

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

def LocallyAffineSpace {S W : Scheme.{0}} (q : W ⟶ S) : Prop :=
  ∀ w : W, ∃ (U : Scheme.{0}) (u : U ⟶ W) (_ : IsOpenImmersion u) (n : ℕ)
    (v : U ⟶ 𝔸(Fin n; S)) (_ : IsOpenImmersion v),
    w ∈ Set.range u.base ∧ v ≫ 𝔸(Fin n; S) ↘ S = u ≫ q

theorem colimit_interface {S : Scheme.{0}} {J : Type} [SmallCategory J] [Quiver.IsThin J]
    [Finite J]
    (F : J ⥤ Scheme.{0}) [∀ {i j : J} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    [(F ⋙ Scheme.forget).IsLocallyDirected]
    (p : ∀ i, F.obj i ⟶ S) (hp : ∀ {i j : J} (f : i ⟶ j), F.map f ≫ p j = p i)
    (n : J → ℕ) (v : ∀ i, F.obj i ⟶ 𝔸(Fin (n i); S)) (hv : ∀ i, IsOpenImmersion (v i))
    (hvS : ∀ i, v i ≫ 𝔸(Fin (n i); S) ↘ S = p i) (hqc : ∀ i, QuasiCompact (p i)) :
    ∃ q : colimit F ⟶ S, (∀ i, colimit.ι F i ≫ q = p i) ∧ LocallyOfFiniteType q ∧
      QuasiCompact q ∧ LocallyAffineSpace q := by
  let c : Cocone F :=
    { pt := S
      ι := { app := p, naturality := fun i j f => (hp f).trans (Category.comp_id _).symm } }
  have hq : ∀ i, colimit.ι F i ≫ colimit.desc F c = p i := fun i => colimit.ι_desc c i
  refine ⟨colimit.desc F c, hq, ?_, ⟨fun U hU hc => ?_⟩, fun w => ?_⟩
  · have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
    refine (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType)
      (Scheme.IsLocallyDirected.openCover F)).mpr fun i => ?_
    change LocallyOfFiniteType (colimit.ι F i ≫ colimit.desc F c)
    rw [hq i, ← hvS i]
    have := hv i
    infer_instance
  · have h : (colimit.desc F c) ⁻¹' U = ⋃ i, colimit.ι F i '' (p i ⁻¹' U) := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
      constructor
      · intro hw
        obtain ⟨i, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F w
        refine ⟨i, x, ?_, rfl⟩
        rw [← hq i, Scheme.Hom.comp_apply]
        exact hw
      · rintro ⟨i, x, hx, rfl⟩
        rw [← hq i, Scheme.Hom.comp_apply] at hx
        exact hx
    rw [h]
    exact isCompact_iUnion fun i =>
      ((hqc i).isCompact_preimage U hU hc).image (colimit.ι F i).continuous
  · obtain ⟨i, x, hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F w
    exact ⟨F.obj i, colimit.ι F i, inferInstance, n i, v i, hv i, ⟨x, hx⟩,
      (hvS i).trans (hq i).symm⟩

end OMA.H39

namespace OMA.H40
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- If the stalk at `y` is a domain, only one irreducible component passes through `y`. -/
theorem component_unique {Y : Scheme.{0}} (y : Y) [IsDomain (Y.presheaf.stalk y)]
    {Z W : Set Y} (hZ : Z ∈ irreducibleComponents Y) (hW : W ∈ irreducibleComponents Y)
    (hyZ : y ∈ Z) (hyW : y ∈ W) : Z = W := by
  let η : Y := Y.fromSpecStalk y (genericPoint (Spec (Y.presheaf.stalk y)))
  have key : ∀ T ∈ irreducibleComponents Y, y ∈ T → T = closure {η} := by
    intro T hT hy
    have hgen := hT.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents T hT)
    have hs : hT.1.genericPoint ⤳ y := hgen.specializes hy
    have hr : hT.1.genericPoint ∈ Set.range (Y.fromSpecStalk y) := by
      rw [Scheme.range_fromSpecStalk]
      exact hs
    obtain ⟨p, hp⟩ := hr
    have h1 : η ⤳ hT.1.genericPoint := by
      rw [← hp]
      exact (genericPoint_specializes p).map (Y.fromSpecStalk y).continuous
    have hsub : T ⊆ closure {η} := by
      rw [← hgen.def]
      exact h1.closure_subset
    exact hsub.antisymm (hT.2 isIrreducible_singleton.closure hsub)
  rw [key Z hZ hyZ, key W hW hyW]

/-- In a noetherian scheme whose stalks are domains, every point has an open and closed
neighbourhood that is integral as an open subscheme. -/
theorem exists_clopen_integral {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y]
    (hdom : ∀ y : Y, IsDomain (Y.presheaf.stalk y)) (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧ IsClosed (U : Set Y) ∧ IsIntegral U.toScheme := by
  have hZ := irreducibleComponent_mem_irreducibleComponents y
  have hfin := finite_irreducibleComponents_of_isNoetherian (X := Y)
  have hcompl : (irreducibleComponent y)ᶜ =
      ⋃ W ∈ irreducibleComponents Y \ {irreducibleComponent y}, W := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      exact ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x,
        fun h => hx (h ▸ mem_irreducibleComponent)⟩, mem_irreducibleComponent⟩
    · rintro ⟨W, ⟨hW, hne⟩, hxW⟩ hx
      exact hne (component_unique x hW hZ hxW hx)
  have hopen : IsOpen (irreducibleComponent y) := by
    rw [← isClosed_compl_iff, hcompl]
    exact hfin.sdiff.isClosed_biUnion fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
  let U : Y.Opens := ⟨irreducibleComponent y, hopen⟩
  refine ⟨U, mem_irreducibleComponent, isClosed_irreducibleComponent, ?_⟩
  have : IsReduced Y := isReduced_of_isReduced_stalk Y
  have : IrreducibleSpace U.toScheme :=
    Subtype.irreducibleSpace (isIrreducible_irreducibleComponent (x := y))
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- Morphisms out of a scheme split along an open and closed subset. -/
theorem exists_glue_clopen {Y N : Scheme.{0}} (U V : Y.Opens) (hUV : U ⊔ V = ⊤)
    (hdisj : U ⊓ V = ⊥) (a : U.toScheme ⟶ N) (b : V.toScheme ⟶ N) :
    ∃ φ : Y ⟶ N, U.ι ≫ φ = a ∧ V.ι ≫ φ = b := by
  have hc : IsCompl U.ι.opensRange V.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr hUV⟩
  obtain ⟨h⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl U.ι V.ι hc
  obtain ⟨φ, h1, h2⟩ := BinaryCofan.IsColimit.desc' h a b
  exact ⟨φ, h1, h2⟩

end OMA.H40

namespace OMA.H42

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem hom_ext_clopen {Y N : Scheme.{0}} (U V : Y.Opens) (hUV : U ⊔ V = ⊤)
    (hdisj : U ⊓ V = ⊥) {a b : Y ⟶ N} (h1 : U.ι ≫ a = U.ι ≫ b) (h2 : V.ι ≫ a = V.ι ≫ b) :
    a = b := by
  have hc : IsCompl U.ι.opensRange V.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr hUV⟩
  obtain ⟨h⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl U.ι V.ι hc
  exact BinaryCofan.IsColimit.hom_ext h h1 h2

theorem main_of_core
    (core : ∀ (S Y₀ : Scheme.{0}), S.IsSeparated → AlgebraicGeometry.IsNoetherian S →
      IsIntegral Y₀ → AlgebraicGeometry.IsNoetherian Y₀ → RegularScheme Y₀ →
      ∀ (g₀ : Y₀ ⟶ S), LocallyOfFiniteType g₀ → QuasiCompact g₀ → ∀ y : Y₀,
      ∃ (V : Y₀.Opens) (N : Scheme.{0}) (q : N ⟶ S) (φ : Y₀ ⟶ N) (σ : S ⟶ N), y ∈ V ∧
        LocallyOfFiniteType q ∧ QuasiCompact q ∧ OMA.H12.LocallyAffineSpace q ∧ φ ≫ q = g₀ ∧
        IsImmersion (V.ι ≫ φ) ∧ σ ≫ q = 𝟙 S) :
    type_of% @OMA.S_mo_122556.main := by
  intro S hsep hS _ _ X Y f g hX hY hf hf' hg hg'
  have : IsLocallyNoetherian Y := OMA.H4.isLocallyNoetherian_of_locallyOfFiniteType g
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have : AlgebraicGeometry.IsNoetherian Y := {}
  have hdom : ∀ y : Y, IsDomain (Y.presheaf.stalk y) := fun y =>
    have : IsRegularLocalRing (Y.presheaf.stalk y) := hY y
    OMA.H16.isDomain_of_isRegularLocalRing _
  refine OMA.H12.main_of_pointwise_charts f g hX fun y => ?_
  obtain ⟨U, hyU, hUc, hUi⟩ := OMA.H40.exists_clopen_integral hdom y
  have : IsLocallyNoetherian U.toScheme :=
    OMA.H4.isLocallyNoetherian_of_locallyOfFiniteType (U.ι ≫ g)
  have : CompactSpace U.toScheme :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set Y))
  have : AlgebraicGeometry.IsNoetherian U.toScheme := {}
  obtain ⟨V₀, N, q, φ₀, σ, hyV, hq, hq', hloc, hφ₀, himm, hσ⟩ :=
    core S U.toScheme hsep hS hUi inferInstance
      (OMA.H4.regularScheme_of_isOpenImmersion U.ι hY) (U.ι ≫ g) inferInstance inferInstance
      ⟨y, hyU⟩
  let W : Y.Opens := ⟨(U : Set Y)ᶜ, hUc.isOpen_compl⟩
  have hUW : U ⊔ W = ⊤ := TopologicalSpace.Opens.ext (Set.union_compl_self (U : Set Y))
  have hUW' : U ⊓ W = ⊥ := TopologicalSpace.Opens.ext (Set.inter_compl_self (U : Set Y))
  obtain ⟨φ, h1, h2⟩ := OMA.H40.exists_glue_clopen U W hUW hUW' φ₀ (W.ι ≫ g ≫ σ)
  refine ⟨U.ι ''ᵁ V₀, N, q, φ, ⟨⟨y, hyU⟩, hyV, rfl⟩, hq, hq', hloc, ?_, ?_⟩
  · refine hom_ext_clopen U W hUW hUW' ?_ ?_
    · rw [reassoc_of% h1, hφ₀]
    · rw [reassoc_of% h2, hσ, Category.comp_id]
  · have e : (U.ι ''ᵁ V₀).ι ≫ φ = (U.ι.isoImage V₀).inv ≫ V₀.ι ≫ φ₀ := by
      rw [← h1, ← Scheme.Hom.isoImage_inv_ι U.ι V₀]
      simp only [Category.assoc]
    rw [e]
    infer_instance

end OMA.H42


namespace OMA.H47

open AlgebraicGeometry CategoryTheory

/-- Finitely many codim-1 points lie outside a nonempty open. -/
theorem finite_compl {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (W : X.Opens) (hW : (W : Set X).Nonempty) :
    {η : X | Order.coheight η = 1 ∧ η ∉ W}.Finite := by
  obtain ⟨S, hSf, hSc, hSi, hSU⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
      W.isOpen.isClosed_compl
  have key : ∀ t (ht : t ∈ S) (η : X), Order.coheight η = 1 → η ∈ t →
      η = (hSi t ht).genericPoint := by
    intro t ht η hη hηt
    have hg := (hSi t ht).isGenericPoint_genericPoint (hSc t ht)
    generalize (hSi t ht).genericPoint = g at hg ⊢
    have hgW : g ∉ W := by
      have h : g ∈ (W : Set X)ᶜ := by
        rw [hSU]
        exact ⟨t, ht, hg.mem⟩
      exact h
    have hle : η ≤ g := hg.specializes hηt
    by_contra hne
    have h1 := Order.coheight_add_one_le (lt_of_le_not_ge hle
      fun h : η ⤳ g => hne (h.antisymm hle).eq)
    rw [hη] at h1
    have h0 : Order.coheight g = 0 := by
      generalize Order.coheight g = c at h1
      cases c with
      | top => simp at h1
      | coe n =>
        norm_cast at h1 ⊢
        omega
    have hmax : g ⤳ genericPoint X := Order.coheight_eq_zero.mp h0 (genericPoint_specializes g)
    obtain ⟨w, hw⟩ := hW
    exact hgW ((hmax.trans (genericPoint_specializes w)).mem_open W.isOpen hw)
  refine (hSf.biUnion (t := fun t => {η : X | Order.coheight η = 1 ∧ η ∈ t})
    fun t ht => Set.Subsingleton.finite fun a ha b hb => ?_).subset fun η hη => ?_
  · exact (key t ht a ha.1 ha.2).trans (key t ht b hb.1 hb.2).symm
  · have h : η ∈ (W : Set X)ᶜ := hη.2
    rw [hSU] at h
    obtain ⟨t, ht, hηt⟩ := h
    exact Set.mem_biUnion ht ⟨hη.1, hηt⟩

/-- A finite set of points, none of which specializes to `z`, misses a neighbourhood of `z`. -/
theorem exists_open_nhds {X : Scheme.{0}} (F : Set X) (hF : F.Finite) (z : X)
    (hz : ∀ η ∈ F, ¬ η ⤳ z) : ∃ O : X.Opens, z ∈ O ∧ ∀ η ∈ O, η ∉ F := by
  refine ⟨⟨(⋃ η ∈ F, closure {η})ᶜ,
    (hF.isClosed_biUnion fun _ _ => isClosed_closure).isOpen_compl⟩, fun h => ?_,
    fun η hη hηF => hη (Set.mem_biUnion hηF (subset_closure rfl))⟩
  obtain ⟨η, hη, h⟩ := Set.mem_iUnion₂.mp h
  exact hz η hη (specializes_iff_mem_closure.mpr h)

open scoped Classical in
theorem exists_twisted_generator {X : Scheme.{0}} [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X]
    (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (V W : X.Opens) (hV : IsAffineOpen V) (hW : (W : Set X).Nonempty) (z : X) (hz : z ∈ V) :
    ∃ (f : X.functionField) (m : ℕ) (O : X.Opens), f ≠ 0 ∧ z ∈ O ∧ O ≤ V ∧
      (∀ η : X, Order.coheight η = 1 →
        0 ≤ Scheme.ord f η + (if η ∈ W then 0 else 1) + m * (if η ∈ V then 0 else 1)) ∧
      (∀ η ∈ O, Order.coheight η = 1 → Scheme.ord f η + (if η ∈ W then 0 else 1) = 0) := by
  have hE := finite_compl W hW
  obtain ⟨f, hf, hfV, hfz⟩ := OMA.H38.exists_generator hufd V hV z hz hE.toFinset
  obtain ⟨B, hB⟩ : ∃ B : X → ℤ, ∀ η, B η = if η ∈ hE.toFinset then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hBW : ∀ η : X, Order.coheight η = 1 → (if η ∈ W then 0 else 1) = B η := fun η hη => by
    rw [hB]
    by_cases h : η ∈ W <;> simp [h, hη]
  have hBf : {η : X | B η ≠ 0}.Finite := hE.subset fun η (hη : B η ≠ 0) => by
    by_contra h
    exact hη ((hB η).trans (if_neg fun h1 => h (hE.mem_toFinset.mp h1)))
  obtain ⟨m, hm⟩ := OMA.H38.exists_bound f B hBf
  obtain ⟨O, hzO, hO⟩ := exists_open_nhds
    {η : X | Order.coheight η = 1 ∧ Scheme.ord f η + B η ≠ 0}
    (((OMA.H37.finite_ord_ne_zero f).union hBf).subset fun η hη => by
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
      exact hη.2 (by rw [hn.1, hn.2, add_zero])) z
    fun η hη h => hη.2 (by rw [hB]; exact hfz η hη.1 h)
  refine ⟨f, m, V ⊓ O, hf, ⟨hz, hzO⟩, inf_le_left, fun η hη => ?_, fun η hηO hη => ?_⟩
  · rw [hBW η hη]
    by_cases h : η ∈ V
    · have h1 := hfV η h hη
      rw [← hB] at h1
      simpa [h] using h1
    · simpa [h] using hm η
  · rw [hBW η hη]
    by_contra h
    exact hO η hηO.2 ⟨hη, h⟩

end OMA.H47


namespace OMA.T

open AddMonoidAlgebra

/-- Laurent polynomials over the integers in the variables `Λ`. -/
abbrev Lau (Λ : Type) : Type := AddMonoidAlgebra ℤ (Λ →₀ ℤ)

/-- The monomial with exponent vector `a`. -/
noncomputable def mono {Λ : Type} (a : Λ →₀ ℤ) : Lau Λ := AddMonoidAlgebra.single a 1

theorem mono_add {Λ : Type} (a b : Λ →₀ ℤ) : mono (a + b) = mono a * mono b := by
  simp [mono, AddMonoidAlgebra.single_mul_single]

theorem mono_zero {Λ : Type} : mono (0 : Λ →₀ ℤ) = 1 := rfl

theorem mono_nsmul {Λ : Type} (k : ℕ) (a : Λ →₀ ℤ) : mono (k • a) = mono a ^ k := by
  induction k with
  | zero => rw [zero_smul, pow_zero, mono_zero]
  | succ k ih => rw [succ_nsmul, mono_add, ih, pow_succ]

theorem mono_sum {Λ S : Type} (s : Finset S) (f : S → (Λ →₀ ℤ)) :
    mono (∑ i ∈ s, f i) = ∏ i ∈ s, mono (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, mono_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, mono_add, ih]


/-- Toric chart data: for each chart `c`, basis coordinates `β c`, normalized exponents `n c`,
and coefficient vectors `κ c`. -/
structure Data (Λ ι C : Type) [Fintype ι] where
  β : C → ι → Λ
  n : C → Λ → (Λ →₀ ℤ)
  κ : C → Λ → ι → ℤ
  hn : ∀ c μ, n c μ = Finsupp.single μ 1 - ∑ j, κ c μ j • Finsupp.single (β c j) 1
  hβ : ∀ c j, n c (β c j) = 0
  htrans : ∀ c c' μ, n c' μ = n c μ - ∑ j, κ c' μ j • n c (β c' j)

namespace Data

variable {Λ ι C : Type} [Fintype ι] (d : Data Λ ι C)

/-- The ring of the overlap of the charts in `σ`. -/
noncomputable def ring (σ : Finset C) : Subalgebra ℤ (Lau Λ) :=
  Algebra.adjoin ℤ ({x | ∃ c ∈ σ, ∃ μ, x = mono (d.n c μ)} ∪
    {x | ∃ c ∈ σ, ∃ c' ∈ σ, ∃ j, x = mono (-(d.n c (d.β c' j)))})

/-- The exponent of the localizing monomial of `σ`, seen in chart `c`. -/
noncomputable def M (c : C) (σ : Finset C) : Λ →₀ ℤ := ∑ c' ∈ σ, ∑ j, d.n c (d.β c' j)

/-! ### Localization of the overlap rings -/

theorem ring_mono {τ σ : Finset C} (h : τ ⊆ σ) : d.ring τ ≤ d.ring σ := by
  refine Algebra.adjoin_mono ?_
  rintro x (⟨c, hc, μ, rfl⟩ | ⟨c, hc, c', hc', j, rfl⟩)
  · exact Or.inl ⟨c, h hc, μ, rfl⟩
  · exact Or.inr ⟨c, h hc, c', h hc', j, rfl⟩

/-- The exponents whose monomials lie in a given subalgebra. -/
def expo {Λ : Type} (A : Subalgebra ℤ (Lau Λ)) : AddSubmonoid (Λ →₀ ℤ) where
  carrier := {a | mono a ∈ A}
  zero_mem' := by
    change mono 0 ∈ A
    rw [mono_zero]
    exact one_mem A
  add_mem' := by
    intro a b ha hb
    change mono (a + b) ∈ A
    rw [mono_add]
    exact mul_mem ha hb

theorem mono_mem {τ : Finset C} {c : C} (hc : c ∈ τ) (a : Λ →₀ ℤ)
    (ha : a ∈ AddSubmonoid.closure (Set.range (d.n c))) : mono a ∈ d.ring τ := by
  have h : AddSubmonoid.closure (Set.range (d.n c)) ≤ expo (d.ring τ) := by
    rw [AddSubmonoid.closure_le]
    rintro _ ⟨μ, rfl⟩
    exact Algebra.subset_adjoin (Or.inl ⟨c, hc, μ, rfl⟩)
  exact h ha

theorem n_mem (c : C) (μ : Λ) : d.n c μ ∈ AddSubmonoid.closure (Set.range (d.n c)) :=
  AddSubmonoid.subset_closure ⟨μ, rfl⟩

theorem M_mem (c : C) (σ : Finset C) :
    d.M c σ ∈ AddSubmonoid.closure (Set.range (d.n c)) :=
  sum_mem fun _ _ => sum_mem fun _ _ => d.n_mem c _

theorem mono_M_mem {τ : Finset C} {c : C} (hc : c ∈ τ) (σ : Finset C) :
    mono (d.M c σ) ∈ d.ring τ :=
  d.mono_mem hc _ (d.M_mem c σ)

theorem neg_add_M_mem (c : C) {σ : Finset C} {c' : C} (hc' : c' ∈ σ) (j : ι) :
    -(d.n c (d.β c' j)) + d.M c σ ∈ AddSubmonoid.closure (Set.range (d.n c)) := by
  classical
  rw [M, ← Finset.add_sum_erase σ _ hc', ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    add_assoc, neg_add_cancel_left]
  exact add_mem (sum_mem fun _ _ => d.n_mem c _)
    (sum_mem fun _ _ => sum_mem fun _ _ => d.n_mem c _)

/-- The exponents which become effective in chart `c` after adding a multiple of `M c σ`. -/
def good (c : C) (σ : Finset C) : AddSubmonoid (Λ →₀ ℤ) where
  carrier := {a | ∃ k : ℕ, a + k • d.M c σ ∈ AddSubmonoid.closure (Set.range (d.n c))}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [add_nsmul, add_add_add_comm]
    exact add_mem hk hl

theorem n_mem_good (c : C) (σ : Finset C) (μ : Λ) : d.n c μ ∈ d.good c σ :=
  ⟨0, by simpa using d.n_mem c μ⟩

theorem neg_mem_good (c : C) {σ : Finset C} {c' : C} (hc' : c' ∈ σ) (j : ι) :
    -(d.n c (d.β c' j)) ∈ d.good c σ :=
  ⟨1, by simpa using d.neg_add_M_mem c hc' j⟩

theorem zsmul_mem_good (c : C) {σ : Finset C} {c' : C} (hc' : c' ∈ σ) (j : ι) (z : ℤ) :
    z • d.n c (d.β c' j) ∈ d.good c σ := by
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [natCast_zsmul]
    exact nsmul_mem (d.n_mem_good c σ _) m
  · rw [neg_smul, natCast_zsmul, ← smul_neg]
    exact nsmul_mem (d.neg_mem_good c hc' j) m

theorem n_other_mem_good (c : C) {σ : Finset C} {c' : C} (hc' : c' ∈ σ) (μ : Λ) :
    d.n c' μ ∈ d.good c σ := by
  rw [d.htrans c c' μ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine add_mem (d.n_mem_good c σ μ) (sum_mem fun j _ => ?_)
  rw [← neg_smul]
  exact d.zsmul_mem_good c hc' j _

theorem neg_other_mem_good (c : C) {σ : Finset C} {c₁ c₂ : C} (h₁ : c₁ ∈ σ) (h₂ : c₂ ∈ σ)
    (j : ι) : -(d.n c₁ (d.β c₂ j)) ∈ d.good c σ := by
  rw [d.htrans c c₁ (d.β c₂ j), neg_sub, sub_eq_add_neg]
  exact add_mem (sum_mem fun i _ => d.zsmul_mem_good c h₁ i _) (d.neg_mem_good c h₂ j)

/-- The elements which land in `A` after multiplication by a power of `u ∈ A`. -/
def denom {Λ : Type} (A : Subalgebra ℤ (Lau Λ)) (u : Lau Λ) (hu : u ∈ A) :
    Subalgebra ℤ (Lau Λ) where
  carrier := {z | ∃ k : ℕ, z * u ^ k ∈ A}
  mul_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact mul_mem hk hl
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have h : (a + b) * u ^ (k + l) = a * u ^ k * u ^ l + b * u ^ l * u ^ k := by
      rw [pow_add]; ring
    rw [h]
    exact add_mem (mul_mem hk (pow_mem hu l)) (mul_mem hl (pow_mem hu k))
  algebraMap_mem' r := ⟨0, by
    rw [pow_zero, mul_one]
    exact A.algebraMap_mem r⟩

theorem exists_mul_pow_mem {τ : Finset C} (σ : Finset C) {c : C} (hc : c ∈ τ) {z : Lau Λ}
    (hz : z ∈ d.ring σ) : ∃ k : ℕ, z * mono (d.M c σ) ^ k ∈ d.ring τ := by
  have key : ∀ a ∈ d.good c σ, mono a ∈ denom (d.ring τ) _ (d.mono_M_mem hc σ) := by
    rintro a ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← mono_nsmul, ← mono_add]
    exact d.mono_mem hc _ hk
  have h : d.ring σ ≤ denom (d.ring τ) _ (d.mono_M_mem hc σ) := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨c₁, h₁, μ, rfl⟩ | ⟨c₁, h₁, c₂, h₂, j, rfl⟩)
    · exact key _ (d.n_other_mem_good c h₁ μ)
    · exact key _ (d.neg_other_mem_good c h₁ h₂ j)
  exact h hz

theorem mono_neg_M_mem {σ : Finset C} {c : C} (hc : c ∈ σ) : mono (-(d.M c σ)) ∈ d.ring σ := by
  have h : -(d.M c σ) ∈ expo (d.ring σ) := by
    rw [M, ← Finset.sum_neg_distrib]
    refine sum_mem fun c' hc' => ?_
    rw [← Finset.sum_neg_distrib]
    exact sum_mem fun j _ => Algebra.subset_adjoin (Or.inr ⟨c, hc, c', hc', j, rfl⟩)
  exact h

theorem isLocalization_away {τ σ : Finset C} (hτσ : τ ⊆ σ) {c : C} (hc : c ∈ τ) :
    @IsLocalization.Away (d.ring τ) _ ⟨mono (d.M c σ), d.mono_M_mem hc σ⟩ (d.ring σ) _
      (Subalgebra.inclusion (d.ring_mono hτσ)).toRingHom.toAlgebra := by
  let _ : Algebra (d.ring τ) (d.ring σ) :=
    (Subalgebra.inclusion (d.ring_mono hτσ)).toRingHom.toAlgebra
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    have hu : IsUnit (algebraMap (d.ring τ) (d.ring σ)
        ⟨mono (d.M c σ), d.mono_M_mem hc σ⟩) := by
      refine IsUnit.of_mul_eq_one ⟨mono (-(d.M c σ)), d.mono_neg_M_mem (hτσ hc)⟩ ?_
      apply Subtype.ext
      change mono (d.M c σ) * mono (-(d.M c σ)) = 1
      rw [← mono_add, add_neg_cancel, mono_zero]
    change IsUnit (algebraMap (d.ring τ) (d.ring σ) (_ ^ k))
    rw [map_pow]
    exact hu.pow k
  · rintro ⟨z, hz⟩
    obtain ⟨k, hk⟩ := d.exists_mul_pow_mem σ hc hz
    exact ⟨(⟨_, hk⟩, ⟨_, k, rfl⟩), Subtype.ext rfl⟩
  · intro x y h
    have : x = y := Subalgebra.inclusion_injective (d.ring_mono hτσ) h
    exact ⟨1, by rw [this]⟩


end Data

namespace Data

variable {Λ ι C : Type} [Fintype ι] (d : Data Λ ι C)

/-- The chart map from the polynomial ring in the non-basis coordinates. -/
noncomputable def chartHom (c : C) :
    MvPolynomial {μ : Λ // μ ∉ Set.range (d.β c)} ℤ →ₐ[ℤ] Lau Λ :=
  MvPolynomial.aeval (fun μ => mono (d.n c μ.1))

@[simp] theorem chartHom_X (c : C) (μ : {μ : Λ // μ ∉ Set.range (d.β c)}) :
    d.chartHom c (MvPolynomial.X μ) = mono (d.n c μ.1) :=
  MvPolynomial.aeval_X _ _

theorem n_apply_of_notMem (c : C) (μ ν : Λ) (hν : ν ∉ Set.range (d.β c)) :
    d.n c μ ν = Finsupp.single μ (1 : ℤ) ν := by
  have h : ∀ j, Finsupp.single (d.β c j) (1 : ℤ) ν = 0 := fun j =>
    Finsupp.single_eq_of_ne (fun e => hν ⟨j, e.symm⟩)
  rw [d.hn, Finsupp.sub_apply, Finsupp.finsetSum_apply,
    Finset.sum_eq_zero (fun j _ => by rw [Finsupp.smul_apply, h, smul_zero]), sub_zero]

/-- The exponent in `Lau Λ` of a monomial in the chart coordinates. -/
noncomputable def chartExp (c : C) (a : {μ : Λ // μ ∉ Set.range (d.β c)} →₀ ℕ) : Λ →₀ ℤ :=
  ∑ μ ∈ a.support, a μ • d.n c μ.1

theorem chartExp_apply (c : C) (a : {μ : Λ // μ ∉ Set.range (d.β c)} →₀ ℕ)
    (ν : {μ : Λ // μ ∉ Set.range (d.β c)}) : d.chartExp c a ν.1 = a ν := by
  rw [chartExp, Finsupp.finsetSum_apply, Finset.sum_eq_single ν]
  · rw [Finsupp.smul_apply, d.n_apply_of_notMem c _ _ ν.2, Finsupp.single_eq_same]
    simp
  · intro μ _ hμ
    rw [Finsupp.smul_apply, d.n_apply_of_notMem c _ _ ν.2,
      Finsupp.single_eq_of_ne (fun e => hμ (Subtype.ext e.symm)), smul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, zero_smul, Finsupp.zero_apply]

theorem chartExp_injective (c : C) : Function.Injective (d.chartExp c) := by
  intro a b h
  ext ν
  have h1 := d.chartExp_apply c a ν
  rw [h, d.chartExp_apply c b ν] at h1
  exact_mod_cast h1.symm

theorem chartHom_monomial (c : C) (a : {μ : Λ // μ ∉ Set.range (d.β c)} →₀ ℕ) (r : ℤ) :
    d.chartHom c (MvPolynomial.monomial a r) = AddMonoidAlgebra.single (d.chartExp c a) r := by
  have h : (a.prod fun i k => mono (d.n c i.1) ^ k) = mono (d.chartExp c a) := by
    rw [chartExp, mono_sum, Finsupp.prod]
    exact Finset.prod_congr rfl fun i _ => (mono_nsmul _ _).symm
  rw [chartHom, MvPolynomial.aeval_monomial, h, ← Algebra.smul_def, mono,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem chartHom_eq_mapDomain (c : C)
    (p : MvPolynomial {μ : Λ // μ ∉ Set.range (d.β c)} ℤ) :
    d.chartHom c p = AddMonoidAlgebra.mapDomain (d.chartExp c) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial a r =>
    rw [chartHom_monomial]
    exact AddMonoidAlgebra.mapDomain_single.symm
  | add p q hp hq =>
    rw [map_add, hp, hq]
    exact (AddMonoidAlgebra.mapDomain_add _ _ _).symm

theorem chartHom_injective (c : C) : Function.Injective (d.chartHom c) := by
  intro p q h
  rw [chartHom_eq_mapDomain, chartHom_eq_mapDomain] at h
  exact AddMonoidAlgebra.mapDomain_injective (d.chartExp_injective c) h

theorem chartHom_range (c : C) : (d.chartHom c).range = d.ring {c} := by
  rw [chartHom, MvPolynomial.aeval_range, ring]
  apply le_antisymm
  · apply Algebra.adjoin_mono
    rintro x ⟨μ, rfl⟩
    exact Or.inl ⟨c, Finset.mem_singleton_self c, μ.1, rfl⟩
  · rw [Algebra.adjoin_le_iff]
    rintro x (⟨c', hc, μ, rfl⟩ | ⟨c', hc, c'', hc', j, rfl⟩)
    · obtain rfl := Finset.mem_singleton.mp hc
      by_cases hμ : μ ∈ Set.range (d.β c')
      · obtain ⟨j, rfl⟩ := hμ
        rw [d.hβ, mono_zero]
        exact Subalgebra.one_mem _
      · exact Algebra.subset_adjoin ⟨⟨μ, hμ⟩, rfl⟩
    · obtain rfl := Finset.mem_singleton.mp hc
      obtain rfl := Finset.mem_singleton.mp hc'
      rw [d.hβ, neg_zero, mono_zero]
      exact Subalgebra.one_mem _

/-- The ring of a single chart is a polynomial ring in the non-basis coordinates. -/
noncomputable def chartEquiv (c : C) :
    MvPolynomial {μ : Λ // μ ∉ Set.range (d.β c)} ℤ ≃ₐ[ℤ] d.ring {c} :=
  (AlgEquiv.ofInjective (d.chartHom c) (d.chartHom_injective c)).trans
    (Subalgebra.equivOfEq _ _ (d.chartHom_range c))

@[simp] theorem coe_chartEquiv (c : C)
    (p : MvPolynomial {μ : Λ // μ ∉ Set.range (d.β c)} ℤ) :
    (d.chartEquiv c p : Lau Λ) = d.chartHom c p := rfl

theorem coe_chartEquiv_X (c : C) (μ : {μ : Λ // μ ∉ Set.range (d.β c)}) :
    (d.chartEquiv c (MvPolynomial.X μ) : Lau Λ) = mono (d.n c μ.1) := by
  simp

end Data

namespace Data

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {Λ ι C : Type} [Fintype ι] (d : Data Λ ι C)

/-- Index poset of the target: nonempty sets of charts, ordered by reverse inclusion. -/
def Idx (C : Type) : Type := {σ : Finset C // σ.Nonempty}

instance (C : Type) : Preorder (Idx C) where
  le a b := b.1 ⊆ a.1
  le_refl a := Finset.Subset.refl _
  le_trans a b c h1 h2 := h2.trans h1

/-- The affine scheme of an overlap ring. -/
noncomputable def specRing (σ : Finset C) : Scheme.{0} := Spec (CommRingCat.of (d.ring σ))

/-- The open immersion between overlap schemes. -/
noncomputable def specMap {σ τ : Finset C} (h : τ ⊆ σ) : d.specRing σ ⟶ d.specRing τ :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (d.ring_mono h)).toRingHom)

theorem specMap_id (σ : Finset C) : d.specMap (Finset.Subset.refl σ) = 𝟙 _ := by
  change Spec.map _ = 𝟙 (Spec (CommRingCat.of (d.ring σ)))
  rw [← Spec.map_id]
  rfl

theorem specMap_comp {σ τ ρ : Finset C} (h1 : τ ⊆ σ) (h2 : ρ ⊆ τ) :
    d.specMap h1 ≫ d.specMap h2 = d.specMap (h2.trans h1) := by
  have h : CommRingCat.ofHom (Subalgebra.inclusion (d.ring_mono h2)).toRingHom ≫
      CommRingCat.ofHom (Subalgebra.inclusion (d.ring_mono h1)).toRingHom =
      CommRingCat.ofHom (Subalgebra.inclusion (d.ring_mono (h2.trans h1))).toRingHom :=
    CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map h)

/-- The diagram of the target over `S`. -/
noncomputable def diagram (S : Scheme.{0}) : Idx C ⥤ Scheme.{0} where
  obj σ := pullback (terminal.from S) (terminal.from (d.specRing σ.1))
  map {σ τ} h := pullback.map _ _ _ _ (𝟙 S) (d.specMap (leOfHom h)) (𝟙 _)
    (by simp) (by simp)
  map_id σ := by
    rw [d.specMap_id]
    simp
  map_comp {σ τ ρ} f g := by
    apply pullback.hom_ext
    · simp only [pullback.map, Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
    · simp only [pullback.map, Category.assoc]
      erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc]
      rw [Category.assoc, d.specMap_comp]

end Data

end OMA.T


namespace OMA.T.Data

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {Λ ι C : Type} [Fintype ι] (d : Data Λ ι C)

/-! ### The transition maps are open immersions -/

theorem isOpenImmersion_specMap {σ τ : Finset C} (h : τ ⊆ σ) (hτ : τ.Nonempty) :
    IsOpenImmersion (d.specMap h) := by
  obtain ⟨c, hc⟩ := hτ
  let _ : Algebra (d.ring τ) (d.ring σ) :=
    (Subalgebra.inclusion (d.ring_mono h)).toRingHom.toAlgebra
  have := d.isLocalization_away h hc
  exact IsOpenImmersion.of_isLocalization (R := d.ring τ) (S := d.ring σ)
    ⟨mono (d.M c σ), d.mono_M_mem hc σ⟩

instance isOpenImmersion_diagram_map (S : Scheme.{0}) {σ τ : Idx C} (f : σ ⟶ τ) :
    IsOpenImmersion ((d.diagram S).map f) := by
  have := d.isOpenImmersion_specMap (leOfHom f) τ.2
  exact Scheme.pullback_map_isOpenImmersion _ _ _ _ (𝟙 S) (d.specMap (leOfHom f)) (𝟙 _)
    (by simp) (by simp)

/-! ### The diagram is locally directed -/

theorem mem_range_specMap {σ τ : Finset C} (h : τ ⊆ σ) {c : C} (hc : c ∈ τ)
    (p : PrimeSpectrum (d.ring τ)) :
    p ∈ Set.range (d.specMap h) ↔
      (⟨mono (d.M c σ), d.mono_M_mem hc σ⟩ : d.ring τ) ∉ p.asIdeal := by
  let _ : Algebra (d.ring τ) (d.ring σ) :=
    (Subalgebra.inclusion (d.ring_mono h)).toRingHom.toAlgebra
  have := d.isLocalization_away h hc
  have key := PrimeSpectrum.localization_away_comap_range (d.ring σ)
    (⟨mono (d.M c σ), d.mono_M_mem hc σ⟩ : d.ring τ)
  exact Set.ext_iff.mp key p

theorem mem_range_specMap_union [DecidableEq C] {σ σ' τ : Finset C} (hτ : τ.Nonempty)
    (h : τ ⊆ σ) (h' : τ ⊆ σ') (h'' : τ ⊆ σ ∪ σ') (p : PrimeSpectrum (d.ring τ))
    (hp : p ∈ Set.range (d.specMap h)) (hp' : p ∈ Set.range (d.specMap h')) :
    p ∈ Set.range (d.specMap h'') := by
  obtain ⟨c, hc⟩ := hτ
  rw [d.mem_range_specMap _ hc] at hp hp' ⊢
  have e1 : d.M c (σ ∪ σ') = d.M c σ + d.M c (σ' \ σ) := by
    rw [M, M, M, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  have e2 : d.M c σ' = d.M c (σ' \ σ) + d.M c (σ' ∩ σ) := by
    rw [M, M, M, ← Finset.sum_union (Finset.disjoint_sdiff_inter σ' σ),
      Finset.sdiff_union_inter]
  intro hmem
  have m1 : (⟨mono (d.M c (σ ∪ σ')), d.mono_M_mem hc _⟩ : d.ring τ) =
      ⟨mono (d.M c σ), d.mono_M_mem hc _⟩ * ⟨mono (d.M c (σ' \ σ)), d.mono_M_mem hc _⟩ :=
    Subtype.ext ((congrArg mono e1).trans (mono_add _ _))
  have m2 : (⟨mono (d.M c σ'), d.mono_M_mem hc _⟩ : d.ring τ) =
      ⟨mono (d.M c (σ' \ σ)), d.mono_M_mem hc _⟩ * ⟨mono (d.M c (σ' ∩ σ)), d.mono_M_mem hc _⟩ :=
    Subtype.ext ((congrArg mono e2).trans (mono_add _ _))
  rw [m1] at hmem
  rcases p.isPrime.mem_or_mem hmem with h1 | h1
  · exact hp h1
  · rw [m2] at hp'
    exact hp' (p.asIdeal.mul_mem_right _ h1)

theorem mem_range_diagram_map (S : Scheme.{0}) {σ τ : Idx C} (f : σ ⟶ τ)
    (x : (d.diagram S).obj τ) :
    x ∈ Set.range ((d.diagram S).map f) ↔
      (pullback.snd (terminal.from S) (terminal.from (d.specRing τ.1))) x ∈
        Set.range (d.specMap (leOfHom f)) := by
  have h := Scheme.Pullback.range_map (terminal.from S) (terminal.from (d.specRing σ.1))
    (terminal.from S) (terminal.from (d.specRing τ.1)) (𝟙 S) (d.specMap (leOfHom f)) (𝟙 _)
    (by simp) (by simp)
  refine (Set.ext_iff.mp h x).trans ⟨fun hx => hx.2, fun hx => ⟨?_, hx⟩⟩
  exact ⟨_, rfl⟩

theorem exists_diagram_lift (S : Scheme.{0}) {i j k : Idx C} (fi : i ⟶ k) (fj : j ⟶ k)
    (xi : (d.diagram S).obj i) (xj : (d.diagram S).obj j)
    (hx : (d.diagram S).map fi xi = (d.diagram S).map fj xj) :
    ∃ (l : Idx C) (fli : l ⟶ i) (flj : l ⟶ j) (x : (d.diagram S).obj l),
      (d.diagram S).map fli x = xi ∧ (d.diagram S).map flj x = xj := by
  classical
  let l : Idx C := ⟨i.1 ∪ j.1, i.2.mono Finset.subset_union_left⟩
  let fli : l ⟶ i := homOfLE (show i.1 ⊆ i.1 ∪ j.1 from Finset.subset_union_left)
  let flj : l ⟶ j := homOfLE (show j.1 ⊆ i.1 ∪ j.1 from Finset.subset_union_right)
  have h1 := (d.mem_range_diagram_map S fi _).mp ⟨xi, rfl⟩
  have h2 := (d.mem_range_diagram_map S fj _).mp ⟨xj, rfl⟩
  rw [← hx] at h2
  let g : l ⟶ k := fli ≫ fi
  have h3 : k.1 ⊆ i.1 ∪ j.1 := leOfHom g
  obtain ⟨y, hy⟩ := (d.mem_range_diagram_map S g _).mpr
    (d.mem_range_specMap_union k.2 (leOfHom fi) (leOfHom fj) h3 _ h1 h2)
  refine ⟨l, fli, flj, y, ?_, ?_⟩
  · apply ((d.diagram S).map fi).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← Functor.map_comp]
    exact hy
  · apply ((d.diagram S).map fj).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, ← hx]
    exact hy

instance isLocallyDirected_diagram (S : Scheme.{0}) :
    ((d.diagram S) ⋙ Scheme.forget).IsLocallyDirected where
  cond fi fj xi xj hx := d.exists_diagram_lift S fi fj xi xj hx

/-! ### Single charts are affine spaces -/

/-- The chart ring as a polynomial ring over the lifted integers, as used by affine space. -/
noncomputable def chartRingIso (c : C) :
    CommRingCat.of (MvPolynomial {μ : Λ // μ ∉ Set.range (d.β c)} (ULift.{0} ℤ)) ≅
      CommRingCat.of (d.ring {c}) :=
  ((MvPolynomial.mapEquiv _ ULift.ringEquiv).trans (d.chartEquiv c).toRingEquiv).toCommRingCatIso

theorem chartRingIso_hom_X (c : C) (μ : {μ : Λ // μ ∉ Set.range (d.β c)}) :
    (d.chartRingIso c).hom (MvPolynomial.X μ) = d.chartEquiv c (MvPolynomial.X μ) := by
  change d.chartEquiv c (MvPolynomial.map _ (MvPolynomial.X μ)) = _
  rw [MvPolynomial.map_X]

/-- The index of a single chart. -/
def single (c : C) : Idx C := ⟨{c}, Finset.singleton_nonempty c⟩

/-- The spectrum of a chart ring is the integral affine space. -/
noncomputable def specChart (c : C) : d.specRing {c} ⟶
    Spec (CommRingCat.of (MvPolynomial {μ : Λ // μ ∉ Set.range (d.β c)} (ULift.{0} ℤ))) :=
  Spec.map (d.chartRingIso c).hom

instance isIso_specChart (c : C) : IsIso (d.specChart c) :=
  inferInstanceAs (IsIso (Spec.map (d.chartRingIso c).hom))

/-- Base change to `S` of a morphism of absolute schemes. -/
noncomputable def baseMap (S : Scheme.{0}) {Y Z : Scheme.{0}} (g : Y ⟶ Z) :
    pullback (terminal.from S) (terminal.from Y) ⟶ pullback (terminal.from S) (terminal.from Z) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g) (terminal.hom_ext _ _)

theorem baseMap_fst (S : Scheme.{0}) {Y Z : Scheme.{0}} (g : Y ⟶ Z) :
    baseMap S g ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

theorem baseMap_snd (S : Scheme.{0}) {Y Z : Scheme.{0}} (g : Y ⟶ Z) :
    baseMap S g ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g :=
  pullback.lift_snd _ _ _

instance isIso_baseMap (S : Scheme.{0}) {Y Z : Scheme.{0}} (g : Y ⟶ Z) [IsIso g] :
    IsIso (baseMap S g) := by
  refine ⟨baseMap S (inv g), ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, baseMap_fst, baseMap_fst, Category.id_comp]
    · rw [Category.assoc, baseMap_snd, ← Category.assoc, baseMap_snd, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, baseMap_fst, baseMap_fst, Category.id_comp]
    · rw [Category.assoc, baseMap_snd, ← Category.assoc, baseMap_snd, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- The part of the diagram over a single chart is an affine space. -/
noncomputable def chartIso (S : Scheme.{0}) (c : C) :
    (d.diagram S).obj (single c) ≅ 𝔸({μ : Λ // μ ∉ Set.range (d.β c)}; S) :=
  @asIso _ _ _ _ (baseMap S (d.specChart c)) (isIso_baseMap S (d.specChart c))

theorem chartIso_hom_over (S : Scheme.{0}) (c : C) :
    (d.chartIso S c).hom ≫ 𝔸({μ : Λ // μ ∉ Set.range (d.β c)}; S) ↘ S =
      pullback.fst (terminal.from S) (terminal.from (d.specRing {c})) :=
  baseMap_fst S (d.specChart c)

theorem chartIso_hom_toSpecMvPoly (S : Scheme.{0}) (c : C) :
    (d.chartIso S c).hom ≫ AffineSpace.toSpecMvPoly _ S =
      pullback.snd (terminal.from S) (terminal.from (d.specRing {c})) ≫ d.specChart c :=
  baseMap_snd S (d.specChart c)

theorem specChart_appTop_X (c : C) (μ : {μ : Λ // μ ∉ Set.range (d.β c)}) :
    (d.specChart c).appTop ((Scheme.ΓSpecIso (CommRingCat.of
      (MvPolynomial {μ : Λ // μ ∉ Set.range (d.β c)} (ULift.{0} ℤ)))).inv (MvPolynomial.X μ)) =
      (Scheme.ΓSpecIso (CommRingCat.of (d.ring {c}))).inv
        (d.chartEquiv c (MvPolynomial.X μ)) := by
  rw [← chartRingIso_hom_X]
  have h := Scheme.ΓSpecIso_inv_naturality (d.chartRingIso c).hom
  exact (congrArg (fun g => g.hom (MvPolynomial.X μ)) h).symm

/-- The affine coordinates on a chart are the functions given by the chart coordinates. -/
theorem chartIso_hom_appTop_coord (S : Scheme.{0}) (c : C)
    (μ : {μ : Λ // μ ∉ Set.range (d.β c)}) :
    (d.chartIso S c).hom.appTop (AffineSpace.coord S μ) =
      (pullback.snd (terminal.from S) (terminal.from (d.specRing {c}))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (d.ring {c}))).inv
          (d.chartEquiv c (MvPolynomial.X μ))) := by
  change AffineSpace.toSpecMvPolyIntEquiv _
    ((d.chartIso S c).hom ≫ AffineSpace.toSpecMvPoly _ S) μ = _
  rw [chartIso_hom_toSpecMvPoly]
  exact congrArg (pullback.snd (terminal.from S) (terminal.from (d.specRing {c}))).appTop
    (d.specChart_appTop_X c μ)

/-! ### The target -/

theorem isIso_reindex {m n : Type} (e : m ≃ n) (S : Scheme.{0}) :
    IsIso (AffineSpace.reindex e S) := by
  refine ⟨AffineSpace.reindex e.symm S, ?_, ?_⟩
  · refine AffineSpace.hom_ext (by simp) fun i => ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
      AffineSpace.reindex_appTop_coord, e.apply_symm_apply]
    simp
  · refine AffineSpace.hom_ext (by simp) fun i => ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
      AffineSpace.reindex_appTop_coord, e.symm_apply_apply]
    simp

theorem diagram_map_fst (S : Scheme.{0}) {σ τ : Idx C} (f : σ ⟶ τ) :
    (d.diagram S).map f ≫ pullback.fst (terminal.from S) (terminal.from (d.specRing τ.1)) =
      pullback.fst (terminal.from S) (terminal.from (d.specRing σ.1)) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem quasiCompact_fst (S : Scheme.{0}) (σ : Finset C) :
    QuasiCompact (pullback.fst (terminal.from S) (terminal.from (d.specRing σ))) := by
  have h : QuasiCompact (terminal.from (Spec (CommRingCat.of (d.ring σ)))) := inferInstance
  have : QuasiCompact (terminal.from (d.specRing σ)) := h
  infer_instance

/-- Every member of the diagram is open in an affine space over the base. -/
theorem exists_openImmersion_affineSpace [Finite Λ] (S : Scheme.{0}) (σ : Idx C) :
    ∃ (n : ℕ) (v : (d.diagram S).obj σ ⟶ 𝔸(Fin n; S)), IsOpenImmersion v ∧
      v ≫ 𝔸(Fin n; S) ↘ S =
        pullback.fst (terminal.from S) (terminal.from (d.specRing σ.1)) := by
  obtain ⟨c, hc⟩ := σ.2
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {μ : Λ // μ ∉ Set.range (d.β c)}
  let f : σ ⟶ single c :=
    homOfLE (show {c} ⊆ σ.1 from Finset.singleton_subset_iff.mpr hc)
  have := isIso_reindex e.symm S
  refine ⟨n, (d.diagram S).map f ≫ (d.chartIso S c).hom ≫ AffineSpace.reindex e.symm S,
    inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, AffineSpace.reindex_over, chartIso_hom_over]
  exact d.diagram_map_fst S f

theorem exists_target [Finite C] [Finite Λ] [Nonempty C] (S : Scheme.{0}) :
    ∃ q : colimit (d.diagram S) ⟶ S,
      (∀ σ, colimit.ι (d.diagram S) σ ≫ q =
        pullback.fst (terminal.from S) (terminal.from (d.specRing σ.1))) ∧
      LocallyOfFiniteType q ∧ QuasiCompact q ∧ OMA.H39.LocallyAffineSpace q ∧
      ∃ s : S ⟶ colimit (d.diagram S), s ≫ q = 𝟙 S := by
  have : Finite (Idx C) := inferInstanceAs (Finite {σ : Finset C // σ.Nonempty})
  choose n v hv hvS using d.exists_openImmersion_affineSpace S
  obtain ⟨q, hq, h1, h2, h3⟩ := OMA.H39.colimit_interface (d.diagram S)
    (fun σ => pullback.fst (terminal.from S) (terminal.from (d.specRing σ.1)))
    (fun f => d.diagram_map_fst S f) n v hv hvS (fun σ => d.quasiCompact_fst S σ.1)
  refine ⟨q, hq, h1, h2, h3, ?_⟩
  obtain ⟨c⟩ := ‹Nonempty C›
  refine ⟨AffineSpace.homOfVector (𝟙 S) 0 ≫ (d.chartIso S c).inv ≫
    colimit.ι (d.diagram S) (single c), ?_⟩
  have hc : colimit.ι (d.diagram S) (single c) ≫ q =
    pullback.fst (terminal.from S) (terminal.from (d.specRing {c})) := hq (single c)
  rw [Category.assoc, Category.assoc, hc, ← d.chartIso_hom_over S c, Iso.inv_hom_id_assoc,
    AffineSpace.homOfVector_over]

end OMA.T.Data


namespace OMA.T.Data

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- `f` is regular on `U`: a section over `U` whose germs give `f`. -/
def RegOn {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) (f : X.functionField) : Prop :=
  ∃ s : Γ(X, U), ∀ (x : X) (hx : x ∈ U),
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) = f

theorem section_unique {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {f : X.functionField}
    {s t : Γ(X, U)}
    (hs : ∀ (x : X) (hx : x ∈ U),
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) = f)
    (ht : ∀ (x : X) (hx : x ∈ U),
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx t) = f) :
    s = t := by
  refine TopCat.Presheaf.section_ext X.sheaf U s t fun x hx => ?_
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have h : s = t := by
    apply X.germToFunctionField_injective U
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hx,
      ← Scheme.algebraMap_germ_eq_germToFunctionField X hx, hs x hx, ht x hx]
  rw [h]

theorem germ_restrict {X : Scheme.{0}} [IsIntegral X] {U V : X.Opens} (h : U ≤ V)
    {f : X.functionField} {s : Γ(X, V)}
    (hs : ∀ (x : X) (hx : x ∈ V),
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ V x hx s) = f)
    (x : X) (hx : x ∈ U) :
    algebraMap (X.presheaf.stalk x) X.functionField
      (X.presheaf.germ U x hx (X.presheaf.map (homOfLE h).op s)) = f := by
  rw [← hs x (h hx)]
  exact congrArg _ (X.presheaf.germ_res_apply (homOfLE h) x hx s)

theorem RegOn.mono {X : Scheme.{0}} [IsIntegral X] {U V : X.Opens} (h : U ≤ V)
    {f : X.functionField} (hf : RegOn V f) : RegOn U f :=
  hf.imp' _ fun _ hs => germ_restrict h hs

/-- The rational functions which are regular on `U`. -/
def regSub {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) : Subalgebra ℤ X.functionField where
  carrier := {f | RegOn U f}
  mul_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s * t, fun x hx => by rw [map_mul, map_mul, hs, ht]⟩
  add_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s + t, fun x hx => by rw [map_add, map_add, hs, ht]⟩
  algebraMap_mem' r := ⟨(r : Γ(X, U)), fun x hx => by
    rw [map_intCast, map_intCast, eq_intCast]⟩

/-- The ring map to the function field given by a character. -/
noncomputable def Theta {Λ : Type} {K : Type} [CommRing K]
    (χ : Multiplicative (Λ →₀ ℤ) →* K) : Lau Λ →ₐ[ℤ] K :=
  AddMonoidAlgebra.lift ℤ K (Λ →₀ ℤ) χ

theorem Theta_mono {Λ : Type} {K : Type} [CommRing K]
    (χ : Multiplicative (Λ →₀ ℤ) →* K) (a : Λ →₀ ℤ) :
    Theta χ (mono a) = χ (Multiplicative.ofAdd a) := by
  rw [Theta, mono, AddMonoidAlgebra.lift_single, one_smul]

variable {Λ ι C : Type} [Fintype ι] (d : Data Λ ι C)

theorem gen_mem (c : C) (μ : Λ) : mono (d.n c μ) ∈ d.ring {c} :=
  Algebra.subset_adjoin (Or.inl ⟨c, Finset.mem_singleton_self c, μ, rfl⟩)

theorem reg_ring {Y₀ : Scheme.{0}} [IsIntegral Y₀]
    (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField) (Y : C → Y₀.Opens)
    (hR1 : ∀ c μ, RegOn (Y c) (χ (Multiplicative.ofAdd (d.n c μ))))
    (hR2 : ∀ c c' j, RegOn (Y c ⊓ Y c') (χ (Multiplicative.ofAdd (-(d.n c (d.β c' j))))))
    {σ : Finset C} {U : Y₀.Opens} (hU : ∀ c ∈ σ, U ≤ Y c) (z : d.ring σ) :
    RegOn U (Theta χ z.1) := by
  have h : d.ring σ ≤ (regSub U).comap (Theta χ) := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨c, hc, μ, rfl⟩ | ⟨c, hc, c', hc', j, rfl⟩)
    · change RegOn U (Theta χ (mono _))
      rw [Theta_mono]
      exact (hR1 c μ).mono (hU c hc)
    · change RegOn U (Theta χ (mono _))
      rw [Theta_mono]
      exact (hR2 c c' j).mono (le_inf (hU c hc) (hU c' hc'))
  exact h z.2

/-- The germs of the values of `θ` are given by the character `χ`. -/
def Fits {Y₀ : Scheme.{0}} [IsIntegral Y₀] (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField)
    {σ : Finset C} {U : Y₀.Opens} (θ : d.ring σ →+* Γ(Y₀, U)) : Prop :=
  ∀ (z : d.ring σ) (x : Y₀) (hx : x ∈ U),
    algebraMap (Y₀.presheaf.stalk x) Y₀.functionField (Y₀.presheaf.germ U x hx (θ z)) =
      Theta χ z.1

theorem exists_theta {Y₀ : Scheme.{0}} [IsIntegral Y₀]
    (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField) (Y : C → Y₀.Opens)
    (hR1 : ∀ c μ, RegOn (Y c) (χ (Multiplicative.ofAdd (d.n c μ))))
    (hR2 : ∀ c c' j, RegOn (Y c ⊓ Y c') (χ (Multiplicative.ofAdd (-(d.n c (d.β c' j))))))
    {σ : Finset C} {U : Y₀.Opens} (hU : ∀ c ∈ σ, U ≤ Y c) :
    ∃ θ : d.ring σ →+* Γ(Y₀, U), d.Fits χ θ := by
  choose s hs using d.reg_ring χ Y hR1 hR2 hU
  refine ⟨{ toFun := s, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hs⟩
  · refine section_unique (hs 1) fun x hx => ?_
    rw [map_one, map_one]
    exact (map_one (Theta χ)).symm
  · intro a b
    refine section_unique (hs (a * b)) fun x hx => ?_
    rw [map_mul, map_mul, hs, hs]
    exact (map_mul (Theta χ) _ _).symm
  · refine section_unique (hs 0) fun x hx => ?_
    rw [map_zero, map_zero]
    exact (map_zero (Theta χ)).symm
  · intro a b
    refine section_unique (hs (a + b)) fun x hx => ?_
    rw [map_add, map_add, hs, hs]
    exact (map_add (Theta χ) _ _).symm

/-- The affine component of the map to an overlap scheme. -/
noncomputable def psiSnd {Y₀ : Scheme.{0}} {σ : Finset C} {U : Y₀.Opens}
    (θ : d.ring σ →+* Γ(Y₀, U)) : U.toScheme ⟶ d.specRing σ :=
  U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom θ)

/-- The map to an overlap scheme. -/
noncomputable def psi {S Y₀ : Scheme.{0}} (g₀ : Y₀ ⟶ S) (σ : Idx C) {U : Y₀.Opens}
    (θ : d.ring σ.1 →+* Γ(Y₀, U)) : U.toScheme ⟶ (d.diagram S).obj σ :=
  pullback.lift (U.ι ≫ g₀) (d.psiSnd θ) (terminal.hom_ext _ _)

theorem psi_fst {S Y₀ : Scheme.{0}} (g₀ : Y₀ ⟶ S) (σ : Idx C) {U : Y₀.Opens}
    (θ : d.ring σ.1 →+* Γ(Y₀, U)) :
    d.psi g₀ σ θ ≫ pullback.fst (terminal.from S) (terminal.from (d.specRing σ.1)) =
      U.ι ≫ g₀ :=
  pullback.lift_fst _ _ _

theorem psi_snd {S Y₀ : Scheme.{0}} (g₀ : Y₀ ⟶ S) (σ : Idx C) {U : Y₀.Opens}
    (θ : d.ring σ.1 →+* Γ(Y₀, U)) :
    d.psi g₀ σ θ ≫ pullback.snd (terminal.from S) (terminal.from (d.specRing σ.1)) =
      d.psiSnd θ :=
  pullback.lift_snd _ _ _

theorem theta_compat {Y₀ : Scheme.{0}} [IsIntegral Y₀]
    (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField) {σ τ : Finset C}
    {U V : Y₀.Opens} (hUV : U ≤ V) {θ : d.ring σ →+* Γ(Y₀, U)} {η : d.ring τ →+* Γ(Y₀, V)}
    (hθ : d.Fits χ θ) (hη : d.Fits χ η) (z : d.ring τ) (w : d.ring σ) (hw : w.1 = z.1) :
    Y₀.presheaf.map (homOfLE hUV).op (η z) = θ w := by
  refine section_unique (f := Theta χ z.1) (germ_restrict hUV (hη z)) fun x hx => ?_
  rw [hθ w x hx, hw]

theorem toSpec_compat {X : Scheme.{0}} {U V : X.Opens} (hUV : U ≤ V) {A B : CommRingCat.{0}}
    (a : A ⟶ Γ(X, V)) (b : B ⟶ Γ(X, U)) (r : A ⟶ B)
    (e : a ≫ X.presheaf.map (homOfLE hUV).op = r ≫ b) :
    X.homOfLE hUV ≫ V.toSpecΓ ≫ Spec.map a = (U.toSpecΓ ≫ Spec.map b) ≫ Spec.map r := by
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc, Category.assoc, ← Spec.map_comp,
    ← Spec.map_comp, e]

theorem ofHom_square {A B : Type} [CommRing A] [CommRing B] {G H : CommRingCat.{0}}
    (η : A →+* G) (θ : B →+* H) (r : A →+* B) (m : G ⟶ H) (h : ∀ z, m (η z) = θ (r z)) :
    CommRingCat.ofHom η ≫ m = CommRingCat.ofHom r ≫ CommRingCat.ofHom θ := by
  ext z
  exact h z

theorem inclusion_val {A : Type} [CommRing A] {P Q : Subalgebra ℤ A} (h : P ≤ Q) (z : P) :
    ((Subalgebra.inclusion h).toRingHom z).1 = z.1 := rfl

theorem theta_pointwise {Y₀ : Scheme.{0}} [IsIntegral Y₀]
    (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField) {σ τ : Finset C} (h : τ ⊆ σ)
    {U V : Y₀.Opens} (hUV : U ≤ V) {θ : d.ring σ →+* Γ(Y₀, U)} {η : d.ring τ →+* Γ(Y₀, V)}
    (hθ : d.Fits χ θ) (hη : d.Fits χ η) (z : d.ring τ) :
    Y₀.presheaf.map (homOfLE hUV).op (η z) =
      θ ((Subalgebra.inclusion (d.ring_mono h)).toRingHom z) :=
  d.theta_compat χ hUV hθ hη z _ (inclusion_val (d.ring_mono h) z)

theorem theta_square {Y₀ : Scheme.{0}} [IsIntegral Y₀]
    (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField) {σ τ : Finset C} (h : τ ⊆ σ)
    {U V : Y₀.Opens} (hUV : U ≤ V) {θ : d.ring σ →+* Γ(Y₀, U)} {η : d.ring τ →+* Γ(Y₀, V)}
    (hθ : d.Fits χ θ) (hη : d.Fits χ η) :
    CommRingCat.ofHom η ≫ Y₀.presheaf.map (homOfLE hUV).op =
      CommRingCat.ofHom (Subalgebra.inclusion (d.ring_mono h)).toRingHom ≫
        CommRingCat.ofHom θ :=
  ofHom_square _ _ _ _ (d.theta_pointwise χ h hUV hθ hη)

theorem psiSnd_square {Y₀ : Scheme.{0}} {σ τ : Finset C} (h : τ ⊆ σ)
    {U V : Y₀.Opens} (hUV : U ≤ V) {θ : d.ring σ →+* Γ(Y₀, U)} {η : d.ring τ →+* Γ(Y₀, V)}
    (e : CommRingCat.ofHom η ≫ Y₀.presheaf.map (homOfLE hUV).op =
      CommRingCat.ofHom (Subalgebra.inclusion (d.ring_mono h)).toRingHom ≫
        CommRingCat.ofHom θ) :
    Y₀.homOfLE hUV ≫ d.psiSnd η = d.psiSnd θ ≫ d.specMap h := by
  unfold psiSnd specMap
  exact toSpec_compat hUV _ _ _ e

theorem psiSnd_compat {Y₀ : Scheme.{0}} [IsIntegral Y₀]
    (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField) {σ τ : Finset C} (h : τ ⊆ σ)
    {U V : Y₀.Opens} (hUV : U ≤ V) {θ : d.ring σ →+* Γ(Y₀, U)} {η : d.ring τ →+* Γ(Y₀, V)}
    (hθ : d.Fits χ θ) (hη : d.Fits χ η) :
    Y₀.homOfLE hUV ≫ d.psiSnd η = d.psiSnd θ ≫ d.specMap h :=
  d.psiSnd_square h hUV (d.theta_square χ h hUV hθ hη)

theorem psi_compat {S Y₀ : Scheme.{0}} [IsIntegral Y₀] (g₀ : Y₀ ⟶ S)
    (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField) {σ τ : Idx C} (f : σ ⟶ τ)
    {U V : Y₀.Opens} (hUV : U ≤ V) {θ : d.ring σ.1 →+* Γ(Y₀, U)} {η : d.ring τ.1 →+* Γ(Y₀, V)}
    (hθ : d.Fits χ θ) (hη : d.Fits χ η) :
    Y₀.homOfLE hUV ≫ d.psi g₀ τ η = d.psi g₀ σ θ ≫ (d.diagram S).map f := by
  have m1 : (d.diagram S).map f ≫
      pullback.fst (terminal.from S) (terminal.from (d.specRing τ.1)) =
      pullback.fst (terminal.from S) (terminal.from (d.specRing σ.1)) :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have m2 : (d.diagram S).map f ≫
      pullback.snd (terminal.from S) (terminal.from (d.specRing τ.1)) =
      pullback.snd (terminal.from S) (terminal.from (d.specRing σ.1)) ≫ d.specMap (leOfHom f) :=
    pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (congrArg (Y₀.homOfLE hUV ≫ ·) (d.psi_fst g₀ τ η)).trans
      ((Y₀.homOfLE_ι_assoc hUV g₀).trans ((d.psi_fst g₀ σ θ).symm.trans
        (congrArg (d.psi g₀ σ θ ≫ ·) m1.symm)))
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (congrArg (Y₀.homOfLE hUV ≫ ·) (d.psi_snd g₀ τ η)).trans
      ((d.psiSnd_compat χ (leOfHom f) hUV hθ hη).trans
        ((congrArg (· ≫ d.specMap (leOfHom f)) (d.psi_snd g₀ σ θ).symm).trans
          ((Category.assoc _ _ _).trans (congrArg (d.psi g₀ σ θ ≫ ·) m2.symm))))

theorem psiSnd_appTop {Y₀ : Scheme.{0}} {σ : Finset C} {U : Y₀.Opens}
    (θ : d.ring σ →+* Γ(Y₀, U)) (z : d.ring σ) :
    (d.psiSnd θ).appTop ((Scheme.ΓSpecIso (CommRingCat.of (d.ring σ))).inv z) =
      U.topIso.inv (θ z) := by
  have e : (Scheme.ΓSpecIso (CommRingCat.of (d.ring σ))).inv ≫
      (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom θ)).appTop =
      CommRingCat.ofHom θ ≫ U.topIso.inv := by
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc,
      Scheme.Opens.toSpecΓ_appTop, Iso.inv_hom_id_assoc]
  exact congrArg (fun q => q.hom z) e

theorem exists_map {Λ ι C : Type} [Fintype ι] [Fintype C] [DecidableEq C] (d : Data Λ ι C)
    {S Y₀ : Scheme.{0}} [IsIntegral Y₀] (g₀ : Y₀ ⟶ S)
    [∀ {σ τ : Idx C} (f : σ ⟶ τ), IsOpenImmersion ((d.diagram S).map f)]
    [((d.diagram S) ⋙ Scheme.forget).IsLocallyDirected] [HasColimit (d.diagram S)]
    (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField)
    (Y : C → Y₀.Opens) (hY : ⨆ c, Y c = ⊤)
    (hR1 : ∀ c μ, RegOn (Y c) (χ (Multiplicative.ofAdd (d.n c μ))))
    (hR2 : ∀ c c' j, RegOn (Y c ⊓ Y c') (χ (Multiplicative.ofAdd (-(d.n c (d.β c' j)))))) :
    ∃ φ : Y₀ ⟶ colimit (d.diagram S),
      (∀ c, ∃ ψ : (Y c).toScheme ⟶ (d.diagram S).obj ⟨{c}, Finset.singleton_nonempty c⟩,
        (Y c).ι ≫ φ = ψ ≫ colimit.ι (d.diagram S) ⟨{c}, Finset.singleton_nonempty c⟩ ∧
        ψ ≫ pullback.fst (terminal.from S) (terminal.from (d.specRing {c})) = (Y c).ι ≫ g₀ ∧
        (∀ μ : Λ, ∀ s : Γ(Y₀, Y c), (∀ (x : Y₀) (hx : x ∈ Y c),
            algebraMap (Y₀.presheaf.stalk x) Y₀.functionField
              (Y₀.presheaf.germ (Y c) x hx s) = χ (Multiplicative.ofAdd (d.n c μ))) →
          (ψ ≫ pullback.snd (terminal.from S) (terminal.from (d.specRing {c}))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (d.ring {c}))).inv
              ⟨mono (d.n c μ), d.gen_mem c μ⟩) = (Y c).topIso.inv s)) ∧
      ∀ q : colimit (d.diagram S) ⟶ S,
        (∀ σ : Idx C, colimit.ι (d.diagram S) σ ≫ q =
          pullback.fst (terminal.from S) (terminal.from (d.specRing σ.1))) → φ ≫ q = g₀ := by
  have hθ : ∀ c, ∃ θ : d.ring {c} →+* Γ(Y₀, Y c), d.Fits χ θ := fun c =>
    d.exists_theta χ Y hR1 hR2 fun c' hc' => by rw [Finset.mem_singleton.mp hc']
  choose θ hθ using hθ
  let i : C → Idx C := fun c => ⟨{c}, Finset.singleton_nonempty c⟩
  let 𝒰 : Y₀.OpenCover := Y₀.openCoverOfIsOpenCover Y hY
  let leg : ∀ c : C, (Y c).toScheme ⟶ colimit (d.diagram S) := fun c =>
    d.psi g₀ (i c) (θ c) ≫ colimit.ι (d.diagram S) (i c)
  have hleg : ∀ c c' : C, pullback.fst (Y c).ι (Y c').ι ≫ leg c =
      pullback.snd (Y c).ι (Y c').ι ≫ leg c' := by
    intro c c'
    obtain ⟨η, hη⟩ := d.exists_theta χ Y hR1 hR2 (σ := {c, c'}) (U := Y c ⊓ Y c') (by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact inf_le_left
      · rw [Finset.mem_singleton.mp ha]
        exact inf_le_right)
    let k : Idx C := ⟨{c, c'}, Finset.insert_nonempty _ _⟩
    let f : k ⟶ i c := homOfLE (show ({c} : Finset C) ⊆ {c, c'} by simp)
    let f' : k ⟶ i c' := homOfLE (show ({c'} : Finset C) ⊆ {c, c'} by simp)
    have P := isPullback_opens_inf (Y c) (Y c')
    rw [← cancel_epi P.isoPullback.hom, IsPullback.isoPullback_hom_fst_assoc,
      IsPullback.isoPullback_hom_snd_assoc]
    change _ ≫ d.psi g₀ (i c) (θ c) ≫ _ = _ ≫ d.psi g₀ (i c') (θ c') ≫ _
    rw [← Category.assoc, ← Category.assoc, d.psi_compat g₀ χ f inf_le_left hη (hθ c),
      d.psi_compat g₀ χ f' inf_le_right hη (hθ c'), Category.assoc, Category.assoc,
      colimit.w, colimit.w]
  have hφ : ∀ c, (Y c).ι ≫ Scheme.Cover.glueMorphisms 𝒰 leg hleg = leg c := fun c =>
    Scheme.Cover.ι_glueMorphisms 𝒰 leg hleg c
  refine ⟨Scheme.Cover.glueMorphisms 𝒰 leg hleg, fun c => ⟨d.psi g₀ (i c) (θ c), hφ c,
    d.psi_fst g₀ (i c) (θ c), fun μ s hs => ?_⟩, fun q hq => ?_⟩
  · rw [d.psi_snd g₀ (i c) (θ c)]
    refine (d.psiSnd_appTop (θ c) ⟨mono (d.n c μ), d.gen_mem c μ⟩).trans ?_
    congr 1
    refine section_unique (hθ c _) fun x hx => ?_
    rw [hs x hx, Theta_mono]
  · refine Scheme.Cover.hom_ext 𝒰 _ _ fun c => ?_
    change (Y c).ι ≫ _ ≫ q = (Y c).ι ≫ g₀
    rw [← Category.assoc, hφ c]
    change (d.psi g₀ (i c) (θ c) ≫ _) ≫ q = _
    rw [Category.assoc, hq]
    exact d.psi_fst g₀ (i c) (θ c)

end OMA.T.Data


namespace OMA.H48

open AlgebraicGeometry CategoryTheory

section Alg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Coordinates of a weight in the basis of a chart. -/
def K (j0 : ι) (m : ι → ℤ) : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) where
  toFun w := w - (∑ i, m i * w i) • Pi.single j0 1
  map_add' v w := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]
    abel
  map_smul' k w := by
    have h : ∑ i, m i * (k • w) i = k * ∑ i, m i * w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h, RingHom.id_apply, smul_sub, mul_smul]

theorem K_apply (j0 : ι) (m w : ι → ℤ) :
    K j0 m w = w - (∑ i, m i * w i) • Pi.single j0 1 := rfl

theorem sum_mul_single (m : ι → ℤ) (i : ι) :
    ∑ k, m k * (Pi.single i 1 : ι → ℤ) k = m i := by
  simp [Pi.single_apply]

theorem K_basis {j0 : ι} {m : ι → ℤ} (hm : m j0 = 0) (i : ι) :
    K j0 m (Pi.single i 1 + m i • Pi.single j0 1) = Pi.single i 1 := by
  rw [map_add, map_smul, K_apply, K_apply, sum_mul_single, sum_mul_single, hm, zero_smul,
    sub_zero, sub_add_cancel]

theorem K_recon {j0 : ι} {m : ι → ℤ} (hm : m j0 = 0) (w : ι → ℤ) :
    ∑ j, K j0 m w j • (Pi.single j 1 + m j • Pi.single j0 1 : ι → ℤ) = w := by
  have h1 : ∑ j, K j0 m w j • (Pi.single j 1 : ι → ℤ) = K j0 m w := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : ∑ j, K j0 m w j * m j = ∑ i, m i * w i := by
    have : ∀ j, K j0 m w j * m j =
        m j * w j - (∑ i, m i * w i) * (m j * (Pi.single j0 1 : ι → ℤ) j) := fun j => by
      rw [K_apply]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_mul_single, hm, mul_zero, sub_zero]
  simp only [smul_add, smul_smul, Finset.sum_add_distrib]
  rw [h1, ← Finset.sum_smul, h2, K_apply, sub_add_cancel]

variable {Λ C : Type}

/-- The exponent data of a family of charts. -/
noncomputable def mkData (wt : Λ → ι → ℤ) (j0 : C → ι) (β : C → ι → Λ) (m : C → ι → ℤ)
    (hm : ∀ c, m c (j0 c) = 0)
    (hb : ∀ c j, wt (β c j) = Pi.single j 1 + m c j • Pi.single (j0 c) 1) :
    OMA.T.Data Λ ι C where
  β := β
  κ c μ := K (j0 c) (m c) (wt μ)
  n c μ := Finsupp.single μ 1 -
    ∑ j, K (j0 c) (m c) (wt μ) j • Finsupp.single (β c j) 1
  hn _ _ := rfl
  hβ c j := by
    rw [hb, K_basis (hm c), sub_eq_zero, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, one_smul]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  htrans c c' μ := by
    have hw : ∑ j, K (j0 c') (m c') (wt μ) j • wt (β c' j) = wt μ := by
      simp only [hb]
      exact K_recon (hm c') (wt μ)
    have hk : ∀ i, K (j0 c) (m c) (wt μ) i =
        ∑ j, K (j0 c') (m c') (wt μ) j * K (j0 c) (m c) (wt (β c' j)) i := fun i => by
      conv_lhs => rw [← hw, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have hs : ∑ i, K (j0 c) (m c) (wt μ) i • (Finsupp.single (β c i) 1 : Λ →₀ ℤ) =
        ∑ j, K (j0 c') (m c') (wt μ) j •
          ∑ i, K (j0 c) (m c) (wt (β c' j)) i • (Finsupp.single (β c i) 1 : Λ →₀ ℤ) := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [hk i, Finset.sum_smul]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← hs]
    abel

theorem mkData_lin {wt : Λ → ι → ℤ} {j0 : C → ι} {β : C → ι → Λ} {m : C → ι → ℤ}
    (hm : ∀ c, m c (j0 c) = 0)
    (hb : ∀ c j, wt (β c j) = Pi.single j 1 + m c j • Pi.single (j0 c) 1)
    (o : Λ → ℤ) (δ : ι → ℤ) (c : C) (h : ∀ j, o (β c j) + ∑ i, wt (β c j) i * δ i = 0) (μ : Λ) :
    Finsupp.linearCombination ℤ o ((mkData wt j0 β m hm hb).n c μ) =
      o μ + ∑ i, wt μ i * δ i := by
  have hw : ∑ j, K (j0 c) (m c) (wt μ) j • wt (β c j) = wt μ := by
    simp only [hb]
    exact K_recon (hm c) (wt μ)
  have h1 : ∑ i, wt μ i * δ i =
      ∑ j, K (j0 c) (m c) (wt μ) j * ∑ i, wt (β c j) i * δ i := by
    conv_lhs => rw [← hw]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∀ j, ∑ i, wt (β c j) i * δ i = - o (β c j) := fun j => by linarith [h j]
  rw [(mkData wt j0 β m hm hb).hn, map_sub, map_sum, h1]
  simp only [map_smul, Finsupp.linearCombination_single, h2, smul_eq_mul, mul_neg, one_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

end Alg

section Chi

variable {Λ : Type} [Fintype Λ] {F : Type} [Field F]

/-- The monomial character with values `φ`. -/
noncomputable def chi (φ : Λ → F) (hφ : ∀ l, φ l ≠ 0) : Multiplicative (Λ →₀ ℤ) →* F where
  toFun a := ∏ l, φ l ^ (Multiplicative.toAdd a l)
  map_one' := by simp
  map_mul' a b := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by
      rw [toAdd_mul, Finsupp.add_apply, zpow_add₀ (hφ l)]

theorem chi_single (φ : Λ → F) (hφ : ∀ l, φ l ≠ 0) (μ : Λ) :
    chi φ hφ (Multiplicative.ofAdd (Finsupp.single μ 1)) = φ μ := by
  change ∏ l, φ l ^ ((Finsupp.single μ 1 : Λ →₀ ℤ) l) = φ μ
  rw [Finset.prod_eq_single μ]
  · rw [Finsupp.single_eq_same, zpow_one]
  · intro l _ hl
    rw [Finsupp.single_eq_of_ne hl, zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ μ) h

theorem chi_sub_smul (φ : Λ → F) (hφ : ∀ l, φ l ≠ 0) (μ b : Λ) (hb : φ b = 1) (k : ℤ) :
    chi φ hφ (Multiplicative.ofAdd (Finsupp.single μ 1 - k • Finsupp.single b 1)) = φ μ := by
  rw [ofAdd_sub, ofAdd_zsmul, map_div, map_zpow, chi_single, chi_single, hb, one_zpow, div_one]

end Chi

section Ord

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] {Λ : Type}

theorem ord_chi (χ : Multiplicative (Λ →₀ ℤ) →* X.functionField) (η : X) (a : Λ →₀ ℤ) :
    Scheme.ord (χ (Multiplicative.ofAdd a)) η =
      Finsupp.linearCombination ℤ
        (fun l => Scheme.ord (χ (Multiplicative.ofAdd (Finsupp.single l 1))) η) a := by
  have h0 : ∀ a, χ a ≠ 0 := fun a h => by
    have h1 : χ (a * a⁻¹) = 1 := by rw [mul_inv_cancel, map_one]
    rw [map_mul, h, zero_mul] at h1
    exact zero_ne_one h1
  let f : (Λ →₀ ℤ) →+ ℤ := AddMonoidHom.mk' (fun a => Scheme.ord (χ (Multiplicative.ofAdd a)) η)
    fun a b => by rw [ofAdd_add, map_mul, Scheme.ord_mul (h0 _) (h0 _)]
  have hf : f.toIntLinearMap = Finsupp.linearCombination ℤ
      (fun l => Scheme.ord (χ (Multiplicative.ofAdd (Finsupp.single l 1))) η) := by
    ext l
    simp [f]
  exact DFunLike.congr_fun hf a

theorem regOn_of_ord_nonneg
    (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (U : X.Opens) (f : X.functionField)
    (hf : ∀ z ∈ U, Order.coheight z = 1 → 0 ≤ Scheme.ord f z) : OMA.T.Data.RegOn U f := by
  by_cases hU : Nonempty U
  · obtain ⟨s, hs⟩ := OMA.H35.mem_range_of_ord_nonneg hufd U f hf
    exact ⟨s, fun x hx => (Scheme.algebraMap_germ_eq_germToFunctionField X hx s).trans hs⟩
  · exact ⟨0, fun x hx => absurd ⟨⟨x, hx⟩⟩ hU⟩

end Ord

open scoped Classical in
theorem exists_data_of_charts {Y₀ : Scheme.{0}} [IsIntegral Y₀] [IsLocallyNoetherian Y₀]
    (hufd : ∀ x : Y₀, UniqueFactorizationMonoid (Y₀.presheaf.stalk x))
    {ι Λ C : Type} [Fintype ι] [Fintype Λ] [Fintype C]
    (wt : Λ → ι → ℤ) (φ : Λ → Y₀.functionField) (hφ : ∀ l, φ l ≠ 0)
    (D : Y₀ → ι → ℤ) (j0 : C → ι) (β : C → ι → Λ) (mm : C → ι → ℤ)
    (hβwt : ∀ c j, wt (β c j) = if j = j0 c then Pi.single j 1
      else Pi.single j 1 + mm c j • Pi.single (j0 c) 1)
    (Y : C → Y₀.Opens)
    (hG1 : ∀ l η, Order.coheight η = 1 → 0 ≤ Scheme.ord (φ l) η + ∑ j, wt l j * D η j)
    (hG2 : ∀ c j, ∀ η ∈ Y c, Order.coheight η = 1 →
      Scheme.ord (φ (β c j)) η + ∑ i, wt (β c j) i * D η i = 0) :
    ∃ (d : OMA.T.Data Λ ι C) (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField),
      d.β = β ∧
      (∀ c μ, OMA.T.Data.RegOn (Y c) (χ (Multiplicative.ofAdd (d.n c μ)))) ∧
      (∀ c c' j, OMA.T.Data.RegOn (Y c ⊓ Y c') (χ (Multiplicative.ofAdd (-(d.n c (d.β c' j)))))) ∧
      (∀ c μ (k : ℤ), wt μ = k • Pi.single (j0 c) 1 → φ (β c (j0 c)) = 1 →
        χ (Multiplicative.ofAdd (d.n c μ)) = φ μ) := by
  let m : C → ι → ℤ := fun c j => if j = j0 c then 0 else mm c j
  have hm : ∀ c, m c (j0 c) = 0 := fun c => if_pos rfl
  have hb : ∀ c j, wt (β c j) = Pi.single j 1 + m c j • Pi.single (j0 c) 1 := fun c j => by
    rw [hβwt]
    by_cases h : j = j0 c
    · rw [if_pos h, show m c j = 0 from if_pos h, zero_smul, add_zero]
    · rw [if_neg h, show m c j = mm c j from if_neg h]
  have hord : ∀ c μ, ∀ η ∈ Y c, Order.coheight η = 1 →
      Finsupp.linearCombination ℤ (fun l => Scheme.ord (φ l) η)
        ((mkData wt j0 β m hm hb).n c μ) = Scheme.ord (φ μ) η + ∑ j, wt μ j * D η j :=
    fun c μ η hη h1 => mkData_lin hm hb (fun l => Scheme.ord (φ l) η) (D η) c
      (fun j => hG2 c j η hη h1) μ
  have hχ : ∀ η a, Scheme.ord (chi φ hφ (Multiplicative.ofAdd a)) η =
      Finsupp.linearCombination ℤ (fun l => Scheme.ord (φ l) η) a := fun η a => by
    have h := ord_chi (chi φ hφ) η a
    simp only [chi_single] at h
    exact h
  refine ⟨mkData wt j0 β m hm hb, chi φ hφ, rfl, fun c μ => ?_, fun c c' j => ?_,
    fun c μ k hk h1 => ?_⟩
  · refine regOn_of_ord_nonneg hufd _ _ fun η hη h1 => ?_
    rw [hχ, hord c μ η hη h1]
    exact hG1 μ η h1
  · refine regOn_of_ord_nonneg hufd _ _ fun η hη h1 => ?_
    rw [hχ, map_neg, hord c _ η hη.1 h1]
    exact (neg_eq_zero.mpr (hG2 c' j η hη.2 h1)).ge
  · have hK : K (j0 c) (m c) (wt μ) = k • Pi.single (j0 c) 1 := by
      rw [hk, map_smul, K_apply, sum_mul_single, hm, zero_smul, sub_zero]
    have hn : (mkData wt j0 β m hm hb).n c μ =
        Finsupp.single μ 1 - k • Finsupp.single (β c (j0 c)) 1 := by
      change Finsupp.single μ 1 -
        ∑ j, K (j0 c) (m c) (wt μ) j • Finsupp.single (β c j) 1 = _
      rw [hK, Finset.sum_eq_single (j0 c)]
      · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro i _ hi
        rw [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hn]
    exact chi_sub_smul φ hφ μ _ h1 k

end OMA.H48



namespace OMA.H48B

open AlgebraicGeometry CategoryTheory
open scoped Classical

variable (habs : ∀ {Y₀ : Scheme.{0}} [IsIntegral Y₀] [IsLocallyNoetherian Y₀]
    (hufd : ∀ x : Y₀, UniqueFactorizationMonoid (Y₀.presheaf.stalk x))
    {ι Λ C : Type} [Fintype ι] [Fintype Λ] [Fintype C]
    (wt : Λ → ι → ℤ) (φ : Λ → Y₀.functionField) (hφ : ∀ l, φ l ≠ 0)
    (D : Y₀ → ι → ℤ) (j0 : C → ι) (β : C → ι → Λ) (mm : C → ι → ℤ)
    (hβwt : ∀ c j, wt (β c j) = if j = j0 c then Pi.single j 1
      else Pi.single j 1 + mm c j • Pi.single (j0 c) 1)
    (Y : C → Y₀.Opens)
    (hG1 : ∀ l η, Order.coheight η = 1 → 0 ≤ Scheme.ord (φ l) η + ∑ j, wt l j * D η j)
    (hG2 : ∀ c j, ∀ η ∈ Y c, Order.coheight η = 1 →
      Scheme.ord (φ (β c j)) η + ∑ i, wt (β c j) i * D η i = 0),
    ∃ (d : OMA.T.Data Λ ι C) (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField),
      d.β = β ∧
      (∀ c μ, OMA.T.Data.RegOn (Y c) (χ (Multiplicative.ofAdd (d.n c μ)))) ∧
      (∀ c c' j, OMA.T.Data.RegOn (Y c ⊓ Y c') (χ (Multiplicative.ofAdd (-(d.n c (d.β c' j)))))) ∧
      (∀ c μ (k : ℤ), wt μ = k • Pi.single (j0 c) 1 → φ (β c (j0 c)) = 1 →
        χ (Multiplicative.ofAdd (d.n c μ)) = φ μ))

include habs

/-- `exists_data` over any finite index type, so that every decidability instance is classical. -/
theorem exists_data_aux {Y₀ : Scheme.{0}} [IsIntegral Y₀] [AlgebraicGeometry.IsNoetherian Y₀]
    (hufd : ∀ x : Y₀, UniqueFactorizationMonoid (Y₀.presheaf.stalk x))
    {ι : Type} [Fintype ι] (V : ι → Y₀.Opens) (hV : ∀ j, IsAffineOpen (V j))
    (hne : ∀ j, (V j : Set Y₀).Nonempty) (hcov : ⨆ j, V j = ⊤) (i0 : ι) (y : Y₀) (hy : y ∈ V i0)
    [Nonempty (V i0)] (n : ℕ) (b : Fin n → Γ(Y₀, V i0)) (hb : ∀ i, b i ≠ 0) :
    ∃ (Λ C : Type) (_ : Fintype Λ) (_ : Fintype C) (_ : DecidableEq C)
      (d : OMA.T.Data Λ ι C) (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField)
      (Y : C → Y₀.Opens) (t : Fin n → Λ) (c₁ : C),
      (⨆ c, Y c = ⊤) ∧
      (∀ c μ, OMA.T.Data.RegOn (Y c) (χ (Multiplicative.ofAdd (d.n c μ)))) ∧
      (∀ c c' j, OMA.T.Data.RegOn (Y c ⊓ Y c') (χ (Multiplicative.ofAdd (-(d.n c (d.β c' j)))))) ∧
      y ∈ Y c₁ ∧ Y c₁ ≤ V i0 ∧ (∀ i, t i ∉ Set.range (d.β c₁)) ∧
      (∀ i, χ (Multiplicative.ofAdd (d.n c₁ (t i))) = Y₀.germToFunctionField (V i0) (b i)) := by
  have hex : ∀ z : Y₀, ∃ j, z ∈ V j ∧ (z = y → j = i0) := fun z => by
    by_cases h : z = y
    · exact ⟨i0, h ▸ hy, fun _ => rfl⟩
    · have hz : z ∈ ⨆ j, V j := hcov ▸ TopologicalSpace.Opens.mem_top z
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
      exact ⟨j, hj, fun h' => absurd h' h⟩
  choose j0 hj0 hj0y using hex
  choose f m O hf hzO hOV hglob hloc using fun (z : Y₀) (j : ι) =>
    OMA.H47.exists_twisted_generator hufd (V (j0 z)) (V j) (hV _) (hne j) z (hj0 z)
  have hY : ∀ z : Y₀, ∃ U : Y₀.Opens, z ∈ U ∧ ∀ j, U ≤ O z j := fun z =>
    ⟨Finset.univ.inf (O z), by
      rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf]
      simpa using hzO z, fun j => Finset.inf_le (Finset.mem_univ j)⟩
  choose Y hzY hYO using hY
  have hYV : ∀ z, Y z ≤ V (j0 z) := fun z => (hYO z i0).trans (hOV z i0)
  obtain ⟨P, hP⟩ := CompactSpace.elim_nhds_subcover (fun z : Y₀ => (Y z : Set Y₀))
    fun z => (Y z).isOpen.mem_nhds (hzY z)
  have hkk : ∀ i, ∃ k : ℕ, ∀ η : Y₀,
      0 ≤ Scheme.ord (Y₀.germToFunctionField (V i0) (b i)) η + k := fun i => by
    obtain ⟨k, hk⟩ := OMA.H38.exists_bound (Y₀.germToFunctionField (V i0) (b i)) (fun _ => 0)
      (by simp)
    exact ⟨k, fun η => by simpa using hk η⟩
  choose kk hkk using hkk
  obtain ⟨D, hD⟩ : ∃ D : Y₀ → ι → ℤ, ∀ η j, D η j = if η ∈ V j then 0 else 1 :=
    ⟨_, fun _ _ => rfl⟩
  have hD0 : ∀ η j, η ∈ V j → D η j = 0 := fun η j h => by rw [hD, if_pos h]
  let C : Type := {z : Y₀ // z ∈ insert y P}
  let Λ : Type := ι ⊕ (C × ι) ⊕ Fin n
  obtain ⟨wt, w1, w2, w3⟩ : ∃ wt : Λ → ι → ℤ, (∀ j, wt (Sum.inl j) = Pi.single j 1) ∧
      (∀ (c : C) j, wt (Sum.inr (Sum.inl (c, j))) =
        Pi.single j 1 + (m c.1 j : ℤ) • Pi.single (j0 c.1) 1) ∧
      (∀ i, wt (Sum.inr (Sum.inr i)) = (kk i : ℤ) • Pi.single i0 1) :=
    ⟨Sum.elim (fun j => Pi.single j 1) (Sum.elim
      (fun p => Pi.single p.2 1 + (m p.1.1 p.2 : ℤ) • Pi.single (j0 p.1.1) 1)
      (fun i => (kk i : ℤ) • Pi.single i0 1)), fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨φ, p1, p2, p3⟩ : ∃ φ : Λ → Y₀.functionField, (∀ j, φ (Sum.inl j) = 1) ∧
      (∀ (c : C) j, φ (Sum.inr (Sum.inl (c, j))) = f c.1 j) ∧
      (∀ i, φ (Sum.inr (Sum.inr i)) = Y₀.germToFunctionField (V i0) (b i)) :=
    ⟨Sum.elim (fun _ => 1) (Sum.elim (fun p => f p.1.1 p.2)
      (fun i => Y₀.germToFunctionField (V i0) (b i))), fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨β, b1, b2⟩ : ∃ β : C → ι → Λ, (∀ (c : C) j, j = j0 c.1 → β c j = Sum.inl j) ∧
      (∀ (c : C) j, j ≠ j0 c.1 → β c j = Sum.inr (Sum.inl (c, j))) :=
    ⟨fun c j => if j = j0 c.1 then Sum.inl j else Sum.inr (Sum.inl (c, j)),
      fun _ _ h => if_pos h, fun _ _ h => if_neg h⟩
  have h1 : ∀ (a : ι) (g : ι → ℤ), ∑ j, (Pi.single a 1 : ι → ℤ) j * g j = g a := fun a g => by
    simp [Pi.single_apply]
  have h2 : ∀ (k : ℤ) (a : ι) (g : ι → ℤ),
      ∑ j, (k • Pi.single a 1 : ι → ℤ) j * g j = k * g a := fun k a g => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h1]
  have h3 : ∀ (k : ℤ) (a a' : ι) (g : ι → ℤ),
      ∑ j, (Pi.single a 1 + k • Pi.single a' 1 : ι → ℤ) j * g j = g a + k * g a' :=
    fun k a a' g => by
      rw [← h1 a g, ← h2 k a' g, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, add_mul]
  have hφ : ∀ l, φ l ≠ 0 := by
    rintro (j | ⟨c, j⟩ | i)
    · rw [p1]; exact one_ne_zero
    · rw [p2]; exact hf _ _
    · rw [p3]
      exact fun h => hb i (Y₀.germToFunctionField_injective (V i0) (h.trans (map_zero _).symm))
  have hβwt : ∀ (c : C) j, wt (β c j) = if j = j0 c.1 then Pi.single j 1
      else Pi.single j 1 + (m c.1 j : ℤ) • Pi.single (j0 c.1) 1 := fun c j => by
    by_cases h : j = j0 c.1
    · rw [b1 c j h, w1, if_pos h]
    · rw [b2 c j h, w2, if_neg h]
  have hG1 : ∀ l η, Order.coheight η = 1 →
      0 ≤ Scheme.ord (φ l) η + ∑ j, wt l j * D η j := by
    rintro (j | ⟨c, j⟩ | i) η hη
    · rw [p1, w1, h1, OMA.H38.ord_one, hD]
      split_ifs <;> norm_num
    · rw [p2, w2, h3, hD, hD, ← add_assoc]
      exact hglob c.1 j η hη
    · rw [p3, w3, h2, hD]
      split_ifs with h
      · rw [mul_zero, add_zero]
        exact OMA.H37.ord_germ_nonneg (V i0) (b i) η h
      · rw [mul_one]
        exact hkk i η
  have hG2 : ∀ (c : C) j, ∀ η ∈ Y c.1, Order.coheight η = 1 →
      Scheme.ord (φ (β c j)) η + ∑ i, wt (β c j) i * D η i = 0 := fun c j η hηY hη => by
    have h0 := hD0 η _ (hYV c.1 hηY)
    by_cases h : j = j0 c.1
    · rw [b1 c j h, p1, w1, h1, OMA.H38.ord_one, h, h0, add_zero]
    · rw [b2 c j h, p2, w2, h3, h0, mul_zero, add_zero, hD]
      exact hloc c.1 j η (hYO c.1 j hηY) hη
  obtain ⟨d, χ, hdβ, hR1, hR2, hχ⟩ := habs hufd wt φ hφ D (fun c : C => j0 c.1) β
    (fun c j => (m c.1 j : ℤ)) hβwt (fun c => Y c.1) hG1 hG2
  let c₁ : C := ⟨y, Finset.mem_insert_self y P⟩
  have hc₁ : j0 c₁.1 = i0 := hj0y y rfl
  refine ⟨Λ, C, inferInstance, inferInstance, inferInstance, d, χ, fun c => Y c.1,
    fun i => Sum.inr (Sum.inr i), c₁, ?_, hR1, hR2, hzY y, ?_, ?_, fun i => ?_⟩
  · refine top_le_iff.mp fun z _ => ?_
    have hz : z ∈ ⋃ x ∈ P, (Y x : Set Y₀) := hP ▸ Set.mem_univ z
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, Finset.mem_insert_of_mem hx⟩, hzx⟩
  · exact hc₁ ▸ hYV c₁.1
  · rintro i ⟨j, hj⟩
    rw [hdβ] at hj
    by_cases h : j = j0 c₁.1
    · rw [b1 c₁ j h] at hj
      cases hj
    · rw [b2 c₁ j h] at hj
      cases hj
  · refine (hχ c₁ (Sum.inr (Sum.inr i)) (kk i) ?_ ?_).trans (p3 i)
    · rw [w3, hc₁]
    · rw [b1 c₁ _ rfl, p1]

theorem exists_data {Y₀ : Scheme.{0}} [IsIntegral Y₀] [AlgebraicGeometry.IsNoetherian Y₀]
    (hufd : ∀ x : Y₀, UniqueFactorizationMonoid (Y₀.presheaf.stalk x))
    (r : ℕ) (V : Fin (r + 1) → Y₀.Opens) (hV : ∀ j, IsAffineOpen (V j))
    (hne : ∀ j, (V j : Set Y₀).Nonempty) (hcov : ⨆ j, V j = ⊤) (y : Y₀) (hy : y ∈ V 0)
    [Nonempty (V 0)] (n : ℕ) (b : Fin n → Γ(Y₀, V 0)) (hb : ∀ i, b i ≠ 0) :
    ∃ (Λ C : Type) (_ : Fintype Λ) (_ : Fintype C) (_ : DecidableEq C)
      (d : OMA.T.Data Λ (Fin (r + 1)) C) (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField)
      (Y : C → Y₀.Opens) (t : Fin n → Λ) (c₁ : C),
      (⨆ c, Y c = ⊤) ∧
      (∀ c μ, OMA.T.Data.RegOn (Y c) (χ (Multiplicative.ofAdd (d.n c μ)))) ∧
      (∀ c c' j, OMA.T.Data.RegOn (Y c ⊓ Y c') (χ (Multiplicative.ofAdd (-(d.n c (d.β c' j)))))) ∧
      y ∈ Y c₁ ∧ Y c₁ ≤ V 0 ∧ (∀ i, t i ∉ Set.range (d.β c₁)) ∧
      (∀ i, χ (Multiplicative.ofAdd (d.n c₁ (t i))) = Y₀.germToFunctionField (V 0) (b i)) :=
  exists_data_aux habs hufd V hV hne hcov 0 y hy n b hb

end OMA.H48B


namespace OMA.H49

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical

theorem homOfLE_appTop_topIso_inv {X : Scheme.{0}} {U V : X.Opens} (h : U ≤ V) (s : Γ(X, V)) :
    (X.homOfLE h).appTop (V.topIso.inv s) =
      U.topIso.inv (X.presheaf.map (homOfLE h).op s) := by
  have e : V.topIso.inv ≫ (X.homOfLE h).appTop =
      X.presheaf.map (homOfLE h).op ≫ U.topIso.inv := by
    rw [Scheme.homOfLE_appTop]
    exact (X.presheaf.map_comp _ _).symm.trans
      (X.presheaf.map_comp (homOfLE h).op (eqToIso U.ι_image_top.symm).op.inv)
  exact congrArg (fun g => g.hom s) e

/-- A finite cover by nonempty affine opens whose first member contains a given point. -/
theorem exists_affine_cover {X : Scheme.{0}} [CompactSpace X] (y : X) :
    ∃ (r : ℕ) (V : Fin (r + 1) → X.Opens), (∀ j, IsAffineOpen (V j)) ∧
      (∀ j, (V j : Set X).Nonempty) ∧ (⨆ j, V j = ⊤) ∧ y ∈ V 0 := by
  have hc : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V := fun x => by
    obtain ⟨W, hW, hx, _⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    exact ⟨W, hW, hx⟩
  choose W hW hxW using hc
  obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover (fun x => (W x : Set X))
    (fun x => (W x).isOpen.mem_nhds (hxW x))
  let p : Fin (F.card + 1) → X := Fin.cons y (fun i => (F.equivFin.symm i).1)
  refine ⟨F.card, fun j => W (p j), fun j => hW _, fun j => ⟨_, hxW _⟩, ?_, hxW y⟩
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ ⋃ x ∈ F, (W x : Set X) := by rw [hF]; trivial
  simp only [Set.mem_iUnion] at hx
  obtain ⟨z, hz, hx⟩ := hx
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨(F.equivFin ⟨z, hz⟩).succ, ?_⟩
  have hp : p (F.equivFin ⟨z, hz⟩).succ = z := by simp [p]
  change x ∈ W (p _)
  rw [hp]
  exact hx

/-- The chart component of the map to the target is an immersion. -/
theorem isImmersion_chart {Λ ι C : Type} [Fintype ι] (d : OMA.T.Data Λ ι C)
    {S Y₀ : Scheme.{0}} [IsIntegral Y₀] (g₀ : Y₀ ⟶ S)
    (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField) (c : C) {U V : Y₀.Opens} (h : U ≤ V)
    [Nonempty V] (ψ : U.toScheme ⟶ (d.diagram S).obj (OMA.T.Data.single c))
    (hψ : ψ ≫ pullback.fst (terminal.from S) (terminal.from (d.specRing {c})) = U.ι ≫ g₀)
    (hψ' : ∀ μ : Λ, ∀ s : Γ(Y₀, U), (∀ (x : Y₀) (hx : x ∈ U),
        algebraMap (Y₀.presheaf.stalk x) Y₀.functionField
          (Y₀.presheaf.germ U x hx s) = χ (Multiplicative.ofAdd (d.n c μ))) →
      (ψ ≫ pullback.snd (terminal.from S) (terminal.from (d.specRing {c}))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (d.ring {c}))).inv
          ⟨OMA.T.mono (d.n c μ), d.gen_mem c μ⟩) = U.topIso.inv s)
    {n : ℕ} (e : V.toScheme ⟶ 𝔸(Fin n; S)) [IsImmersion e]
    (he : e ≫ 𝔸(Fin n; S) ↘ S = V.ι ≫ g₀) (δ : Fin n → ℤ) (t : Fin n → Λ)
    (ht : ∀ i, t i ∉ Set.range (d.β c))
    (hχ : ∀ i, χ (Multiplicative.ofAdd (d.n c (t i))) = Y₀.germToFunctionField V
      (V.topIso.hom (e.appTop (AffineSpace.coord S i)) + (δ i : Γ(Y₀, V)))) :
    IsImmersion ψ := by
  let π : 𝔸({μ : Λ // μ ∉ Set.range (d.β c)}; S) ⟶ 𝔸(Fin n; S) :=
    AffineSpace.homOfVector (𝔸({μ : Λ // μ ∉ Set.range (d.β c)}; S) ↘ S)
      (fun i => AffineSpace.coord S ⟨t i, ht i⟩ - (δ i : Γ(𝔸({μ : Λ // μ ∉ Set.range (d.β c)}; S), ⊤)))
  have hco : ∀ i, ψ.appTop ((d.chartIso S c).hom.appTop (AffineSpace.coord S ⟨t i, ht i⟩)) =
      (Y₀.homOfLE h).appTop (e.appTop (AffineSpace.coord S i)) + (δ i : Γ(U.toScheme, ⊤)) := by
    intro i
    have h1 := hψ' (t i) _ (OMA.T.Data.germ_restrict h
      (s := V.topIso.hom (e.appTop (AffineSpace.coord S i)) + (δ i : Γ(Y₀, V)))
      (fun x hx => (Scheme.algebraMap_germ_eq_germToFunctionField Y₀ hx _).trans (hχ i).symm))
    rw [← homOfLE_appTop_topIso_inv, map_add, map_add, map_intCast, map_intCast,
      Iso.hom_inv_id_apply] at h1
    rw [d.chartIso_hom_appTop_coord S c, (Subtype.ext (d.coe_chartEquiv_X c _) :
      d.chartEquiv c (MvPolynomial.X ⟨t i, ht i⟩) =
        ⟨OMA.T.mono (d.n c (t i)), d.gen_mem c (t i)⟩)]
    exact (congrArg (fun g : Γ(d.specRing {c}, ⊤) ⟶ Γ(U.toScheme, ⊤) => g.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (d.ring {c}))).inv
        ⟨OMA.T.mono (d.n c (t i)), d.gen_mem c (t i)⟩)) (Scheme.Hom.comp_appTop ψ
      (pullback.snd (terminal.from S) (terminal.from (d.specRing {c}))))).symm.trans h1
  have key : ψ ≫ (d.chartIso S c).hom ≫ π = Y₀.homOfLE h ≫ e := by
    refine AffineSpace.hom_ext ?_ fun i => ?_
    · have h1 : π ≫ 𝔸(Fin n; S) ↘ S = 𝔸({μ : Λ // μ ∉ Set.range (d.β c)}; S) ↘ S :=
        AffineSpace.homOfVector_over _ _
      rw [Category.assoc, Category.assoc, Category.assoc, h1, d.chartIso_hom_over S c, he,
        Scheme.homOfLE_ι_assoc]
      exact hψ
    · have h1 : π.appTop (AffineSpace.coord S i) =
          AffineSpace.coord S ⟨t i, ht i⟩ - (δ i : Γ(𝔸({μ : Λ // μ ∉ Set.range (d.β c)}; S), ⊤)) :=
        AffineSpace.homOfVector_appTop_coord _ _ _
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply, h1,
        map_sub, map_sub, map_intCast, map_intCast, hco i, add_sub_cancel_right]
  have : IsImmersion (ψ ≫ (d.chartIso S c).hom ≫ π) := by
    rw [key]
    infer_instance
  exact IsImmersion.of_comp ψ ((d.chartIso S c).hom ≫ π)

theorem isImmersion_comp_open {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsImmersion f) (hg : IsOpenImmersion g) : IsImmersion (f ≫ g) :=
  inferInstance

theorem isOpenImmersion_colimit_ι {J : Type} [SmallCategory J] [Quiver.IsThin J]
    (F : J ⥤ Scheme.{0}) [∀ {i j : J} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    [(F ⋙ Scheme.forget).IsLocallyDirected] (i : J) : IsOpenImmersion (colimit.ι F i) :=
  inferInstance

theorem core_of_data
    (hdata : ∀ {Y₀ : Scheme.{0}} [IsIntegral Y₀] [AlgebraicGeometry.IsNoetherian Y₀]
      (hufd : ∀ x : Y₀, UniqueFactorizationMonoid (Y₀.presheaf.stalk x))
      (r : ℕ) (V : Fin (r + 1) → Y₀.Opens) (hV : ∀ j, IsAffineOpen (V j))
      (hne : ∀ j, (V j : Set Y₀).Nonempty) (hcov : ⨆ j, V j = ⊤) (y : Y₀) (hy : y ∈ V 0)
      [Nonempty (V 0)] (n : ℕ) (b : Fin n → Γ(Y₀, V 0)) (hb : ∀ i, b i ≠ 0),
      ∃ (Λ C : Type) (_ : Fintype Λ) (_ : Fintype C) (_ : DecidableEq C)
        (d : OMA.T.Data Λ (Fin (r + 1)) C) (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField)
        (Y : C → Y₀.Opens) (t : Fin n → Λ) (c₁ : C),
        (⨆ c, Y c = ⊤) ∧
        (∀ c μ, OMA.T.Data.RegOn (Y c) (χ (Multiplicative.ofAdd (d.n c μ)))) ∧
        (∀ c c' j, OMA.T.Data.RegOn (Y c ⊓ Y c')
          (χ (Multiplicative.ofAdd (-(d.n c (d.β c' j)))))) ∧
        y ∈ Y c₁ ∧ Y c₁ ≤ V 0 ∧ (∀ i, t i ∉ Set.range (d.β c₁)) ∧
        (∀ i, χ (Multiplicative.ofAdd (d.n c₁ (t i))) = Y₀.germToFunctionField (V 0) (b i))) :
    ∀ (S Y₀ : Scheme.{0}), S.IsSeparated → AlgebraicGeometry.IsNoetherian S →
      IsIntegral Y₀ → AlgebraicGeometry.IsNoetherian Y₀ → RegularScheme Y₀ →
      ∀ (g₀ : Y₀ ⟶ S), LocallyOfFiniteType g₀ → QuasiCompact g₀ → ∀ y : Y₀,
      ∃ (V : Y₀.Opens) (N : Scheme.{0}) (q : N ⟶ S) (φ : Y₀ ⟶ N) (σ : S ⟶ N), y ∈ V ∧
        LocallyOfFiniteType q ∧ QuasiCompact q ∧ OMA.H12.LocallyAffineSpace q ∧ φ ≫ q = g₀ ∧
        IsImmersion (V.ι ≫ φ) ∧ σ ≫ q = 𝟙 S := by
  intro S Y₀ hsep hS hint hN hreg g₀ hg hg' y
  obtain ⟨r, V, hV, hne, hcov, hy⟩ := exists_affine_cover y
  have : IsAffine (V 0).toScheme := hV 0
  have hne0 : Nonempty (V 0) := ⟨⟨y, hy⟩⟩
  obtain ⟨n, e, hecl, he⟩ := OMA.H6.embedding_of_isAffine_of_separated ((V 0).ι ≫ g₀)
  let a : Fin n → Γ(Y₀, V 0) := fun i => (V 0).topIso.hom (e.appTop (AffineSpace.coord S i))
  let δ : Fin n → ℤ := fun i => if a i = 0 then 1 else 0
  have hb : ∀ i, a i + (δ i : Γ(Y₀, V 0)) ≠ 0 := by
    intro i
    by_cases h0 : a i = 0
    · have h1 : δ i = 1 := if_pos h0
      rw [h0, h1, Int.cast_one, zero_add]
      exact one_ne_zero
    · have h1 : δ i = 0 := if_neg h0
      rw [h1, Int.cast_zero, add_zero]
      exact h0
  obtain ⟨Λ, C, _, _, _, d, χ, Y, t, c₁, hY, hR1, hR2, hyc, hle, ht, hχ⟩ :=
    hdata (OMA.H22.ufd_stalk hreg) r V hV hne hcov y hy n _ hb
  have : Nonempty C := ⟨c₁⟩
  obtain ⟨q, hq, h1, h2, h3, s, hs⟩ := d.exists_target S
  obtain ⟨φ, hφ, hφq⟩ := d.exists_map g₀ χ Y hY hR1 hR2
  obtain ⟨ψ, hψ, hψ1, hψ2⟩ := hφ c₁
  have himm : IsImmersion ψ :=
    isImmersion_chart d g₀ χ c₁ hle ψ hψ1 hψ2 e he δ t ht hχ
  refine ⟨Y c₁, _, q, φ, s, hyc, h1, h2, h3, hφq q hq, ?_, hs⟩
  rw [hψ]
  exact isImmersion_comp_open ψ (colimit.ι (d.diagram S) (OMA.T.Data.single c₁)) himm
    (isOpenImmersion_colimit_ι (d.diagram S) (OMA.T.Data.single c₁))

theorem main_of_data
    (hdata : ∀ {Y₀ : Scheme.{0}} [IsIntegral Y₀] [AlgebraicGeometry.IsNoetherian Y₀]
      (hufd : ∀ x : Y₀, UniqueFactorizationMonoid (Y₀.presheaf.stalk x))
      (r : ℕ) (V : Fin (r + 1) → Y₀.Opens) (hV : ∀ j, IsAffineOpen (V j))
      (hne : ∀ j, (V j : Set Y₀).Nonempty) (hcov : ⨆ j, V j = ⊤) (y : Y₀) (hy : y ∈ V 0)
      [Nonempty (V 0)] (n : ℕ) (b : Fin n → Γ(Y₀, V 0)) (hb : ∀ i, b i ≠ 0),
      ∃ (Λ C : Type) (_ : Fintype Λ) (_ : Fintype C) (_ : DecidableEq C)
        (d : OMA.T.Data Λ (Fin (r + 1)) C) (χ : Multiplicative (Λ →₀ ℤ) →* Y₀.functionField)
        (Y : C → Y₀.Opens) (t : Fin n → Λ) (c₁ : C),
        (⨆ c, Y c = ⊤) ∧
        (∀ c μ, OMA.T.Data.RegOn (Y c) (χ (Multiplicative.ofAdd (d.n c μ)))) ∧
        (∀ c c' j, OMA.T.Data.RegOn (Y c ⊓ Y c')
          (χ (Multiplicative.ofAdd (-(d.n c (d.β c' j)))))) ∧
        y ∈ Y c₁ ∧ Y c₁ ≤ V 0 ∧ (∀ i, t i ∉ Set.range (d.β c₁)) ∧
        (∀ i, χ (Multiplicative.ofAdd (d.n c₁ (t i))) = Y₀.germToFunctionField (V 0) (b i))) :
    type_of% @OMA.S_mo_122556.main :=
  OMA.H42.main_of_core (core_of_data hdata)

end OMA.H49


theorem OMA.solution : type_of% @OMA.S_mo_122556.main :=
  OMA.H49.main_of_data (OMA.H48B.exists_data OMA.H48.exists_data_of_charts)
