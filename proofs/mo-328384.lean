import OMAStatements.S_mo_328384

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace OMA.Core

/-- finite products of proper schemes over a base -/
lemma exists_prod (S : Scheme.{0}) : ∀ (m : ℕ) (P : Fin m → Scheme.{0}) (s : ∀ i, P i ⟶ S),
    (∀ i, IsProper (s i)) →
    ∃ (Q : Scheme.{0}) (t : Q ⟶ S) (p : ∀ i, Q ⟶ P i), IsProper t ∧ (∀ i, p i ≫ s i = t) ∧
      ∀ (T : Scheme.{0}) (c : T ⟶ S) (f : ∀ i, T ⟶ P i), (∀ i, f i ≫ s i = c) →
        ∃ g : T ⟶ Q, g ≫ t = c ∧ ∀ i, g ≫ p i = f i := by
  intro m
  induction m with
  | zero =>
    intro P s _
    exact ⟨S, 𝟙 S, fun i => i.elim0, inferInstance, fun i => i.elim0,
      fun T c f _ => ⟨c, by simp, fun i => i.elim0⟩⟩
  | succ m ih =>
    intro P s hs
    obtain ⟨Q, t, p, ht, hp, hu⟩ := ih (fun i => P i.succ) (fun i => s i.succ) (fun i => hs i.succ)
    have h0 := hs 0
    refine ⟨pullback (s 0) t, pullback.snd (s 0) t ≫ t,
      Fin.cons (pullback.fst (s 0) t) (fun i => pullback.snd (s 0) t ≫ p i), inferInstance, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using pullback.condition
      · simp [hp]
    · intro T c f hf
      obtain ⟨g, hg1, hg2⟩ := hu T c (fun i => f i.succ) (fun i => hf i.succ)
      refine ⟨pullback.lift (f 0) g (by rw [hf, hg1]), by rw [← Category.assoc, pullback.lift_snd, hg1], fun i => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact pullback.lift_fst _ _ _
      · change pullback.lift (f 0) g _ ≫ pullback.snd (s 0) t ≫ p i = f i.succ
        rw [← Category.assoc, pullback.lift_snd, hg2]

lemma image_reduced {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] [IsReduced X] :
    IsReduced f.image := by
  have h : ∀ U : Y.affineOpens, IsReduced ((f.imageι ⁻¹ᵁ U.1 : f.image.Opens) : Scheme.{0}) := by
    intro U
    have hU : IsAffineOpen (f.imageι ⁻¹ᵁ U.1) := U.2.preimage f.imageι
    have : IsAffine ((f.imageι ⁻¹ᵁ U.1 : f.image.Opens) : Scheme.{0}) := hU
    have h1 : _root_.IsReduced Γ(f.image, f.imageι ⁻¹ᵁ U.1) :=
      isReduced_of_injective _ (f.toImage_app_injective U)
    have h2 : _root_.IsReduced Γ((f.imageι ⁻¹ᵁ U.1 : f.image.Opens), ⊤) :=
      isReduced_of_injective (f.imageι ⁻¹ᵁ U.1).topIso.hom.hom
        (f.imageι ⁻¹ᵁ U.1).topIso.commRingCatIsoToRingEquiv.injective
    exact isReduced_of_isAffine_isReduced _
  have hc : ⨆ U : Y.affineOpens, (f.imageι ⁻¹ᵁ U.1) = ⊤ := by
    have := iSup_affineOpens_eq_top Y
    rw [← Scheme.Hom.preimage_iSup, this]
    rfl
  have : ∀ i, IsReduced ((f.image.openCoverOfIsOpenCover _ hc).X i) := fun i => h i
  exact IsReduced.of_openCover _ (f.image.openCoverOfIsOpenCover _ hc)

lemma image_integral {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] [IsIntegral X] :
    IsIntegral f.image := by
  have := image_reduced f
  have : Nonempty f.image := ⟨f.toImage (Classical.arbitrary X)⟩
  have : IrreducibleSpace f.image := by
    have h : IsIrreducible (closure (Set.range f.toImage)) := by
      rw [← Set.image_univ]
      exact ((IrreducibleSpace.isIrreducible_univ X).image _ f.toImage.continuous.continuousOn).closure
    rw [f.toImage.denseRange.closure_range] at h
    exact (irreducibleSpace_def _).mpr h
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- Closure of the graph of a morphism defined on a nonempty open subscheme. -/
lemma graph {S X P U : Scheme.{0}} (sX : X ⟶ S) (sP : P ⟶ S) [IsProper sP] [IsIntegral X]
    [IsNoetherian X] (u : U ⟶ X) [IsOpenImmersion u] [Nonempty U] (φ : U ⟶ P)
    (h : u ≫ sX = φ ≫ sP) :
    ∃ (X' : Scheme.{0}) (π : X' ⟶ X) (q : X' ⟶ P) (σ : U ⟶ X'), IsIntegral X' ∧ IsProper π ∧
      IsDominant σ ∧ σ ≫ π = u ∧ σ ≫ q = φ ∧ ∃ w : π ≫ sX = q ≫ sP,
        IsClosedImmersion (pullback.lift π q w) ∧ IsPullback σ (𝟙 U) π u := by
  have hUi : IsIntegral U := isIntegral_of_isOpenImmersion u
  have hUn : NoetherianSpace U := u.isOpenEmbedding.isInducing.noetherianSpace
  let g : U ⟶ pullback sX sP := pullback.lift u φ h
  have hg : QuasiCompact g := inferInstance
  have h1 : IsIntegral g.image := image_integral g
  let π : g.image ⟶ X := g.imageι ≫ pullback.fst sX sP
  let q : g.image ⟶ P := g.imageι ≫ pullback.snd sX sP
  have hπ : IsProper π := inferInstance
  have e1 : g.toImage ≫ π = u := by
    simp only [π, ← Category.assoc, Scheme.Hom.toImage_imageι]
    exact pullback.lift_fst _ _ _
  have e2 : g.toImage ≫ q = φ := by
    simp only [q, ← Category.assoc, Scheme.Hom.toImage_imageι]
    exact pullback.lift_snd _ _ _
  have w : π ≫ sX = q ≫ sP := by simp [π, q, pullback.condition]
  have hl : pullback.lift π q w = g.imageι := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  refine ⟨g.image, π, q, g.toImage, h1, hπ, inferInstance, e1, e2, w, ?_, ?_⟩
  · rw [hl]; infer_instance
  · -- the preimage of `U` is `U`
    let a : pullback π u ⟶ g.image := pullback.fst π u
    let b : pullback π u ⟶ U := pullback.snd π u
    have hab : a ≫ π = b ≫ u := pullback.condition
    let s : U ⟶ pullback π u := pullback.lift g.toImage (𝟙 U) (by simp [e1])
    have s1 : s ≫ a = g.toImage := pullback.lift_fst _ _ _
    have s2 : s ≫ b = 𝟙 U := pullback.lift_snd _ _ _
    have hd : IsDominant (s ≫ a) := by rw [s1]; infer_instance
    have hs : IsDominant s := IsDominant.of_comp_of_isOpenImmersion s a
    have hr : IsReduced (pullback π u) := isReduced_of_isOpenImmersion a
    have hbs : b ≫ s = 𝟙 _ := by
      rw [← cancel_mono a, Category.assoc, s1, Category.id_comp]
      refine ext_of_isDominant_of_isSeparated π (by rw [Category.assoc, e1, hab]) s ?_
      rw [← Category.assoc, s2, Category.id_comp, s1]
    have hi : IsIso s := ⟨b, s2, hbs⟩
    exact IsPullback.of_iso_pullback ⟨by simp [e1]⟩ (asIso s) s1 s2

/-- An immersion of a noetherian integral scheme into a proper scheme gives a compactification. -/
lemma compactify {S X P : Scheme.{0}} (sP : P ⟶ S) [IsProper sP] [IsIntegral X] [NoetherianSpace X]
    (i : X ⟶ P) [IsImmersion i] :
    ∃ (Y : Scheme.{0}) (j : X ⟶ Y) (t : Y ⟶ S), IsIntegral Y ∧ IsProper t ∧ IsOpenImmersion j ∧
      IsDominant j ∧ j ≫ t = i ≫ sP := by
  have : QuasiCompact i := inferInstance
  exact ⟨i.image, i.toImage, i.imageι ≫ sP, image_integral i, inferInstance, inferInstance,
    inferInstance, by simp⟩

end OMA.Core

namespace OMA.P328384

open OMA.S_mo_328384

/-- Polynomials in `n + 1` variables, graded by total degree. -/
noncomputable instance grading (K : Type) [CommRing K] (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) :=
  MvPolynomial.gradedAlgebra

/-- Projective space of dimension `n` over `K`, as `Proj` of the polynomial ring. -/
noncomputable abbrev projSpace (K : Type) [CommRing K] (n : ℕ) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)

/-- The structure morphism of projective space. -/
noncomputable def projSpaceStr (K : Type) [CommRing K] (n : ℕ) :
    projSpace K n ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom
    (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K 0)))

section Projective

variable (K : Type) [CommRing K] (n : ℕ)

abbrev Gr := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

lemma algebraMap_zero_surj : Function.Surjective (algebraMap K (Gr K n 0)) := by
  intro x
  have hx : (x : MvPolynomial (Fin (n + 1)) K).totalDegree = 0 :=
    Nat.le_zero.mp (MvPolynomial.IsHomogeneous.totalDegree_le x.2)
  refine ⟨MvPolynomial.coeff 0 (x : MvPolynomial (Fin (n + 1)) K), Subtype.ext ?_⟩
  exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hx).symm

instance projSpace_proper : IsProper (projSpaceStr K n) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap K (Gr K n 0)))) :=
    IsClosedImmersion.spec_of_surjective _ (algebraMap_zero_surj K n)
  have : IsScalarTower K (Gr K n 0) (MvPolynomial (Fin (n + 1)) K) :=
    ⟨fun a b c => smul_mul_assoc a (b : MvPolynomial (Fin (n + 1)) K) c⟩
  have : Algebra.FiniteType (Gr K n 0) (MvPolynomial (Fin (n + 1)) K) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  unfold projSpaceStr
  infer_instance

variable {K n}

lemma X_deg (i : Fin (n + 1)) : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) ∈ Gr K n 1 :=
  MvPolynomial.isHomogeneous_X K i

/-- the coordinate `X j / X i` on the chart `i` -/
noncomputable def ratio (i j : Fin (n + 1)) :
    HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i) :=
  HomogeneousLocalization.Away.mk (Gr K n) (X_deg i) 1 (MvPolynomial.X j)
    (by simpa using X_deg j)

/-- the inclusion of the chart `i` -/
noncomputable abbrev chart (i : Fin (n + 1)) :
    Spec (CommRingCat.of (HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i))) ⟶ projSpace K n :=
  Proj.awayι (Gr K n) (MvPolynomial.X i) (X_deg i) one_pos

/-- the ring map from the chart ring given by the values of the coordinates -/
noncomputable def chartHom {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) :
    HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i) →+* B :=
  (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K))
    (MvPolynomial.X i) (g := (MvPolynomial.aeval b : MvPolynomial (Fin (n + 1)) K →ₐ[K] B).toRingHom)
    (by simp [hb])).comp (algebraMap _ _)

lemma chartHom_apply {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1)
    (z : HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i)) :
    chartHom (K := K) i b hb z = IsLocalization.Away.lift
      (S := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K))
      (MvPolynomial.X i) (g := (MvPolynomial.aeval b : MvPolynomial (Fin (n + 1)) K →ₐ[K] B).toRingHom)
      (by simp [hb]) z.val := rfl

lemma chartHom_ratio {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) (j : Fin (n + 1)) :
    chartHom (K := K) i b hb (ratio i j) = b j := by
  have h1 : (ratio i j).val * algebraMap (MvPolynomial (Fin (n + 1)) K)
      (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) (MvPolynomial.X i) =
      algebraMap (MvPolynomial (Fin (n + 1)) K) _ (MvPolynomial.X j) := by
    simp only [ratio, HomogeneousLocalization.Away.val_mk, pow_one]
    rw [Localization.mk_eq_mk'_apply]
    exact IsLocalization.mk'_spec _ _ ⟨MvPolynomial.X i, _⟩
  have h2 := congrArg (IsLocalization.Away.lift
    (S := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K))
    (MvPolynomial.X i) (g := (MvPolynomial.aeval b : MvPolynomial (Fin (n + 1)) K →ₐ[K] B).toRingHom)
    (by simp [hb])) h1
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h2
  simpa [chartHom_apply, hb] using h2

lemma chartHom_const {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) (c : K) :
    chartHom (K := K) i b hb (HomogeneousLocalization.fromZeroRingHom (Gr K n) _
      (algebraMap K (Gr K n 0) c)) = algebraMap K B c := by
  have h1 : (HomogeneousLocalization.fromZeroRingHom (Gr K n)
      (Submonoid.powers (MvPolynomial.X i)) (algebraMap K (Gr K n 0) c)).val =
      algebraMap (MvPolynomial (Fin (n + 1)) K)
        (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) (MvPolynomial.C c) := by
    exact Localization.mk_one_eq_algebraMap
      (M := Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) _
  rw [chartHom_apply, h1, IsLocalization.Away.lift_eq]
  simp

/-- the morphism to projective space with homogeneous coordinates `b`, where `b i = 1` -/
noncomputable def toProj {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) : Spec (CommRingCat.of B) ⟶ projSpace K n :=
  Spec.map (CommRingCat.ofHom (chartHom (K := K) i b hb)) ≫ chart i

lemma toProj_str {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) :
    toProj (K := K) i b hb ≫ projSpaceStr K n = Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
  simp only [toProj, chart, projSpaceStr, Category.assoc]
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext c
  exact chartHom_const i b hb c

lemma chartHom_surj {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) (h : Algebra.adjoin K (Set.range b) = ⊤) :
    Function.Surjective (chartHom (K := K) i b hb) := by
  intro y
  have hy : y ∈ Algebra.adjoin K (Set.range b) := by rw [h]; trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ⟨_, chartHom_ratio i b hb j⟩
  | algebraMap c => exact ⟨_, chartHom_const i b hb c⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; exact ⟨u + v, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; exact ⟨u * v, map_mul _ _ _⟩

lemma toProj_immersion {B : Type} [CommRing B] [Algebra K B] (i : Fin (n + 1))
    (b : Fin (n + 1) → B) (hb : b i = 1) (h : Algebra.adjoin K (Set.range b) = ⊤) :
    IsImmersion (toProj (K := K) i b hb) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (chartHom (K := K) i b hb))) :=
    IsClosedImmersion.spec_of_surjective _ (chartHom_surj i b hb h)
  unfold toProj
  infer_instance

/-- An algebra with `n` generators embeds in projective space of dimension `n`. -/
lemma embed {B : Type} [CommRing B] [Algebra K B] (a : Fin n → B)
    (h : Algebra.adjoin K (Set.range a) = ⊤) :
    ∃ f : Spec (CommRingCat.of B) ⟶ projSpace K n, IsImmersion f ∧
      f ≫ projSpaceStr K n = Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
  refine ⟨toProj (K := K) 0 (Fin.cons 1 a) rfl, toProj_immersion _ _ _ ?_, toProj_str _ _ _⟩
  rw [← top_le_iff, ← h]
  apply Algebra.adjoin_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.succ, by simp⟩

lemma iSup_chart : ⨆ i : Fin (n + 1), (chart (K := K) i).opensRange = ⊤ := by
  have h := Proj.iSup_basicOpen_eq_top' (Gr K n) (fun i : Fin (n + 1) => MvPolynomial.X i)
    (fun i => ⟨1, X_deg i⟩) (by
      rw [← top_le_iff]
      intro p _
      have hp : p ∈ Algebra.adjoin K (Set.range (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)) := by
        rw [MvPolynomial.adjoin_range_X]; trivial
      induction hp using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin hx
      | algebraMap c =>
        exact (Algebra.adjoin (Gr K n 0) _).algebraMap_mem (algebraMap K (Gr K n 0) c)
      | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
      | mul x y _ _ hx hy => exact mul_mem (hx trivial) (hy trivial))
  rw [← h]
  congr 1
  funext i
  exact Proj.opensRange_awayι (Gr K n) _ (X_deg i) one_pos

lemma exists_chart (x : projSpace K n) : ∃ i : Fin (n + 1), x ∈ (chart (K := K) i).opensRange := by
  have h : x ∈ (⨆ i : Fin (n + 1), (chart (K := K) i).opensRange) := by rw [iSup_chart]; trivial
  exact Opens.mem_iSup.mp h

/-- Coordinates of one point in two charts. -/
lemma ratio_rel {T : Type} [CommRing T] (i j l : Fin (n + 1))
    (f : HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X i) →+* T)
    (g : HomogeneousLocalization.Away (Gr K n) (MvPolynomial.X j) →+* T)
    (h : Spec.map (CommRingCat.ofHom f) ≫ chart i = Spec.map (CommRingCat.ofHom g) ≫ chart j) :
    g (ratio j l) * f (ratio i j) = f (ratio i l) := by
  let e := Proj.pullbackAwayιIso (Gr K n) (X_deg i) one_pos (X_deg j) one_pos
    (x := MvPolynomial.X i * MvPolynomial.X j) rfl
  let t := pullback.lift _ _ h ≫ e.hom
  let r := (Spec.preimage t).hom
  have ht : Spec.map (CommRingCat.ofHom r) = t := by simp [r]
  have h1 : f = r.comp (HomogeneousLocalization.awayMap (Gr K n) (X_deg j) rfl) := by
    have : CommRingCat.ofHom f = CommRingCat.ofHom
        (HomogeneousLocalization.awayMap (Gr K n) (X_deg j) rfl) ≫ CommRingCat.ofHom r := by
      apply Spec.map_injective
      rw [Spec.map_comp, ht]
      have q := Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left (Gr K n) (X_deg i) one_pos (X_deg j) one_pos
        (x := MvPolynomial.X i * MvPolynomial.X j) rfl
      change _ = (pullback.lift _ _ h ≫ e.hom) ≫ _
      rw [Category.assoc, q]
      exact (pullback.lift_fst _ _ _).symm
    exact congrArg CommRingCat.Hom.hom this
  have h2 : g = r.comp (HomogeneousLocalization.awayMap (Gr K n) (X_deg i) (mul_comm _ _)) := by
    have : CommRingCat.ofHom g = CommRingCat.ofHom
        (HomogeneousLocalization.awayMap (Gr K n) (X_deg i) (mul_comm _ _)) ≫ CommRingCat.ofHom r := by
      apply Spec.map_injective
      rw [Spec.map_comp, ht]
      have q := Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right (Gr K n) (X_deg i) one_pos (X_deg j) one_pos
        (x := MvPolynomial.X i * MvPolynomial.X j) rfl
      change _ = (pullback.lift _ _ h ≫ e.hom) ≫ _
      rw [Category.assoc, q]
      exact (pullback.lift_snd _ _ _).symm
    exact congrArg CommRingCat.Hom.hom this
  rw [h1, h2]
  simp only [RingHom.comp_apply, ← map_mul]
  congr 1
  apply HomogeneousLocalization.val_injective
  simp only [ratio, HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one]
  ring

end Projective

open Scheme in
lemma ideal_ne_bot {X : Scheme.{0}} [IsIntegral X] (J : X.IdealSheafData) (hJ : J.support ≠ ⊤)
    (V : X.affineOpens) (hV : (V.1 : Set X).Nonempty) : J.ideal V ≠ ⊥ := by
  intro h
  apply hJ
  have h1 := J.coe_support_inter V
  rw [h] at h1
  have h2 : (V.1 : Set X) ⊆ J.support := by
    intro x hx
    have : x ∈ X.zeroLocus (U := V.1) ((⊥ : Ideal Γ(X, V.1)) : Set Γ(X, V.1)) ∩ V.1 := by
      refine ⟨?_, hx⟩
      simp
    rw [← h1] at this
    exact this.1
  apply SetLike.coe_injective
  rw [Closeds.coe_top, ← Set.univ_subset_iff, ← (V.1.isOpen.dense hV).closure_eq]
  exact J.support.isClosed.closure_subset_iff.mpr h2

/-- generators with a nonzero first one -/
lemma exists_gens {B : Type} [CommRing B] [IsNoetherianRing B] (I : Ideal B) (hI : I ≠ ⊥) :
    ∃ (n : ℕ) (a : Fin (n + 1) → B), a 0 ≠ 0 ∧ Ideal.span (Set.range a) = I := by
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine ⟨n, Fin.cons a g, by simpa using ha, ?_⟩
  rw [Fin.range_cons]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | hx)
    · exact haI
    · rw [← hg]; exact Submodule.subset_span hx
  · rw [← hg]
    exact Submodule.span_mono (Set.subset_insert _ _)

/-- Two families of coordinates, compared at the generic point. -/
lemma local_principal {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X'] (π : X' ⟶ X)
    (V W : X.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen W) (hWV : W ≤ V)
    (σ : Spec Γ(X, W) ⟶ X') [IsOpenImmersion σ] [Nonempty (Spec Γ(X, W))] (hσ : σ ≫ π = hW.fromSpec)
    (n : ℕ) (a : Fin (n + 1) → Γ(X, V)) (b : Fin (n + 1) → Γ(X, W)) (hb : b 0 = 1)
    (hab : ∀ l, X.presheaf.map (homOfLE hWV).op (a 0) * b l = X.presheaf.map (homOfLE hWV).op (a l))
    (q : X' ⟶ projSpace ℤ n) (hq : σ ≫ q = toProj (K := ℤ) (B := Γ(X, W)) 0 b hb)
    (U : X'.Opens) (hU : IsAffineOpen U) [Nonempty U] (hUV : U ≤ π ⁻¹ᵁ V) (c : Fin (n + 1))
    (hUc : U ≤ q ⁻¹ᵁ (chart (K := ℤ) c).opensRange) (l : Fin (n + 1)) :
    ∃ y : Γ(X', U), π.appLE V U hUV (a l) = y * π.appLE V U hUV (a c) := by
  -- the coordinates on `U`
  have hr : Set.range (hU.fromSpec ≫ q) ⊆ Set.range (chart (K := ℤ) (n := n) c) := by
    rintro _ ⟨x, rfl⟩
    have h1 : hU.fromSpec x ∈ U := by
      have : hU.fromSpec x ∈ Set.range hU.fromSpec := ⟨x, rfl⟩
      rwa [hU.range_fromSpec] at this
    exact hUc h1
  let k := IsOpenImmersion.lift (chart (K := ℤ) (n := n) c) (hU.fromSpec ≫ q) hr
  have hk : k ≫ chart (K := ℤ) c = hU.fromSpec ≫ q := IsOpenImmersion.lift_fac _ _ _
  let fc := (Spec.preimage k).hom
  have hfc : Spec.map (CommRingCat.ofHom fc) = k := Spec.map_preimage k
  -- the generic point
  let η := genericPoint X'
  have hηU : η ∈ U := ((genericPoint_spec X').mem_open_set_iff U.isOpen).mpr
    (by simpa using (Set.nonempty_coe_sort.mp ‹Nonempty U›))
  let F := X'.presheaf.stalk η
  let g₂ : Γ(X', U) ⟶ F := X'.presheaf.germ U η hηU
  have hinj : Function.Injective g₂ := germ_injective_of_isIntegral X' η hηU
  have hηr : Set.range (Spec.map g₂ ≫ hU.fromSpec) ⊆ Set.range σ := by
    have hopen : IsOpen (Set.range σ) := σ.isOpenEmbedding.isOpen_range
    have hησ : η ∈ Set.range σ := ((genericPoint_spec X').mem_open_set_iff hopen).mpr
      (by simpa using Set.range_nonempty σ)
    have h1 : Spec.map g₂ ≫ hU.fromSpec = X'.fromSpecStalk η := hU.fromSpecStalk_eq_fromSpecStalk hηU
    rw [h1, Scheme.range_fromSpecStalk]
    intro y hy
    exact hy.mem_open hopen hησ
  let e₁ := IsOpenImmersion.lift σ (Spec.map g₂ ≫ hU.fromSpec) hηr
  have he₁ : e₁ ≫ σ = Spec.map g₂ ≫ hU.fromSpec := IsOpenImmersion.lift_fac _ _ _
  let g₁ : Γ(X, W) ⟶ F := Spec.preimage e₁
  have hg₁ : Spec.map g₁ = e₁ := Spec.map_preimage e₁
  -- functions from `V`
  have cmp : ∀ s : Γ(X, V), g₂ (π.appLE V U hUV s) = g₁ (X.presheaf.map (homOfLE hWV).op s) := by
    have : π.appLE V U hUV ≫ g₂ = X.presheaf.map (homOfLE hWV).op ≫ g₁ := by
      apply Spec.map_injective
      rw [← cancel_mono hV.fromSpec, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
        IsAffineOpen.SpecMap_appLE_fromSpec π hV hU hUV, hV.map_fromSpec hW, hg₁, ← Category.assoc,
        ← he₁, Category.assoc, hσ]
    intro s
    exact congrArg (fun m => m.hom s) this
  -- coordinates
  have rel := ratio_rel (K := ℤ) (n := n) (T := F) 0 c l
    (g₁.hom.comp (chartHom (K := ℤ) (B := Γ(X, W)) 0 b hb)) (g₂.hom.comp fc) (by
      have h1 : Spec.map (CommRingCat.ofHom (g₁.hom.comp (chartHom (K := ℤ) (B := Γ(X, W)) 0 b hb))) =
          Spec.map g₁ ≫ Spec.map (CommRingCat.ofHom (chartHom (K := ℤ) (B := Γ(X, W)) 0 b hb)) := by
        rw [← Spec.map_comp]; rfl
      have h2 : Spec.map (CommRingCat.ofHom (g₂.hom.comp fc)) =
          Spec.map g₂ ≫ Spec.map (CommRingCat.ofHom fc) := by
        rw [← Spec.map_comp]; rfl
      have h3 : Spec.map (CommRingCat.ofHom (chartHom (K := ℤ) (B := Γ(X, W)) 0 b hb)) ≫
          chart (K := ℤ) 0 = σ ≫ q := hq.symm
      have h4 : Spec.map g₂ ≫ hU.fromSpec ≫ q = e₁ ≫ σ ≫ q := by
        rw [← Category.assoc, ← he₁, Category.assoc]
      rw [h1, h2, Category.assoc, Category.assoc, hfc, hk, hg₁, h4]
      exact congrArg (fun m => e₁ ≫ m) h3)
  simp only [RingHom.comp_apply, chartHom_ratio] at rel
  refine ⟨fc (ratio c l), hinj ?_⟩
  have m1 : g₂ (fc (ratio c l) * π.appLE V U hUV (a c)) =
      g₂ (fc (ratio c l)) * g₂ (π.appLE V U hUV (a c)) := map_mul g₂.hom _ _
  have m2 : ∀ x y, g₁ (x * y) = g₁ x * g₁ y := map_mul g₁.hom
  rw [m1, cmp, cmp, ← hab l, ← hab c, m2, m2]
  have rel' : g₂ (fc (ratio c l)) * g₁ (b c) = g₁ (b l) := rel
  rw [← rel']
  ring

lemma dominant_of_open {X U : Scheme.{0}} [IsIntegral X] [Nonempty U] (u : U ⟶ X)
    [IsOpenImmersion u] : IsDominant u :=
  ⟨u.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩

/-- a nonzero function stays nonzero under a dominant morphism of integral schemes -/
lemma pull_ne_zero {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X'] (π : X' ⟶ X) [IsDominant π]
    (V : X.Opens) (U : X'.Opens) (hU : (U : Set X').Nonempty) (h : U ≤ π ⁻¹ᵁ V) (a : Γ(X, V))
    (ha : a ≠ 0) : π.appLE V U h a ≠ 0 := by
  intro h0
  have h1 : X.basicOpen a ≠ ⊥ := fun h => ha ((basicOpen_eq_bot_iff a).mp h)
  have h2 : (X.basicOpen a : Set X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h; exact h1 (Opens.ext h)
  -- the generic point of `X'` maps into the basic open set
  have h3 : π (genericPoint X') ∈ X.basicOpen a := by
    obtain ⟨y, hy⟩ := π.denseRange.exists_mem_open (X.basicOpen a).isOpen h2
    have : (π ⁻¹ᵁ X.basicOpen a : Set X').Nonempty := ⟨y, hy⟩
    exact ((genericPoint_spec X').mem_open_set_iff (π ⁻¹ᵁ X.basicOpen a).isOpen).mpr (by simpa using this)
  have h4 : genericPoint X' ∈ U :=
    ((genericPoint_spec X').mem_open_set_iff U.isOpen).mpr (by simpa using hU)
  have h5 : genericPoint X' ∈ X'.basicOpen (π.appLE V U h a) := by
    have h6 : X'.basicOpen (π.appLE V U h a) = U ⊓ X'.basicOpen (π.app V a) := by
      rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
      exact Scheme.basicOpen_res _ _ _
    rw [h6]
    refine ⟨h4, ?_⟩
    rw [← Scheme.preimage_basicOpen]
    exact h3
  rw [h0, Scheme.basicOpen_zero] at h5
  exact h5

lemma blowup (X : Scheme.{0}) [IsIntegral X] [IsNoetherian X] (r : ℕ) (J : Fin r → X.IdealSheafData)
    (hJ : ∀ i, (J i).support ≠ ⊤) :
    ∃ (X' : Scheme.{0}) (f : X' ⟶ X), IsIntegral X' ∧ IsProper f ∧ Surjective f ∧
        (∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (f ∣_ U)) ∧
        ∀ i, InverseImageIsCartier f (J i) := by
  -- a finite cover by nonempty affine opens
  obtain ⟨m, V, hVne, hVc⟩ : ∃ (m : ℕ) (V : Fin m → X.affineOpens),
      (∀ i, ((V i).1 : Set X).Nonempty) ∧ ∀ x : X, ∃ i, x ∈ (V i).1 := by
    have hx : ∀ x : X, ∃ W : X.affineOpens, x ∈ W.1 := by
      intro x
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact ⟨⟨W, hW⟩, hxW⟩
    choose W hxW using hx
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x => ((W x).1 : Set X))
      (fun x => (W x).1.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxW x⟩)
    let e := T.equivFin
    refine ⟨T.card, fun i => W (e.symm i), fun i => ⟨_, hxW _⟩, fun x => ?_⟩
    have := hT (Set.mem_univ x)
    simp only [Set.mem_iUnion] at this
    obtain ⟨y, hy, hxy⟩ := this
    exact ⟨e ⟨y, hy⟩, by simpa using hxy⟩
  -- generators
  have hgen : ∀ (α : Fin m) (i : Fin r), ∃ (n : ℕ) (a : Fin (n + 1) → Γ(X, (V α).1)), a 0 ≠ 0 ∧
      Ideal.span (Set.range a) = (J i).ideal (V α) := by
    intro α i
    have : IsNoetherianRing Γ(X, (V α).1) := IsLocallyNoetherian.component_noetherian (V α)
    exact exists_gens _ (ideal_ne_bot (J i) (hJ i) (V α) (hVne α))
  choose n a ha0 haJ using hgen
  -- a common affine open on which the first generators are units
  obtain ⟨W, hW, hWne, hWV, hWu⟩ : ∃ W : X.Opens, IsAffineOpen W ∧ (W : Set X).Nonempty ∧
      (∀ α, W ≤ (V α).1) ∧ ∀ α i, W ≤ X.basicOpen (a α i 0) := by
    have hg1 : ∀ O : X.Opens, (O : Set X).Nonempty → genericPoint X ∈ O := fun O hO =>
      ((genericPoint_spec X).mem_open_set_iff O.isOpen).mpr (by simpa using hO)
    let O : X.Opens := ⟨(⋂ α, ((V α).1 : Set X)) ∩ ⋂ α, ⋂ i, (X.basicOpen (a α i 0) : Set X),
      (isOpen_iInter_of_finite fun α => (V α).1.isOpen).inter
        (isOpen_iInter_of_finite fun α => isOpen_iInter_of_finite fun i => (X.basicOpen _).isOpen)⟩
    have hO : genericPoint X ∈ O := by
      refine ⟨Set.mem_iInter.mpr fun α => hg1 _ (hVne α),
        Set.mem_iInter.mpr fun α => Set.mem_iInter.mpr fun i => hg1 _ ?_⟩
      rw [Set.nonempty_iff_ne_empty]
      intro h
      exact ha0 α i ((basicOpen_eq_bot_iff _).mp (Opens.ext h))
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWO⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hO O.isOpen
    exact ⟨W, hW, ⟨_, hxW⟩, fun α x hx => Set.mem_iInter.mp (hWO hx).1 α,
      fun α i x hx => Set.mem_iInter.mp (Set.mem_iInter.mp (hWO hx).2 α) i⟩
  have hWne' : Nonempty W := hWne.to_subtype
  let ρ : ∀ α, Γ(X, (V α).1) ⟶ Γ(X, W) := fun α => X.presheaf.map (homOfLE (hWV α)).op
  have hunit : ∀ α i, IsUnit (ρ α (a α i 0)) := by
    intro α i
    have h1 := RingedSpace.isUnit_res_basicOpen X.toRingedSpace (a α i 0)
    have h2 := h1.map (X.presheaf.map (homOfLE (hWu α i)).op).hom
    have h3 : X.presheaf.map (homOfLE (X.basicOpen_le (a α i 0))).op ≫
        X.presheaf.map (homOfLE (hWu α i)).op = ρ α := by
      rw [← Functor.map_comp]; rfl
    rw [← h3]
    exact h2
  let b : ∀ α i, Fin (n α i + 1) → Γ(X, W) := fun α i l =>
    ((hunit α i).unit⁻¹ : (Γ(X, W))ˣ) * ρ α (a α i l)
  have hb : ∀ α i, b α i 0 = 1 := fun α i => (hunit α i).val_inv_mul
  have hab : ∀ α i l, ρ α (a α i 0) * b α i l = ρ α (a α i l) := by
    intro α i l
    simp only [b, ← mul_assoc]
    rw [(hunit α i).mul_val_inv, one_mul]
  -- the product of projective spaces
  let eq := (finProdFinEquiv : Fin m × Fin r ≃ Fin (m * r))
  obtain ⟨Q, tQ, p, hQ, hp, hu⟩ := Core.exists_prod (Spec (CommRingCat.of ℤ)) (m * r)
    (fun x => projSpace ℤ (n (eq.symm x).1 (eq.symm x).2))
    (fun x => projSpaceStr ℤ (n (eq.symm x).1 (eq.symm x).2)) (fun x => inferInstance)
  have hterm : IsTerminal (Spec (CommRingCat.of ℤ)) := specZIsTerminal
  obtain ⟨φ, -, hφ⟩ := hu (Spec Γ(X, W)) (hterm.from _)
    (fun x => toProj (K := ℤ) (B := Γ(X, W)) 0 (b (eq.symm x).1 (eq.symm x).2) (hb _ _))
    (fun x => hterm.hom_ext _ _)
  have hne : Nonempty (Spec Γ(X, W)) := by
    have : Nontrivial Γ(X, W) := inferInstance
    exact inferInstanceAs (Nonempty (PrimeSpectrum Γ(X, W)))
  obtain ⟨X', π, q, σ, hX', hπ, hσ, e1, e2, w, -, hpb⟩ :=
    Core.graph (hterm.from X) tQ hW.fromSpec φ (hterm.hom_ext _ _)
  have hσo : IsOpenImmersion σ := MorphismProperty.of_isPullback hpb.flip (inferInstance : IsOpenImmersion hW.fromSpec)
  have hdu : IsDominant hW.fromSpec := dominant_of_open _
  have hdπ : IsDominant π := by
    have : IsDominant (σ ≫ π) := by rw [e1]; exact hdu
    exact IsDominant.of_comp σ π
  refine ⟨X', π, hX', hπ, surjective_of_isDominant_of_isClosed_range π π.isClosedMap.isClosed_range,
    ⟨W, hWne, ?_⟩, ?_⟩
  · have h1 : IsPullback σ hW.isoSpec.inv π W.ι := by
      refine IsPullback.of_iso hpb (Iso.refl _) (Iso.refl _) hW.isoSpec.symm (Iso.refl _) ?_ ?_ ?_ ?_
      · exact (Category.comp_id σ).trans (Category.id_comp σ).symm
      · rfl
      · exact (Category.comp_id π).trans (Category.id_comp π).symm
      · exact Category.comp_id _
    have h2 := (isPullback_morphismRestrict π W).flip
    let e := h1.isoIsPullback _ _ h2
    have he : e.hom ≫ (π ∣_ W) = hW.isoSpec.inv := IsPullback.isoIsPullback_hom_snd _ _ h1 h2
    have : IsIso (e.hom ≫ (π ∣_ W)) := by rw [he]; infer_instance
    exact IsIso.of_isIso_comp_left e.hom _
  · intro i x'
    obtain ⟨α, hα⟩ := hVc (π x')
    -- the component of `q`
    obtain ⟨qi, hqi⟩ : ∃ qi : X' ⟶ projSpace ℤ (n α i),
        σ ≫ qi = toProj (K := ℤ) (B := Γ(X, W)) 0 (b α i) (hb α i) := by
      have key : ∀ x y (h : eq.symm x = y), ∃ qi : X' ⟶ projSpace ℤ (n y.1 y.2),
          σ ≫ qi = toProj (K := ℤ) (B := Γ(X, W)) 0 (b y.1 y.2) (hb y.1 y.2) := by
        rintro x _ rfl
        exact ⟨q ≫ p x, by rw [← Category.assoc, e2, hφ]⟩
      exact key (eq (α, i)) (α, i) (eq.symm_apply_apply _)
    obtain ⟨c, hc⟩ := exists_chart (qi x')
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUO⟩ :=
      X'.isBasis_affineOpens.exists_subset_of_mem_open
        (show x' ∈ (π ⁻¹ᵁ (V α).1 ⊓ qi ⁻¹ᵁ (chart (K := ℤ) c).opensRange : X'.Opens) from ⟨hα, hc⟩)
        (π ⁻¹ᵁ (V α).1 ⊓ qi ⁻¹ᵁ (chart (K := ℤ) c).opensRange : X'.Opens).isOpen
    have hUV : U ≤ π ⁻¹ᵁ (V α).1 := fun y hy => (hUO hy).1
    have hUc : U ≤ qi ⁻¹ᵁ (chart (K := ℤ) c).opensRange := fun y hy => (hUO hy).2
    have hUne : Nonempty U := ⟨⟨x', hxU⟩⟩
    have key := local_principal π (V α).1 W (V α).2 hW (hWV α) σ e1 (n α i) (a α i) (b α i)
      (hb α i) (hab α i) qi hqi U hU hUV c hUc
    refine ⟨V α, ⟨U, hU⟩, hUV, hxU, π.appLE (V α).1 U hUV (a α i c), ?_, ?_⟩
    · apply mem_nonZeroDivisors_of_ne_zero
      intro h0
      obtain ⟨y, hy⟩ := key 0
      rw [h0, mul_zero] at hy
      exact pull_ne_zero π (V α).1 U ⟨x', hxU⟩ hUV _ (ha0 α i) hy
    · rw [← haJ, Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
        obtain ⟨y, hy⟩ := key l
        exact Ideal.mem_span_singleton'.mpr ⟨y, hy.symm⟩
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact Ideal.subset_span ⟨_, ⟨c, rfl⟩, rfl⟩

lemma support_ne_top {X : Scheme.{0}} [IsIntegral X] (D : X.IdealSheafData) (hD : IsCartier D) :
    D.support ≠ ⊤ := by
  intro h
  have h1 : D = ⊥ := Scheme.IdealSheafData.support_eq_top_iff.mp h
  obtain ⟨U, hx, a, ha, hU⟩ := hD (genericPoint X)
  have : Nonempty U.1 := ⟨⟨_, hx⟩⟩
  rw [h1, Scheme.IdealSheafData.ideal_bot] at hU
  have h2 : a = 0 := by
    have : a ∈ (⊥ : Ideal Γ(X, U.1)) := by
      have h3 : a ∈ Ideal.span {a} := Ideal.mem_span_singleton_self a
      rw [← hU] at h3
      exact h3
    exact (Submodule.mem_bot _).mp this
  exact nonZeroDivisors.ne_zero ha h2

lemma components_finite {X : Scheme.{0}} [IsNoetherian X] (D : X.IdealSheafData) :
    {Z : Closeds X | IsComponent D Z}.Finite := by
  obtain ⟨S, hS, hirr, hsup⟩ := NoetherianSpace.exists_finite_set_closeds_irreducible D.support
  refine hS.subset fun Z hZ => ?_
  have hle : ∀ t ∈ S, t ≤ D.support := fun t ht => by rw [hsup]; exact le_sSup ht
  have hZS : (Z : Set X) ⊆ ⋃₀ ((hS.toFinset.image (fun t : Closeds X => (t : Set X)) : Finset (Set X)) : Set (Set X)) := by
    have h1 : (D.support : Set X) = ⋃ t ∈ S, (t : Set X) := by
      rw [hsup]
      lift S to Finset (Closeds X) using hS
      rw [← Finset.sup_id_eq_sSup, Closeds.coe_finset_sup]
      simp
    intro x hx
    have h2 : x ∈ (D.support : Set X) := hZ.1.2 hx
    rw [h1] at h2
    simp only [Set.mem_iUnion] at h2
    obtain ⟨t, ht, hxt⟩ := h2
    exact ⟨t, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, hS.mem_toFinset.mpr ht, rfl⟩), hxt⟩
  obtain ⟨t, ht, hZt⟩ := isIrreducible_iff_sUnion_isClosed.mp hZ.1.1 _ (by
    intro z hz
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
    exact t.isClosed) hZS
  obtain ⟨t, ht2, rfl⟩ := Finset.mem_image.mp ht
  have ht' : t ∈ S := hS.mem_toFinset.mp ht2
  have : t ≤ Z := hZ.2 ⟨hirr t ht', hle t ht'⟩ hZt
  have h3 : Z = t := le_antisymm hZt this
  rw [h3]; exact ht'

lemma main_proof (X : Scheme.{0}) [IsIntegral X] [IsNoetherian X] (D : X.IdealSheafData)
    (hD : IsCartier D) :
      ∃ (X' : Scheme.{0}) (f : X' ⟶ X), IsIntegral X' ∧ IsProper f ∧ Surjective f ∧
        (∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (f ∣_ U)) ∧
        InverseImageIsCartier f D ∧
        ∀ Z : Closeds X, IsComponent D Z →
          InverseImageIsCartier f (Scheme.IdealSheafData.vanishingIdeal Z) := by
  have hfin := components_finite D
  let T := hfin.toFinset
  let e := T.equivFin
  let J : Fin (T.card + 1) → X.IdealSheafData :=
    Fin.cons D (fun i => Scheme.IdealSheafData.vanishingIdeal (e.symm i).1)
  have hDt := support_ne_top D hD
  obtain ⟨X', f, h1, h2, h3, h4, h5⟩ := blowup X (T.card + 1) J (by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hDt
    · have hZ : IsComponent D (e.symm i).1 := hfin.mem_toFinset.mp (e.symm i).2
      intro h
      apply hDt
      rw [← top_le_iff, ← h]
      have : (Scheme.IdealSheafData.vanishingIdeal (e.symm i).1).support = (e.symm i).1 :=
        Closeds.ext (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
      change (Scheme.IdealSheafData.vanishingIdeal (e.symm i).1).support ≤ _
      rw [this]
      exact hZ.1.2)
  refine ⟨X', f, h1, h2, h3, h4, h5 0, fun Z hZ => ?_⟩
  have := h5 (e ⟨Z, hfin.mem_toFinset.mpr hZ⟩).succ
  simpa [J] using this

end OMA.P328384

theorem OMA.solution : type_of% @OMA.S_mo_328384.main := by
  intro X _ _ D hD
  exact OMA.P328384.main_proof X D hD
