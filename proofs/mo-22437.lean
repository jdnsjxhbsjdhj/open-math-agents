import OMAStatements.S_mo_22437
import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA_Helpers
universe u

theorem image_integral {X Y : Scheme.{u}} (j : X ⟶ Y) [IsIntegral X] [QuasiCompact j] :
    IsIntegral j.image := by
  have : IsDominant j.toImage := inferInstance
  have : IrreducibleSpace j.image := by
    rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set j.image)
    rw [← j.toImage.denseRange.closure_range]
    exact by
      have h := (IrreducibleSpace.isIrreducible_univ X).image _ j.toImage.continuous.continuousOn
      rw [Set.image_univ] at h
      exact h.closure
  have : IsReduced j.image := by
    suffices ∀ x : j.image, _root_.IsReduced (j.image.presheaf.stalk x) from
      isReduced_of_isReduced_stalk _
    intro x
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
      (TopologicalSpace.Opens.mem_top (j.imageι x))
    have hV := hU.preimage j.imageι
    have hr : _root_.IsReduced Γ(j.image, j.imageι ⁻¹ᵁ U) :=
      isReduced_of_injective _ (j.toImage_app_injective ⟨U, hU⟩)
    have hx' : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hx
    obtain ⟨y, rfl⟩ := hx'
    exact isReduced_of_injective _ (asIso (hV.fromSpec.stalkMap y)).commRingCatIsoToRingEquiv.injective
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem prod_exists {U S : Scheme.{u}} (f : U ⟶ S) {ι : Type*} (Y : ι → Scheme.{u})
    (t : ∀ i, Y i ⟶ S) (ht : ∀ i, IsProper (t i)) (a : ∀ i, U ⟶ Y i) (ha : ∀ i, a i ≫ t i = f)
    (s : Finset ι) : ∃ (P : Scheme.{u}) (r : P ⟶ S) (b : U ⟶ P), IsProper r ∧ b ≫ r = f ∧
      ∀ i ∈ s, ∃ q : P ⟶ Y i, q ≫ t i = r ∧ b ≫ q = a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, 𝟙 S, f, inferInstance, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨P, r, b, hr, hb, hq⟩ := ih
    have := ht i
    have e : b ≫ r = a i ≫ t i := by rw [hb, ha]
    have e1 : pullback.lift b (a i) e ≫ pullback.fst r (t i) = b := pullback.lift_fst _ _ _
    have e2 : pullback.lift b (a i) e ≫ pullback.snd r (t i) = a i := pullback.lift_snd _ _ _
    refine ⟨pullback r (t i), pullback.fst _ _ ≫ r, pullback.lift b (a i) e,
      inferInstance, by rw [reassoc_of% e1, hb], ?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact ⟨pullback.snd _ _, pullback.condition.symm, e2⟩
    · obtain ⟨q, h1, h2⟩ := hq l hl
      exact ⟨pullback.fst _ _ ≫ q, by rw [Category.assoc, h1], by rw [reassoc_of% e1, h2]⟩

theorem restrict_dominant {X Y : Scheme.{u}} (f : X ⟶ Y) [IsDominant f] (U : Y.Opens) :
    IsDominant (f ∣_ U) := IsZariskiLocalAtTarget.restrict ‹_› U

theorem chow {S X : Scheme.{u}} (s : X ⟶ S) [IsIntegral X] [IsSeparated s]
    {ι : Type*} [Finite ι] (V : ι → X.Opens) (hV : iSup V = ⊤)
    (U : X.Opens) (hU : (U : Set X).Nonempty) (hUV : ∀ i, U ≤ V i) [QuasiCompact (U.ι ≫ s)]
    (Y : ι → Scheme.{u}) (t : ∀ i, Y i ⟶ S) (ht : ∀ i, IsProper (t i))
    (j : ∀ i, (V i).toScheme ⟶ Y i) (hjo : ∀ i, IsOpenImmersion (j i))
    (hj : ∀ i, j i ≫ t i = (V i).ι ≫ s) :
    ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (p : X' ⟶ P) (r : P ⟶ S), IsIntegral X' ∧ IsProper π ∧
      Surjective π ∧ IsIso (π ∣_ U) ∧ IsImmersion p ∧ IsProper r ∧ p ≫ r = π ≫ s := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨P, r, b, hr, hb, hq⟩ := prod_exists (U.ι ≫ s) Y t ht
    (fun i ↦ X.homOfLE (hUV i) ≫ j i) (fun i ↦ by simp [hj]) Finset.univ
  choose q hq1 hq2 using fun i ↦ hq i (Finset.mem_univ i)
  let u : U.toScheme ⟶ pullback s r := pullback.lift U.ι b hb.symm
  have hu1 : u ≫ pullback.fst s r = U.ι := pullback.lift_fst _ _ _
  have hu2 : u ≫ pullback.snd s r = b := pullback.lift_snd _ _ _
  have : QuasiCompact (u ≫ pullback.fst _ _ ≫ s) := by
    rw [reassoc_of% hu1]; infer_instance
  have : QuasiCompact u := QuasiCompact.of_comp u (pullback.fst _ _ ≫ s)
  have : Nonempty U := hU.to_subtype
  have : Nonempty U.toScheme := this
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have hX' := image_integral u
  let v := u.toImage
  have hv : IsDominant v := inferInstance
  let π : u.image ⟶ X := u.imageι ≫ pullback.fst _ _
  let p : u.image ⟶ P := u.imageι ≫ pullback.snd _ _
  have hvπ : v ≫ π = U.ι := by rw [← hu1]; exact u.toImage_imageι_assoc _
  have hvp : v ≫ p = b := by rw [← hu2]; exact u.toImage_imageι_assoc _
  have hpr : p ≫ r = π ≫ s := by
    simp only [p, π, Category.assoc]; rw [pullback.condition]
  have hπ : IsProper π := inferInstance
  have hUd : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense hU)
  have hπd : IsDominant π := by
    rw [← hvπ] at hUd
    exact IsDominant.of_comp v π
  have hπs : Surjective π :=
    surjective_of_isDominant_of_isClosed_range _ π.isClosedMap.isClosed_range
  refine ⟨u.image, P, π, p, r, hX', hπ, hπs, ?_, ?_, hr, hpr⟩
  · let σ : U.toScheme ⟶ (π ⁻¹ᵁ U).toScheme := IsOpenImmersion.lift (π ⁻¹ᵁ U).ι v (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change π (v x) ∈ U
      rw [← Scheme.Hom.comp_apply, hvπ]
      exact x.2)
    have hσ : σ ≫ (π ⁻¹ᵁ U).ι = v := IsOpenImmersion.lift_fac _ _ _
    have h1 : σ ≫ (π ∣_ U) = 𝟙 _ := by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hσ, hvπ,
        Category.id_comp]
    have hσd : IsDominant σ := by
      have : IsDominant (σ ≫ (π ⁻¹ᵁ U).ι) := by rw [hσ]; exact hv
      exact IsDominant.of_comp_of_isOpenImmersion σ (π ⁻¹ᵁ U).ι
    have h2 : (π ∣_ U) ≫ σ = 𝟙 _ := by
      refine ext_of_isDominant_of_isSeparated (π ∣_ U) ?_ σ ?_
      · rw [Category.assoc, h1]; simp
      · rw [reassoc_of% h1]; simp
    exact ⟨σ, h2, h1⟩
  · let Q : ι → P.Opens := fun i ↦ q i ⁻¹ᵁ (j i).opensRange
    have : MorphismProperty.RespectsRight @IsImmersion @IsOpenImmersion :=
      ⟨fun i hi f hf ↦ by
        have : IsOpenImmersion i := hi
        have : IsImmersion f := hf
        exact IsImmersion.comp f i⟩
    apply IsZariskiLocalAtTarget.of_range_subset_iSup Q
    · rintro _ ⟨x, rfl⟩
      have hx : π x ∈ iSup V := by rw [hV]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
      have hd := restrict_dominant v (π ⁻¹ᵁ V i)
      have := ht i
      have key : (π ∣_ V i) ≫ j i = (π ⁻¹ᵁ V i).ι ≫ p ≫ q i := by
        refine ext_of_isDominant_of_isSeparated (t i) ?_ (v ∣_ (π ⁻¹ᵁ V i)) ?_
        · simp only [Category.assoc, hj, hq1, hpr, morphismRestrict_ι_assoc]
        · rw [morphismRestrict_ι_assoc, reassoc_of% hvp, hq2, ← Category.assoc, ← Category.assoc]
          congr 1
          rw [← cancel_mono (V i).ι]
          simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, hvπ,
            Scheme.homOfLE_ι]
      let y : (π ⁻¹ᵁ V i).toScheme := ⟨x, hi⟩
      exact ⟨(π ∣_ V i) y, congrArg (fun f : (π ⁻¹ᵁ V i).toScheme ⟶ Y i ↦ f y) key⟩
    · intro i
      let l : (Q i).toScheme ⟶ (V i).toScheme := IsOpenImmersion.lift (j i) ((Q i).ι ≫ q i) (by
        rintro _ ⟨x, rfl⟩
        exact x.2)
      have hl : l ≫ j i = (Q i).ι ≫ q i := IsOpenImmersion.lift_fac _ _ _
      let g := l ≫ (V i).ι
      have hg : g ≫ s = (Q i).ι ≫ r := by
        simp only [g, Category.assoc, ← hj, reassoc_of% hl, hq1]
      have hd := restrict_dominant v (p ⁻¹ᵁ Q i)
      have key : (p ∣_ Q i) ≫ g = (p ⁻¹ᵁ Q i).ι ≫ π := by
        refine ext_of_isDominant_of_isSeparated s ?_ (v ∣_ (p ⁻¹ᵁ Q i)) ?_
        · simp only [Category.assoc, hg, morphismRestrict_ι_assoc, hpr]
        · rw [morphismRestrict_ι_assoc, hvπ, ← X.homOfLE_ι (hUV i)]
          simp only [g, ← Category.assoc]
          congr 1
          rw [← cancel_mono (j i)]
          simp only [Category.assoc, hl, morphismRestrict_ι_assoc, reassoc_of% hvp, hq2]
      have e : (p ∣_ Q i) ≫ pullback.lift g (Q i).ι hg = (p ⁻¹ᵁ Q i).ι ≫ u.imageι := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, key, Category.assoc]
        · rw [Category.assoc, pullback.lift_snd, morphismRestrict_ι, Category.assoc]
      have : IsImmersion ((p ∣_ Q i) ≫ pullback.lift g (Q i).ι hg) := by
        rw [e]; infer_instance
      exact IsImmersion.of_comp _ (pullback.lift g (Q i).ι hg)

theorem small_open {X : Scheme.{u}} [IsIntegral X] {ι : Type*} (V : ι → X.Opens)
    (hV : ∀ i, (V i : Set X).Nonempty) (s : Finset ι) :
    ∃ U : X.Opens, (U : Set X).Nonempty ∧ ∀ i ∈ s, U ≤ V i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, ⟨Classical.arbitrary X, trivial⟩, by simp⟩
  | insert i s hi ih =>
    obtain ⟨U, hU, h⟩ := ih
    refine ⟨U ⊓ V i, nonempty_preirreducible_inter U.isOpen (V i).isOpen hU (hV i), ?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact inf_le_right
    · exact inf_le_left.trans (h l hl)

noncomputable section
open MvPolynomial HomogeneousLocalization

section
variable (k : Type) [Field k] (σ : Type)
abbrev gr := homogeneousSubmodule σ k
abbrev c : k →+* gr k σ 0 := algebraMap k (gr k σ 0)
lemma cb : Function.Bijective (c k σ) := by
  refine ⟨fun a b e ↦ MvPolynomial.C_injective σ k (congrArg Subtype.val e), ?_⟩
  intro x
  have hx := x.property
  change (x : MvPolynomial σ k) ∈ homogeneousSubmodule σ k 0 at hx
  rw [homogeneousSubmodule_zero, Submodule.mem_one] at hx
  obtain ⟨r, hr⟩ := hx
  exact ⟨r, Subtype.ext hr⟩
instance : GradedRing (gr k σ) := MvPolynomial.gradedAlgebra
lemma ft [Finite σ] : Algebra.FiniteType (gr k σ 0) (MvPolynomial σ k) := by
  change (algebraMap (gr k σ 0) (MvPolynomial σ k)).FiniteType
  apply RingHom.FiniteType.of_comp_finiteType (f := c k σ)
  change (algebraMap k (MvPolynomial σ k)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  infer_instance
lemma str_proper [Finite σ] :
    IsProper (Proj.toSpecZero (gr k σ) ≫ Spec.map (CommRingCat.ofHom (c k σ))) := by
  have := ft k σ
  have : IsIso (CommRingCat.ofHom (c k σ)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (cb k σ)
  infer_instance
end

open OMA.S_mo_22437

theorem of_imm {k : Type} [Field k] {X P : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of k))
    (p : X ⟶ P) (r : P ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [QuasiCompact s]
    [IsImmersion p] [IsProper r] (h : p ≫ r = s) : HasCompactification s := by
  have : QuasiCompact (p ≫ r) := by rw [h]; infer_instance
  have : QuasiCompact p := QuasiCompact.of_comp p r
  have := image_integral p
  exact ⟨p.image, p.toImage, p.imageι ≫ r, ⟨inferInstance, inferInstance, inferInstance,
    inferInstance⟩, inferInstance, inferInstance, inferInstance, by simp [h]⟩

variable (k : Type) [Field k] (n : ℕ)
abbrev A := MvPolynomial (Option (Fin n)) k
abbrev t : A k n := X none
lemma ht : t k n ∈ gr k (Option (Fin n)) 1 := isHomogeneous_X _ _
abbrev D := Away (gr k (Option (Fin n))) (t k n)
abbrev ev : A k n →+* MvPolynomial (Fin n) k :=
  (aeval (R := k) (fun i : Option (Fin n) ↦ i.elim 1 X)).toRingHom
lemma ev_t : ev k n (t k n) = 1 := by simp [ev,t]
abbrev deh : D k n →+* MvPolynomial (Fin n) k :=
  (IsLocalization.Away.lift (S := Localization.Away (t k n)) (g := ev k n) (t k n)
    (by rw [ev_t]; exact isUnit_one)).comp (algebraMap (D k n) (Localization.Away (t k n)))
lemma deh_c (r : k) :
    deh k n (fromZeroRingHom (gr k _) (Submonoid.powers (t k n)) (c k _ r)) = C r := by
  rw [deh, RingHom.comp_apply]
  change IsLocalization.Away.lift (S := Localization.Away (t k n)) (g := ev k n) (t k n)
    _ (algebraMap (A k n) _ (C r)) = _
  rw [IsLocalization.Away.lift_eq]
  simp [ev]
lemma deh_x (i : Fin n) : ∃ v, deh k n v = X i := by
  have hx : X (some i) ∈ gr k (Option (Fin n)) (1 • (1 : ℕ)) := by
    rw [one_smul]
    exact isHomogeneous_X _ _
  refine ⟨Away.mk (gr k _) (ht k n) 1 _ hx, ?_⟩
  rw [deh, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk']
  have e := congrArg (IsLocalization.Away.lift (S := Localization.Away (t k n)) (g := ev k n)
    (t k n) (by rw [ev_t]; exact isUnit_one)) (IsLocalization.mk'_spec
      (Localization.Away (t k n)) (X (some i)) (⟨t k n ^ 1, by use 1⟩ : Submonoid.powers (t k n)))
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at e
  simpa [ev,t] using e
lemma deh_surj : Function.Surjective (deh k n) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨_, deh_c k n a⟩
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨_, map_add _ x y⟩
  | mul_X p i hp =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, hy⟩ := deh_x k n i
    exact ⟨x*y, by rw [map_mul, hy]⟩

theorem affine_compact {k : Type} [Field k] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [LocallyOfFiniteType s] [IsAffine X] : HasCompactification s := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.isoSpec.inv ≫ s)
  have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  let : Algebra k Γ(X, ⊤) := φ.hom.toAlgebra
  have h : φ.hom.FiniteType :=
    HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) |>.mp inferInstance
  have hft : Algebra.FiniteType k Γ(X, ⊤) := h
  obtain ⟨m, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  let a : CommRingCat.of (D k m) ⟶ Γ(X, ⊤) := CommRingCat.ofHom (p.toRingHom.comp (deh k m))
  have : IsClosedImmersion (Spec.map a) :=
    IsClosedImmersion.spec_of_surjective a (hp.comp (deh_surj k m))
  let j := Spec.map a ≫ Proj.awayι (gr k _) (t k m) (ht k m) (by decide)
  have := str_proper k (Option (Fin m))
  have eq : j ≫ (Proj.toSpecZero (gr k _) ≫ Spec.map (CommRingCat.ofHom (c k _))) = Spec.map φ := by
    dsimp only [j]
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    change p (deh k m (fromZeroRingHom _ _ (c k _ r))) = _
    rw [deh_c]
    exact p.commutes r
  have : QuasiCompact s := by
    have : s = X.isoSpec.hom ≫ Spec.map φ := by simp [hφ]
    rw [this]; infer_instance
  exact of_imm s (X.isoSpec.hom ≫ j) _ (by rw [Category.assoc, eq, hφ]; simp)

end
end OMA_Helpers

open OMA_Helpers OMA.S_mo_22437 in
theorem OMA.solution : type_of% @OMA.S_mo_22437.main := by
  intro k _ X s hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  constructor
  · rintro (h | ⟨n, i, hi, he⟩)
    · exact affine_compact s
    · have : IsProper (projSpaceStr k n) := str_proper k (Fin (n + 1))
      exact of_imm s i _ he
  · have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun i : X.affineOpens ↦ (i.1 : Set X))
      (fun i ↦ i.1.isOpen) (by
        intro x _
        obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
          (TopologicalSpace.Opens.mem_top x)
        exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hx⟩)
    let ι := {i : T // (i.1.1 : Set X).Nonempty}
    let V : ι → X.Opens := fun i ↦ i.1.1.1
    have hV : iSup V = ⊤ := by
      refine top_unique fun x _ ↦ ?_
      obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨i, hi⟩, ⟨x, hx⟩⟩, hx⟩
    have hc : ∀ i, HasCompactification ((V i).ι ≫ s) := fun i ↦ by
      have : Nonempty (V i).toScheme := i.2.to_subtype
      have : IsIntegral (V i).toScheme := isIntegral_of_isOpenImmersion (V i).ι
      have : IsAffine (V i).toScheme := i.1.1.2
      exact affine_compact _
    choose Y j t hvar ht hjo hjd hj using hc
    have := Fintype.ofFinite ι
    obtain ⟨U', ⟨x, hx⟩, hU'⟩ := small_open V (fun i ↦ i.2) Finset.univ
    obtain ⟨U, hUa, hxU, hUU⟩ := exists_isAffineOpen_mem_and_subset hx
    have : IsAffine U.toScheme := hUa
    obtain ⟨X', P, π, p, r, a1, a2, a3, a4, a5, a6, a7⟩ := chow s V hV U ⟨x, hxU⟩
      (fun i ↦ le_trans hUU (hU' i (Finset.mem_univ i))) Y t ht j hjo hj
    exact ⟨X', π, ⟨a1, inferInstance, inferInstance, inferInstance⟩, a2, a3,
      ⟨U, ⟨x, hxU⟩, a4⟩, of_imm _ p r a7⟩
