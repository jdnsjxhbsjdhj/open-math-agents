import OMAStatements.S_mo_272528

namespace OMA.P_mo_272528

open AlgebraicGeometry CategoryTheory Limits OMA.S_mo_272528

/-! ## Section 0: Generic affine open-subscheme and stalk helpers -/

section GenericHelpers

abbrev specBasicOpen (R : Type) [CommRing R] (f : R) : (Spec (CommRingCat.of R)).Opens :=
  PrimeSpectrum.basicOpen f

noncomputable def eBasicOpen (R : Type) [CommRing R] (f : R) :
    Spec (CommRingCat.of (Localization.Away f)) ≅ (specBasicOpen R f).toScheme :=
  haveI : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of R) f
  IsOpenImmersion.isoOfRangeEq
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))
    (specBasicOpen R f).ι
    (by
      rw [Scheme.Opens.range_ι, Spec.map_base]
      exact PrimeSpectrum.localization_away_comap_range (Localization.Away f) f)

lemma eBasicOpen_hom_ι (R : Type) [CommRing R] (f : R) :
    (eBasicOpen R f).hom ≫ (specBasicOpen R f).ι =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) := by
  have _ : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of R) f
  exact IsOpenImmersion.isoOfRangeEq_hom_fac
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))
    (specBasicOpen R f).ι _

lemma etale_of_isIso {X Y : Scheme} (f : X ⟶ Y) [IsIso f] : Etale f := inferInstance

lemma isLocalHom_stalkPullback {k : Type} [Field k] {X Y : VarPt k} (f : EtalePtHom X Y) :
    IsLocalHom (stalkPullback f).hom := by
  dsimp [stalkPullback]
  have heq : ∀ {p q : Y.scheme} (hpq : p = q),
      IsLocalHom (eqToHom (congrArg (fun z => Y.scheme.presheaf.stalk z) hpq)).hom := by
    rintro p _ rfl
    simp only [eqToHom_refl, CommRingCat.hom_id]
    infer_instance
  have h1 : IsLocalHom
      (eqToHom (congrArg (fun z => Y.scheme.presheaf.stalk z) f.map_pt.symm)).hom :=
    heq f.map_pt.symm
  have h2 : IsLocalHom (f.hom.stalkMap X.pt).hom := inferInstance
  exact @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ h2 h1

lemma stalkIso_spec_map_algebraMap {R : Type} [CommRing R] (φ : R →+* R)
    (x : PrimeSpectrum R) (hx : PrimeSpectrum.comap φ x = x) (a : R) :
    (eqToHom (congrArg (fun p => (Spec (CommRingCat.of R)).presheaf.stalk p) hx.symm) ≫
      (Spec.map (CommRingCat.ofHom φ)).stalkMap x)
        ((Spec.stalkIso (CommRingCat.of R) x).inv (algebraMap R _ a)) =
      (Spec.stalkIso (CommRingCat.of R) x).inv (algebraMap R _ (φ a)) := by
  let X := Spec (CommRingCat.of R)
  let g := Spec.map (CommRingCat.ofHom φ)
  have hto : ∀ (y : PrimeSpectrum R) (b : R),
      (Spec.stalkIso (CommRingCat.of R) y).inv
          (algebraMap R (Localization.AtPrime y.asIdeal) b) =
        X.presheaf.germ ⊤ y trivial ((Scheme.ΓSpecIso (CommRingCat.of R)).inv b) := by
    intro y b
    let _ : Algebra R ((structurePresheafInCommRingCat R).stalk y) :=
      StructureSheaf.stalkAlgebra R y
    have h1 : (Spec.stalkIso (CommRingCat.of R) y).inv
        (algebraMap R (Localization.AtPrime y.asIdeal) b) =
        StructureSheaf.toStalk R y b :=
      (StructureSheaf.stalkIso R y).commutes b
    have h2 := ConcreteCategory.congr_hom (StructureSheaf.algebraMap_germ (R := R) ⊤ y trivial) b
    rw [h1, ← h2]
    rfl
  rw [hto x a, hto x (φ a)]
  have hgx : g x = x := by
    dsimp [g]
    rw [Spec.map_base]
    exact hx
  have hgerm := Scheme.Hom.germ_stalkMap g ⊤ x trivial
  have hnat : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
    have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have heq : ∀ {y : PrimeSpectrum R} (hy : y = x),
      (eqToHom (congrArg (fun p => X.presheaf.stalk p) hy.symm))
          (X.presheaf.germ ⊤ x trivial ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)) =
        X.presheaf.germ ⊤ y trivial ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) := by
    rintro y rfl
    simp
  change g.stalkMap x ((eqToHom (congrArg (fun p => X.presheaf.stalk p) hgx.symm))
      (X.presheaf.germ ⊤ x trivial ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a))) = _
  rw [heq hgx]
  have hg := ConcreteCategory.congr_hom hgerm ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)
  have hn := ConcreteCategory.congr_hom hnat a
  change g.stalkMap x (X.presheaf.germ ⊤ (g x) trivial
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)) =
    X.presheaf.germ (g ⁻¹ᵁ ⊤) x trivial (g.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a))
    at hg
  change g.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) =
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv (φ a) at hn
  rw [hg, hn]
  rfl

lemma smooth1_of_iso_spec {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k)) {S : Type} [CommRing S] [Algebra k S]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 k S]
    (e : Spec (CommRingCat.of S) ≅ X)
    (he : e.hom ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k S))) :
    SmoothOfRelativeDimension 1 f := by
  have : IsAffine X := IsAffine.of_isIso e.inv
  refine SmoothOfRelativeDimension.mk (fun x => ?_)
  refine ⟨⊤, isAffineOpen_top _, ⊤, isAffineOpen_top X, trivial, le_rfl, ?_⟩
  let eAppTop : Γ(X, ⊤) ≅ Γ(Spec (CommRingCat.of S), ⊤) :=
    { hom := e.hom.appTop
      inv := e.inv.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id]; simp
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, e.hom_inv_id]; simp }
  let ringIso : Γ(X, ⊤) ≅ CommRingCat.of S :=
    eAppTop ≪≫ Scheme.ΓSpecIso (CommRingCat.of S)
  let eRing : Γ(X, ⊤) ≃+* S := ringIso.commRingCatIsoToRingEquiv
  let eK : Γ(Spec (CommRingCat.of k), ⊤) ≅ CommRingCat.of k :=
    Scheme.ΓSpecIso (CommRingCat.of k)
  -- Express f.appLE ⊤ ⊤ le_rfl as eK.hom ≫ algebraMap k S ≫ ringIso.inv
  have happ : eK.inv ≫ f.appLE ⊤ ⊤ le_rfl ≫ ringIso.hom =
      CommRingCat.ofHom (algebraMap k S) := by
    have h1 : f.appLE ⊤ ⊤ le_rfl ≫ e.hom.appTop = (e.hom ≫ f).appTop := by
      have htop : f.appLE ⊤ ⊤ le_rfl = f.appTop := by
        change f.appTop ≫ X.presheaf.map (𝟙 _) = f.appTop
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
      rw [htop, Scheme.Hom.comp_appTop]
    have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k S))
    dsimp [ringIso, eAppTop]
    rw [← Category.assoc (f.appLE ⊤ ⊤ le_rfl), h1, he, hnat]
    simp [eK]
  let _ : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, ⊤) := (f.appLE ⊤ ⊤ le_rfl).hom.toAlgebra
  -- Convert via AlgEquiv over Γ(Spec k, ⊤)
  let _ : Algebra k Γ(X, ⊤) := (eK.inv ≫ f.appLE ⊤ ⊤ le_rfl).hom.toAlgebra
  have hX_k : Algebra.IsStandardSmoothOfRelativeDimension 1 k Γ(X, ⊤) := by
    let eAlg : S ≃ₐ[k] Γ(X, ⊤) :=
      AlgEquiv.ofRingEquiv (f := eRing.symm) (fun c => by
        have hc := ConcreteCategory.congr_hom happ c
        have hc' := congrArg ringIso.inv.hom hc
        change ringIso.inv.hom (ringIso.hom.hom ((f.appLE ⊤ ⊤ le_rfl).hom (eK.inv.hom c))) =
          ringIso.inv.hom (algebraMap k S c) at hc'
        have hinv : ringIso.inv.hom (ringIso.hom.hom ((f.appLE ⊤ ⊤ le_rfl).hom (eK.inv.hom c))) =
            (f.appLE ⊤ ⊤ le_rfl).hom (eK.inv.hom c) :=
          ConcreteCategory.congr_hom ringIso.hom_inv_id _
        rw [hinv] at hc'
        exact hc'.symm)
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 eAlg
  have hcomp_eq : (f.appLE ⊤ ⊤ le_rfl).hom =
      (eK.inv ≫ f.appLE ⊤ ⊤ le_rfl).hom.comp eK.hom.hom := by
    have h : eK.hom ≫ (eK.inv ≫ f.appLE ⊤ ⊤ le_rfl) = f.appLE ⊤ ⊤ le_rfl := by simp
    exact (congrArg CommRingCat.Hom.hom h).symm
  -- Standard smooth is stable under precomposition by an isomorphism of base rings
  let _ : Algebra Γ(Spec (CommRingCat.of k), ⊤) k := eK.hom.hom.toAlgebra
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 Γ(Spec (CommRingCat.of k), ⊤) k := by
    let eBase : Γ(Spec (CommRingCat.of k), ⊤) ≃ₐ[Γ(Spec (CommRingCat.of k), ⊤)] k :=
      AlgEquiv.ofRingEquiv (f := eK.commRingCatIsoToRingEquiv) (fun _ => rfl)
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 0 eBase
  have _ : IsScalarTower Γ(Spec (CommRingCat.of k), ⊤) k Γ(X, ⊤) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change (f.appLE ⊤ ⊤ le_rfl).hom r = ((eK.inv ≫ f.appLE ⊤ ⊤ le_rfl).hom) (eK.hom.hom r)
      rw [hcomp_eq]; rfl)
  have htr := Algebra.IsStandardSmoothOfRelativeDimension.trans 0 1
    Γ(Spec (CommRingCat.of k), ⊤) k Γ(X, ⊤)
  rw [add_zero] at htr
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr htr

end GenericHelpers

/-! ## Section 1: The integral tacnode curve `y^2 + x^2 y + x^5 = 0` in char 2 -/

section CharTwoCurve

variable (k : Type) [Field k]

abbrev R2 : Type := MvPolynomial (Fin 2) k

noncomputable def xR : R2 k := MvPolynomial.X 0
noncomputable def yR : R2 k := MvPolynomial.X 1

noncomputable def relPoly : R2 k := (yR k) ^ 2 + (xR k) ^ 2 * yR k + (xR k) ^ 5

noncomputable def Irel : Ideal (R2 k) := Ideal.span {relPoly k}

abbrev A : Type := R2 k ⧸ Irel k

noncomputable def mkA : R2 k →ₐ[k] A k := Ideal.Quotient.mkₐ k (Irel k)

noncomputable def xA : A k := mkA k (xR k)
noncomputable def yA : A k := mkA k (yR k)

lemma rel_eq : (yA k) ^ 2 + (xA k) ^ 2 * yA k + (xA k) ^ 5 = 0 := by
  have hmem : relPoly k ∈ Irel k := Ideal.subset_span (Set.mem_singleton _)
  have h0 : mkA k (relPoly k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  simpa [relPoly, xA, yA, map_add, map_mul, map_pow] using h0

noncomputable def uP : Polynomial k := Polynomial.X
noncomputable def tP : Polynomial k := (uP k) ^ 2 + uP k

lemma tP_natDegree : (tP k).natDegree = 2 := by
  have hX2 : ((Polynomial.X : Polynomial k) ^ 2).natDegree = 2 := Polynomial.natDegree_X_pow 2
  have hX1 : (Polynomial.X : Polynomial k).natDegree = 1 := Polynomial.natDegree_X
  change ((Polynomial.X : Polynomial k) ^ 2 + Polynomial.X).natDegree = 2
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact hX2
  · omega

lemma tP_ne_zero : tP k ≠ 0 := by
  intro h
  have := tP_natDegree k
  rw [h, Polynomial.natDegree_zero] at this
  omega

lemma comp_tP_eq_zero {p : Polynomial k} (hp : p.comp (tP k) = 0) : p = 0 := by
  by_contra hne
  have hdeg : (p.comp (tP k)).natDegree = p.natDegree * 2 := by
    rw [Polynomial.natDegree_comp, tP_natDegree]
  rw [hp, Polynomial.natDegree_zero] at hdeg
  have h0 : p.natDegree = 0 := by omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hp hne
  rw [Polynomial.C_comp] at hp
  exact hne hp

noncomputable def ev00R2 : R2 k →ₐ[k] k := MvPolynomial.aeval ![0, 0]

lemma ev00R2_relPoly : ev00R2 k (relPoly k) = 0 := by
  simp [ev00R2, relPoly, xR, yR]

noncomputable def ev00 : A k →ₐ[k] k :=
  Ideal.Quotient.liftₐ (Irel k) (ev00R2 k) (by
    intro r hr
    rw [Irel, Ideal.mem_span_singleton] at hr
    rcases hr with ⟨q, rfl⟩
    rw [map_mul, ev00R2_relPoly, zero_mul])

lemma ev00_surjective : Function.Surjective (ev00 k) :=
  fun c => ⟨algebraMap k (A k) c, by simp⟩

lemma isMaximal_ker_ev00 : (RingHom.ker (ev00 k).toRingHom).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (ev00 k).toRingHom (ev00_surjective k)

noncomputable def x0 : PrimeSpectrum (A k) :=
  ⟨RingHom.ker (ev00 k).toRingHom, (isMaximal_ker_ev00 k).isPrime⟩

lemma isClosed_x0 : IsClosed ({x0 k} : Set (PrimeSpectrum (A k))) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal (x0 k)).mpr (isMaximal_ker_ev00 k)

lemma xA_mem_x0 : xA k ∈ (x0 k).asIdeal := by
  change ev00 k (xA k) = 0
  change ev00R2 k (xR k) = 0
  simp [ev00R2, xR]

lemma yA_mem_x0 : yA k ∈ (x0 k).asIdeal := by
  change ev00 k (yA k) = 0
  change ev00R2 k (yR k) = 0
  simp [ev00R2, yR]

lemma x0_asIdeal_eq_span : (x0 k).asIdeal = Ideal.span {xA k, yA k} := by
  apply le_antisymm
  · intro a ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hr0 : ev00R2 k r = 0 := ha
    have hmem : ∀ s : R2 k,
        mkA k s - algebraMap k (A k) (ev00R2 k s) ∈ Ideal.span ({xA k, yA k} : Set (A k)) := by
      intro s
      induction s using MvPolynomial.induction_on with
      | C c =>
        simp [mkA, ev00R2]
      | add s₁ s₂ h₁ h₂ =>
        have h : mkA k (s₁ + s₂) - algebraMap k (A k) (ev00R2 k (s₁ + s₂)) =
            (mkA k s₁ - algebraMap k (A k) (ev00R2 k s₁)) +
            (mkA k s₂ - algebraMap k (A k) (ev00R2 k s₂)) := by
          simp [map_add]; ring
        rw [h]
        exact Ideal.add_mem _ h₁ h₂
      | mul_X s i hs =>
        have hxi : ev00R2 k (MvPolynomial.X i) = 0 := by
          fin_cases i <;> simp [ev00R2]
        have h2 : mkA k (s * MvPolynomial.X i) -
            algebraMap k (A k) (ev00R2 k (s * MvPolynomial.X i)) =
            mkA k s * mkA k (MvPolynomial.X i) := by
          rw [map_mul, map_mul, hxi, mul_zero, map_zero, sub_zero]
        rw [h2]
        fin_cases i
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [xA, xR]))
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [yA, yR]))
    have h := hmem r
    rw [hr0, map_zero, sub_zero] at h
    exact h
  · rw [Ideal.span_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz2
    · exact xA_mem_x0 k
    · rw [Set.mem_singleton_iff.mp hz2]
      exact yA_mem_x0 k

lemma isMaximal_ker_eval (c : k) :
    (RingHom.ker (Polynomial.evalRingHom c)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩)

noncomputable def p0 : PrimeSpectrum (Polynomial k) :=
  ⟨RingHom.ker (Polynomial.evalRingHom (0 : k)), (isMaximal_ker_eval k 0).isPrime⟩

noncomputable def p1 : PrimeSpectrum (Polynomial k) :=
  ⟨RingHom.ker (Polynomial.evalRingHom (1 : k)), (isMaximal_ker_eval k 1).isPrime⟩

lemma p0_ne_p1 : p0 k ≠ p1 k := by
  intro h
  have hmem : uP k ∈ (p0 k).asIdeal := by
    change Polynomial.eval (0 : k) Polynomial.X = 0
    simp
  rw [h] at hmem
  have h1 : Polynomial.eval (1 : k) Polynomial.X = 0 := hmem
  simp at h1

noncomputable def xA2Submonoid : Submonoid.powers (xA k) :=
  ⟨(xA k) ^ 2, ⟨2, rfl⟩⟩

noncomputable def uInLocA : Localization.Away (xA k) :=
  IsLocalization.mk' (Localization.Away (xA k)) (yA k) (xA2Submonoid k)

lemma xA2_mul_uInLocA :
    algebraMap (A k) (Localization.Away (xA k)) ((xA k) ^ 2) * uInLocA k =
      algebraMap (A k) (Localization.Away (xA k)) (yA k) := by
  simpa [uInLocA, xA2Submonoid, mul_comm] using
    IsLocalization.mk'_spec' (Localization.Away (xA k)) (yA k) (xA2Submonoid k)

noncomputable def structA : Spec (CommRingCat.of (A k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (A k)))

noncomputable def structTilde : Spec (CommRingCat.of (Polynomial k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))

lemma lft_structA : LocallyOfFiniteType (structA k) := by
  rw [structA, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact (RingHom.finiteType_algebraMap (A := k) (B := A k)).mpr
    (Algebra.FiniteType.of_surjective (mkA k) Ideal.Quotient.mk_surjective)

lemma isStandardSmooth1_poly :
    Algebra.IsStandardSmoothOfRelativeDimension 1 k (Polynomial k) := by
  refine ⟨Unit, Empty, inferInstance, inferInstance, ?_⟩
  let e : MvPolynomial Unit k ≃ₐ[k] Polynomial k := MvPolynomial.uniqueAlgEquiv k Unit
  have haeval : MvPolynomial.aeval (fun _ : Unit => (Polynomial.X : Polynomial k)) =
      e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    simp [e]
  let P : Algebra.PreSubmersivePresentation k (Polynomial k) Unit Empty :=
    { val := fun _ => Polynomial.X
      σ' := e.symm
      aeval_val_σ' := fun s => by
        rw [haeval]
        exact e.apply_symm_apply s
      relation := Empty.elim
      span_range_relation_eq_ker := by
        have hrange : Set.range (Empty.elim : Empty → MvPolynomial Unit k) = ∅ := by
          ext x; simp
        rw [hrange, Ideal.span_empty]
        symm
        rw [eq_bot_iff]
        intro f hf
        have hf0 : e f = 0 := by
          change MvPolynomial.aeval (fun _ : Unit => (Polynomial.X : Polynomial k)) f = 0 at hf
          rwa [haeval] at hf
        exact e.injective (hf0.trans (map_zero e).symm)
      map := Empty.elim
      map_inj := fun x => Empty.elim x }
  refine ⟨⟨P, ?_⟩, ?_⟩
  · rw [P.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty (A := P.jacobiMatrix), map_one]
    exact isUnit_one
  · change Nat.card Unit - Nat.card Empty = 1
    simp

lemma smooth1_of_isStandardSmooth1 {S : Type} [CommRing S] [Algebra k S]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 k S] :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k S))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  refine ⟨{(1 : S)}, by simp, ?_⟩
  intro t ht
  rw [Set.mem_singleton_iff.mp ht]
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 S (Localization.Away (1 : S)) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away (1 : S)
  have h := Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 k S (Localization.Away (1 : S))
  rw [zero_add] at h
  have hcomp : (algebraMap S (Localization.Away (1 : S))).comp (algebraMap k S) =
      algebraMap k (Localization.Away (1 : S)) :=
    (IsScalarTower.algebraMap_eq k S (Localization.Away (1 : S))).symm
  change RingHom.IsStandardSmoothOfRelativeDimension 1
    ((algebraMap S (Localization.Away (1 : S))).comp (algebraMap k S))
  rw [hcomp]
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr h

lemma smooth1_structTilde : SmoothOfRelativeDimension 1 (structTilde k) := by
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 1 k (Polynomial k) :=
    isStandardSmooth1_poly k
  exact smooth1_of_isStandardSmooth1 k (S := Polynomial k)

noncomputable abbrev Uopen : (Spec (CommRingCat.of (A k))).Opens :=
  specBasicOpen (A k) (xA k)

noncomputable def ιLocA :
    Spec (CommRingCat.of (Localization.Away (xA k))) ⟶ Spec (CommRingCat.of (A k)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (A k) (Localization.Away (xA k))))

noncomputable def ιLocT :
    Spec (CommRingCat.of (Localization.Away (tP k))) ⟶ Spec (CommRingCat.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (Localization.Away (tP k))))

noncomputable def sigmaP : Polynomial k →ₐ[k] Polynomial k :=
  Polynomial.aeval (uP k + 1)

noncomputable def gTildeMap :
    Spec (CommRingCat.of (Polynomial k)) ⟶ Spec (CommRingCat.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (sigmaP k).toRingHom)

lemma gTildeMap_p0 : gTildeMap k (p0 k) = p1 k := by
  dsimp [gTildeMap]
  rw [Spec.map_base]
  apply PrimeSpectrum.ext
  ext p
  change Polynomial.eval (0 : k) (sigmaP k p) = 0 ↔ Polynomial.eval (1 : k) p = 0
  have h : (Polynomial.aeval (0 : k)).comp (sigmaP k) = Polynomial.aeval (1 : k) := by
    apply Polynomial.algHom_ext
    simp [sigmaP, uP]
  have hp : Polynomial.eval (0 : k) (sigmaP k p) = Polynomial.eval (1 : k) p := by
    simpa using AlgHom.congr_fun h p
  rw [hp]

/-! ## Section 2: Characteristic 2 algebra & normalization `nuAlgHom` -/

section WithChar2

variable [CharP k 2]

lemma two_eq_zero_k : (2 : k) = 0 := CharP.cast_eq_zero k 2

lemma two_eq_zero_of_alg {S : Type*} [CommRing S] [Algebra k S] : (2 : S) = 0 := by
  have h := congrArg (algebraMap k S) (two_eq_zero_k k)
  simpa only [map_ofNat, map_zero] using h

lemma add_self_of_alg {S : Type*} [CommRing S] [Algebra k S] (x : S) : x + x = 0 := by
  have h : (2 : S) * x = 0 := by rw [two_eq_zero_of_alg (k := k), zero_mul]
  rwa [two_mul] at h

lemma yA_sq : (yA k) ^ 2 = (xA k) ^ 2 * yA k + (xA k) ^ 5 := by
  have h := rel_eq k
  have hneg : ∀ a : A k, -a = a := fun a => neg_eq_iff_add_eq_zero.mpr (add_self_of_alg (k := k) a)
  have h1 := eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h)
  rwa [hneg] at h1

noncomputable def nuR2 : R2 k →ₐ[k] Polynomial k :=
  MvPolynomial.aeval ![tP k, (tP k) ^ 2 * uP k]

lemma nuR2_relPoly : nuR2 k (relPoly k) = 0 := by
  have h1 : nuR2 k (xR k) = tP k := by simp [nuR2, xR]
  have h2 : nuR2 k (yR k) = (tP k) ^ 2 * uP k := by simp [nuR2, yR]
  change nuR2 k ((yR k) ^ 2 + (xR k) ^ 2 * yR k + (xR k) ^ 5) = 0
  rw [map_add, map_add, map_mul, map_pow, map_pow, map_pow, h1, h2]
  have hfac : ((tP k) ^ 2 * uP k) ^ 2 + (tP k) ^ 2 * ((tP k) ^ 2 * uP k) + (tP k) ^ 5 =
      (tP k) ^ 4 * (tP k + tP k) := by
    simp only [tP]
    ring
  rw [hfac, add_self_of_alg (k := k), mul_zero]

noncomputable def nuAlgHom : A k →ₐ[k] Polynomial k :=
  Ideal.Quotient.liftₐ (Irel k) (nuR2 k) (by
    intro r hr
    rw [Irel, Ideal.mem_span_singleton] at hr
    rcases hr with ⟨q, rfl⟩
    rw [map_mul, nuR2_relPoly, zero_mul])

lemma nuAlgHom_xA : nuAlgHom k (xA k) = tP k := by
  change nuR2 k (xR k) = tP k
  simp [nuR2, xR]

lemma nuAlgHom_yA : nuAlgHom k (yA k) = (tP k) ^ 2 * uP k := by
  change nuR2 k (yR k) = (tP k) ^ 2 * uP k
  simp [nuR2, yR]

lemma exists_poly_repr (a : A k) :
    ∃ p q : Polynomial k, a = Polynomial.aeval (xA k) p + Polynomial.aeval (xA k) q * yA k := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  change ∃ p q : Polynomial k,
    mkA k r = Polynomial.aeval (xA k) p + Polynomial.aeval (xA k) q * yA k
  induction r using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Polynomial.C c, 0, ?_⟩
    simp [mkA]
  | add r₁ r₂ h₁ h₂ =>
    rcases h₁ with ⟨p₁, q₁, h₁⟩
    rcases h₂ with ⟨p₂, q₂, h₂⟩
    refine ⟨p₁ + p₂, q₁ + q₂, ?_⟩
    rw [map_add, h₁, h₂, map_add, map_add]
    ring
  | mul_X r i hr =>
    rcases hr with ⟨p, q, hr⟩
    fin_cases i
    · refine ⟨p * Polynomial.X, q * Polynomial.X, ?_⟩
      change mkA k (r * xR k) = _
      rw [map_mul, hr, show mkA k (xR k) = xA k from rfl, map_mul, map_mul, Polynomial.aeval_X]
      ring
    · refine ⟨q * Polynomial.X ^ 5, p + q * Polynomial.X ^ 2, ?_⟩
      change mkA k (r * yR k) = _
      rw [map_mul, hr, show mkA k (yR k) = yA k from rfl]
      rw [map_mul, map_add, map_mul, map_pow, map_pow, Polynomial.aeval_X]
      have hsq := yA_sq k
      calc
        (Polynomial.aeval (xA k) p + Polynomial.aeval (xA k) q * yA k) * yA k
            = Polynomial.aeval (xA k) p * yA k + Polynomial.aeval (xA k) q * (yA k) ^ 2 := by ring
        _ = Polynomial.aeval (xA k) p * yA k +
              Polynomial.aeval (xA k) q * ((xA k) ^ 2 * yA k + (xA k) ^ 5) := by rw [hsq]
        _ = Polynomial.aeval (xA k) q * (xA k) ^ 5 +
              (Polynomial.aeval (xA k) p + Polynomial.aeval (xA k) q * (xA k) ^ 2) * yA k := by ring

lemma sigmaP_tP : sigmaP k (tP k) = tP k := by
  simp only [sigmaP, tP, uP, map_add, map_pow, Polynomial.aeval_X]
  have h1 : (Polynomial.X + 1 : Polynomial k) ^ 2 + (Polynomial.X + 1) =
      (Polynomial.X ^ 2 + Polynomial.X) + (Polynomial.X + Polynomial.X) + (1 + 1) := by ring
  rw [h1, add_self_of_alg (k := k), add_self_of_alg (k := k), add_zero, add_zero]

lemma sigmaP_comp_tP (p : Polynomial k) : sigmaP k (p.comp (tP k)) = p.comp (tP k) := by
  have h : (sigmaP k).comp (Polynomial.aeval (tP k)) = Polynomial.aeval (tP k) := by
    apply Polynomial.algHom_ext
    simp [sigmaP_tP]
  have hp := AlgHom.congr_fun h p
  simpa [Polynomial.comp_eq_aeval] using hp

lemma nuAlgHom_injective : Function.Injective (nuAlgHom k) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨p, q, rfl⟩ := exists_poly_repr k a
  have hcomp : ∀ s : Polynomial k,
      nuAlgHom k (Polynomial.aeval (xA k) s) = s.comp (tP k) := by
    intro s
    have h1 : (nuAlgHom k).comp (Polynomial.aeval (xA k)) = Polynomial.aeval (tP k) := by
      apply Polynomial.algHom_ext
      simp [nuAlgHom_xA]
    have hs := AlgHom.congr_fun h1 s
    simpa [Polynomial.comp_eq_aeval] using hs
  rw [map_add, map_mul, hcomp p, hcomp q, nuAlgHom_yA] at ha
  have hsig := congrArg (sigmaP k) ha
  rw [map_zero, map_add, map_mul, map_mul, map_pow, sigmaP_comp_tP, sigmaP_comp_tP,
    sigmaP_tP] at hsig
  have hsig_u : sigmaP k (uP k) = uP k + 1 := by simp [sigmaP, uP]
  rw [hsig_u] at hsig
  have hadd : (p.comp (tP k) + q.comp (tP k) * ((tP k) ^ 2 * uP k)) +
      (p.comp (tP k) + q.comp (tP k) * ((tP k) ^ 2 * (uP k + 1))) = 0 := by
    rw [ha, hsig, add_zero]
  have hsimp : (p.comp (tP k) + q.comp (tP k) * ((tP k) ^ 2 * uP k)) +
      (p.comp (tP k) + q.comp (tP k) * ((tP k) ^ 2 * (uP k + 1))) =
      (p.comp (tP k) + p.comp (tP k)) +
      (q.comp (tP k) * (tP k) ^ 2 * uP k + q.comp (tP k) * (tP k) ^ 2 * uP k) +
      q.comp (tP k) * (tP k) ^ 2 := by ring
  rw [hsimp, add_self_of_alg (k := k), add_self_of_alg (k := k), zero_add, zero_add] at hadd
  have hqt : q.comp (tP k) = 0 := by
    rcases mul_eq_zero.mp hadd with hq | ht
    · exact hq
    · exact False.elim (pow_ne_zero 2 (tP_ne_zero k) ht)
  have hq0 : q = 0 := comp_tP_eq_zero k hqt
  rw [hq0, Polynomial.zero_comp, zero_mul, add_zero] at ha
  have hp0 : p = 0 := comp_tP_eq_zero k ha
  rw [hp0, hq0, map_zero, zero_mul, add_zero]

lemma isDomain_A : IsDomain (A k) :=
  (nuAlgHom_injective k).isDomain (nuAlgHom k).toRingHom

lemma xA_ne_zero : xA k ≠ 0 := by
  intro h
  have := congrArg (nuAlgHom k) h
  rw [nuAlgHom_xA, map_zero] at this
  exact tP_ne_zero k this

lemma finite_nuAlgHom : (nuAlgHom k).toRingHom.Finite := by
  let _ : Algebra (A k) (Polynomial k) := (nuAlgHom k).toRingHom.toAlgebra
  change Module.Finite (A k) (Polynomial k)
  refine Module.Finite.of_fg_top ?_
  rw [Submodule.fg_def]
  refine ⟨{1, uP k}, by simp, ?_⟩
  rw [eq_top_iff]
  intro p _
  refine Polynomial.induction_on' p ?_ ?_
  · intro p₁ p₂ h₁ h₂
    exact Submodule.add_mem _ h₁ h₂
  · intro n c
    induction n with
    | zero =>
      rw [Polynomial.monomial_zero_left]
      have h1 : (1 : Polynomial k) ∈ Submodule.span (A k) ({1, uP k} : Set (Polynomial k)) :=
        Submodule.subset_span (by simp)
      have hc : Polynomial.C c = (algebraMap k (A k) c) • (1 : Polynomial k) := by
        change Polynomial.C c = (nuAlgHom k (algebraMap k (A k) c)) * 1
        simp
      rw [hc]
      exact Submodule.smul_mem _ _ h1
    | succ n ih =>
      have hmul : Polynomial.monomial (n + 1) c = Polynomial.monomial n c * uP k := by
        simp [uP, Polynomial.monomial_mul_X]
      rw [hmul]
      have hclosed : ∀ q ∈ Submodule.span (A k) ({1, uP k} : Set (Polynomial k)),
          q * uP k ∈ Submodule.span (A k) ({1, uP k} : Set (Polynomial k)) := by
        intro q hq
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
        · intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hz2
          · rw [one_mul]
            exact Submodule.subset_span (by simp)
          · rw [Set.mem_singleton_iff.mp hz2]
            have hu2 : uP k * uP k = (xA k) • (1 : Polynomial k) + uP k := by
              change uP k * uP k = nuAlgHom k (xA k) * 1 + uP k
              rw [nuAlgHom_xA, mul_one, tP]
              have h := add_self_of_alg (k := k) (uP k)
              calc uP k * uP k = (uP k) ^ 2 + (uP k + uP k) := by rw [h, add_zero]; ring
                _ = ((uP k) ^ 2 + uP k) + uP k := by ring
            rw [hu2]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.subset_span (by simp))
        · rw [zero_mul]
          exact Submodule.zero_mem _
        · intro x y _ _ hx hy
          rw [add_mul]
          exact Submodule.add_mem _ hx hy
        · intro a x _ hx
          rw [Algebra.smul_mul_assoc]
          exact Submodule.smul_mem _ a hx
      exact hclosed _ ih

lemma surjective_comap_nuAlgHom :
    Function.Surjective (PrimeSpectrum.comap (nuAlgHom k).toRingHom) := by
  let _ : Algebra (A k) (Polynomial k) := (nuAlgHom k).toRingHom.toAlgebra
  have _ : Module.Finite (A k) (Polynomial k) := finite_nuAlgHom k
  have _ : Algebra.IsIntegral (A k) (Polynomial k) :=
    Algebra.IsIntegral.of_finite (A k) (Polynomial k)
  intro P
  have hker : RingHom.ker (algebraMap (A k) (Polynomial k)) ≤ P.asIdeal := by
    intro a ha
    have ha0 : nuAlgHom k a = 0 := ha
    have h0 : a = 0 := nuAlgHom_injective k (ha0.trans (map_zero _).symm)
    rw [h0]
    exact P.asIdeal.zero_mem
  obtain ⟨Q, hQprime, hQcomap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P.asIdeal hker
  refine ⟨⟨Q, hQprime⟩, ?_⟩
  ext1
  exact hQcomap

noncomputable def nuMap : Spec (CommRingCat.of (Polynomial k)) ⟶ Spec (CommRingCat.of (A k)) :=
  Spec.map (CommRingCat.ofHom (nuAlgHom k).toRingHom)

lemma nuMap_comm : nuMap k ≫ structA k = structTilde k := by
  dsimp [nuMap, structA, structTilde]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact (nuAlgHom k).commutes c

/-! ## Section 3: Localization isomorphism `A[1/xA] ≃ₐ[k] k[u][1/tP]` and `resLE` iso -/

noncomputable def locForward : Localization.Away (xA k) →+* Localization.Away (tP k) :=
  IsLocalization.Away.lift (xA k)
    (g := (algebraMap (Polynomial k) (Localization.Away (tP k))).comp (nuAlgHom k).toRingHom)
    (by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, nuAlgHom_xA]
      exact IsLocalization.Away.algebraMap_isUnit (tP k))

lemma locForward_algebraMap (a : A k) :
    locForward k (algebraMap (A k) (Localization.Away (xA k)) a) =
      algebraMap (Polynomial k) (Localization.Away (tP k)) (nuAlgHom k a) := by
  simp [locForward, IsLocalization.Away.lift_eq]

lemma uInLocA_sq_add : (uInLocA k) ^ 2 + uInLocA k = algebraMap (A k) _ (xA k) := by
  have hmul : (algebraMap (A k) (Localization.Away (xA k)) (xA k)) ^ 4 *
      ((uInLocA k) ^ 2 + uInLocA k) =
      (algebraMap (A k) (Localization.Away (xA k)) (xA k)) ^ 4 *
      algebraMap (A k) _ (xA k) := by
    have hu := xA2_mul_uInLocA k
    have h4 : (algebraMap (A k) (Localization.Away (xA k)) (xA k)) ^ 4 =
        algebraMap (A k) _ ((xA k) ^ 2) * algebraMap (A k) _ ((xA k) ^ 2) := by
      rw [map_pow]; ring
    calc
      (algebraMap (A k) (Localization.Away (xA k)) (xA k)) ^ 4 *
          ((uInLocA k) ^ 2 + uInLocA k)
          = (algebraMap (A k) _ ((xA k) ^ 2) * uInLocA k) ^ 2 +
            algebraMap (A k) _ ((xA k) ^ 2) * (algebraMap (A k) _ ((xA k) ^ 2) * uInLocA k) := by
            rw [h4]; ring
      _ = (algebraMap (A k) _ (yA k)) ^ 2 +
            algebraMap (A k) _ ((xA k) ^ 2) * algebraMap (A k) _ (yA k) := by rw [hu]
      _ = algebraMap (A k) _ ((yA k) ^ 2 + (xA k) ^ 2 * yA k) := by
            simp [map_add, map_mul, map_pow]
      _ = algebraMap (A k) _ ((xA k) ^ 5) := by
            congr 1
            have h := rel_eq k
            calc (yA k) ^ 2 + (xA k) ^ 2 * yA k
                = ((yA k) ^ 2 + (xA k) ^ 2 * yA k + (xA k) ^ 5) + (xA k) ^ 5 := by
                  rw [add_assoc, add_self_of_alg (k := k), add_zero]
              _ = (xA k) ^ 5 := by rw [h, zero_add]
      _ = (algebraMap (A k) _ (xA k)) ^ 4 * algebraMap (A k) _ (xA k) := by
            rw [map_pow]; ring
  have hunit : IsUnit ((algebraMap (A k) (Localization.Away (xA k)) (xA k)) ^ 4) :=
    (IsLocalization.Away.algebraMap_isUnit (xA k)).pow 4
  exact hunit.mul_left_cancel hmul

noncomputable def locBackwardPoly : Polynomial k →+* Localization.Away (xA k) :=
  (Polynomial.aeval (uInLocA k) : Polynomial k →ₐ[k] Localization.Away (xA k)).toRingHom

lemma locBackwardPoly_tP : locBackwardPoly k (tP k) = algebraMap (A k) _ (xA k) := by
  simp only [locBackwardPoly, tP, uP, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_add, map_pow, Polynomial.aeval_X]
  exact uInLocA_sq_add k

noncomputable def locBackward : Localization.Away (tP k) →+* Localization.Away (xA k) :=
  IsLocalization.Away.lift (tP k) (g := locBackwardPoly k)
    (by rw [locBackwardPoly_tP]; exact IsLocalization.Away.algebraMap_isUnit (xA k))

lemma locForward_comp_locBackward :
    (locForward k).comp (locBackward k) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (tP k))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply, locBackward, IsLocalization.Away.lift_eq]
    have h1 : locBackwardPoly k (Polynomial.C c) =
        algebraMap (A k) (Localization.Away (xA k)) (algebraMap k (A k) c) := by
      dsimp [locBackwardPoly]
      rw [Polynomial.aeval_C, IsScalarTower.algebraMap_apply k (A k)]
    rw [h1, locForward_algebraMap]
    simp
  · simp only [RingHom.comp_apply, RingHom.id_apply, locBackward, IsLocalization.Away.lift_eq]
    have h1 : locBackwardPoly k Polynomial.X = uInLocA k := by
      simp [locBackwardPoly]
    rw [h1]
    have hunit : IsUnit (algebraMap (Polynomial k) (Localization.Away (tP k)) ((tP k) ^ 2)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (tP k)).pow 2
    apply hunit.mul_left_cancel
    have hmap := congrArg (locForward k) (xA2_mul_uInLocA k)
    rw [map_mul, locForward_algebraMap, locForward_algebraMap, map_pow, nuAlgHom_xA,
      nuAlgHom_yA] at hmap
    simpa [uP, map_mul, map_pow] using hmap

lemma locBackward_comp_locForward :
    (locBackward k).comp (locForward k) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (xA k))
  apply RingHom.ext
  intro a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  change locBackward k (locForward k (algebraMap (A k) _ (mkA k r))) =
    algebraMap (A k) _ (mkA k r)
  induction r using MvPolynomial.induction_on with
  | C c =>
    have hC : mkA k (MvPolynomial.C c) = algebraMap k (A k) c := rfl
    rw [hC, locForward_algebraMap, (nuAlgHom k).commutes c]
    change locBackward k (algebraMap (Polynomial k) _ (Polynomial.C c)) = _
    rw [locBackward, IsLocalization.Away.lift_eq]
    dsimp [locBackwardPoly]
    rw [Polynomial.aeval_C, IsScalarTower.algebraMap_apply k (A k)]
  | add s₁ s₂ h₁ h₂ =>
    simp [map_add, h₁, h₂]
  | mul_X s i hs =>
    rw [map_mul, map_mul, map_mul, map_mul, hs]
    congr 1
    fin_cases i
    · change locBackward k (locForward k (algebraMap (A k) _ (xA k))) =
        algebraMap (A k) _ (xA k)
      rw [locForward_algebraMap, nuAlgHom_xA]
      simp [locBackward, IsLocalization.Away.lift_eq, locBackwardPoly_tP]
    · change locBackward k (locForward k (algebraMap (A k) _ (yA k))) =
        algebraMap (A k) _ (yA k)
      rw [locForward_algebraMap, nuAlgHom_yA]
      simp only [locBackward, IsLocalization.Away.lift_eq, map_mul, map_pow, locBackwardPoly_tP]
      have huP : locBackwardPoly k (uP k) = uInLocA k := by
        simp [locBackwardPoly, uP]
      rw [huP, ← map_pow]
      exact xA2_mul_uInLocA k

noncomputable def locAlgEquiv : Localization.Away (tP k) ≃ₐ[k] Localization.Away (xA k) :=
  AlgEquiv.ofRingEquiv
    (f := RingEquiv.ofRingHom (locBackward k) (locForward k)
      (locBackward_comp_locForward k) (locForward_comp_locBackward k))
    (fun c => by
      change locBackward k (algebraMap (Polynomial k) _ (Polynomial.C c)) = _
      rw [locBackward, IsLocalization.Away.lift_eq]
      dsimp [locBackwardPoly]
      rw [Polynomial.aeval_C])

lemma isStandardSmooth1_locA :
    Algebra.IsStandardSmoothOfRelativeDimension 1 k (Localization.Away (xA k)) := by
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 1 k (Polynomial k) :=
    isStandardSmooth1_poly k
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial k)
      (Localization.Away (tP k)) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away (tP k)
  have hT : Algebra.IsStandardSmoothOfRelativeDimension 1 k (Localization.Away (tP k)) := by
    have h := Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 k (Polynomial k)
      (Localization.Away (tP k))
    rwa [zero_add] at h
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 (locAlgEquiv k)

lemma dense_Uopen : Dense (Uopen k : Set (Spec (CommRingCat.of (A k)))) := by
  have _ : IsDomain (A k) := isDomain_A k
  have _ : IsIntegral (Spec (CommRingCat.of (A k))) := inferInstance
  have hne : (Uopen k : Set (Spec (CommRingCat.of (A k)))).Nonempty := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    change xA k ∉ (⊥ : Ideal (A k))
    rw [Ideal.mem_bot]
    exact xA_ne_zero k
  exact (Uopen k).isOpen.dense hne

lemma finite_compl_Uopen : (Uopen k : Set (Spec (CommRingCat.of (A k))))ᶜ.Finite := by
  have hsub : (Uopen k : Set (Spec (CommRingCat.of (A k))))ᶜ ⊆ {x0 k} := by
    intro p hp
    have hx : xA k ∈ p.asIdeal := by
      change ¬ (xA k ∉ p.asIdeal) at hp
      exact not_not.mp hp
    have hx2 : (xA k) ^ 2 ∈ p.asIdeal := by
      rw [sq]; exact Ideal.mul_mem_left _ _ hx
    have hx5 : (xA k) ^ 5 ∈ p.asIdeal := by
      have : (xA k) ^ 5 = (xA k) ^ 4 * xA k := by ring
      rw [this]; exact Ideal.mul_mem_left _ _ hx
    have hy2 : (yA k) ^ 2 ∈ p.asIdeal := by
      rw [yA_sq k]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx2) hx5
    have hy : yA k ∈ p.asIdeal := p.isPrime.mem_of_pow_mem 2 hy2
    have hle : (x0 k).asIdeal ≤ p.asIdeal := by
      rw [x0_asIdeal_eq_span k, Ideal.span_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz2
      · exact hx
      · rw [Set.mem_singleton_iff.mp hz2]; exact hy
    have heq : (x0 k).asIdeal = p.asIdeal :=
      (isMaximal_ker_ev00 k).eq_of_le p.isPrime.ne_top hle
    exact Set.mem_singleton_iff.mpr (PrimeSpectrum.ext heq.symm)
  exact (Set.finite_singleton (x0 k)).subset hsub

lemma preimage_Uopen_eq :
    nuMap k ⁻¹ᵁ Uopen k = specBasicOpen (Polynomial k) (tP k) := by
  ext p
  change xA k ∉ Ideal.comap (nuAlgHom k).toRingHom p.asIdeal ↔ tP k ∉ p.asIdeal
  simp [Ideal.mem_comap, nuAlgHom_xA]

lemma isIso_nuMap_resLE :
    IsIso ((nuMap k).resLE (Uopen k) (nuMap k ⁻¹ᵁ Uopen k) le_rfl) := by
  let eU := eBasicOpen (A k) (xA k)
  let eV := eBasicOpen (Polynomial k) (tP k)
  have hVU : nuMap k ⁻¹ᵁ Uopen k = specBasicOpen (Polynomial k) (tP k) := preimage_Uopen_eq k
  let ePre : (nuMap k ⁻¹ᵁ Uopen k).toScheme ≅ (specBasicOpen (Polynomial k) (tP k)).toScheme :=
    eqToIso (congrArg Scheme.Opens.toScheme hVU)
  have hPre_ι : ePre.hom ≫ (specBasicOpen (Polynomial k) (tP k)).ι =
      (nuMap k ⁻¹ᵁ Uopen k).ι := by
    have hgen : ∀ {V₁ V₂ : (Spec (CommRingCat.of (Polynomial k))).Opens} (h : V₁ = V₂),
        (eqToIso (congrArg Scheme.Opens.toScheme h)).hom ≫ V₂.ι = V₁.ι := by
      rintro V₁ _ rfl; simp
    exact hgen hVU
  have hsq : Spec.map (CommRingCat.ofHom (locForward k)) ≫ ιLocA k = ιLocT k ≫ nuMap k := by
    dsimp [ιLocA, ιLocT, nuMap]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact locForward_algebraMap k a
  have hfac : ePre.hom ≫ eV.inv ≫ Spec.map (CommRingCat.ofHom (locForward k)) ≫ eU.hom =
      (nuMap k).resLE (Uopen k) (nuMap k ⁻¹ᵁ Uopen k) le_rfl := by
    rw [← cancel_mono (Uopen k).ι]
    rw [Category.assoc, Category.assoc, Category.assoc, eBasicOpen_hom_ι (A k) (xA k)]
    change ePre.hom ≫ eV.inv ≫ (Spec.map (CommRingCat.ofHom (locForward k)) ≫ ιLocA k) = _
    rw [hsq, Scheme.Hom.resLE_comp_ι]
    dsimp only [ιLocT, eV]
    rw [← eBasicOpen_hom_ι (Polynomial k) (tP k), Category.assoc ((eBasicOpen _ _).hom),
      Iso.inv_hom_id_assoc, ← Category.assoc, hPre_ι]
  rw [← hfac]
  have _ : IsIso (Spec.map (CommRingCat.ofHom (locForward k))) := by
    refine ⟨⟨Spec.map (CommRingCat.ofHom (locBackward k)), ?_, ?_⟩⟩
    · rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      apply CommRingCat.hom_ext
      exact locForward_comp_locBackward k
    · rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      apply CommRingCat.hom_ext
      exact locBackward_comp_locForward k
  exact IsIso.comp_isIso

lemma smooth1_Uopen : SmoothOfRelativeDimension 1 ((Uopen k).ι ≫ structA k) := by
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 1 k (Localization.Away (xA k)) :=
    isStandardSmooth1_locA k
  refine smooth1_of_iso_spec ((Uopen k).ι ≫ structA k) (eBasicOpen (A k) (xA k)) ?_
  rw [← Category.assoc, eBasicOpen_hom_ι (A k) (xA k)]
  dsimp [structA]
  rw [← Spec.map_comp]
  congr 1

/-! ## Section 4: Automorphism `g`, its lift `gTilde`, and tangent-cone equality -/

noncomputable def gR2 : R2 k →ₐ[k] R2 k :=
  MvPolynomial.aeval ![xR k, yR k + (xR k) ^ 2]

lemma gR2_relPoly : gR2 k (relPoly k) = relPoly k := by
  have h1 : gR2 k (xR k) = xR k := by simp [gR2, xR]
  have h2 : gR2 k (yR k) = yR k + (xR k) ^ 2 := by simp [gR2, yR]
  change gR2 k ((yR k) ^ 2 + (xR k) ^ 2 * yR k + (xR k) ^ 5) = _
  rw [map_add, map_add, map_mul, map_pow, map_pow, map_pow, h1, h2]
  have hexp : (yR k + (xR k) ^ 2) ^ 2 + (xR k) ^ 2 * (yR k + (xR k) ^ 2) + (xR k) ^ 5 =
      relPoly k + ((xR k) ^ 2 * yR k + (xR k) ^ 2 * yR k) + ((xR k) ^ 4 + (xR k) ^ 4) := by
    simp only [relPoly]; ring
  rw [hexp, add_self_of_alg (k := k), add_self_of_alg (k := k), add_zero, add_zero]

noncomputable def gAlgHom : A k →ₐ[k] A k :=
  Ideal.Quotient.liftₐ (Irel k) ((mkA k).comp (gR2 k)) (by
    intro r hr
    rw [Irel, Ideal.mem_span_singleton] at hr
    rcases hr with ⟨q, rfl⟩
    rw [AlgHom.comp_apply, map_mul, gR2_relPoly, map_mul]
    have h0 : mkA k (relPoly k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [h0, zero_mul])

lemma gAlgHom_xA : gAlgHom k (xA k) = xA k := by
  change mkA k (gR2 k (xR k)) = mkA k (xR k)
  simp [gR2, xR]

lemma gAlgHom_yA : gAlgHom k (yA k) = yA k + (xA k) ^ 2 := by
  change mkA k (gR2 k (yR k)) = mkA k (yR k) + (mkA k (xR k)) ^ 2
  simp [gR2, yR, xR]

lemma gAlgHom_invol : (gAlgHom k).comp (gAlgHom k) = AlgHom.id k (A k) := by
  apply AlgHom.ext
  intro a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  change gAlgHom k (gAlgHom k (mkA k r)) = mkA k r
  induction r using MvPolynomial.induction_on with
  | C c => simp [mkA]
  | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X r i hr =>
    rw [map_mul, map_mul, map_mul, hr]
    congr 1
    fin_cases i
    · change gAlgHom k (gAlgHom k (xA k)) = xA k
      rw [gAlgHom_xA, gAlgHom_xA]
    · change gAlgHom k (gAlgHom k (yA k)) = yA k
      rw [gAlgHom_yA, map_add, map_pow, gAlgHom_yA, gAlgHom_xA]
      rw [add_assoc, add_self_of_alg (k := k), add_zero]

noncomputable def gHom : Spec (CommRingCat.of (A k)) ⟶ Spec (CommRingCat.of (A k)) :=
  Spec.map (CommRingCat.ofHom (gAlgHom k).toRingHom)

lemma isIso_gHom : IsIso (gHom k) := by
  have h1 : gHom k ≫ gHom k = 𝟙 _ := by
    dsimp [gHom]
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact AlgHom.congr_fun (gAlgHom_invol k) a
  exact ⟨⟨gHom k, h1, h1⟩⟩

lemma gHom_comm : gHom k ≫ structA k = structA k := by
  dsimp [gHom, structA]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact (gAlgHom k).commutes c

lemma ev00_comp_gAlgHom : (ev00 k).comp (gAlgHom k) = ev00 k := by
  apply AlgHom.ext
  intro a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  change ev00 k (gAlgHom k (mkA k r)) = ev00 k (mkA k r)
  induction r using MvPolynomial.induction_on with
  | C c => simp [mkA]
  | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X r i hr =>
    rw [map_mul, map_mul, map_mul, map_mul, hr]
    congr 1
    fin_cases i
    · change ev00 k (gAlgHom k (xA k)) = ev00 k (xA k)
      rw [gAlgHom_xA]
    · change ev00 k (gAlgHom k (yA k)) = ev00 k (yA k)
      rw [gAlgHom_yA, map_add, map_pow]
      have hx : ev00 k (xA k) = 0 := xA_mem_x0 k
      rw [hx, zero_pow (by decide), add_zero]

lemma comap_gAlgHom_x0 : PrimeSpectrum.comap (gAlgHom k).toRingHom (x0 k) = x0 k := by
  apply PrimeSpectrum.ext
  ext a
  change ev00 k (gAlgHom k a) = 0 ↔ ev00 k a = 0
  have h : ev00 k (gAlgHom k a) = ev00 k a := AlgHom.congr_fun (ev00_comp_gAlgHom k) a
  rw [h]

lemma gHom_x0 : gHom k (x0 k) = x0 k := by
  dsimp [gHom]
  rw [Spec.map_base]
  exact comap_gAlgHom_x0 k

lemma gTilde_lift : gTildeMap k ≫ nuMap k = nuMap k ≫ gHom k := by
  dsimp [gTildeMap, nuMap, gHom]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  change sigmaP k (nuAlgHom k (mkA k r)) = nuAlgHom k (gAlgHom k (mkA k r))
  induction r using MvPolynomial.induction_on with
  | C c =>
    have hC : mkA k (MvPolynomial.C c) = algebraMap k (A k) c := rfl
    rw [hC, (gAlgHom k).commutes c, (nuAlgHom k).commutes c, (sigmaP k).commutes c]
  | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X r i hr =>
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, hr]
    congr 1
    fin_cases i
    · change sigmaP k (nuAlgHom k (xA k)) = nuAlgHom k (gAlgHom k (xA k))
      rw [gAlgHom_xA, nuAlgHom_xA, sigmaP_tP]
    · change sigmaP k (nuAlgHom k (yA k)) = nuAlgHom k (gAlgHom k (yA k))
      rw [gAlgHom_yA, map_add, map_pow, nuAlgHom_yA, nuAlgHom_xA, map_mul, map_pow,
        sigmaP_tP]
      have hsu : sigmaP k (uP k) = uP k + 1 := by simp [sigmaP, uP]
      rw [hsu]
      ring

lemma eval_comp_nuAlgHom (c : k) (hc : c ^ 2 + c = 0) :
    (Polynomial.aeval c : Polynomial k →ₐ[k] k).comp (nuAlgHom k) = ev00 k := by
  apply AlgHom.ext
  intro a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  change Polynomial.aeval c (nuAlgHom k (mkA k r)) = ev00 k (mkA k r)
  induction r using MvPolynomial.induction_on with
  | C d => simp [mkA]
  | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X r i hr =>
    rw [map_mul, map_mul, map_mul, map_mul, hr]
    congr 1
    fin_cases i
    · change Polynomial.aeval c (nuAlgHom k (xA k)) = ev00 k (xA k)
      rw [nuAlgHom_xA, show ev00 k (xA k) = 0 from xA_mem_x0 k]
      simp [tP, uP, hc]
    · change Polynomial.aeval c (nuAlgHom k (yA k)) = ev00 k (yA k)
      rw [nuAlgHom_yA, show ev00 k (yA k) = 0 from yA_mem_x0 k]
      simp [tP, uP, hc]

lemma nuMap_p0 : nuMap k (p0 k) = x0 k := by
  dsimp [nuMap]
  rw [Spec.map_base]
  apply PrimeSpectrum.ext
  ext a
  change Polynomial.eval (0 : k) (nuAlgHom k a) = 0 ↔ ev00 k a = 0
  have h : Polynomial.eval (0 : k) (nuAlgHom k a) = ev00 k a := by
    simpa using AlgHom.congr_fun (eval_comp_nuAlgHom k 0 (by simp)) a
  rw [h]

lemma gAlgHom_sub_mem_sq (a : A k) : gAlgHom k a - a ∈ (x0 k).asIdeal ^ 2 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  change gAlgHom k (mkA k r) - mkA k r ∈ (x0 k).asIdeal ^ 2
  induction r using MvPolynomial.induction_on with
  | C c =>
    simp [mkA]
  | add r₁ r₂ h₁ h₂ =>
    have h : gAlgHom k (mkA k (r₁ + r₂)) - mkA k (r₁ + r₂) =
        (gAlgHom k (mkA k r₁) - mkA k r₁) + (gAlgHom k (mkA k r₂) - mkA k r₂) := by
      simp [map_add]; ring
    rw [h]
    exact Ideal.add_mem _ h₁ h₂
  | mul_X r i hr =>
    fin_cases i
    · change gAlgHom k (mkA k r * xA k) - mkA k r * xA k ∈ (x0 k).asIdeal ^ 2
      have h : gAlgHom k (mkA k r * xA k) - mkA k r * xA k =
          (gAlgHom k (mkA k r) - mkA k r) * xA k := by
        rw [map_mul, gAlgHom_xA]; ring
      rw [h]
      exact Ideal.mul_mem_right _ _ hr
    · change gAlgHom k (mkA k r * yA k) - mkA k r * yA k ∈ (x0 k).asIdeal ^ 2
      have h : gAlgHom k (mkA k r * yA k) - mkA k r * yA k =
          (gAlgHom k (mkA k r) - mkA k r) * yA k + gAlgHom k (mkA k r) * (xA k) ^ 2 := by
        rw [map_mul, gAlgHom_yA]; ring
      rw [h]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hr) ?_
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (xA_mem_x0 k) 2)

/-! ## Section 5: Packaging `VarPt`, `SmoothCurveNormalization`, and `SameTangentConeMap` -/

noncomputable def tacnodeVarPt : VarPt k :=
  { scheme := Spec (CommRingCat.of (A k))
    struct := structA k
    integral := by
      have _ : IsDomain (A k) := isDomain_A k
      infer_instance
    lft := lft_structA k
    pt := x0 k
    closed_pt := isClosed_x0 k }

noncomputable def tacnodeNorm : SmoothCurveNormalization (tacnodeVarPt k) :=
  { tilde := Spec (CommRingCat.of (Polynomial k))
    struct := structTilde k
    smooth1 := smooth1_structTilde k
    norm := nuMap k
    comm := nuMap_comm k
    finite := (IsFinite.SpecMap_iff _).mpr (finite_nuAlgHom k)
    surj := Surjective.mk (by
      dsimp [nuMap]
      rw [Spec.map_base]
      exact surjective_comap_nuAlgHom k)
    denseOpen := Uopen k
    dense_open := dense_Uopen k
    smooth_open := smooth1_Uopen k
    iso_open := isIso_nuMap_resLE k
    finite_complement := finite_compl_Uopen k }

noncomputable def gEtalePtHom : EtalePtHom (tacnodeVarPt k) (tacnodeVarPt k) :=
  { hom := gHom k
    comm := gHom_comm k
    map_pt := gHom_x0 k
    etale := @etale_of_isIso _ _ (gHom k) (isIso_gHom k) }

lemma stalkPullback_id (r : (tacnodeVarPt k).scheme.presheaf.stalk (tacnodeVarPt k).pt) :
    stalkPullback (EtalePtHom.id (tacnodeVarPt k)) r = r := by
  unfold stalkPullback
  change (eqToHom rfl ≫ Scheme.Hom.stalkMap (𝟙 (tacnodeVarPt k).scheme) (tacnodeVarPt k).pt) r = r
  rw [eqToHom_refl, Category.id_comp]
  simp
  rfl

lemma stalkIso_mem_maximalIdeal_sq {a : A k} (ha : a ∈ (x0 k).asIdeal ^ 2) :
    (Spec.stalkIso (CommRingCat.of (A k)) (x0 k)).inv
        (algebraMap (A k) (Localization.AtPrime (x0 k).asIdeal) a) ∈
      (IsLocalRing.maximalIdeal
        ((tacnodeVarPt k).scheme.presheaf.stalk (tacnodeVarPt k).pt)) ^ 2 := by
  let e : Localization.AtPrime (x0 k).asIdeal ≃+*
      (tacnodeVarPt k).scheme.presheaf.stalk (tacnodeVarPt k).pt :=
    (Spec.stalkIso (CommRingCat.of (A k)) (x0 k)).symm.commRingCatIsoToRingEquiv
  let φ : A k →+* (tacnodeVarPt k).scheme.presheaf.stalk (tacnodeVarPt k).pt :=
    e.toRingHom.comp (algebraMap (A k) (Localization.AtPrime (x0 k).asIdeal))
  have hmap : ∀ z ∈ (x0 k).asIdeal,
      φ z ∈ IsLocalRing.maximalIdeal
        ((tacnodeVarPt k).scheme.presheaf.stalk (tacnodeVarPt k).pt) := by
    intro z hz
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hloc : IsUnit (algebraMap (A k) (Localization.AtPrime (x0 k).asIdeal) z) := by
      have hu' := hu.map e.symm.toRingHom
      simpa [φ] using hu'
    rcases hloc with ⟨u, hu⟩
    obtain ⟨⟨b, s⟩, hinv⟩ := IsLocalization.surj (x0 k).asIdeal.primeCompl (u⁻¹ : _).val
    have hzb : algebraMap (A k) (Localization.AtPrime (x0 k).asIdeal) (z * b) =
        algebraMap (A k) (Localization.AtPrime (x0 k).asIdeal) (s : A k) := by
      rw [map_mul, ← hinv, ← mul_assoc, ← hu, Units.mul_inv, one_mul]
    rw [IsLocalization.eq_iff_exists (x0 k).asIdeal.primeCompl] at hzb
    rcases hzb with ⟨t, htzb⟩
    have hmem : (t : A k) * (s : A k) ∈ (x0 k).asIdeal := by
      rw [← htzb]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hz)
    rcases (x0 k).isPrime.mem_or_mem hmem with ht | hs
    · exact t.2 ht
    · exact s.2 hs
  have hle1 : Ideal.map φ (x0 k).asIdeal ≤
      IsLocalRing.maximalIdeal ((tacnodeVarPt k).scheme.presheaf.stalk (tacnodeVarPt k).pt) :=
    Ideal.map_le_iff_le_comap.mpr hmap
  have hle : Ideal.map φ ((x0 k).asIdeal ^ 2) ≤
      (IsLocalRing.maximalIdeal
        ((tacnodeVarPt k).scheme.presheaf.stalk (tacnodeVarPt k).pt)) ^ 2 := by
    rw [Ideal.map_pow, sq, sq]
    exact Ideal.mul_mono hle1 hle1
  exact hle (Ideal.mem_map_of_mem φ ha)

lemma stalkPullback_g_sub_mem_sq
    (r : (tacnodeVarPt k).scheme.presheaf.stalk (tacnodeVarPt k).pt) :
    stalkPullback (gEtalePtHom k) r - r ∈
      (IsLocalRing.maximalIdeal
        ((tacnodeVarPt k).scheme.presheaf.stalk (tacnodeVarPt k).pt)) ^ 2 := by
  let e : Localization.AtPrime (x0 k).asIdeal ≃+*
      (tacnodeVarPt k).scheme.presheaf.stalk (tacnodeVarPt k).pt :=
    (Spec.stalkIso (CommRingCat.of (A k)) (x0 k)).symm.commRingCatIsoToRingEquiv
  obtain ⟨q, rfl⟩ := e.surjective r
  obtain ⟨⟨a, s⟩, hq⟩ := IsLocalization.surj (x0 k).asIdeal.primeCompl q
  have hmul : e q * e (algebraMap (A k) _ (s : A k)) = e (algebraMap (A k) _ a) := by
    rw [← map_mul, hq]
  have hmul_g := congrArg (stalkPullback (gEtalePtHom k)) hmul
  have hg_alg : ∀ b : A k,
      stalkPullback (gEtalePtHom k) (e (algebraMap (A k) _ b)) =
        e (algebraMap (A k) _ (gAlgHom k b)) :=
    fun b => stalkIso_spec_map_algebraMap (gAlgHom k).toRingHom (x0 k) (comap_gAlgHom_x0 k) b
  rw [map_mul, hg_alg, hg_alg] at hmul_g
  have hkey : e (algebraMap (A k) _ (s : A k)) * e (algebraMap (A k) _ (gAlgHom k s)) *
      (stalkPullback (gEtalePtHom k) (e q) - e q) =
      e (algebraMap (A k) _ ((s : A k) * (gAlgHom k a - a) - a * (gAlgHom k s - s))) := by
    calc
      e (algebraMap (A k) _ (s : A k)) * e (algebraMap (A k) _ (gAlgHom k s)) *
          (stalkPullback (gEtalePtHom k) (e q) - e q)
          = e (algebraMap (A k) _ (s : A k)) *
              (stalkPullback (gEtalePtHom k) (e q) * e (algebraMap (A k) _ (gAlgHom k s))) -
            e (algebraMap (A k) _ (gAlgHom k s)) *
              (e q * e (algebraMap (A k) _ (s : A k))) := by ring
      _ = e (algebraMap (A k) _ (s : A k)) * e (algebraMap (A k) _ (gAlgHom k a)) -
            e (algebraMap (A k) _ (gAlgHom k s)) * e (algebraMap (A k) _ a) := by
            rw [hmul_g, hmul]
      _ = e (algebraMap (A k) _ ((s : A k) * (gAlgHom k a - a) - a * (gAlgHom k s - s))) := by
            simp only [map_sub, map_mul]
            ring
  have hs_unit : IsUnit (e (algebraMap (A k) _ (s : A k))) :=
    (IsLocalization.map_units (Localization.AtPrime (x0 k).asIdeal) s).map e.toRingHom
  have hgs_mem : gAlgHom k s ∈ (x0 k).asIdeal.primeCompl := by
    change ev00 k (gAlgHom k s) ≠ 0
    have h : ev00 k (gAlgHom k s) = ev00 k s := AlgHom.congr_fun (ev00_comp_gAlgHom k) s
    rw [h]
    exact s.2
  have hgs_unit : IsUnit (e (algebraMap (A k) _ (gAlgHom k s))) :=
    (IsLocalization.map_units (Localization.AtPrime (x0 k).asIdeal) ⟨gAlgHom k s, hgs_mem⟩).map
      e.toRingHom
  have hu : IsUnit (e (algebraMap (A k) _ (s : A k)) * e (algebraMap (A k) _ (gAlgHom k s))) :=
    hs_unit.mul hgs_unit
  have hnum : (s : A k) * (gAlgHom k a - a) - a * (gAlgHom k s - s) ∈ (x0 k).asIdeal ^ 2 :=
    Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (gAlgHom_sub_mem_sq k a))
      (Ideal.mul_mem_left _ _ (gAlgHom_sub_mem_sq k s))
  have hrhs := stalkIso_mem_maximalIdeal_sq k hnum
  change e _ ∈ _ at hrhs
  rw [← hkey] at hrhs
  rcases hu with ⟨u, hu⟩
  have h1 : (↑u⁻¹ : (tacnodeVarPt k).scheme.presheaf.stalk (tacnodeVarPt k).pt) *
      (e (algebraMap (A k) _ (s : A k)) * e (algebraMap (A k) _ (gAlgHom k s)) *
        (stalkPullback (gEtalePtHom k) (e q) - e q)) =
      stalkPullback (gEtalePtHom k) (e q) - e q := by
    rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [← h1]
  exact Ideal.mul_mem_left _ _ hrhs

lemma sameTangentConeMap_id_g :
    SameTangentConeMap (EtalePtHom.id (tacnodeVarPt k)) (gEtalePtHom k) := by
  let S := (tacnodeVarPt k).scheme.presheaf.stalk (tacnodeVarPt k).pt
  let m : Ideal S := IsLocalRing.maximalIdeal S
  let φ : S →+* S := (stalkPullback (gEtalePtHom k)).hom
  have hφ_local : IsLocalHom φ := isLocalHom_stalkPullback (gEtalePtHom k)
  have hφ_m : ∀ v ∈ m, φ v ∈ m := by
    intro v hv
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hv ⊢
    intro hu
    exact hv (hφ_local.map_nonunit v hu)
  have hstep : ∀ d : ℕ, ∀ r : S, r ∈ m ^ d → φ r - r ∈ m ^ (d + 1) := by
    intro d
    induction d with
    | zero =>
      intro r _
      have h2 := stalkPullback_g_sub_mem_sq k r
      have hle : m ^ 2 ≤ m ^ 1 := Ideal.pow_le_pow_right (by omega)
      exact hle h2
    | succ d ih =>
      intro r hr
      rw [pow_succ] at hr
      refine Submodule.mul_induction_on hr ?_ ?_
      · intro u hu v hv
        have hdecomp : φ (u * v) - u * v = (φ u - u) * φ v + u * (φ v - v) := by
          rw [map_mul]; ring
        rw [hdecomp]
        refine Ideal.add_mem _ ?_ ?_
        · rw [pow_succ]
          exact Ideal.mul_mem_mul (ih u hu) (hφ_m v hv)
        · have hv2 : φ v - v ∈ m ^ 2 := stalkPullback_g_sub_mem_sq k v
          have hpow : m ^ d * m ^ 2 = m ^ (d + 1 + 1) := by
            rw [← pow_add]
          rw [← hpow]
          exact Ideal.mul_mem_mul hu hv2
      · intro x y hx hy
        have hdecomp : φ (x + y) - (x + y) = (φ x - x) + (φ y - y) := by
          rw [map_add]; ring
        rw [hdecomp]
        exact Ideal.add_mem _ hx hy
  intro d r hr
  rw [stalkPullback_id]
  have h := hstep d r hr
  have hneg : r - φ r = -(φ r - r) := by ring
  change r - φ r ∈ m ^ (d + 1)
  rw [hneg]
  exact Submodule.neg_mem _ h

end WithChar2

end CharTwoCurve

/-! ## Section 6: Final disproof of MO 272528 -/

theorem disproof_aux :
    ¬ (∀ (k : Type) [Field k] [IsAlgClosed k] (E : Type) [Field E] [CharZero E],
        ∃ IC : LocalICTheory k E,
          ∀ (X Y : VarPt k) (f g : EtalePtHom X Y),
            SameTangentConeMap f g → ∀ d : ℤ, IC.map f d = IC.map g d) := by
  intro hMain
  let k := AlgebraicClosure (ZMod 2)
  obtain ⟨IC, hIC⟩ := hMain k ℚ
  have hEq := hIC (tacnodeVarPt k) (tacnodeVarPt k)
    (EtalePtHom.id (tacnodeVarPt k)) (gEtalePtHom k) (sameTangentConeMap_id_g k) (-1)
  classical
  let q0 : normFiber (tacnodeNorm k) := ⟨p0 k, nuMap_p0 k⟩
  let psi : normFiber (tacnodeNorm k) → ℚ := fun q => if q.1 = p0 k then 1 else 0
  let v : IC.cohom (tacnodeVarPt k) (-1) :=
    (IC.curveNormIso (tacnodeVarPt k) (tacnodeNorm k)).symm psi
  have hfv : IC.curveNormIso (tacnodeVarPt k) (tacnodeNorm k)
      (IC.map (EtalePtHom.id (tacnodeVarPt k)) (-1) v) q0 = 1 := by
    rw [IC.map_id (tacnodeVarPt k) (-1)]
    change IC.curveNormIso (tacnodeVarPt k) (tacnodeNorm k) v q0 = 1
    dsimp [v]
    rw [LinearEquiv.apply_symm_apply]
    dsimp [psi, q0]
    exact if_pos rfl
  have hgv : IC.curveNormIso (tacnodeVarPt k) (tacnodeNorm k)
      (IC.map (gEtalePtHom k) (-1) v) q0 = 0 := by
    have hnat := IC.curveNormIso_nat (gEtalePtHom k) (tacnodeNorm k) (tacnodeNorm k)
      (gTildeMap k) (gTilde_lift k) v q0
    rw [hnat]
    dsimp [v]
    rw [LinearEquiv.apply_symm_apply]
    change (if (gTildeMap k) (p0 k) = p0 k then (1 : ℚ) else 0) = 0
    rw [gTildeMap_p0 k]
    exact if_neg (p0_ne_p1 k).symm
  have hcontra : (1 : ℚ) = 0 := by
    rw [← hfv, hEq, hgv]
  norm_num at hcontra

end OMA.P_mo_272528

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272528.main) :=
  OMA.P_mo_272528.disproof_aux
