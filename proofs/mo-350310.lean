import OMAStatements.S_mo_350310
import Mathlib

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace OMA_Helpers

lemma exists_aut {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (t : Ω)
    (ht : ¬ IsIntegral k t) :
    ∃ σ : Ω ≃+* Ω, (∀ a, IsIntegral k a → σ a = a) ∧ σ t ≠ t := by
  let F := algebraicClosure k Ω
  have htF : Transcendental F t := fun h => ht (by
    have h1 : IsIntegral F t := h.isIntegral
    exact isIntegral_trans (R := k) (A := F) t h1)
  have hs : AlgebraicIndepOn F id ({t} : Set Ω) := by
    have := (algebraicIndependent_unique_type_iff (R := F) (ι := ({t} : Set Ω))
      (x := fun i => (i : Ω))).2 (by simpa using htF)
    exact this
  obtain ⟨B, hB, hBt⟩ := exists_isTranscendenceBasis_superset hs
  let v : B → Ω := fun i => i
  have hv : IsTranscendenceBasis F v := hBt
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let sh : MvPolynomial B F ≃ₐ[F] MvPolynomial B F :=
    AlgEquiv.ofAlgHom (MvPolynomial.aeval fun i => MvPolynomial.X i + 1)
      (MvPolynomial.aeval fun i => MvPolynomial.X i - 1)
      (by ext; simp) (by ext; simp)
  let e : Algebra.adjoin F (Set.range v) ≃ₐ[F] Algebra.adjoin F (Set.range v) :=
    (hv.1.aevalEquiv.symm.trans sh).trans hv.1.aevalEquiv
  let σ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv
  have hσ : ∀ a : Algebra.adjoin F (Set.range v), σ a = (e a : Ω) := fun a =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e.toRingEquiv a
  refine ⟨σ, fun a ha => ?_, ?_⟩
  · have haF : a ∈ F := ha
    have h := hσ (algebraMap F _ ⟨a, haF⟩)
    rw [e.commutes] at h
    exact h
  · let i : B := ⟨t, hB rfl⟩
    have h := hσ (hv.1.aevalEquiv (MvPolynomial.X i))
    have h2 : e (hv.1.aevalEquiv (MvPolynomial.X i)) = hv.1.aevalEquiv (MvPolynomial.X i + 1) := by
      simp [e, sh]
    rw [h2] at h
    have h3 : ((hv.1.aevalEquiv (MvPolynomial.X i) : Algebra.adjoin F (Set.range v)) : Ω) = t := by
      simp [v, i]
    rw [map_add, map_one] at h
    push_cast at h
    rw [h3] at h
    rw [h]
    simp

lemma fix_lift {X U : Scheme.{0}} (g : U ⟶ X) [Etale g] {Ω : Type} [Field Ω] (x : X)
    (a : X.residueField x ⟶ .of Ω) (σ : Ω ≃+* Ω)
    (hσ : ∀ z, a.hom.IsIntegralElem z → σ z = z) (t : Spec (.of Ω) ⟶ U)
    (ht : t ≫ g = Spec.map a ≫ X.fromSpecResidueField x) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ t = t := by
  obtain ⟨⟨u, b⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω U).symm.surjective t
  change (Spec.map b ≫ U.fromSpecResidueField u) ≫ g = _ at ht
  change _ ≫ (Spec.map b ≫ U.fromSpecResidueField u) = Spec.map b ≫ U.fromSpecResidueField u
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc] at ht
  have h2 : (⟨g u, g.residueFieldMap u ≫ b⟩ : Σ x, X.residueField x ⟶ .of Ω) = ⟨x, a⟩ :=
    (Scheme.SpecToEquivOfField Ω X).symm.injective ht
  cases h2
  rw [← Spec.map_comp_assoc]
  congr 2
  ext z
  refine hσ _ ?_
  have hz : (g.residueFieldMap u).hom.IsIntegralElem z := by
    letI : Algebra (X.residueField (g u)) (U.residueField u) := (g.residueFieldMap u).hom.toAlgebra
    have : Algebra.IsSeparable (X.residueField (g u)) (U.residueField u) := inferInstance
    exact Algebra.IsIntegral.isIntegral (R := X.residueField (g u)) z
  obtain ⟨p, hp, hpz⟩ := hz
  refine ⟨p, hp, ?_⟩
  have := congrArg b.hom hpz
  rw [Polynomial.hom_eval₂, map_zero] at this
  exact this

open OMA.S_mo_350310

/-- translate by an automorphism -/
noncomputable def fibIso {S : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (p p' : Spec (.of Ω) ⟶ S) (s : Spec (.of Ω) ≅ Spec (.of Ω)) (h : s.hom ≫ p = p') :
    Fib p ≅ Fib p' :=
  Functor.isoWhiskerLeft (Scheme.Etale.forget S)
    (coyoneda.mapIso (Over.isoMk (f := Over.mk p') (g := Over.mk p) s h).op)

lemma push_fibIso {X Y : Scheme.{0}} (f : Y ⟶ X) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (p p' : Spec (.of Ω) ⟶ Y) (s : Spec (.of Ω) ≅ Spec (.of Ω)) (h : s.hom ≫ p = p')
    (U : X.Etale) (t : Spec (.of Ω) ⟶ U.left) (ht : t ≫ U.hom = p ≫ f) :
    pushIso f (fibIso p p' s h) U t ht = s.hom ≫ t := by
  have : pushIso f (fibIso p p' s h) U t ht =
    (s.hom ≫ pullback.lift t p ht) ≫ pullback.fst U.hom f := rfl
  rw [this, Category.assoc]
  exact congrArg (s.hom ≫ ·) (pullback.lift_fst t p ht)

lemma mem_of_fib {S : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (p p' : Spec (.of Ω) ⟶ S) (e : Fib p ⟶ Fib p') (U : S.Opens) (h : p default ∈ U) :
    p' default ∈ U := by
  have hr : Set.range p ⊆ Set.range U.ι := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a default]
    simpa using h
  let l := IsOpenImmersion.lift U.ι p hr
  let z := e.app (Scheme.Etale.mk U.ι) (Over.homMk l (IsOpenImmersion.lift_fac U.ι p hr))
  let zl : Spec (.of Ω) ⟶ U.toScheme := z.left
  have hz : zl ≫ U.ι = p' := Over.w z
  rw [← hz]
  exact (zl default).2

lemma point_eq {S : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (p p' : Spec (.of Ω) ⟶ S) (e : Fib p ≅ Fib p') : p default = p' default := by
  refine (inseparable_iff_forall_isOpen.2 fun s hs => ⟨?_, ?_⟩).eq
  · exact mem_of_fib p p' e.hom ⟨s, hs⟩
  · exact mem_of_fib p' p e.inv ⟨s, hs⟩

lemma section_eq {W : Scheme.{0}} {Ω : Type} [Field Ω] (r : W ⟶ Spec (.of Ω))
    (w w' : Spec (.of Ω) ⟶ W) (h : w ≫ r = 𝟙 _) (h' : w' ≫ r = 𝟙 _)
    (e : w default = w' default) : w = w' := by
  obtain ⟨⟨v, b⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω W).symm.surjective w
  obtain ⟨⟨v', b'⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω W).symm.surjective w'
  change (Spec.map b ≫ W.fromSpecResidueField v) ≫ r = _ at h
  change (Spec.map b' ≫ W.fromSpecResidueField v') ≫ r = _ at h'
  change (Spec.map b ≫ W.fromSpecResidueField v) default = (Spec.map b' ≫ W.fromSpecResidueField v') default at e
  have hv : v = v' := by simpa using e
  subst hv
  obtain ⟨c, hc⟩ := Spec.map_surjective (W.fromSpecResidueField v ≫ r)
  rw [Category.assoc, ← hc, ← Spec.map_comp, ← Spec.map_id] at h h'
  have h1 := Spec.map_injective h
  have h1' := Spec.map_injective h'
  have : b = b' := by
    ext z
    have h2 : b.hom (c.hom (b.hom z)) = b.hom z := congr($(h1).hom (b.hom z))
    have h3 : c.hom (b.hom z) = z := b.hom.injective h2
    have h4 : b'.hom (c.hom (b.hom z)) = b.hom z := congr($(h1').hom (b.hom z))
    rw [h3] at h4
    exact h4.symm
  rw [this]

theorem part1_aux {X Y : Scheme.{0}} (f : Y ⟶ X) (H : ReflectsPoints f) (y : Y) (Ω : Type)
    [Field Ω] [IsAlgClosed Ω] (i : Y.residueField y ⟶ .of Ω) :
    (f.residueFieldMap y).hom.IsIntegral := by
  intro s
  by_contra hs
  let a : X.residueField (f y) ⟶ .of Ω := f.residueFieldMap y ≫ i
  letI : Algebra (X.residueField (f y)) Ω := a.hom.toAlgebra
  obtain ⟨σ, h1, h2⟩ := exists_aut (k := X.residueField (f y)) (i.hom s) (by
    rintro ⟨p, hp, hpz⟩
    refine hs ⟨p, hp, i.hom.injective ?_⟩
    rw [Polynomial.hom_eval₂, map_zero]
    exact hpz)
  let yb : Spec (.of Ω) ⟶ Y := Spec.map i ≫ Y.fromSpecResidueField y
  have hyb : yb ≫ f = Spec.map a ≫ X.fromSpecResidueField (f y) := by
    simp [yb, a]
  let S : Spec (.of Ω) ≅ Spec (.of Ω) := Scheme.Spec.mapIso σ.toCommRingCatIso.op
  have hS : S.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) := rfl
  have fixes : ∀ {U : Scheme.{0}} (g : U ⟶ X) [Etale g] (t : Spec (.of Ω) ⟶ U),
      t ≫ g = yb ≫ f → S.hom ≫ t = t := fun g _ t ht =>
    fix_lift g (f y) a σ h1 t (ht.trans hyb)
  have hb : (S.hom ≫ yb) ≫ f = yb ≫ f := by
    rw [Category.assoc]
    exact fixes (𝟙 X) (yb ≫ f) (Category.comp_id _)
  let g := yb ≫ f
  let w : Spec (.of Ω) ⟶ pullback f g := pullback.lift yb (𝟙 _) (Category.id_comp _).symm
  let w' : Spec (.of Ω) ⟶ pullback f g :=
    pullback.lift (S.hom ≫ yb) (𝟙 _) (hb.trans (Category.id_comp _).symm)
  have w1 : w ≫ pullback.fst f g = yb := pullback.lift_fst _ _ _
  have w2 : w ≫ pullback.snd f g = 𝟙 _ := pullback.lift_snd _ _ _
  have w1' : w' ≫ pullback.fst f g = S.hom ≫ yb := pullback.lift_fst _ _ _
  have w2' : w' ≫ pullback.snd f g = 𝟙 _ := pullback.lift_snd _ _ _
  obtain ⟨e⟩ := H _ g Ω w w' (fibIso _ _ S (by rw [w1, w1']))
    (fibIso _ _ (Iso.refl _) (by rw [w2, w2']; rfl))
    (fun U t ha hb => by
      rw [push_fibIso, push_fibIso]
      rw [fixes U.hom t (by rw [ha, w1])]
      exact (Category.id_comp _).symm)
  have hw : w = w' := section_eq (pullback.snd f g) w w' w2 w2' (point_eq _ _ e)
  have h3 : yb = S.hom ≫ yb := by rw [← w1', ← hw, w1]
  rw [hS] at h3
  simp only [yb] at h3
  rw [← Category.assoc, cancel_mono, ← Spec.map_comp] at h3
  have h4 := Spec.map_injective h3
  exact h2 congr($(h4).hom s).symm

theorem part1 {X Y : Scheme.{0}} (f : Y ⟶ X) (H : ReflectsPoints f) (y : Y) :
    (f.residueFieldMap y).hom.IsIntegral :=
  part1_aux f H y (AlgebraicClosure (Y.residueField y))
    (CommRingCat.ofHom (algebraMap (Y.residueField y) (AlgebraicClosure (Y.residueField y))))

lemma quasiFinite_of {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (h : ∀ (q : Ideal S) [q.IsPrime] (s : S), ∃ p : R[X],
      p.map (Ideal.Quotient.mk (q.comap (algebraMap R S))) ≠ 0 ∧ p.eval₂ (algebraMap R S) s ∈ q) :
    Algebra.QuasiFinite R S := by
  refine ⟨fun P hP => (Module.finite_iff_krullDimLE_zero _ _).mpr (.mk₀ fun I hI => ?_)⟩
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI.ne_top
  let e := PrimeSpectrum.primesOverOrderIsoFiber R S P
  let I' : PrimeSpectrum (P.Fiber S) := ⟨I, hI⟩
  let M' : PrimeSpectrum (P.Fiber S) := ⟨M, hM.isPrime⟩
  have hle : (e.symm I').1 ≤ (e.symm M').1 := e.symm.monotone (show I' ≤ M' from hIM)
  have := (e.symm I').2.1
  have hu : (e.symm I').1.comap (algebraMap R S) = (e.symm M').1.comap (algebraMap R S) :=
    (e.symm I').2.2.1.symm.trans (e.symm M').2.2.1
  have heq : (e.symm I').1 = (e.symm M').1 := by
    by_contra hne
    obtain ⟨_, x, hx, hx'⟩ := SetLike.lt_iff_le_and_exists.1 (lt_of_le_of_ne hle hne)
    obtain ⟨p, hp, hp'⟩ := h (e.symm I').1 x
    exact (Ideal.comap_lt_comap_of_root_mem_sdiff hle ⟨hx, hx'⟩ hp hp').ne hu
  have : I' = M' := e.symm.injective (Subtype.ext heq)
  have : I = M := congrArg PrimeSpectrum.asIdeal this
  rwa [this]

lemma rel_of_residue {R S : CommRingCat.{0}} (φ : R ⟶ S) (z : Spec S)
    (h : ((Spec.map φ).residueFieldMap z).hom.IsIntegral) (s : S) : ∃ p : R[X],
      p.map (Ideal.Quotient.mk (z.asIdeal.comap φ.hom)) ≠ 0 ∧ p.eval₂ φ.hom s ∈ z.asIdeal := by
  let x : Spec R := Spec.map φ z
  haveI : x.asIdeal.IsPrime := x.isPrime
  haveI : z.asIdeal.IsPrime := z.isPrime
  let ψ : CommRingCat.of x.asIdeal.ResidueField ⟶ CommRingCat.of z.asIdeal.ResidueField :=
    (Scheme.Spec.residueFieldIso R x).inv ≫ (Spec.map φ).residueFieldMap z ≫
      (Scheme.Spec.residueFieldIso S z).hom
  have hψ : ψ.hom.IsIntegral := by
    refine RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ ?_)
      (RingHom.IsIntegral.trans _ _ h (RingHom.isIntegral_of_surjective _ ?_))
    · exact (ConcreteCategory.bijective_of_isIso (Scheme.Spec.residueFieldIso R x).inv).2
    · exact (ConcreteCategory.bijective_of_isIso (Scheme.Spec.residueFieldIso S z).hom).2
  have hc : CommRingCat.ofHom (algebraMap R x.asIdeal.ResidueField) ≫ ψ =
      φ ≫ CommRingCat.ofHom (algebraMap S z.asIdeal.ResidueField) := by
    rw [← cancel_mono (Scheme.Spec.residueFieldIso S z).inv]
    apply Spec.map_injective
    simp only [ψ, Category.assoc, Iso.hom_inv_id, Category.comp_id, Spec.map_comp]
    rw [Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
      ← Category.assoc (Spec.map (Scheme.Spec.residueFieldIso S z).inv),
      Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (Spec.map φ) z
  letI : Algebra x.asIdeal.ResidueField z.asIdeal.ResidueField := ψ.hom.toAlgebra
  letI : Algebra (R ⧸ x.asIdeal) z.asIdeal.ResidueField :=
    (ψ.hom.comp (algebraMap (R ⧸ x.asIdeal) x.asIdeal.ResidueField)).toAlgebra
  haveI : IsScalarTower (R ⧸ x.asIdeal) x.asIdeal.ResidueField z.asIdeal.ResidueField :=
    .of_algebraMap_eq fun _ => rfl
  have h1 : IsAlgebraic x.asIdeal.ResidueField (algebraMap S z.asIdeal.ResidueField s) :=
    IsIntegral.isAlgebraic (hψ _)
  obtain ⟨p, hp, hp'⟩ := (IsFractionRing.isAlgebraic_iff (R ⧸ x.asIdeal) x.asIdeal.ResidueField
    z.asIdeal.ResidueField).2 h1
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
  refine ⟨P, hp, ?_⟩
  rw [← Ideal.algebraMap_residueField_eq_zero, Polynomial.hom_eval₂]
  rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hp'
  rw [← hp']
  congr 1
  ext r
  exact congr($(hc).hom r).symm

theorem part2 {X Y : Scheme.{0}} (f : Y ⟶ X) (H : ∀ y : Y, (f.residueFieldMap y).hom.IsIntegral)
    [LocallyOfFiniteType f] : LocallyQuasiFinite f := by
  refine ⟨fun {U} hU {V} hV e => ?_⟩
  have hft : (f.appLE U V e).hom.FiniteType := f.finiteType_appLE hU hV e
  have hres : ∀ z, ((Spec.map (f.appLE U V e)).residueFieldMap z).hom.IsIntegral := by
    intro z
    have h1 : ((hV.fromSpec ≫ f).residueFieldMap z).hom.IsIntegral := by
      rw [Scheme.residueFieldMap_comp]
      refine RingHom.IsIntegral.trans _ _ (H _) (RingHom.isIntegral_of_surjective _ ?_)
      exact (ConcreteCategory.bijective_of_isIso (hV.fromSpec.residueFieldMap z)).2
    have h2 : ∀ g : Spec Γ(Y, V) ⟶ X, hV.fromSpec ≫ f = g → (g.residueFieldMap z).hom.IsIntegral := by
      rintro _ rfl; exact h1
    have h3 := h2 _ (hU.SpecMap_appLE_fromSpec f hV e).symm
    rw [Scheme.residueFieldMap_comp] at h3
    exact RingHom.IsIntegral.tower_top _ _ h3
  algebraize [(f.appLE U V e).hom]
  exact quasiFinite_of fun q hq s => rel_of_residue (f.appLE U V e) ⟨q, hq⟩ (hres _) s

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_350310.main := by
  intro X Y f H
  exact ⟨OMA_Helpers.part1 f H, fun _ => OMA_Helpers.part2 f (OMA_Helpers.part1 f H)⟩
