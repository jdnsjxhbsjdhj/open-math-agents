import OMAStatements.S_mo_443822
import Mathlib

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace OMA.P_mo_443822

private lemma pderiv_sumAlgEquiv {R σ κ : Type*} [CommRing R] (s : σ)
    (p : MvPolynomial (σ ⊕ κ) R) :
    pderiv s (sumAlgEquiv R σ κ p) = sumAlgEquiv R σ κ (pderiv (Sum.inl s) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [sumAlgEquiv_C_inl]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, hp]
    refine congrArg₂ (· + ·) (congrArg (sumAlgEquiv R σ κ p * ·) ?_) rfl
    cases i with
    | inl t =>
      rw [sumAlgEquiv_X_inl]
      by_cases h : t = s
      · subst h
        rw [pderiv_X_self, pderiv_X_self, map_one]
      · have hs : (Sum.inl t : σ ⊕ κ) ≠ Sum.inl s := fun heq => h (Sum.inl.inj heq)
        rw [pderiv_X_of_ne h, pderiv_X_of_ne hs, map_zero]
    | inr k =>
      rw [sumAlgEquiv_X_inr]
      have hs : (Sum.inr k : σ ⊕ κ) ≠ Sum.inl s := by simp
      rw [pderiv_C, pderiv_X_of_ne hs, map_zero]

private lemma etale_mvPolynomial_of_submersive {R S ι σ : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Finite ι] [Finite σ] (P : Algebra.SubmersivePresentation R S ι σ) :
    ∃ (n : ℕ) (_ : Algebra (MvPolynomial (Fin n) R) S),
      IsScalarTower R (MvPolynomial (Fin n) R) S ∧
        Algebra.Etale (MvPolynomial (Fin n) R) S := by
  classical
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite σ
  let κ := { i : ι // i ∉ Set.range P.map }
  let n : ℕ := Fintype.card κ
  let eκ : κ ≃ Fin n := Fintype.equivFin κ
  let e₀ : σ ⊕ κ ≃ ι :=
    Equiv.ofBijective
      (Sum.elim P.map Subtype.val)
      ⟨fun a b hab => by
        cases a with
        | inl s₁ =>
          cases b with
          | inl s₂ => exact congrArg Sum.inl (P.map_inj hab)
          | inr k₂ => exact False.elim (k₂.2 ⟨s₁, hab⟩)
        | inr k₁ =>
          cases b with
          | inl s₂ => exact False.elim (k₁.2 ⟨s₂, hab.symm⟩)
          | inr k₂ => exact congrArg Sum.inr (Subtype.ext hab),
       fun i => by
        by_cases hi : i ∈ Set.range P.map
        · obtain ⟨s, rfl⟩ := hi; exact ⟨Sum.inl s, rfl⟩
        · exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩⟩
  let e : σ ⊕ Fin n ≃ ι := (Equiv.sumCongr (Equiv.refl σ) eκ.symm).trans e₀
  let Q : Algebra.SubmersivePresentation R S (σ ⊕ Fin n) σ := P.reindex e (Equiv.refl σ)
  have hQmap : ∀ s : σ, Q.map s = Sum.inl s := fun s => by
    change e.symm (P.map s) = Sum.inl s
    exact e.symm_apply_eq.mpr rfl
  let R' := MvPolynomial (Fin n) R
  let fR' : R' →ₐ[R] S := MvPolynomial.aeval (fun k : Fin n => Q.val (Sum.inr k))
  letI algR' : Algebra R' S := fR'.toRingHom.toAlgebra
  haveI : IsScalarTower R R' S := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R S r = fR' (algebraMap R R' r)
    simp [fR']
  let φ : MvPolynomial (σ ⊕ Fin n) R ≃ₐ[R] MvPolynomial σ R' := sumAlgEquiv R σ (Fin n)
  have haeval : ∀ p : MvPolynomial (σ ⊕ Fin n) R,
      MvPolynomial.aeval (R := R') (fun s : σ => Q.val (Sum.inl s)) (φ p) =
        MvPolynomial.aeval (R := R) Q.val p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      dsimp only [φ]
      rw [sumAlgEquiv_C_inl, aeval_C, aeval_C]
      exact (IsScalarTower.algebraMap_apply R R' S r).symm
    | add p q hp hq =>
      simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      cases i with
      | inl s =>
        dsimp only [φ]
        rw [sumAlgEquiv_X_inl, aeval_X, aeval_X]
      | inr k =>
        dsimp only [φ]
        rw [sumAlgEquiv_X_inr, aeval_C, aeval_X]
        change fR' (X k) = Q.val (Sum.inr k)
        exact aeval_X _ k
  let P'gen : Algebra.Generators R' S σ :=
    { val := fun s => Q.val (Sum.inl s)
      σ' := fun x => φ (Q.σ' x)
      aeval_val_σ' := fun x => by rw [haeval, Q.aeval_val_σ'] }
  have hker : Ideal.span (Set.range (fun j : σ => φ (Q.relation j))) = P'gen.ker := by
    rw [P'gen.ker_eq_ker_aeval_val]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      change MvPolynomial.aeval (R := R') (fun s : σ => Q.val (Sum.inl s)) (φ (Q.relation j)) = 0
      rw [haeval, Q.aeval_val_relation j]
    · intro q hq
      let p := φ.symm q
      have hp : p ∈ Q.ker := by
        rw [Q.ker_eq_ker_aeval_val]
        change MvPolynomial.aeval (R := R) Q.val p = 0
        rw [← haeval p, φ.apply_symm_apply]
        exact hq
      rw [← Q.span_range_relation_eq_ker] at hp
      have hqmem : φ p ∈ Ideal.map φ.toRingHom (Ideal.span (Set.range Q.relation)) :=
        Ideal.mem_map_of_mem φ.toRingHom hp
      rw [φ.apply_symm_apply, Ideal.map_span] at hqmem
      convert hqmem using 2
      ext y; simp [Set.mem_image]
  let P'pre : Algebra.PreSubmersivePresentation R' S σ σ :=
    { toGenerators := P'gen
      relation := fun j => φ (Q.relation j)
      span_range_relation_eq_ker := hker
      map := id
      map_inj := Function.injective_id }
  have hdiff : P'pre.aevalDifferential = Q.aevalDifferential := by
    apply (Pi.basisFun S σ).ext; intro i
    ext j
    simp only [Algebra.PreSubmersivePresentation.aevalDifferential_single, Pi.basisFun_apply]
    change MvPolynomial.aeval (R := R') (fun s : σ => Q.val (Sum.inl s))
        (pderiv j (φ (Q.relation i))) =
      MvPolynomial.aeval (R := R) Q.val (pderiv (Q.map j) (Q.relation i))
    rw [pderiv_sumAlgEquiv, haeval, hQmap j]
  let P' : Algebra.SubmersivePresentation R' S σ σ :=
    { toPreSubmersivePresentation := P'pre
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_det_aevalDifferential, hdiff,
          ← Algebra.PreSubmersivePresentation.jacobian_eq_det_aevalDifferential]
        exact Q.jacobian_isUnit }
  have hdim : P'.dimension = 0 := by
    simp [Algebra.Presentation.dimension]
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 R' S :=
    P'.isStandardSmoothOfRelativeDimension hdim
  exact ⟨n, algR', inferInstance, inferInstance⟩

end OMA.P_mo_443822

theorem OMA.solution : type_of% @OMA.S_mo_443822.main := by
  refine ⟨?_, ?_⟩
  · intro R S _ _ _ hss
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hss.out
    exact OMA.P_mo_443822.etale_mvPolynomial_of_submersive P
  · intro X Y f _ x
    obtain ⟨U, hU, V, hV, hxV, e, hsm⟩ := Smooth.exists_isStandardSmooth f x
    letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
    have hstd : Algebra.IsStandardSmooth Γ(Y, U) Γ(X, V) := hsm.toAlgebra
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hstd.out
    obtain ⟨n, algFin, htower, hEtale⟩ := OMA.P_mo_443822.etale_mvPolynomial_of_submersive P
    let φ : CommRingCat.of (MvPolynomial (Fin n) Γ(Y, U)) ⟶ Γ(X, V) :=
      CommRingCat.ofHom (algebraMap (MvPolynomial (Fin n) Γ(Y, U)) Γ(X, V))
    let g : V.toScheme ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) Γ(Y, U))) :=
      hV.isoSpec.hom ≫ Spec.map φ
    have hEtaleSpec : Etale (Spec.map φ) := by
      rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      exact RingHom.etale_algebraMap.mpr hEtale
    have hEtaleg : Etale g := inferInstance
    have hfacRing : CommRingCat.ofHom (MvPolynomial.C : Γ(Y, U) →+* MvPolynomial (Fin n) Γ(Y, U)) ≫
        φ = f.appLE U V e := by
      ext r
      change algebraMap (MvPolynomial (Fin n) Γ(Y, U)) Γ(X, V)
        (algebraMap Γ(Y, U) (MvPolynomial (Fin n) Γ(Y, U)) r) = (f.appLE U V e).hom r
      rw [← IsScalarTower.algebraMap_apply Γ(Y, U) (MvPolynomial (Fin n) Γ(Y, U)) Γ(X, V) r]
      rfl
    have hcomm : V.ι ≫ f = g ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
        hU.isoSpec.inv ≫ U.ι := by
      dsimp only [g]
      rw [Category.assoc, ← Spec.map_comp_assoc, hfacRing]
      change V.ι ≫ f = V.toSpecΓ ≫ Spec.map (f.appLE U V e) ≫ hU.isoSpec.inv ≫ U.ι
      have hhom : V.toSpecΓ ≫ Spec.map (X.presheaf.map (homOfLE e).op) =
          X.homOfLE e ≫ (f ⁻¹ᵁ U).toSpecΓ := by
        delta Scheme.Opens.toSpecΓ
        rw [Category.assoc, ← Spec.map_comp, ← Category.assoc (X.homOfLE e),
          Scheme.toSpecΓ_naturality (X.homOfLE e), Category.assoc, ← Spec.map_comp]
        congr 2
        rw [Scheme.homOfLE_appTop]
        simp only [Scheme.Opens.topIso]
        change X.presheaf.map _ ≫ X.presheaf.map _ = X.presheaf.map _ ≫ X.presheaf.map _
        exact (X.presheaf.map_comp _ _).symm.trans ((congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_comp _ _))
      rw [Scheme.Hom.appLE, Spec.map_comp, Category.assoc, ← Category.assoc V.toSpecΓ,
        hhom, Category.assoc, ← Category.assoc (f ⁻¹ᵁ U).toSpecΓ,
        Scheme.Opens.toSpecΓ_naturality f U, Category.assoc]
      have hinv : U.toSpecΓ ≫ hU.isoSpec.inv = 𝟙 U.toScheme := hU.toSpecΓ_isoSpec_inv
      rw [reassoc_of% hinv, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
    exact ⟨U, hU, V, hV, hxV, n, g, hEtaleg, hcomm⟩
