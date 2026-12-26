import OMAReductions.R_mo_500472_R1

/-!
Direct proof of `mo-500472.R1.H2`.

Pick any point `z` of the integral base change `X_E = X ×_K Spec E`, project it to
`x ∈ X`, and choose an affine open neighborhood `j : Spec A ⟶ X` of `x` from `X.affineCover`.
Then `j ≫ f = Spec.map φ` is locally of finite type, giving `Algebra.FiniteType K A`.
Pulling back `j` along `X_E ⟶ X` gives a nonempty open subscheme of the integral scheme `X_E`
isomorphic to `Spec (A ⊗[K] E)`, whence `IsIntegral (Spec (A ⊗[K] E))` and `IsDomain (A ⊗[K] E)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

theorem OMA.solution : OMA.R_mo_500472_R1.H2 := by
  intro K E _ _ _ X f hf hint
  let g : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K E))
  have : LocallyOfFiniteType f := hf
  have : IsIntegral (pullback f g) := hint
  let z : (pullback f g : Scheme.{0}) := Classical.arbitrary _
  let x : X := (pullback.fst f g) z
  let idx := X.affineCover.idx x
  let U : Scheme.{0} := X.affineCover.X idx
  let A : Type := Γ(U, ⊤)
  let j : Spec (CommRingCat.of A) ⟶ X := U.isoSpec.inv ≫ X.affineCover.f idx
  have : IsOpenImmersion j := inferInstance
  let φ : CommRingCat.of K ⟶ CommRingCat.of A := Spec.preimage (j ≫ f)
  let : Algebra K A := φ.hom.toAlgebra
  have hcomp : Spec.map (CommRingCat.ofHom (algebraMap K A)) = j ≫ f := by
    have hφ : CommRingCat.ofHom (algebraMap K A) = φ := rfl
    rw [hφ]
    exact Spec.map_preimage (j ≫ f)
  have hft : Algebra.FiniteType K A := by
    have : LocallyOfFiniteType (j ≫ f) := inferInstance
    have hspec : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
      rwa [hcomp]
    have hrf : (CommRingCat.ofHom (algebraMap K A)).hom.FiniteType :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hspec
    exact RingHom.finiteType_algebraMap.mp hrf
  have hdom : IsDomain (A ⊗[K] E) := by
    let P := pullback j (pullback.fst f g)
    let p2 : P ⟶ pullback f g := pullback.snd j (pullback.fst f g)
    have : IsOpenImmersion p2 := inferInstance
    obtain ⟨u₀, hu₀⟩ := X.affineCover.covers x
    let u : Spec (CommRingCat.of A) := U.isoSpec.hom u₀
    have hu : j u = (pullback.fst f g) z := by
      change (U.isoSpec.inv ≫ X.affineCover.f idx) (U.isoSpec.hom u₀) = x
      rw [← Scheme.Hom.comp_apply, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      exact hu₀
    have hne : Nonempty P := by
      obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback u z hu
      exact ⟨w⟩
    have : Nonempty P := hne
    have : IsIntegral P := isIntegral_of_isOpenImmersion p2
    let e1 : P ≅ pullback (j ≫ f) g :=
      pullbackRightPullbackFstIso f g j
    let e2 : pullback (j ≫ f) g ≅
        pullback (Spec.map (CommRingCat.ofHom (algebraMap K A))) g :=
      pullback.congrHom hcomp.symm rfl
    let e3 : pullback (Spec.map (CommRingCat.ofHom (algebraMap K A))) g ≅
        Spec (CommRingCat.of (A ⊗[K] E)) :=
      pullbackSpecIso K A E
    have : IsIntegral (Spec (CommRingCat.of (A ⊗[K] E))) :=
      IsIntegral.of_isIso (e1 ≪≫ e2 ≪≫ e3).hom
    exact (affine_isIntegral_iff (CommRingCat.of (A ⊗[K] E))).mp inferInstance
  exact ⟨A, inferInstance, inferInstance, j, hcomp, hft, hdom⟩
