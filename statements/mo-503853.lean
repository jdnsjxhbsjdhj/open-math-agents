import Mathlib

/-!
# A finiteness question concerning adelic Galois cohomology

Source: https://mathoverflow.net/questions/503853

Let `F` be a number field, `B` a finite abelian `F`-group (an affine commutative group scheme of
finite order over `F`, represented by a finite-dimensional commutative `F`-algebra `R` with a
functorial commutative group structure on `A`-points `B(A) = Hom_{F-Alg}(R, A)` — equivalently, by
Yoneda, a finite-dimensional commutative cocommutative Hopf `F`-algebra), and `Fbar` a fixed
algebraic closure of `F`.

For any finite Galois extension `K / F` inside `Fbar`, the adele ring `𝔸_K` identifies canonically
with `𝔸_F ⊗[F] K`, so the direct limit `Abar = lim_K 𝔸_K` identifies canonically (with its
`Gal(Fbar / F)`-action) with `𝔸_F ⊗[F] Fbar`.

For each place `v` of `F` (archimedean or non-archimedean) with completion `F_v` and algebraic
closure `Fvbar v`, an `F`-algebra embedding `ι v : Fbar →ₐ[F] Fvbar v` induces a continuous
restriction homomorphism `Gal(Fvbar v / F_v) →* Gal(Fbar / F)` and an equivariant ring
homomorphism `Abar →ₐ[F] Fvbar v`, hence a natural localization map on continuous second Galois
cohomology:
`H²(F, B(Abar)) → H²(F_v, B)`.

The question asks whether the image of `H²(F, B(Abar))` in `∏_{v ∈ V(F)} H²(F_v, B)` is contained
in the direct sum `⨁_{v ∈ V(F)} H²(F_v, B)` of sequences equal to `1` for all but finitely many
places `v`. We state this in the affirmative.
-/

namespace OMA.S_mo_503853

open scoped TensorProduct NumberField

/-- A finite abelian `F`-group: an affine commutative group scheme of finite order over a field `F`,
given by its finite-dimensional coordinate `F`-algebra `R` and the functorial commutative group
structure on `A`-valued points `B(A) = (R →ₐ[F] A)` (equivalently, by Yoneda, a finite-dimensional
commutative cocommutative Hopf `F`-algebra). -/
structure FiniteAbelianGroupScheme (F : Type) [Field F] where
  /-- Coordinate ring of the finite affine group scheme `B = Spec R`. -/
  R : Type
  [commRing : CommRing R]
  [algebra : Algebra F R]
  [finite : Module.Finite F R]
  /-- Functorial commutative group structure on `B(A) = (R →ₐ[F] A)`. -/
  pointsGroup : ∀ (A : Type) [CommRing A] [Algebra F A], CommGroup (R →ₐ[F] A)
  /-- Post-composition by an `F`-algebra homomorphism preserves multiplication on points. -/
  map_mul : ∀ {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂]
    (φ : A₁ →ₐ[F] A₂) (f g : R →ₐ[F] A₁),
    @HMul.hMul _ _ _ (@instHMul _ (pointsGroup A₂).toMul) (φ.comp f) (φ.comp g) =
      φ.comp (@HMul.hMul _ _ _ (@instHMul _ (pointsGroup A₁).toMul) f g)
  /-- Post-composition by an `F`-algebra homomorphism preserves the identity point. -/
  map_one : ∀ {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂]
    (φ : A₁ →ₐ[F] A₂),
    φ.comp (@OfNat.ofNat _ 1 (@One.toOfNat1 _ (pointsGroup A₁).toOne)) =
      @OfNat.ofNat _ 1 (@One.toOfNat1 _ (pointsGroup A₂).toOne)

instance FiniteAbelianGroupScheme.instCommRing {F : Type} [Field F]
    (B : FiniteAbelianGroupScheme F) : CommRing B.R := B.commRing

instance FiniteAbelianGroupScheme.instAlgebra {F : Type} [Field F]
    (B : FiniteAbelianGroupScheme F) : Algebra F B.R := B.algebra

instance FiniteAbelianGroupScheme.instFinite {F : Type} [Field F]
    (B : FiniteAbelianGroupScheme F) : Module.Finite F B.R := B.finite

/-- The `A`-valued points `B(A) = Hom_{F-Alg}(B.R, A)` of a finite abelian `F`-group `B`. -/
abbrev FiniteAbelianGroupScheme.Points {F : Type} [Field F]
    (B : FiniteAbelianGroupScheme F) (A : Type) [CommRing A] [Algebra F A] : Type :=
  B.R →ₐ[F] A

instance FiniteAbelianGroupScheme.pointsCommGroup {F : Type} [Field F]
    (B : FiniteAbelianGroupScheme F) (A : Type) [CommRing A] [Algebra F A] :
    CommGroup (B.Points A) :=
  B.pointsGroup A

/-- Functorial group homomorphism `B(φ) : B(A₁) →* B(A₂)` induced by an `F`-algebra map `φ`. -/
def FiniteAbelianGroupScheme.mapPoints {F : Type} [Field F]
    (B : FiniteAbelianGroupScheme F) {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁]
    [CommRing A₂] [Algebra F A₂] (φ : A₁ →ₐ[F] A₂) :
    B.Points A₁ →* B.Points A₂ where
  toFun f := φ.comp f
  map_one' := B.map_one φ
  map_mul' f g := (B.map_mul φ f g).symm

/-- The set `V(F)` of all places (archimedean and non-archimedean) of a number field `F`. -/
abbrev Place (F : Type) [Field F] [NumberField F] : Type :=
  NumberField.InfinitePlace F ⊕ IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)

/-- The completion `F_v` of a number field `F` at a place `v ∈ V(F)`. -/
abbrev Place.Completion (F : Type) [Field F] [NumberField F] : Place F → Type
  | Sum.inl v => v.Completion
  | Sum.inr v => v.adicCompletion F

noncomputable instance Place.completionField (F : Type) [Field F] [NumberField F] (v : Place F) :
    Field (Place.Completion F v) :=
  match v with
  | Sum.inl w => inferInstanceAs (Field w.Completion)
  | Sum.inr w => inferInstanceAs (Field (w.adicCompletion F))

noncomputable instance Place.completionAlgebra (F : Type) [Field F] [NumberField F] (v : Place F) :
    Algebra F (Place.Completion F v) :=
  match v with
  | Sum.inl w => inferInstanceAs (Algebra F w.Completion)
  | Sum.inr w => inferInstanceAs (Algebra F (w.adicCompletion F))

/-- The ring `Abar = lim_K 𝔸_K ≅ 𝔸_F ⊗[F] Fbar` associated to a number field `F` and algebraic
closure `Fbar`. -/
abbrev Abar (F Fbar : Type) [Field F] [NumberField F] [Field Fbar] [Algebra F Fbar] : Type :=
  NumberField.AdeleRing (NumberField.RingOfIntegers F) F ⊗[F] Fbar

/-- Canonical `F`-algebra projection `𝔸_F →ₐ[F] F_v` onto the completion at `v`. -/
noncomputable def adeleProj (F : Type) [Field F] [NumberField F] (v : Place F) :
    NumberField.AdeleRing (NumberField.RingOfIntegers F) F →ₐ[F] Place.Completion F v :=
  match v with
  | Sum.inl w =>
    { toFun := fun a => a.1 w
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun x =>
        NumberField.AdeleRing.algebraMap_fst_apply (NumberField.RingOfIntegers F) F x w }
  | Sum.inr w =>
    { toFun := fun a => a.2 w
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun x =>
        NumberField.AdeleRing.algebraMap_snd_apply (NumberField.RingOfIntegers F) F x w }

/-- Natural `F`-algebra localization map `Abar = 𝔸_F ⊗[F] Fbar →ₐ[F] Fvbar` induced by an embedding
`ι : Fbar →ₐ[F] Fvbar`. -/
noncomputable def locAlgHom (F Fbar : Type) [Field F] [NumberField F] [Field Fbar] [Algebra F Fbar]
    (v : Place F) (Fvbar : Type) [Field Fvbar] [Algebra (Place.Completion F v) Fvbar]
    [Algebra F Fvbar] [IsScalarTower F (Place.Completion F v) Fvbar]
    (ι : Fbar →ₐ[F] Fvbar) : Abar F Fbar →ₐ[F] Fvbar :=
  Algebra.TensorProduct.lift
    ((IsScalarTower.toAlgHom F (Place.Completion F v) Fvbar).comp (adeleProj F v))
    ι
    (fun _ _ => mul_comm _ _)

/-- Action of `Gal(Fbar / F)` on `B(Abar)` through the second tensor factor of
`Abar = 𝔸_F ⊗[F] Fbar`. -/
noncomputable def galoisActionAbar (F Fbar : Type) [Field F] [NumberField F]
    [Field Fbar] [Algebra F Fbar] (B : FiniteAbelianGroupScheme F) :
    (Fbar ≃ₐ[F] Fbar) →* MulAut (B.Points (Abar F Fbar)) where
  toFun σ :=
    let e := Algebra.TensorProduct.congr
      (AlgEquiv.refl (R := F) (A₁ := NumberField.AdeleRing (NumberField.RingOfIntegers F) F)) σ
    { toFun := B.mapPoints e.toAlgHom
      invFun := B.mapPoints e.symm.toAlgHom
      left_inv := fun f => AlgHom.ext fun x => e.symm_apply_apply (f x)
      right_inv := fun f => AlgHom.ext fun x => e.apply_symm_apply (f x)
      map_mul' := (B.mapPoints e.toAlgHom).map_mul }
  map_one' :=
    MulEquiv.ext fun f =>
      AlgHom.ext fun x =>
        DFunLike.congr_fun
          (Algebra.TensorProduct.ext
            (f := (Algebra.TensorProduct.congr
              (AlgEquiv.refl (R := F)
                (A₁ := NumberField.AdeleRing (NumberField.RingOfIntegers F) F))
              (1 : Fbar ≃ₐ[F] Fbar)).toAlgHom)
            (g := AlgHom.id F (Abar F Fbar))
            (AlgHom.ext fun _ => rfl) (AlgHom.ext fun _ => rfl))
          (f x)
  map_mul' σ τ :=
    MulEquiv.ext fun f =>
      AlgHom.ext fun x =>
        DFunLike.congr_fun
          (Algebra.TensorProduct.ext
            (f := (Algebra.TensorProduct.congr
              (AlgEquiv.refl (R := F)
                (A₁ := NumberField.AdeleRing (NumberField.RingOfIntegers F) F))
              (σ * τ)).toAlgHom)
            (g := ((Algebra.TensorProduct.congr
              (AlgEquiv.refl (R := F)
                (A₁ := NumberField.AdeleRing (NumberField.RingOfIntegers F) F))
              σ).toAlgHom).comp
              (Algebra.TensorProduct.congr
                (AlgEquiv.refl (R := F)
                  (A₁ := NumberField.AdeleRing (NumberField.RingOfIntegers F) F))
                τ).toAlgHom)
            (AlgHom.ext fun _ => rfl) (AlgHom.ext fun _ => rfl))
          (f x)

/-- Action of `Gal(Fvbar / F_v)` on `B(Fvbar)`. -/
noncomputable def galoisActionLocal (F : Type) [Field F] [NumberField F]
    (B : FiniteAbelianGroupScheme F) (v : Place F) (Fvbar : Type) [Field Fvbar]
    [Algebra (Place.Completion F v) Fvbar] [Algebra F Fvbar]
    [IsScalarTower F (Place.Completion F v) Fvbar] :
    (Fvbar ≃ₐ[Place.Completion F v] Fvbar) →* MulAut (B.Points Fvbar) where
  toFun σ :=
    { toFun := B.mapPoints (σ.restrictScalars F).toAlgHom
      invFun := B.mapPoints (σ.symm.restrictScalars F).toAlgHom
      left_inv := fun f => AlgHom.ext fun x => σ.symm_apply_apply (f x)
      right_inv := fun f => AlgHom.ext fun x => σ.apply_symm_apply (f x)
      map_mul' := (B.mapPoints (σ.restrictScalars F).toAlgHom).map_mul }
  map_one' := MulEquiv.ext fun _ => AlgHom.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => AlgHom.ext fun _ => rfl

/-- Restriction homomorphism `Gal(Fvbar / F_v) →* Gal(Fbar / F)` induced by an embedding
`ι : Fbar →ₐ[F] Fvbar`. -/
noncomputable def resLocalGal (F Fbar : Type) [Field F] [NumberField F]
    [Field Fbar] [Algebra F Fbar] [IsAlgClosure F Fbar]
    (v : Place F) (Fvbar : Type) [Field Fvbar] [Algebra (Place.Completion F v) Fvbar]
    [Algebra F Fvbar] [IsScalarTower F (Place.Completion F v) Fvbar]
    (ι : Fbar →ₐ[F] Fvbar) :
    (Fvbar ≃ₐ[Place.Completion F v] Fvbar) →* (Fbar ≃ₐ[F] Fbar) :=
  letI : Algebra Fbar Fvbar := ι.toRingHom.toAlgebra
  letI : IsScalarTower F Fbar Fvbar :=
    IsScalarTower.of_algebraMap_eq (fun x => (ι.commutes x).symm)
  (AlgEquiv.restrictNormalHom (F := F) (K₁ := Fvbar) Fbar).comp
    (AlgEquiv.restrictScalarsHom F (S := Place.Completion F v) (A := Fvbar))

/-- Continuous inhomogeneous 2-cocycles `Z²_cont(G, M)` with the discrete topology on `M`. -/
structure ContCocycle2 (G : Type) [Group G] [TopologicalSpace G]
    (M : Type) [CommGroup M] (act : G →* MulAut M) where
  toFun : G × G → M
  continuous_toFun : @Continuous (G × G) M _ ⊥ toFun
  cocycle : ∀ g₁ g₂ g₃ : G,
    act g₁ (toFun (g₂, g₃)) * toFun (g₁, g₂ * g₃) = toFun (g₁ * g₂, g₃) * toFun (g₁, g₂)

/-- Predicate stating that a function `G × G → M` is a continuous 2-coboundary. -/
def IsContCoboundary2 (G : Type) [Group G] [TopologicalSpace G]
    (M : Type) [CommGroup M] (act : G →* MulAut M) (c : G × G → M) : Prop :=
  ∃ f : G → M, @Continuous G M _ ⊥ f ∧
    ∀ g₁ g₂ : G, c (g₁, g₂) = act g₁ (f g₂) * (f (g₁ * g₂))⁻¹ * f g₁

/-- The localized 2-cocycle `Gal(Fvbar / F_v)² → B(Fvbar)` obtained from a continuous 2-cocycle
`c ∈ Z²_cont(Gal(Fbar / F), B(Abar))` via `resLocalGal` and `locAlgHom`. -/
noncomputable def locCocycleFun (F Fbar : Type) [Field F] [NumberField F]
    [Field Fbar] [Algebra F Fbar] [IsAlgClosure F Fbar]
    (B : FiniteAbelianGroupScheme F) (v : Place F) (Fvbar : Type) [Field Fvbar]
    [Algebra (Place.Completion F v) Fvbar] [Algebra F Fvbar]
    [IsScalarTower F (Place.Completion F v) Fvbar]
    (ι : Fbar →ₐ[F] Fvbar)
    (c : ContCocycle2 (Fbar ≃ₐ[F] Fbar) (B.Points (Abar F Fbar))
      (galoisActionAbar F Fbar B)) :
    (Fvbar ≃ₐ[Place.Completion F v] Fvbar) × (Fvbar ≃ₐ[Place.Completion F v] Fvbar) →
      B.Points Fvbar :=
  fun p =>
    B.mapPoints (locAlgHom F Fbar v Fvbar ι)
      (c.toFun (resLocalGal F Fbar v Fvbar ι p.1, resLocalGal F Fbar v Fvbar ι p.2))

/-- **Main Theorem (MathOverflow 503853)**: For every number field `F`, every finite abelian
`F`-group `B`, every algebraic closure `Fbar` of `F` and local algebraic closures `Fvbar v`
with embeddings `ι v : Fbar →ₐ[F] Fvbar v`, and every continuous 2-cocycle
`c ∈ Z²_cont(Gal(Fbar / F), B(Abar))`, the localized cohomology class of `c` in `H²(F_v, B)` is
trivial (a continuous 2-coboundary) for all but finitely many places `v ∈ V(F)`.
Equivalently, the image of `H²(F, B(Abar))` in `∏_{v ∈ V(F)} H²(F_v, B)` is contained in the
direct sum `⨁_{v ∈ V(F)} H²(F_v, B)`. -/
theorem main :
    ∀ (F : Type) [Field F] [NumberField F]
      (B : FiniteAbelianGroupScheme F)
      (Fbar : Type) [Field Fbar] [Algebra F Fbar] [IsAlgClosure F Fbar]
      (Fvbar : Place F → Type)
      [∀ v, Field (Fvbar v)]
      [∀ v, Algebra (Place.Completion F v) (Fvbar v)]
      [∀ v, Algebra F (Fvbar v)]
      [∀ v, IsScalarTower F (Place.Completion F v) (Fvbar v)]
      [∀ v, IsAlgClosure (Place.Completion F v) (Fvbar v)]
      (ι : ∀ v : Place F, Fbar →ₐ[F] Fvbar v)
      (c : ContCocycle2 (Fbar ≃ₐ[F] Fbar) (B.Points (Abar F Fbar))
        (galoisActionAbar F Fbar B)),
      Set.Finite {v : Place F |
        ¬ IsContCoboundary2 (Fvbar v ≃ₐ[Place.Completion F v] Fvbar v)
            (B.Points (Fvbar v)) (galoisActionLocal F B v (Fvbar v))
            (locCocycleFun F Fbar B v (Fvbar v) (ι v) c)} := by
  sorry

end OMA.S_mo_503853
