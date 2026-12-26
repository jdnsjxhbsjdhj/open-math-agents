import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.KrullDimension

/-!
# MathOverflow Question 456295

Title: Abstract definition of hypertoric varieties
Author: TheWildCat
Source: https://mathoverflow.net/questions/456295

Proudfoot (A survey of hypertoric geometry and topology, Section 1.4, Conjecture 1.4.2):
Any connected, symplectic, algebraic variety (of dimension `2d`) which is projective over its
affinization and admits an effective, Hamiltonian action of the algebraic torus `T^d` is
equivariantly isomorphic to a Zariski open subset of a hypertoric variety.
-/

namespace OMA.S_mo_456295

open AlgebraicGeometry CategoryTheory Limits Opposite
open scoped DirectSum

/-- The complex base scheme `Spec ℂ`. -/
noncomputable abbrev specC : Scheme := Spec (CommRingCat.of ℂ)

/-- An algebraic variety over `ℂ`: an integral, quasi-compact, separated scheme locally of finite
type over `Spec ℂ`. -/
def IsVarietyOverC (X : Scheme) (π : X ⟶ specC) : Prop :=
  IsIntegral X ∧ LocallyOfFiniteType π ∧ CompactSpace X ∧ IsSeparated π

/-- Standard projective `N`-space `ℙ^N_A = Proj A[x_0, ..., x_N]` over a commutative ring `A`. -/
noncomputable def projSpaceOver (A : CommRingCat) (N : ℕ) : Scheme :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) :=
    MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)

/-- The canonical projection `ℙ^N_A ⟶ Spec A`. -/
noncomputable def projSpaceToSpec (A : CommRingCat) (N : ℕ) :
    projSpaceOver A N ⟶ Spec A :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) :=
    MvPolynomial.gradedAlgebra
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap A (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A 0)))

/-- A scheme `X` is projective over its affinization `Spec Γ(X, 𝒪_X)` if the canonical affinization
morphism `X.toSpecΓ : X ⟶ Spec Γ(X, ⊤)` factors as a closed immersion into `ℙ^N_{Γ(X, ⊤)}`
followed by `ℙ^N_{Γ(X, ⊤)} ⟶ Spec Γ(X, ⊤)` for some `N : ℕ`. -/
def IsProjectiveOverAffinization (X : Scheme) : Prop :=
  ∃ (N : ℕ) (ι : X ⟶ projSpaceOver Γ(X, ⊤) N),
    IsClosedImmersion ι ∧ ι ≫ projSpaceToSpec Γ(X, ⊤) N = X.toSpecΓ

/-- The structure ring homomorphism `ℂ →+* Γ(X, U)` induced by `π : X ⟶ Spec ℂ`. -/
noncomputable def sectionRingHom {X : Scheme} (π : X ⟶ specC) (U : X.Opens) :
    ℂ →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ π.appTop ≫
    X.presheaf.map (homOfLE le_top).op).hom

/-- Canonical pairing `ω(D₁, D₂) ∈ A` of an algebraic `2`-form `ω ∈ ⋀[A]^2 Ω¹_{A/ℂ}` with two
`ℂ`-derivations `D₁, D₂`, sending `α ∧ β` to `⟨D₁, α⟩ ⟨D₂, β⟩ - ⟨D₁, β⟩ ⟨D₂, α⟩`. -/
noncomputable def evalTwoForm (A : Type*) [CommRing A] [Algebra ℂ A]
    (ω : ⋀[A]^2 Ω[A⁄ℂ]) (D₁ D₂ : Derivation ℂ A A) : A :=
  exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating (n := Fin 2) (R := A)).compLinearMap
      (LinearMap.pi ![D₁.liftKaehlerDifferential, D₂.liftKaehlerDifferential])) ω

/-- An algebraic `2`-form `ω ∈ ⋀[A]^2 Ω¹_{A/ℂ}` is closed if its exterior derivative `dω` vanishes
on all triples of `ℂ`-derivations. -/
def IsClosedTwoForm (A : Type*) [CommRing A] [Algebra ℂ A] (ω : ⋀[A]^2 Ω[A⁄ℂ]) : Prop :=
  ∀ D₁ D₂ D₃ : Derivation ℂ A A,
    D₁ (evalTwoForm A ω D₂ D₃) - D₂ (evalTwoForm A ω D₁ D₃) + D₃ (evalTwoForm A ω D₁ D₂) -
      evalTwoForm A ω ⁅D₁, D₂⁆ D₃ + evalTwoForm A ω ⁅D₁, D₃⁆ D₂ -
      evalTwoForm A ω ⁅D₂, D₃⁆ D₁ = 0

/-- An algebraic `2`-form `ω ∈ ⋀[A]^2 Ω¹_{A/ℂ}` is everywhere nondegenerate if contraction
`D ↦ ι_D ω` gives a bijection between `Der_ℂ(A, A)` and `Ω¹_{A/ℂ}`. -/
def IsNondegenerateTwoForm (A : Type*) [CommRing A] [Algebra ℂ A] (ω : ⋀[A]^2 Ω[A⁄ℂ]) : Prop :=
  ∀ α : Ω[A⁄ℂ], ∃! D : Derivation ℂ A A,
    ∀ E : Derivation ℂ A A, evalTwoForm A ω D E = E.liftKaehlerDifferential α

/-- Pullback of algebraic `2`-forms `⋀[A]^2 Ω¹_{A/ℂ} → ⋀[B]^2 Ω¹_{B/ℂ}` along a `ℂ`-algebra
homomorphism `φ : A →ₐ[ℂ] B`. -/
noncomputable def mapTwoForm {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (ω : ⋀[A]^2 Ω[A⁄ℂ]) : ⋀[B]^2 Ω[B⁄ℂ] :=
  letI : Algebra A B := φ.toRingHom.toAlgebra
  letI : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  letI : Module A Ω[B⁄ℂ] := RestrictScalars.module A B Ω[B⁄ℂ]
  letI : IsScalarTower A B Ω[B⁄ℂ] := RestrictScalars.isScalarTower A B Ω[B⁄ℂ]
  let W2 : Type _ := ⋀[B]^2 Ω[B⁄ℂ]
  letI : AddCommGroup W2 := inferInstanceAs (AddCommGroup (⋀[B]^2 Ω[B⁄ℂ]))
  letI : Module B W2 := inferInstanceAs (Module B (⋀[B]^2 Ω[B⁄ℂ]))
  letI : Module A W2 := RestrictScalars.module A B W2
  letI : IsScalarTower A B W2 := RestrictScalars.isScalarTower A B W2
  let m1 : Ω[A⁄ℂ] →ₗ[A] Ω[B⁄ℂ] :=
    { toFun := KaehlerDifferential.map ℂ ℂ A B
      map_add' := map_add _
      map_smul' := fun a η => (KaehlerDifferential.map ℂ ℂ A B).map_smulₛₗ a η }
  let ιB : Ω[B⁄ℂ] [⋀^Fin 2]→ₗ[B] W2 := exteriorPower.ιMulti B 2
  let alt : Ω[A⁄ℂ] [⋀^Fin 2]→ₗ[A] W2 :=
    { toFun := fun v => ιB (m1 ∘ v)
      map_update_add' := fun v i x y =>
        (congr_arg ιB (Function.comp_update m1 v i (x + y))).trans
          ((congr_arg (fun z => ιB (Function.update (m1 ∘ v) i z)) (m1.map_add x y)).trans
            ((ιB.map_update_add (m1 ∘ v) i (m1 x) (m1 y)).trans
              (congr_arg₂ Add.add
                (congr_arg ιB (Function.comp_update m1 v i x).symm)
                (congr_arg ιB (Function.comp_update m1 v i y).symm))))
      map_update_smul' := fun v i a x =>
        (congr_arg ιB (Function.comp_update m1 v i (a • x))).trans
          ((congr_arg (fun z => ιB (Function.update (m1 ∘ v) i z)) (m1.map_smul a x)).trans
            ((ιB.map_update_smul (m1 ∘ v) i (algebraMap A B a) (m1 x)).trans
              ((algebraMap_smul B a (ιB (Function.update (m1 ∘ v) i (m1 x)))).trans
                (congr_arg (a • ·) (congr_arg ιB (Function.comp_update m1 v i x).symm)))))
      map_eq_zero_of_eq' := fun v _ _ h hne =>
        ιB.map_eq_zero_of_eq (m1 ∘ v) (congr_arg m1 h) hne }
  (exteriorPower.alternatingMapLinearEquiv alt) ω

/-- The section type `⋀[Γ(X, U)]^2 Ω¹_{Γ(X, U)/ℂ}` of algebraic `2`-forms on an open `U ⊆ X`. -/
noncomputable def TwoFormOn {X : Scheme} (π : X ⟶ specC) (U : X.Opens) : Type _ :=
  letI : Algebra ℂ Γ(X, U) := (sectionRingHom π U).toAlgebra
  ⋀[Γ(X, U)]^2 Ω[Γ(X, U)⁄ℂ]

/-- Pullback of `2`-forms along a `ℂ`-scheme morphism `f : Y ⟶ X` mapping `V` into `U`. -/
noncomputable def pullbackTwoForm {X Y : Scheme} {πX : X ⟶ specC} {πY : Y ⟶ specC}
    (f : Y ⟶ X) (hf : f ≫ πX = πY) {U : X.Opens} {V : Y.Opens} (hVU : V ≤ f ⁻¹ᵁ U) :
    TwoFormOn πX U → TwoFormOn πY V :=
  letI : Algebra ℂ Γ(X, U) := (sectionRingHom πX U).toAlgebra
  letI : Algebra ℂ Γ(Y, V) := (sectionRingHom πY V).toAlgebra
  let rU : U ⟶ ⊤ := homOfLE le_top
  let rfU : f ⁻¹ᵁ U ⟶ ⊤ := homOfLE le_top
  let rV : V ⟶ ⊤ := homOfLE le_top
  let rVU : V ⟶ f ⁻¹ᵁ U := homOfLE hVU
  let htop : πX.appTop ≫ f.appTop = πY.appTop :=
    (Scheme.Hom.comp_appTop f πX).symm.trans (congr_arg Scheme.Hom.appTop hf)
  let hnat : X.presheaf.map rU.op ≫ f.app U = f.appTop ≫ Y.presheaf.map rfU.op :=
    (f.naturality rU.op).trans
      (congr_arg (fun k : f ⁻¹ᵁ U ⟶ f ⁻¹ᵁ ⊤ => f.appTop ≫ Y.presheaf.map k.op)
        (Subsingleton.elim _ rfU))
  let hmap : X.presheaf.map rU.op ≫ f.app U ≫ Y.presheaf.map rVU.op =
      f.appTop ≫ Y.presheaf.map rV.op :=
    (Category.assoc _ _ _).symm.trans
      ((congr_arg (· ≫ Y.presheaf.map rVU.op) hnat).trans
        ((Category.assoc _ _ _).trans
          (congr_arg (f.appTop ≫ ·)
            ((Y.presheaf.map_comp _ _).symm.trans
              (congr_arg (fun k : V ⟶ ⊤ => Y.presheaf.map k.op) (Subsingleton.elim _ rV))))))
  let φ : Γ(X, U) →ₐ[ℂ] Γ(Y, V) :=
    { toRingHom := (f.app U ≫ Y.presheaf.map rVU.op).hom
      commutes' := fun c =>
        ConcreteCategory.congr_hom
          (congr_arg ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ ·)
            ((Category.assoc πX.appTop _ _).trans
              ((congr_arg (πX.appTop ≫ ·) hmap).trans
                ((Category.assoc _ _ _).symm.trans
                  (congr_arg (· ≫ Y.presheaf.map rV.op) htop))))) c }
  mapTwoForm φ

/-- An algebraic symplectic structure on a smooth `ℂ`-variety `(X, π)`: a compatible global section
`ω` of `Ω²_{X/ℂ}` whose restriction to every affine open is closed and everywhere nondegenerate. -/
structure AlgebraicSymplecticForm (X : Scheme) (π : X ⟶ specC) where
  smooth : Smooth π
  form : ∀ (U : X.Opens), IsAffineOpen U → TwoFormOn π U
  map_res : ∀ {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U),
    pullbackTwoForm (𝟙 X) (Category.id_comp π) hVU (form U hU) = form V hV
  closed : ∀ (U : X.Opens) (hU : IsAffineOpen U),
    @IsClosedTwoForm Γ(X, U) _ (sectionRingHom π U).toAlgebra (form U hU)
  nondegenerate : ∀ (U : X.Opens) (hU : IsAffineOpen U),
    @IsNondegenerateTwoForm Γ(X, U) _ (sectionRingHom π U).toAlgebra (form U hU)

/-- The algebraic `d`-torus `T^d = Spec ℂ[ℤ^d]` over `ℂ`. -/
noncomputable def algTorus (d : ℕ) : Scheme :=
  Spec (CommRingCat.of (AddMonoidAlgebra ℂ (Fin d → ℤ)))

/-- Structure morphism `T^d ⟶ Spec ℂ`. -/
noncomputable def algTorusProj (d : ℕ) : algTorus d ⟶ specC :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ (Fin d → ℤ))))

/-- Ring homomorphism `ℂ[ℤ^d] →+* B` classifying a `d`-tuple of units `u : Fin d → Bˣ`. -/
noncomputable def torusEvalHom {d : ℕ} {B : Type*} [CommRing B] (cHom : ℂ →+* B)
    (u : Fin d → Bˣ) : AddMonoidAlgebra ℂ (Fin d → ℤ) →+* B :=
  AddMonoidAlgebra.liftNCRingHom cHom
    { toFun := fun m => ∏ i : Fin d, ((u i) ^ (Multiplicative.toAdd m i) : Bˣ)
      map_one' := Finset.prod_eq_one fun i _ => congr_arg Units.val (zpow_zero (u i))
      map_mul' := fun m₁ m₂ =>
        (Finset.prod_congr rfl fun i _ =>
          congr_arg Units.val
            (zpow_add (u i) (Multiplicative.toAdd m₁ i) (Multiplicative.toAdd m₂ i))).trans
          Finset.prod_mul_distrib }
    (fun _ _ => Commute.all _ _)

/-- The `ℂ`-scheme morphism `S ⟶ T^d` corresponding to a `d`-tuple of global units on `S`. -/
noncomputable def torusTupleHom {d : ℕ} {S : Scheme} (πS : S ⟶ specC)
    (u : Fin d → Γ(S, ⊤)ˣ) : S ⟶ algTorus d :=
  S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (torusEvalHom (sectionRingHom πS ⊤) u))

/-- Action of a `T^d`-valued point `u : Fin d → Γ(S, ⊤)ˣ` on an `X`-valued point `x : S ⟶ X`. -/
noncomputable def torusTupleLift {d : ℕ} {X S : Scheme} {π : X ⟶ specC}
    (πS : S ⟶ specC) (u : Fin d → Γ(S, ⊤)ˣ) (x : S ⟶ X) (hx : x ≫ π = πS) :
    S ⟶ pullback (algTorusProj d) π :=
  let mHom : Multiplicative (Fin d → ℤ) →* Γ(S, ⊤) :=
    { toFun := fun m => ∏ i : Fin d, ((u i) ^ (Multiplicative.toAdd m i) : Γ(S, ⊤)ˣ)
      map_one' := Finset.prod_eq_one fun i _ => congr_arg Units.val (zpow_zero (u i))
      map_mul' := fun m₁ m₂ =>
        (Finset.prod_congr rfl fun i _ =>
          congr_arg Units.val
            (zpow_add (u i) (Multiplicative.toAdd m₁ i) (Multiplicative.toAdd m₂ i))).trans
          Finset.prod_mul_distrib }
  let hcomp : (torusEvalHom (sectionRingHom πS ⊤) u).comp
      (algebraMap ℂ (AddMonoidAlgebra ℂ (Fin d → ℤ))) = sectionRingHom πS ⊤ :=
    RingHom.ext fun c =>
      (AddMonoidAlgebra.liftNCRingHom_single (sectionRingHom πS ⊤) mHom
        (fun _ _ => Commute.all _ _) (0 : Fin d → ℤ) c).trans
        ((congr_arg (sectionRingHom πS ⊤ c * ·) mHom.map_one).trans (mul_one _))
  let htopId : S.presheaf.map (homOfLE (le_top : (⊤ : S.Opens) ≤ ⊤)).op = 𝟙 Γ(S, ⊤) :=
    (congr_arg S.presheaf.map (congr_arg Quiver.Hom.op (Subsingleton.elim _ (𝟙 ⊤)))).trans
      (S.presheaf.map_id (op ⊤))
  let hsec : sectionRingHom πS ⊤ =
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ πS.appTop).hom :=
    congr_arg CommRingCat.Hom.hom
      ((congr_arg ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ πS.appTop ≫ ·) htopId).trans
        ((Category.assoc _ _ _).symm.trans (Category.comp_id _)))
  let hhom : CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ (Fin d → ℤ))) ≫
      CommRingCat.ofHom (torusEvalHom (sectionRingHom πS ⊤) u) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ πS.appTop :=
    (CommRingCat.ofHom_comp _ _).symm.trans
      (congr_arg CommRingCat.ofHom (hcomp.trans hsec))
  let hspecId : specC.toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv = 𝟙 specC :=
    ΓSpec.adjunction.right_triangle_components (Opposite.op (CommRingCat.of ℂ))
  let hover : torusTupleHom πS u ≫ algTorusProj d = πS :=
    (Category.assoc _ _ _).trans
      ((congr_arg (S.toSpecΓ ≫ ·)
        ((Spec.map_comp _ _).symm.trans
          ((congr_arg Spec.map hhom).trans (Spec.map_comp _ _)))).trans
        ((Category.assoc _ _ _).symm.trans
          ((congr_arg (· ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv)
            (Scheme.toSpecΓ_naturality πS).symm).trans
            ((Category.assoc _ _ _).trans
              ((congr_arg (πS ≫ ·) hspecId).trans (Category.comp_id πS))))))
  pullback.lift (torusTupleHom πS u) x (hover.trans hx.symm)

/-- Action of a `T^d`-valued point `u : Fin d → Γ(S, ⊤)ˣ` on an `X`-valued point `x : S ⟶ X`. -/
noncomputable def applyTorusAct {d : ℕ} {X S : Scheme} {π : X ⟶ specC}
    (act : pullback (algTorusProj d) π ⟶ X) (πS : S ⟶ specC)
    (u : Fin d → Γ(S, ⊤)ˣ) (x : S ⟶ X) (hx : x ≫ π = πS) : S ⟶ X :=
  torusTupleLift πS u x hx ≫ act

/-- Helper returning both `applyTorusAct` and its projection compatibility over `Spec ℂ`. -/
noncomputable def applyTorusActOver {d : ℕ} {X S : Scheme} {π : X ⟶ specC}
    (act : pullback (algTorusProj d) π ⟶ X)
    (over : act ≫ π = pullback.snd (algTorusProj d) π ≫ π)
    (πS : S ⟶ specC) (u : Fin d → Γ(S, ⊤)ˣ) (x : S ⟶ X) (hx : x ≫ π = πS) :
    { y : S ⟶ X // y ≫ π = πS } :=
  ⟨applyTorusAct act πS u x hx,
    (Category.assoc (torusTupleLift πS u x hx) act π).trans
      ((congr_arg (torusTupleLift πS u x hx ≫ ·) over).trans
        ((Category.assoc (torusTupleLift πS u x hx) _ π).symm.trans
          ((congr_arg (· ≫ π) (pullback.lift_snd _ x _)).trans hx)))⟩

/-- An algebraic action of the torus `T^d` on a `ℂ`-scheme `(X, π)`: a `ℂ`-scheme morphism
`act : T^d ×_{Spec ℂ} X ⟶ X` satisfying the unit and associativity laws on all `S`-points. -/
structure AlgTorusAction (d : ℕ) (X : Scheme) (π : X ⟶ specC) where
  act : pullback (algTorusProj d) π ⟶ X
  over : act ≫ π = pullback.snd (algTorusProj d) π ≫ π
  one_act : ∀ {S : Scheme} (πS : S ⟶ specC) (x : S ⟶ X) (hx : x ≫ π = πS),
    applyTorusAct act πS 1 x hx = x
  mul_act : ∀ {S : Scheme} (πS : S ⟶ specC) (u v : Fin d → Γ(S, ⊤)ˣ)
      (x : S ⟶ X) (hx : x ≫ π = πS),
    applyTorusAct act πS u (applyTorusAct act πS v x hx)
      (applyTorusActOver act over πS v x hx).2 =
      applyTorusAct act πS (u * v) x hx

/-- The `ℂ`-scheme endomorphism of `X` given by the action of `t : Fin d → ℂˣ`. -/
noncomputable def AlgTorusAction.actBy {d : ℕ} {X : Scheme} {π : X ⟶ specC}
    (act : AlgTorusAction d X π) (t : Fin d → ℂˣ) : X ⟶ X :=
  applyTorusAct act.act π
    (fun i => Units.map (sectionRingHom π ⊤).toMonoidHom (t i)) (𝟙 X) (Category.id_comp π)

/-- An algebraic `T^d`-action is effective if only `1 ∈ T^d(ℂ)` acts as the identity on `X`. -/
def AlgTorusAction.IsEffective {d : ℕ} {X : Scheme} {π : X ⟶ specC}
    (act : AlgTorusAction d X π) : Prop :=
  ∀ t : Fin d → ℂˣ, act.actBy t = 𝟙 X → t = 1

/-- The `i`-th infinitesimal `1`-parameter unit `(1 + δ_{ij} ε)_j` over `DualNumber A`. -/
noncomputable def dualBasisUnits {d : ℕ} (A : Type*) [CommRing A] (i : Fin d) :
    Fin d → (DualNumber A)ˣ :=
  fun j =>
    if j = i then
      { val := 1 + DualNumber.eps
        inv := 1 - DualNumber.eps
        val_inv := (mul_sub (1 + DualNumber.eps) (1 : DualNumber A) DualNumber.eps).trans
          ((congr_arg₂ Sub.sub (mul_one _)
            ((add_mul (1 : DualNumber A) DualNumber.eps DualNumber.eps).trans
              ((congr_arg₂ Add.add (one_mul _) DualNumber.eps_mul_eps).trans (add_zero _)))).trans
            (add_sub_cancel_right 1 DualNumber.eps))
        inv_val := (sub_mul (1 : DualNumber A) DualNumber.eps (1 + DualNumber.eps)).trans
          ((congr_arg₂ Sub.sub (one_mul _)
            ((mul_add DualNumber.eps (1 : DualNumber A) DualNumber.eps).trans
              ((congr_arg₂ Add.add (mul_one _) DualNumber.eps_mul_eps).trans (add_zero _)))).trans
            (add_sub_cancel_right 1 DualNumber.eps)) }
    else 1

/-- A `ℂ`-linear derivation `D : Γ(X, U) → Γ(X, U)` is the `i`-th fundamental vector field of
`act` on `U` if the dual-number action of `1 + ε e_i` pulls `f ∈ Γ(X, U)` back to `f + ε D(f)`. -/
def IsFundamentalDeriv {d : ℕ} {X : Scheme} {π : X ⟶ specC}
    (act : AlgTorusAction d X π) (i : Fin d) (U : X.Opens) (hU : IsAffineOpen U)
    (D : Γ(X, U) → Γ(X, U)) : Prop :=
  let S : Scheme := Spec (CommRingCat.of (DualNumber Γ(X, U)))
  let pU : S ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (DualNumber Γ(X, U)))) ≫ hU.fromSpec
  let eTop : (DualNumber Γ(X, U))ˣ →* Γ(S, ⊤)ˣ :=
    Units.map (Scheme.ΓSpecIso (CommRingCat.of (DualNumber Γ(X, U)))).inv.hom.toMonoidHom
  let actInf : S ⟶ X :=
    applyTorusAct act.act (pU ≫ π) (fun j => eTop (dualBasisUnits Γ(X, U) i j)) pU rfl
  ∃ hU : ⊤ ≤ actInf ⁻¹ᵁ U,
    ∀ f : Γ(X, U),
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber Γ(X, U)))).hom.hom
        ((actInf.app U ≫ S.presheaf.map (homOfLE hU).op).hom f) =
        algebraMap Γ(X, U) (DualNumber Γ(X, U)) f +
          algebraMap Γ(X, U) (DualNumber Γ(X, U)) (D f) * DualNumber.eps

/-- An algebraic `T^d`-action on `(X, π, ω)` is Hamiltonian if it preserves `ω` and admits a
`T^d`-invariant algebraic moment map `μ : X ⟶ (𝔱^d)* ≅ 𝔸^d_ℂ` satisfying `ι_{(e_i)_X} ω = dμ_i`. -/
def IsHamiltonianAction {d : ℕ} {X : Scheme} {π : X ⟶ specC}
    (ω : AlgebraicSymplecticForm X π) (act : AlgTorusAction d X π) : Prop :=
  (∀ (t : Fin d → ℂˣ) (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
      (hVU : V ≤ act.actBy t ⁻¹ᵁ U),
    pullbackTwoForm (act.actBy t)
      (applyTorusActOver act.act act.over π
        (fun i => Units.map (sectionRingHom π ⊤).toMonoidHom (t i)) (𝟙 X) (Category.id_comp π)).2
      hVU (ω.form U hU) = ω.form V hV) ∧
  ∃ μ : Fin d → Γ(X, ⊤),
    (∀ (t : Fin d → ℂˣ) (i : Fin d), (act.actBy t).appTop (μ i) = μ i) ∧
    ∀ (i : Fin d) (U : X.Opens) (hU : IsAffineOpen U),
      letI : Algebra ℂ Γ(X, U) := (sectionRingHom π U).toAlgebra
      ∃ D : Derivation ℂ Γ(X, U) Γ(X, U),
        IsFundamentalDeriv act i U hU D ∧
        ∀ E : Derivation ℂ Γ(X, U) Γ(X, U),
          evalTwoForm Γ(X, U) (ω.form U hU) D E =
            E (X.presheaf.map (homOfLE le_top).op (μ i))

/-- The linear map `𝔱^n = ℂ^n →ₗ[ℂ] ℂ^d = 𝔱^d` sending `ε_i` to `a_i`. -/
noncomputable def weightLinearMap {n d : ℕ} (a : Fin n → Fin d → ℤ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin d → ℂ) where
  toFun v j := ∑ i : Fin n, v i * (a i j : ℂ)
  map_add' u v := funext fun j =>
    (Finset.sum_congr rfl fun i _ => add_mul (u i) (v i) (a i j : ℂ)).trans
      Finset.sum_add_distrib
  map_smul' c v := funext fun j =>
    (Finset.sum_congr rfl fun i _ => mul_assoc c (v i) (a i j : ℂ)).trans
      (Finset.mul_sum Finset.univ (fun i => v i * (a i j : ℂ)) c).symm

/-- The quotient homomorphism of algebraic tori `T^n = (ℂˣ)^n →* (ℂˣ)^d = T^d`. -/
def torusQuotHom {n d : ℕ} (a : Fin n → Fin d → ℤ) : (Fin n → ℂˣ) →* (Fin d → ℂˣ) where
  toFun g j := ∏ i : Fin n, (g i) ^ (a i j)
  map_one' := funext fun _ => Finset.prod_eq_one fun _ _ => one_zpow _
  map_mul' g₁ g₂ := funext fun j =>
    (Finset.prod_congr rfl fun i _ => mul_zpow (g₁ i) (g₂ i) (a i j)).trans
      Finset.prod_mul_distrib

/-- Defining data `(n, {a_1, ..., a_n}, α, λ)` of a `2d`-dimensional hypertoric variety
(Proudfoot Section 1.2): nonzero integer vectors `a_1, ..., a_n ∈ ℤ^d` spanning `ℂ^d`, an
algebraic multiplicative character `α` of `T^k = ker(T^n → T^d)` (lifted to `r ∈ ℤ^n`), and a
level `λ ∈ (𝔱^k)*` where `𝔱^k = ker(ℂ^n → ℂ^d)`. -/
structure HypertoricData (d : ℕ) where
  n : ℕ
  a : Fin n → Fin d → ℤ
  a_ne_zero : ∀ i : Fin n, a i ≠ 0
  weight_surj : Function.Surjective (weightLinearMap a)
  r : Fin n → ℤ
  lam : LinearMap.ker (weightLinearMap a) →ₗ[ℂ] ℂ

/-- Defining ideal of the moment map level set `μ⁻¹(λ) ⊆ T^* ℂ^n`, generated by
`(∑_i ξ_i z_i w_i) - λ(ξ)` for `ξ ∈ 𝔱^k`. -/
noncomputable def momentIdeal {d : ℕ} (D : HypertoricData d) :
    Ideal (MvPolynomial (Fin D.n ⊕ Fin D.n) ℂ) :=
  Ideal.span (Set.range fun ξ : LinearMap.ker (weightLinearMap D.a) =>
    (∑ i : Fin D.n,
      MvPolynomial.C (ξ.1 i) * MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)) -
    MvPolynomial.C (D.lam ξ))

/-- Coordinate ring `Fun(μ⁻¹(λ)) = ℂ[z, w] / I_λ` of `μ⁻¹(λ)`. -/
noncomputable abbrev MomentFiberRing {d : ℕ} (D : HypertoricData d) : Type :=
  MvPolynomial (Fin D.n ⊕ Fin D.n) ℂ ⧸ momentIdeal D

/-- Diagonal action `ν(g)^*` of `g ∈ T^n = (ℂˣ)^n` on `ℂ[z, w]`, scaling `z_i` by `g_i` and `w_i`
by `g_i⁻¹`. -/
noncomputable def nuPolyAlgHom {n : ℕ} (g : Fin n → ℂˣ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  MvPolynomial.aeval (Sum.elim
    (fun i => MvPolynomial.C ((g i : ℂˣ) : ℂ) * MvPolynomial.X (Sum.inl i))
    (fun i => MvPolynomial.C (((g i)⁻¹ : ℂˣ) : ℂ) * MvPolynomial.X (Sum.inr i)))

/-- Induced ring endomorphism `ν(g)^*` of `Fun(μ⁻¹(λ))` for `g ∈ T^n`. -/
noncomputable def nuFiberRingHom {d : ℕ} (D : HypertoricData d) (g : Fin D.n → ℂˣ) :
    MomentFiberRing D →+* MomentFiberRing D :=
  let phi : MvPolynomial (Fin D.n ⊕ Fin D.n) ℂ →+* MomentFiberRing D :=
    (Ideal.Quotient.mk (momentIdeal D)).comp (nuPolyAlgHom g).toRingHom
  let hle : momentIdeal D ≤ RingHom.ker phi :=
    Ideal.span_le.mpr fun _ hξ =>
      Exists.elim hξ fun ξ h =>
        let hfix (i : Fin D.n) :
            nuPolyAlgHom g
              (MvPolynomial.C (ξ.1 i) * MvPolynomial.X (Sum.inl i) *
                MvPolynomial.X (Sum.inr i)) =
            MvPolynomial.C (ξ.1 i) * MvPolynomial.X (Sum.inl i) *
              MvPolynomial.X (Sum.inr i) :=
          let c := MvPolynomial.C (ξ.1 i)
          let u := MvPolynomial.C ((g i : ℂˣ) : ℂ)
          let v := MvPolynomial.C (((g i)⁻¹ : ℂˣ) : ℂ)
          let z : MvPolynomial (Fin D.n ⊕ Fin D.n) ℂ := MvPolynomial.X (Sum.inl i)
          let w : MvPolynomial (Fin D.n ⊕ Fin D.n) ℂ := MvPolynomial.X (Sum.inr i)
          let huv : u * v = 1 :=
            MvPolynomial.C_mul.symm.trans
              ((congr_arg MvPolynomial.C (Units.mul_inv (g i))).trans MvPolynomial.C_1)
          (((nuPolyAlgHom g).map_mul _ _).trans
            (congr_arg₂ Mul.mul
              (((nuPolyAlgHom g).map_mul _ _).trans
                (congr_arg₂ Mul.mul (MvPolynomial.aeval_C _ (ξ.1 i))
                  (MvPolynomial.aeval_X _ (Sum.inl i))))
              (MvPolynomial.aeval_X _ (Sum.inr i)))).trans
            ((mul_assoc c (u * z) (v * w)).trans
              ((congr_arg (c * ·)
                ((mul_mul_mul_comm u z v w).trans
                  ((congr_arg (· * (z * w)) huv).trans (one_mul _)))).trans
                (mul_assoc c z w).symm))
        (congr_arg phi h.symm).trans
          ((congr_arg (Ideal.Quotient.mk (momentIdeal D))
            (((nuPolyAlgHom g).map_sub _ _).trans
              (congr_arg₂ Sub.sub
                ((map_sum (nuPolyAlgHom g) _ Finset.univ).trans
                  (Finset.sum_congr rfl fun i _ => hfix i))
                (MvPolynomial.aeval_C _ (D.lam ξ))))).trans
            (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨ξ, rfl⟩)))
  Ideal.Quotient.lift (momentIdeal D) phi fun _ hp => hle hp

/-- The multiplicative character `α(g) = ∏_i g_i^{r_i}` evaluated at `g ∈ T^n`. -/
def alphaChar {d : ℕ} (D : HypertoricData d) (g : Fin D.n → ℂˣ) : ℂ :=
  ((∏ i : Fin D.n, (g i) ^ (D.r i) : ℂˣ) : ℂ)

/-- Predicate that `f ∈ Fun(μ⁻¹(λ))` is an `α^m`-semi-invariant for `T^k = ker(T^n → T^d)`. -/
def IsSemiInvariant {d : ℕ} (D : HypertoricData d) (m : ℕ) (f : MomentFiberRing D) : Prop :=
  ∀ g : Fin D.n → ℂˣ, torusQuotHom D.a g = 1 →
    nuFiberRingHom D g f = algebraMap ℂ (MomentFiberRing D) (alphaChar D g ^ m) * f

/-- The GIT graded subring `⨁_{m ≥ 0} Fun(μ⁻¹(λ))^{T^k, α^m}` inside `Fun(μ⁻¹(λ))[T]`
(Proudfoot Section 1.1, Equation (1.1)). -/
noncomputable def hypertoricSubring {d : ℕ} (D : HypertoricData d) :
    Subring (Polynomial (MomentFiberRing D)) where
  carrier := { p | ∀ m : ℕ, IsSemiInvariant D m (p.coeff m) }
  zero_mem' m g _ :=
    (congr_arg (nuFiberRingHom D g) (Polynomial.coeff_zero m)).trans
      ((map_zero _).trans
        ((congr_arg _ (Polynomial.coeff_zero m)).trans (mul_zero _)).symm)
  one_mem' m g _ :=
    Decidable.byCases
      (fun hm : m = 0 =>
        hm ▸ (congr_arg (nuFiberRingHom D g) Polynomial.coeff_one_zero).trans
          ((map_one _).trans
            ((congr_arg₂ Mul.mul
              ((congr_arg (algebraMap ℂ _) (pow_zero _)).trans (map_one _))
              Polynomial.coeff_one_zero).trans (mul_one 1)).symm))
      (fun hm : m ≠ 0 =>
        let hc : (1 : Polynomial (MomentFiberRing D)).coeff m = 0 :=
          Polynomial.coeff_one.trans (if_neg hm)
        (congr_arg (nuFiberRingHom D g) hc).trans
          ((map_zero _).trans ((congr_arg _ hc).trans (mul_zero _)).symm))
  add_mem' {p q} hp hq m g hg :=
    (congr_arg (nuFiberRingHom D g) (Polynomial.coeff_add p q m)).trans
      ((map_add _ _ _).trans
        ((congr_arg₂ Add.add (hp m g hg) (hq m g hg)).trans
          ((mul_add _ _ _).symm.trans
            (congr_arg _ (Polynomial.coeff_add p q m).symm))))
  neg_mem' {p} hp m g hg :=
    let c := algebraMap ℂ (MomentFiberRing D) (alphaChar D g ^ m)
    (congr_arg (nuFiberRingHom D g) (Polynomial.coeff_neg p m)).trans
      ((map_neg (nuFiberRingHom D g) (p.coeff m)).trans
        ((congr_arg Neg.neg (hp m g hg)).trans
          ((mul_neg c (p.coeff m)).symm.trans
            (congr_arg (c * ·) (Polynomial.coeff_neg p m).symm))))
  mul_mem' {p q} hp hq m g hg :=
    (congr_arg (nuFiberRingHom D g) (Polynomial.coeff_mul p q m)).trans
      ((map_sum (nuFiberRingHom D g) _ _).trans
        ((Finset.sum_congr rfl fun (ij : ℕ × ℕ) hij =>
          let hsum : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
          (map_mul _ _ _).trans
            ((congr_arg₂ Mul.mul (hp ij.1 g hg) (hq ij.2 g hg)).trans
              ((mul_mul_mul_comm _ _ _ _).trans
                (congr_arg (· * (p.coeff ij.1 * q.coeff ij.2))
                  ((map_mul (algebraMap ℂ (MomentFiberRing D)) _ _).symm.trans
                    (congr_arg (algebraMap ℂ _)
                      ((pow_add (alphaChar D g) ij.1 ij.2).symm.trans
                        (congr_arg _ hsum)))))))).trans
          ((Finset.mul_sum _ _ _).symm.trans
            (congr_arg _ (Polynomial.coeff_mul p q m).symm))))

/-- The `m`-th homogeneous component `Fun(μ⁻¹(λ))^{T^k, α^m}` of `hypertoricSubring D`. -/
noncomputable def hypertoricPiece {d : ℕ} (D : HypertoricData d) (m : ℕ) :
    AddSubgroup (hypertoricSubring D) where
  carrier := { p | p.1 = Polynomial.monomial m (p.1.coeff m) }
  zero_mem' := ((congr_arg (Polynomial.monomial m) (Polynomial.coeff_zero m)).trans
    (Polynomial.monomial_zero_right m)).symm
  add_mem' {p q} hp hq :=
    (congr_arg₂ Add.add hp hq).trans
      ((map_add (Polynomial.monomial m) _ _).symm.trans
        (congr_arg (Polynomial.monomial m) (Polynomial.coeff_add p.1 q.1 m).symm))
  neg_mem' {p} hp :=
    (congr_arg Neg.neg hp).trans
      ((Polynomial.monomial_neg m _).symm.trans
        (congr_arg (Polynomial.monomial m) (Polynomial.coeff_neg p.1 m).symm))

/-- Extraction of the `m`-th homogeneous component of `p ∈ hypertoricSubring D`. -/
noncomputable def hypertoricTerm {d : ℕ} (D : HypertoricData d)
    (p : hypertoricSubring D) (m : ℕ) : hypertoricPiece D m :=
  ⟨⟨Polynomial.monomial m (p.1.coeff m), fun k =>
    Decidable.byCases
      (fun hk : m = k =>
        let hsame : (Polynomial.monomial m (p.1.coeff m)).coeff m = p.1.coeff m :=
          Polynomial.coeff_monomial_same m (p.1.coeff m)
        let hp2 : ∀ j, IsSemiInvariant D j (p.1.coeff j) := p.2
        hk ▸ hsame.symm ▸ hp2 m)
      (fun hk : m ≠ k =>
        let h0 : (Polynomial.monomial m (p.1.coeff m)).coeff k = 0 :=
          Polynomial.coeff_monomial_of_ne (p.1.coeff m) hk.symm
        fun g _ =>
          (congr_arg (nuFiberRingHom D g) h0).trans
            ((map_zero _).trans ((congr_arg _ h0).trans (mul_zero _)).symm))⟩,
    congr_arg (Polynomial.monomial m) (Polynomial.coeff_monomial_same m (p.1.coeff m)).symm⟩

/-- The `ℕ`-grading on `⨁_{m ≥ 0} Fun(μ⁻¹(λ))^{T^k, α^m}`. -/
noncomputable instance hypertoricGradedRing {d : ℕ} (D : HypertoricData d) :
    GradedRing (hypertoricPiece D) where
  one_mem := (congr_arg (Polynomial.monomial 0) Polynomial.coeff_one_zero).symm
  mul_mem {i j p q} hp hq :=
    let hmul : (p * q).1 = Polynomial.monomial (i + j) (p.1.coeff i * q.1.coeff j) :=
      (congr_arg₂ Mul.mul hp hq).trans (Polynomial.monomial_mul_monomial i j _ _)
    hmul.trans
      (congr_arg (Polynomial.monomial (i + j))
        ((congr_arg (fun s => Polynomial.coeff s (i + j)) hmul).trans
          (Polynomial.coeff_monomial_same (i + j) _)).symm)
  decompose' p :=
    ∑ m ∈ p.1.support, DirectSum.of (fun k => hypertoricPiece D k) m (hypertoricTerm D p m)
  left_inv p :=
    Subtype.ext
      ((congr_arg Subtype.val
        (map_sum (DirectSum.coeAddMonoidHom (hypertoricPiece D)) _ p.1.support)).trans
        ((AddSubmonoidClass.coe_finsetSum _ _).trans
          ((Finset.sum_congr rfl fun i _ =>
            congr_arg Subtype.val
              (DirectSum.coeAddMonoidHom_of (hypertoricPiece D) i (hypertoricTerm D p i))).trans
            (Polynomial.as_sum_support p.1).symm)))
  right_inv x :=
    let f : hypertoricSubring D →+ DirectSum ℕ (fun k => hypertoricPiece D k) :=
      { toFun := fun p =>
          ∑ m ∈ p.1.support, DirectSum.of (fun k => hypertoricPiece D k) m (hypertoricTerm D p m)
        map_zero' := (congr_arg (Finset.sum · _) Polynomial.support_zero).trans Finset.sum_empty
        map_add' := fun p q =>
          let hzero (r : hypertoricSubring D) (m : ℕ) (hm : m ∉ r.1.support) :
              DirectSum.of (fun k => hypertoricPiece D k) m (hypertoricTerm D r m) = 0 :=
            (congr_arg (DirectSum.of (fun k => hypertoricPiece D k) m)
              (Subtype.ext (Subtype.ext
                ((congr_arg (Polynomial.monomial m) (Polynomial.notMem_support_iff.mp hm)).trans
                  (Polynomial.monomial_zero_right m))))).trans (map_zero _)
          (Finset.sum_subset Polynomial.support_add fun m _ => hzero (p + q) m).trans
            ((Finset.sum_congr rfl fun m _ =>
              (congr_arg (DirectSum.of (fun k => hypertoricPiece D k) m)
                (Subtype.ext (Subtype.ext
                  ((congr_arg (Polynomial.monomial m) (Polynomial.coeff_add p.1 q.1 m)).trans
                    (map_add (Polynomial.monomial m) _ _))))).trans
                (map_add (DirectSum.of (fun k => hypertoricPiece D k) m) _ _)).trans
              (Finset.sum_add_distrib.trans
                (congr_arg₂ Add.add
                  (Finset.sum_subset Finset.subset_union_left fun m _ => hzero p m).symm
                  (Finset.sum_subset Finset.subset_union_right fun m _ => hzero q m).symm))) }
    show f (DirectSum.coeAddMonoidHom (hypertoricPiece D) x) = x from
    DirectSum.induction_on x
      ((congr_arg f (map_zero _)).trans f.map_zero)
      (fun m y =>
        let hy : y.1.1 = Polynomial.monomial m (y.1.1.coeff m) := y.2
        letI : Decidable (y.1.1.coeff m = 0) := Classical.propDecidable _
        Decidable.byCases
          (fun h0 : y.1.1.coeff m = 0 =>
            let hys : y = 0 := Subtype.ext (Subtype.ext
              (hy.trans ((congr_arg (Polynomial.monomial m) h0).trans
                (Polynomial.monomial_zero_right m))))
            (congr_arg (fun z : hypertoricPiece D m =>
              f (DirectSum.coeAddMonoidHom (hypertoricPiece D)
                (DirectSum.of (fun k => hypertoricPiece D k) m z))) hys).trans
              ((congr_arg (fun z => f (DirectSum.coeAddMonoidHom (hypertoricPiece D) z))
                (map_zero _)).trans
                ((congr_arg f (map_zero _)).trans
                  (f.map_zero.trans
                    ((map_zero (DirectSum.of (fun k => hypertoricPiece D k) m)).symm.trans
                      (congr_arg _ hys.symm))))))
          (fun h0 : y.1.1.coeff m ≠ 0 =>
            let hsupp : y.1.1.support = {m} :=
              (congr_arg Polynomial.support hy).trans (Polynomial.support_monomial m h0)
            (congr_arg f (DirectSum.coeAddMonoidHom_of (hypertoricPiece D) m y)).trans
              ((congr_arg (fun s => ∑ k ∈ s,
                DirectSum.of (fun j => hypertoricPiece D j) k (hypertoricTerm D y.1 k)) hsupp).trans
              ((Finset.sum_singleton _ m).trans
                (congr_arg (DirectSum.of (fun j => hypertoricPiece D j) m)
                  (Subtype.ext (Subtype.ext hy.symm)))))))
      (fun x₁ x₂ hx₁ hx₂ =>
        (congr_arg f (map_add (DirectSum.coeAddMonoidHom (hypertoricPiece D)) x₁ x₂)).trans
          ((f.map_add _ _).trans (congr_arg₂ Add.add hx₁ hx₂)))

/-- The hypertoric variety `𝔐_{α, λ} = Proj ⨁_{m ≥ 0} Fun(μ⁻¹(λ))^{T^k, α^m}`
(Proudfoot Sections 1.1–1.2, Equation (1.1)). -/
noncomputable def hypertoricScheme {d : ℕ} (D : HypertoricData d) : Scheme :=
  Proj (hypertoricPiece D)

/-- The canonical `ℂ`-structure homomorphism `ℂ →+* hypertoricPiece D 0`. -/
noncomputable def hypertoricBaseHom {d : ℕ} (D : HypertoricData d) :
    ℂ →+* hypertoricPiece D 0 where
  toFun c :=
    let fc : MomentFiberRing D := algebraMap ℂ (MomentFiberRing D) c
    ⟨⟨Polynomial.C fc,
      show ∀ m : ℕ, IsSemiInvariant D m ((Polynomial.C fc).coeff m) from fun m g _ =>
      Decidable.byCases
        (fun hm : m = 0 =>
          let h0 : (Polynomial.C fc).coeff 0 = fc := Polynomial.coeff_C_zero
          let hfix : nuFiberRingHom D g fc = fc :=
            congr_arg (Ideal.Quotient.mk (momentIdeal D)) (MvPolynomial.aeval_C _ c)
          let h1 : algebraMap ℂ (MomentFiberRing D) (alphaChar D g ^ 0) = 1 :=
            (congr_arg (algebraMap ℂ (MomentFiberRing D)) (pow_zero _)).trans (map_one _)
          hm ▸ (congr_arg (nuFiberRingHom D g) h0).trans
            (hfix.trans ((congr_arg₂ Mul.mul h1 h0).trans (one_mul fc)).symm))
        (fun hm : m ≠ 0 =>
          let hc : (Polynomial.C fc).coeff m = 0 := Polynomial.coeff_C_of_ne_zero hm
          (congr_arg (nuFiberRingHom D g) hc).trans
            ((map_zero _).trans ((congr_arg _ hc).trans (mul_zero _)).symm))⟩,
      Polynomial.monomial_zero_left.symm.trans
        (congr_arg (Polynomial.monomial 0) Polynomial.coeff_C_zero.symm)⟩
  map_zero' := Subtype.ext (Subtype.ext
    ((congr_arg Polynomial.C (map_zero _)).trans Polynomial.C_0))
  map_one' := Subtype.ext (Subtype.ext
    ((congr_arg Polynomial.C (map_one _)).trans Polynomial.C_1))
  map_add' a b := Subtype.ext (Subtype.ext
    ((congr_arg Polynomial.C (map_add _ a b)).trans Polynomial.C_add))
  map_mul' a b := Subtype.ext (Subtype.ext
    ((congr_arg Polynomial.C (map_mul _ a b)).trans Polynomial.C_mul))

/-- Structure morphism `𝔐_{α, λ} ⟶ Spec ℂ` factoring through `𝔐_{0, λ}`. -/
noncomputable def hypertoricProj {d : ℕ} (D : HypertoricData d) :
    hypertoricScheme D ⟶ specC :=
  Proj.toSpecZero (hypertoricPiece D) ≫
    Spec.map (CommRingCat.ofHom (hypertoricBaseHom D))

/-- Graded endomorphism of `hypertoricSubring D` induced by `τ ∈ T^n`. -/
noncomputable def nuGradedHom {d : ℕ} (D : HypertoricData d) (τ : Fin D.n → ℂˣ) :
    hypertoricPiece D →+*ᵍ hypertoricPiece D where
  toFun p :=
    ⟨p.1.map (nuFiberRingHom D τ), fun m g hg =>
      let hmul (g₁ g₂ : Fin D.n → ℂˣ) :
          (nuFiberRingHom D g₁).comp (nuFiberRingHom D g₂) = nuFiberRingHom D (g₁ * g₂) :=
        let hpoly : (nuPolyAlgHom g₁).comp (nuPolyAlgHom g₂) = nuPolyAlgHom (g₁ * g₂) :=
      MvPolynomial.algHom_ext fun s =>
        Sum.casesOn s
          (fun i =>
            let z : MvPolynomial (Fin D.n ⊕ Fin D.n) ℂ := MvPolynomial.X (Sum.inl i)
            (congr_arg (nuPolyAlgHom g₁) (MvPolynomial.aeval_X _ (Sum.inl i))).trans
              (((nuPolyAlgHom g₁).map_mul _ _).trans
                ((congr_arg₂ Mul.mul (MvPolynomial.aeval_C _ _)
                  (MvPolynomial.aeval_X _ (Sum.inl i))).trans
                  ((mul_assoc _ _ z).symm.trans
                    ((congr_arg (· * z)
                      (MvPolynomial.C_mul.symm.trans
                        (congr_arg MvPolynomial.C (mul_comm _ _)))).trans
                      (MvPolynomial.aeval_X
                        (Sum.elim
                          (fun j => MvPolynomial.C ((g₁ * g₂) j : ℂ) *
                            MvPolynomial.X (Sum.inl j))
                          (fun j => MvPolynomial.C ((((g₁ * g₂) j)⁻¹ : ℂˣ) : ℂ) *
                            MvPolynomial.X (Sum.inr j)))
                        (Sum.inl i)).symm)))))
          (fun i =>
            let w : MvPolynomial (Fin D.n ⊕ Fin D.n) ℂ := MvPolynomial.X (Sum.inr i)
            (congr_arg (nuPolyAlgHom g₁) (MvPolynomial.aeval_X _ (Sum.inr i))).trans
              (((nuPolyAlgHom g₁).map_mul _ _).trans
                ((congr_arg₂ Mul.mul (MvPolynomial.aeval_C _ _)
                  (MvPolynomial.aeval_X _ (Sum.inr i))).trans
                  ((mul_assoc _ _ w).symm.trans
                    ((congr_arg (· * w)
                      (MvPolynomial.C_mul.symm.trans
                        (congr_arg MvPolynomial.C
                          ((mul_comm _ _).trans
                            (congr_arg Units.val (mul_inv (g₁ i) (g₂ i)).symm))))).trans
                      (MvPolynomial.aeval_X
                        (Sum.elim
                          (fun j => MvPolynomial.C ((g₁ * g₂) j : ℂ) *
                            MvPolynomial.X (Sum.inl j))
                          (fun j => MvPolynomial.C ((((g₁ * g₂) j)⁻¹ : ℂˣ) : ℂ) *
                            MvPolynomial.X (Sum.inr j)))
                        (Sum.inr i)).symm)))))
    Ideal.Quotient.ringHom_ext (RingHom.ext fun q =>
      congr_arg (Ideal.Quotient.mk (momentIdeal D)) (AlgHom.congr_fun hpoly q))
      let hc : nuFiberRingHom D τ (algebraMap ℂ (MomentFiberRing D) (alphaChar D g ^ m)) =
          algebraMap ℂ (MomentFiberRing D) (alphaChar D g ^ m) :=
        congr_arg (Ideal.Quotient.mk (momentIdeal D))
          (MvPolynomial.aeval_C _ (alphaChar D g ^ m))
      (congr_arg (nuFiberRingHom D g) (Polynomial.coeff_map _ m)).trans
        ((RingHom.congr_fun (hmul g τ) (p.1.coeff m)).trans
          ((congr_arg (fun k => nuFiberRingHom D k (p.1.coeff m)) (mul_comm g τ)).trans
            ((RingHom.congr_fun (hmul τ g).symm (p.1.coeff m)).trans
              ((congr_arg (nuFiberRingHom D τ) (p.2 m g hg)).trans
                (((nuFiberRingHom D τ).map_mul _ _).trans
                  (congr_arg₂ Mul.mul hc (Polynomial.coeff_map _ m).symm))))))⟩
  map_zero' := Subtype.ext (Polynomial.map_zero _)
  map_one' := Subtype.ext (Polynomial.map_one _)
  map_add' := fun _ _ => Subtype.ext (Polynomial.map_add _)
  map_mul' := fun _ _ => Subtype.ext (Polynomial.map_mul _)
  map_mem := fun {m p} hp =>
    let hcm : (p.1.map (nuFiberRingHom D τ)).coeff m = nuFiberRingHom D τ (p.1.coeff m) :=
      Polynomial.coeff_map (nuFiberRingHom D τ) m
    (congr_arg (Polynomial.map (nuFiberRingHom D τ)) hp).trans
      ((Polynomial.map_monomial _).trans (congr_arg (Polynomial.monomial m) hcm.symm))

/-- Induced action of `τ ∈ T^n` (descending to `T^d = T^n / T^k`) on the hypertoric variety
`𝔐_{α, λ}`. -/
noncomputable def hypertoricNuAct {d : ℕ} (D : HypertoricData d) (τ : Fin D.n → ℂˣ) :
    hypertoricScheme D ⟶ hypertoricScheme D :=
  Proj.map (nuGradedHom D τ) fun p hp =>
    let q : hypertoricSubring D := nuGradedHom D τ⁻¹ p
    let hpoly : (nuPolyAlgHom τ).comp (nuPolyAlgHom τ⁻¹) = AlgHom.id ℂ _ :=
      MvPolynomial.algHom_ext fun s =>
        Sum.casesOn s
          (fun i =>
            let z : MvPolynomial (Fin D.n ⊕ Fin D.n) ℂ := MvPolynomial.X (Sum.inl i)
            (congr_arg (nuPolyAlgHom τ) (MvPolynomial.aeval_X _ (Sum.inl i))).trans
              (((nuPolyAlgHom τ).map_mul _ _).trans
                ((congr_arg₂ Mul.mul (MvPolynomial.aeval_C _ _)
                  (MvPolynomial.aeval_X _ (Sum.inl i))).trans
                  ((mul_assoc _ _ z).symm.trans
                    ((congr_arg (· * z)
                      (MvPolynomial.C_mul.symm.trans
                        ((congr_arg MvPolynomial.C (Units.inv_mul (τ i))).trans
                          MvPolynomial.C_1))).trans (one_mul z))))))
          (fun i =>
            let w : MvPolynomial (Fin D.n ⊕ Fin D.n) ℂ := MvPolynomial.X (Sum.inr i)
            (congr_arg (nuPolyAlgHom τ) (MvPolynomial.aeval_X _ (Sum.inr i))).trans
              (((nuPolyAlgHom τ).map_mul _ _).trans
                ((congr_arg₂ Mul.mul (MvPolynomial.aeval_C _ _)
                  (MvPolynomial.aeval_X _ (Sum.inr i))).trans
                  ((mul_assoc _ _ w).symm.trans
                    ((congr_arg (· * w)
                      (MvPolynomial.C_mul.symm.trans
                        ((congr_arg MvPolynomial.C (Units.inv_mul (τ i)⁻¹)).trans
                          MvPolynomial.C_1))).trans (one_mul w))))))
    let hfib : (nuFiberRingHom D τ).comp (nuFiberRingHom D τ⁻¹) = RingHom.id _ :=
      Ideal.Quotient.ringHom_ext (RingHom.ext fun x =>
        congr_arg (Ideal.Quotient.mk (momentIdeal D)) (AlgHom.congr_fun hpoly x))
    let hq_val : q.1 = p.1.map (nuFiberRingHom D τ⁻¹) := rfl
    let hinv : nuGradedHom D τ q = p :=
      Subtype.ext
        ((Polynomial.map_map (nuFiberRingHom D τ⁻¹) (nuFiberRingHom D τ) p.1).trans
          ((congr_arg (fun f => Polynomial.map f p.1) hfib).trans Polynomial.map_id))
    let hq_mem : q ∈ (HomogeneousIdeal.irrelevant (hypertoricPiece D)).toIdeal :=
      let hp0_el : DirectSum.decompose (hypertoricPiece D) p 0 = 0 :=
        Subtype.ext ((HomogeneousIdeal.mem_irrelevant_iff (hypertoricPiece D) p).mp hp)
      let hp0 : (DirectSum.decompose (hypertoricPiece D) p 0).1.1.coeff 0 = 0 :=
        congr_arg (fun z : hypertoricPiece D 0 => z.1.1.coeff 0) hp0_el
      let hc0 : p.1.coeff 0 = 0 :=
        Decidable.byCases
          (fun hmem : 0 ∈ p.1.support =>
            let hsingle : DirectSum.decompose (hypertoricPiece D) p 0 = hypertoricTerm D p 0 :=
              (DFinsupp.finsetSum_apply p.1.support
                (fun k => DirectSum.of (fun j => hypertoricPiece D j) k (hypertoricTerm D p k))
                0).trans
                ((Finset.sum_eq_single 0
                  (fun k _ hk => DirectSum.of_eq_of_ne (β := fun j => hypertoricPiece D j) k 0
                    (hypertoricTerm D p k) hk.symm)
                  (fun hn => False.elim (hn hmem))).trans
                  (DirectSum.of_eq_same (β := fun j => hypertoricPiece D j) 0
                    (hypertoricTerm D p 0)))
            (Polynomial.coeff_monomial_same 0 (p.1.coeff 0)).symm.trans
              ((congr_arg (fun z : hypertoricPiece D 0 => z.1.1.coeff 0) hsingle.symm).trans hp0))
          (fun hmem : 0 ∉ p.1.support => Polynomial.notMem_support_iff.mp hmem)
      let hqc0 : q.1.coeff 0 = 0 :=
        (congr_arg (fun r => Polynomial.coeff r 0) hq_val).trans
          ((Polynomial.coeff_map (nuFiberRingHom D τ⁻¹) 0).trans
            ((congr_arg (nuFiberRingHom D τ⁻¹) hc0).trans (map_zero _)))
      let hproj0 : DirectSum.decompose (hypertoricPiece D) q 0 = 0 :=
        (DFinsupp.finsetSum_apply q.1.support
          (fun k => DirectSum.of (fun j => hypertoricPiece D j) k (hypertoricTerm D q k)) 0).trans
          (Finset.sum_eq_zero fun k hk =>
            Decidable.byCases
              (fun hk0 : k = 0 =>
                False.elim ((Polynomial.notMem_support_iff.mpr hqc0) (hk0 ▸ hk)))
              (fun hk0 : k ≠ 0 =>
                DirectSum.of_eq_of_ne (β := fun j => hypertoricPiece D j) k 0
                  (hypertoricTerm D q k) hk0.symm))
      (HomogeneousIdeal.mem_irrelevant_iff (hypertoricPiece D) q).mpr
        (congr_arg Subtype.val hproj0)
    @Eq.ndrec _ (nuGradedHom D τ q)
      (fun x => x ∈ Ideal.map (nuGradedHom D τ).toRingHom
        (HomogeneousIdeal.irrelevant (hypertoricPiece D)).toIdeal)
      (Ideal.mem_map_of_mem (nuGradedHom D τ).toRingHom hq_mem) p hinv

/-- Proudfoot's Conjecture 1.4.2 (MO 456295): every connected `2d`-dimensional algebraic symplectic
variety over `ℂ` (`d ≥ 1`) that is projective over its affinization and admits an effective
Hamiltonian action of the algebraic torus `T^d` is `T^d`-equivariantly isomorphic to a Zariski open
subset of a hypertoric variety `𝔐_{α, λ}`. -/
theorem main :
    ∀ (d : ℕ) (X : Scheme) (π : X ⟶ specC),
      0 < d →
      IsVarietyOverC X π →
      ConnectedSpace X →
      topologicalKrullDim X = ((2 * d : ℕ) : WithBot ℕ∞) →
      IsProjectiveOverAffinization X →
      ∀ (ω : AlgebraicSymplecticForm X π) (act : AlgTorusAction d X π),
        act.IsEffective →
        IsHamiltonianAction ω act →
        ∃ (D : HypertoricData d) (U : (hypertoricScheme D).Opens) (e : X ≅ U.toScheme),
          e.hom ≫ U.ι ≫ hypertoricProj D = π ∧
          ∀ τ : Fin D.n → ℂˣ,
            act.actBy (torusQuotHom D.a τ) ≫ e.hom ≫ U.ι =
              e.hom ≫ U.ι ≫ hypertoricNuAct D τ := by sorry

end OMA.S_mo_456295
