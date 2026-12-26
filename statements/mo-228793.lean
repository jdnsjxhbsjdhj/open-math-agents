import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# MathOverflow 228793: Obstruction to lifting of global sections of invertible sheaves

Asked by Ron on 2016-01-19.
Source: https://mathoverflow.net/questions/228793

Are there known examples of a smooth projective hypersurface `X` in `ℙ³` and an invertible
sheaf `L` on `X` with `H⁰(X, L) > 0` admitting an infinitesimal deformation `X'` of `X` such
that `L` lifts as an invertible sheaf `L'` on `X'` (pulling back to `L` on `X`), while there
is a section `s ∈ H⁰(X, L)` that does not lift to a global section in `H⁰(X', L')`?
-/

universe u

namespace OMA.S_mo_228793

open AlgebraicGeometry CategoryTheory Opposite

/-- Standard degree grading on the homogeneous coordinate ring `R[x₀, x₁, x₂, x₃]`. -/
noncomputable abbrev polyGrading (R : Type u) [CommRing R] :=
  MvPolynomial.homogeneousSubmodule (Fin 4) R

/-- Projective 3-space `ℙ³_R = Proj R[x₀, x₁, x₂, x₃]` over a commutative ring `R`. -/
noncomputable def projectiveThreeSpace (R : Type u) [CommRing R] : Scheme.{u} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  Proj (polyGrading R)

/-- The canonical structure morphism `ℙ³_R ⟶ Spec R`. -/
noncomputable def projectiveThreeSpaceToSpec (R : Type u) [CommRing R] :
    projectiveThreeSpace R ⟶ Spec (.of R) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  Proj.toSpecZero (polyGrading R) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (polyGrading R 0)))

/-- The `i`-th standard affine chart `D_+(xᵢ) ⊆ ℙ³_R` (`i : Fin 4`), as an affine open. -/
noncomputable def standardChart (R : Type u) [CommRing R] (i : Fin 4) :
    (projectiveThreeSpace R).affineOpens :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  ⟨ProjectiveSpectrum.basicOpen (polyGrading R) (MvPolynomial.X i),
    @IsAffine.of_isIso _ _
      (Proj.basicOpenIsoSpec (polyGrading R) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X R i) Nat.one_pos).hom
      (Iso.isIso_hom _) inferInstance⟩

/-- The degree-`0` fraction `F / xᵢ^d` in the homogeneous localization `R[x₀, x₁, x₂, x₃]_{(xᵢ)}`
associated to a degree-`d` homogeneous polynomial `F`. -/
noncomputable def dehomogAway {R : Type u} [CommRing R] (i : Fin 4) (d : ℕ)
    (F : MvPolynomial (Fin 4) R) (hF : F.IsHomogeneous d) :
    HomogeneousLocalization.Away (polyGrading R) (MvPolynomial.X i) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  HomogeneousLocalization.mk
    { deg := d
      num := ⟨F, hF⟩
      den := ⟨(MvPolynomial.X i) ^ d,
        Eq.ndrec (motive := fun m => (MvPolynomial.X i ^ d).IsHomogeneous m)
          ((MvPolynomial.isHomogeneous_X R i).pow d) (one_mul d)⟩
      den_mem := ⟨d, rfl⟩ }

/-- The regular function `F / xᵢ^d ∈ Γ(ℙ³_R, D_+(xᵢ))` obtained by dehomogenizing a degree-`d`
homogeneous polynomial `F` on the standard affine chart `D_+(xᵢ)`. -/
noncomputable def chartEquation {R : Type u} [CommRing R] (i : Fin 4) (d : ℕ)
    (F : MvPolynomial (Fin 4) R) (hF : F.IsHomogeneous d) :
    Γ(projectiveThreeSpace R, (standardChart R i).1) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  ((Scheme.ΓSpecIso
      (.of (HomogeneousLocalization.Away (polyGrading R) (MvPolynomial.X i)))).inv ≫
    (Proj.basicOpenIsoSpec (polyGrading R) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X R i) Nat.one_pos).hom.appTop ≫
    (standardChart R i).1.topIso.hom)
    (dehomogAway i d F hF)

/-- A closed immersion `j : X ⟶ ℙ³_k` exhibits `X` as a smooth projective hypersurface in `ℙ³_k`
when `X` is nonempty, smooth of relative dimension `2` over `Spec k`, and cut out on every
standard affine chart `D_+(xᵢ)` by `F / xᵢ^d` for a single nonzero homogeneous polynomial `F`
of positive degree `d`. -/
def IsSmoothProjectiveHypersurface {k : Type u} [Field k]
    {X : Scheme.{u}} (j : X ⟶ projectiveThreeSpace k) : Prop :=
  IsClosedImmersion j ∧
  Nonempty X ∧
  SmoothOfRelativeDimension 2 (j ≫ projectiveThreeSpaceToSpec k) ∧
  ∃ (d : ℕ) (F : MvPolynomial (Fin 4) k) (hF : F.IsHomogeneous d),
    0 < d ∧ F ≠ 0 ∧
    ∀ i : Fin 4, j.ker.ideal (standardChart k i) = Ideal.span {chartEquation i d F hF}

/-- An `𝒪_Y`-module `L` on a scheme `Y` is an invertible sheaf (locally free of rank `1`) if
every point of `Y` has an open neighborhood `U` on which `L|_U ≅ 𝒪_U`. -/
def IsInvertibleSheaf {Y : Scheme.{u}} (L : Y.Modules) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
    Nonempty (L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- The canonical closed point `Spec k ↪ Spec k[ε]/(ε²)` induced by `a + b ε ↦ a`. -/
noncomputable def dualNumberClosedPoint (k : Type u) [Field k] :
    Spec (.of k) ⟶ Spec (.of (DualNumber k)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)

/-- A first-order infinitesimal deformation of a `k`-scheme `(X, π)` is a flat morphism
`π' : X' ⟶ Spec k[ε]/(ε²)` together with a closed immersion `ι : X ⟶ X'` forming a Cartesian
square over `Spec k ↪ Spec k[ε]/(ε²)`. -/
def IsFirstOrderDeformation {k : Type u} [Field k]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    {X' : Scheme.{u}} (π' : X' ⟶ Spec (.of (DualNumber k)))
    (ι : X ⟶ X') : Prop :=
  Flat π' ∧ IsClosedImmersion ι ∧ IsPullback ι π π' (dualNumberClosedPoint k)

/-- The canonical restriction map `H⁰(X', L') → H⁰(X, L)` on global sections induced by a
scheme morphism `ι : X ⟶ X'` and a pullback isomorphism `φ : ι^* L' ≅ L`. -/
noncomputable def restrictGlobalSection {X X' : Scheme.{u}} (ι : X ⟶ X')
    {L' : X'.Modules} {L : X.Modules}
    (φ : (Scheme.Modules.pullback ι).obj L' ≅ L)
    (s' : L'.val.obj (op ⊤)) : L.val.obj (op ⊤) :=
  L.val.map (homOfLE le_top).op
    ((((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L' ≫
        (Scheme.Modules.pushforward ι).map φ.hom).val.app (op ⊤)) s')

theorem main :
    ∀ (k : Type u) [Field k] [CharZero k],
      ∃ (X : Scheme.{u}) (j : X ⟶ projectiveThreeSpace k)
        (L : X.Modules) (s : L.val.obj (op ⊤))
        (X' : Scheme.{u}) (π' : X' ⟶ Spec (.of (DualNumber k)))
        (ι : X ⟶ X') (L' : X'.Modules),
        IsSmoothProjectiveHypersurface j ∧
        IsInvertibleSheaf L ∧
        s ≠ 0 ∧
        IsFirstOrderDeformation (j ≫ projectiveThreeSpaceToSpec k) π' ι ∧
        IsInvertibleSheaf L' ∧
        Nonempty ((Scheme.Modules.pullback ι).obj L' ≅ L) ∧
        ∀ (φ : (Scheme.Modules.pullback ι).obj L' ≅ L) (s' : L'.val.obj (op ⊤)),
          restrictGlobalSection ι φ s' ≠ s := by
  sorry

end OMA.S_mo_228793
