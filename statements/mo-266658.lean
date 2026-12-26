import Mathlib

/-!
# Smooth morphisms of real affine schemes are locally projections on real points

Source: https://mathoverflow.net/questions/266658

The question asks for a notion of smoothness for maps of real closed spaces such that every smooth map
is locally of the form (0,1)^n x U -> U, and such that smooth maps of schemes induce smooth maps. It
remarks that maps induced by smooth morphisms have the first property. Main proves this for the spaces of
real points: for a smooth homomorphism A -> B of arbitrary R-algebras, the map from the real points of
Spec B to the real points of Spec A is, near every point, isomorphic over the base to a projection
U x (0,1)^n -> U with U open; if A -> B is etale then n = 0, so the map is a local homeomorphism.
The base Spec A may be singular and need not be of finite type.
Only real points with the Euclidean topology are treated, not real spectra or real closed spaces in the
sense of Schwartz, nor other real closed fields.
-/

namespace OMA.S_mo_266658

/-- The set `X(R)` of real points of the affine scheme `X = Spec A` over `R`. -/
def RealPoints (A : Type) [CommRing A] [Algebra ℝ A] : Type := A →ₐ[ℝ] ℝ

/-- The Euclidean topology on real points: the coarsest topology for which every function `a ∈ A` is
continuous. For `A` of finite type it is the subspace topology of a closed embedding in `R^N`. -/
instance (A : Type) [CommRing A] [Algebra ℝ A] : TopologicalSpace (RealPoints A) :=
  TopologicalSpace.induced (fun (φ : A →ₐ[ℝ] ℝ) (a : A) => φ a) inferInstance

/-- The map on real points induced by the morphism `Spec B → Spec A`. -/
def restrict (A B : Type) [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B] [Algebra A B]
    [IsScalarTower ℝ A B] (φ : RealPoints B) : RealPoints A :=
  AlgHom.comp (φ : B →ₐ[ℝ] ℝ) (IsScalarTower.toAlgHom ℝ A B)

theorem main :
    ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B] [Algebra A B]
      [IsScalarTower ℝ A B],
      (Algebra.Smooth A B → ∀ y : RealPoints B,
        ∃ (n : ℕ) (U : Set (RealPoints A)) (V : Set (RealPoints B)),
          IsOpen U ∧ IsOpen V ∧ y ∈ V ∧
          ∃ e : V ≃ₜ U × (Fin n → Set.Ioo (0 : ℝ) 1),
            ∀ z : V, ((e z).1 : RealPoints A) = restrict A B z) ∧
      (Algebra.Etale A B → ∀ y : RealPoints B,
        ∃ (U : Set (RealPoints A)) (V : Set (RealPoints B)),
          IsOpen U ∧ IsOpen V ∧ y ∈ V ∧
          ∃ e : V ≃ₜ U, ∀ z : V, (e z : RealPoints A) = restrict A B z) := by
  sorry

end OMA.S_mo_266658
