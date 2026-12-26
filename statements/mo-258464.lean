import Mathlib

/-!
# Galois representations on the cohomology of function spaces

Source: https://mathoverflow.net/questions/258464

For varieties X and Y the question asks for a natural mixed Hodge structure, or over a finite field a Galois
representation (EDIT), which could be called the cohomology of Hom (X_top, Y_top), and for a way to compute it.
`main` treats the Galois version in the setting suggested there (homotopy types with an action of the Galois group).
(1) Let C be a cartesian closed category, such as simplicial sets, and let a group G act on objects X and Y. There is
exactly one action of G on the mapping object Hom (X, Y) for which the evaluation X x Hom (X, Y) -> Y is equivariant.
(2) It is natural: equivariant maps X' -> X and Y -> Y' induce an equivariant map Hom (X, Y) -> Hom (X', Y'). So for every
contravariant functor H to K-modules, such as a cohomology group, G acts on H (Hom (X, Y)) naturally in X and Y.
(3) In dimension zero, X and Y are finite sets with permutations σ and τ given by the Frobenius, and H^0 of Hom (X, Y) is
the space of functions on the set of maps. The trace of the Frobenius on it is the number of maps commuting with σ and τ,
which is the number of morphisms X -> Y over the finite field.
(4) The representation is not determined by the spaces alone: for two-point sets X and Y two choices of the action give
different traces.
Hodge structures are not treated.
-/

namespace OMA.S_mo_258464

open CategoryTheory MonoidalCategory

/-- The action `ρM` on `Hom (X, Y)` makes the evaluation map equivariant. -/
def EvEquivariant {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C] [MonoidalClosed C] {G : Type} [Group G]
    {X Y : C} (ρX : G →* Aut X) (ρY : G →* Aut Y) (ρM : G →* Aut ((ihom X).obj Y)) : Prop :=
  ∀ g : G, ((ρX g).hom ⊗ₘ (ρM g).hom) ≫ (ihom.ev X).app Y = (ihom.ev X).app Y ≫ (ρY g).hom

/-- The Frobenius on `H^0 (Hom (X, Y)) = ((X → Y) → K)`, for the permutations `σ` of `X` and `τ` of `Y`. -/
def frobH0 (K : Type) [Field K] {X Y : Type} (σ : Equiv.Perm X) (τ : Equiv.Perm Y) :
    ((X → Y) → K) →ₗ[K] ((X → Y) → K) :=
  LinearMap.funLeft K K fun f : X → Y => τ.symm ∘ f ∘ σ

theorem main :
    (∀ (C : Type 1) [Category.{0} C] [CartesianMonoidalCategory C] [MonoidalClosed C] (G : Type) [Group G],
      (∀ (X Y : C) (ρX : G →* Aut X) (ρY : G →* Aut Y),
        ∃! ρM : G →* Aut ((ihom X).obj Y), EvEquivariant ρX ρY ρM) ∧
      (∀ (X Y X' Y' : C) (ρX : G →* Aut X) (ρY : G →* Aut Y) (ρX' : G →* Aut X') (ρY' : G →* Aut Y')
        (ρM : G →* Aut ((ihom X).obj Y)) (ρM' : G →* Aut ((ihom X').obj Y')),
        EvEquivariant ρX ρY ρM → EvEquivariant ρX' ρY' ρM' → ∀ (u : X' ⟶ X) (v : Y ⟶ Y'),
          (∀ g, (ρX' g).hom ≫ u = u ≫ (ρX g).hom) → (∀ g, (ρY g).hom ≫ v = v ≫ (ρY' g).hom) →
          (∀ g, (ρM g).hom ≫ ((MonoidalClosed.pre u).app Y ≫ (ihom X').map v) =
            ((MonoidalClosed.pre u).app Y ≫ (ihom X').map v) ≫ (ρM' g).hom) ∧
          ∀ (K : Type) [Field K] (H : Cᵒᵖ ⥤ ModuleCat.{0} K),
            ∃ (r : Representation K G (H.obj (Opposite.op ((ihom X).obj Y))))
              (r' : Representation K G (H.obj (Opposite.op ((ihom X').obj Y')))),
              (∀ g, r g = (H.map (ρM g⁻¹).hom.op).hom) ∧ (∀ g, r' g = (H.map (ρM' g⁻¹).hom.op).hom) ∧
              ∀ g x, (H.map ((MonoidalClosed.pre u).app Y ≫ (ihom X').map v).op).hom (r' g x) =
                r g ((H.map ((MonoidalClosed.pre u).app Y ≫ (ihom X').map v).op).hom x))) ∧
    (∀ (K : Type) [Field K] (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : Equiv.Perm X)
      (τ : Equiv.Perm Y),
      LinearMap.trace K _ (frobH0 K σ τ) = (Fintype.card {f : X → Y // ∀ x, f (σ x) = τ (f x)} : K)) ∧
    (∃ σ τ σ' τ' : Equiv.Perm Bool, LinearMap.trace ℚ _ (frobH0 ℚ σ τ) ≠ LinearMap.trace ℚ _ (frobH0 ℚ σ' τ')) := by
  sorry

end OMA.S_mo_258464
