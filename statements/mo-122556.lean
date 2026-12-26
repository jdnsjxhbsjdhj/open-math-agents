import Mathlib

/-!
# Embedding a fibre product of regular schemes in a regular scheme

Source: https://mathoverflow.net/questions/122556
Credit: @xstreck1
-/

namespace OMA.S_mo_122556

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

/-- All local rings of the affine scheme are regular local rings. -/
def RegularRing (R : Type) [CommRing R] : Prop :=
  ∀ p : PrimeSpectrum R, IsRegularLocalRing (Localization.AtPrime p.asIdeal)

/-- Geometric regularity of the fibres of the completion of a Noetherian
local ring: test each fibre after every finite extension of its residue field. -/
def RegularFormalFibres (B : Type) [CommRing B] [IsLocalRing B] : Prop :=
  ∀ (q : PrimeSpectrum B) (L : Type) [Field L] [Algebra q.asIdeal.ResidueField L]
    [FiniteDimensional q.asIdeal.ResidueField L],
    letI : Algebra B L :=
      ((algebraMap q.asIdeal.ResidueField L).comp (algebraMap B q.asIdeal.ResidueField)).toAlgebra
    RegularRing ((AdicCompletion (IsLocalRing.maximalIdeal B) B) ⊗[B] L)

/-- Excellence via the G-ring, J-2, and universal catenarity conditions
(Stacks Project, Tag 07QS). A saturated prime chain uses the covering relation. -/
def ExcellentRing (R : Type) [CommRing R] : Prop :=
  IsNoetherianRing R ∧
  (∀ p : PrimeSpectrum R, RegularFormalFibres (Localization.AtPrime p.asIdeal)) ∧
  ∀ (B : Type) [CommRing B] [Algebra R B] [Algebra.FiniteType R B],
    IsOpen {q : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime q.asIdeal)} ∧
    ∀ c d : RelSeries {(p, q) : PrimeSpectrum B × PrimeSpectrum B | p ⋖ q},
      c.head = d.head → c.last = d.last → c.length = d.length

def RegularScheme (X : Scheme) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

/-- A closed immersion of the full fibre product also gives one of its
reduction by composition. The ambient structure map must be over the given base. -/
theorem main :
    ∀ (S : Scheme.{0}), S.IsSeparated → AlgebraicGeometry.IsNoetherian S →
    (∃ d : ℕ, topologicalKrullDim S ≤ (d : WithBot ℕ∞)) →
    (∀ (R : CommRingCat) (i : Spec R ⟶ S), IsOpenImmersion i → ExcellentRing R) →
    ∀ (X Y : Scheme) (f : X ⟶ S) (g : Y ⟶ S),
      RegularScheme X → RegularScheme Y →
      LocallyOfFiniteType f → QuasiCompact f → LocallyOfFiniteType g → QuasiCompact g →
      ∃ (T : Scheme) (h : T ⟶ S) (i : pullback f g ⟶ T),
        RegularScheme T ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧
        IsClosedImmersion i ∧ i ≫ h = pullback.fst f g ≫ f := by
  sorry

end OMA.S_mo_122556
