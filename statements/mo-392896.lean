import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PointsPi
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.Tactic.NormNum

/-!
# Infinitely many schemes with identical field-point data

Source https://mathoverflow.net/questions/392896
Credit: @asternberg

Use the standard point-count presentation of the arithmetic zeta
function, with one local factor for each rational prime. Equality
over all finite fields is equality of all the input counts to the
local exponential series. The examples actually have bijective point
sets over every reduced test ring.

Each nonempty separated scheme X of finite type over ℤ has a finite
field point. There is a sequence of separated schemes of finite type
with the same point sets on every reduced test ring, distinguished by
counts on the dual numbers of that finite field. The construction
works simultaneously for every finite field over which X has a point.
The empty case is detected by the absence of finite field points.
-/

namespace OMA.S_mo_392896
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

def eligible (X : Scheme.{0}) : Prop :=
  let f := specZIsTerminal.from X
  IsSeparated f ∧ QuasiCompact f ∧ LocallyOfFiniteType f

abbrev values (R : Type) [CommRing R] (X : Scheme.{0}) :=
  Spec (CommRingCat.of R) ⟶ X

def sameZeta (X Y : Scheme.{0}) : Prop :=
  ∀ (k : Type) [Field k] [Finite k], Nat.card (values k X) = Nat.card (values k Y)

theorem main : ∀ X : Scheme.{0}, eligible X →
    (∀ (k : Type) [Field k] [Finite k], Finite (values k X)) ∧
    (IsEmpty X ↔ ∀ (k : Type) [Field k] [Finite k], IsEmpty (values k X)) ∧
    (Nonempty X → ∃ Y : ℕ → Scheme.{0},
      (∀ n, eligible (Y n) ∧ sameZeta X (Y n) ∧
          ∀ (R : Type) [CommRing R] [IsReduced R], Nonempty (values R (Y n) ≃ values R X)) ∧
      (∀ (k : Type) [Field k] [Finite k], Nonempty (values k X) →
        ∀ n, Nat.card (values (DualNumber k) (Y n)) =
          Nat.card (values (DualNumber k) X) * (Nat.card k)^n) ∧
      ∀ m n, m ≠ n → ¬ Nonempty (Y m ≅ Y n)) := by
  sorry
end
end OMA.S_mo_392896
