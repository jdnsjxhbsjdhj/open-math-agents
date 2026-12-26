import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.UnitInterval

/-!
# Stable splitting of products

Source: https://mathoverflow.net/questions/337414

For pointed CW complexes `(X, x₀)` and `(Y, y₀)`, there is a classical stable homotopy equivalence
`Σ(X × Y) ≃ Σ(X ∨ Y) ∨ Σ(X ∧ Y)` as well as a point-set partition
`Σ(X × Y) = Σ(X ∨ Y) ∪ C°(X ∧ Y)` into the reduced suspension of the wedge sum and the open
reduced cone on the smash product. The question asks whether `Σ(X × Y)` is homeomorphic to the
reduced mapping cone `Σ(X ∨ Y) ∪_α C(X ∧ Y)` of some pointed continuous map
`α : X ∧ Y → Σ(X ∨ Y)`.
-/

namespace OMA.S_mo_337414

open Topology

/-- A point `x₀` of a CW complex `X` is a `0`-cell of `X`. -/
def IsZeroCell (X : Type) [TopologicalSpace X] [CWComplex (Set.univ : Set X)] (x₀ : X) : Prop :=
  ∃ i : RelCWComplex.cell (Set.univ : Set X) 0,
    RelCWComplex.map (C := (Set.univ : Set X)) 0 i 0 = x₀

/-- Generating relation for the wedge sum `X ∨ Y`, identifying `x₀ ∈ X` with `y₀ ∈ Y`. -/
def wedgeRel (X Y : Type) (x₀ : X) (y₀ : Y) (u v : X ⊕ Y) : Prop :=
  u = Sum.inl x₀ ∧ v = Sum.inr y₀

/-- The wedge sum `X ∨ Y` of pointed topological spaces `(X, x₀)` and `(Y, y₀)`. -/
def Wedge (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y) : Type :=
  Quot (wedgeRel X Y x₀ y₀)

/-- Quotient topology on `Wedge X Y x₀ y₀`. -/
instance instTopologicalSpaceWedge (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) : TopologicalSpace (Wedge X Y x₀ y₀) :=
  instTopologicalSpaceQuot

/-- Basepoint of `Wedge X Y x₀ y₀`. -/
def wedgeBase (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y) :
    Wedge X Y x₀ y₀ :=
  Quot.mk (wedgeRel X Y x₀ y₀) (Sum.inl x₀)

/-- Generating relation for the smash product `X ∧ Y`, collapsing `X ∨ Y ⊆ X × Y` to a point. -/
def smashRel (X Y : Type) (x₀ : X) (y₀ : Y) (p q : X × Y) : Prop :=
  (p.1 = x₀ ∨ p.2 = y₀) ∧ (q.1 = x₀ ∨ q.2 = y₀)

/-- The smash product `X ∧ Y` of pointed topological spaces `(X, x₀)` and `(Y, y₀)`. -/
def Smash (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y) : Type :=
  Quot (smashRel X Y x₀ y₀)

/-- Quotient topology on `Smash X Y x₀ y₀`. -/
instance instTopologicalSpaceSmash (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) : TopologicalSpace (Smash X Y x₀ y₀) :=
  instTopologicalSpaceQuot

/-- Basepoint of `Smash X Y x₀ y₀`. -/
def smashBase (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y) :
    Smash X Y x₀ y₀ :=
  Quot.mk (smashRel X Y x₀ y₀) (x₀, y₀)

/-- Generating relation for the reduced suspension `ΣA`, collapsing
`(A × {0, 1}) ∪ ({a₀} × I)` to the basepoint. -/
def reducedSuspRel (A : Type) (a₀ : A) (p q : A × unitInterval) : Prop :=
  (p.1 = a₀ ∨ p.2 = 0 ∨ p.2 = 1) ∧ (q.1 = a₀ ∨ q.2 = 0 ∨ q.2 = 1)

/-- The reduced suspension `ΣA` of a pointed topological space `(A, a₀)`. -/
def ReducedSuspension (A : Type) [TopologicalSpace A] (a₀ : A) : Type :=
  Quot (reducedSuspRel A a₀)

/-- Quotient topology on `ReducedSuspension A a₀`. -/
instance instTopologicalSpaceReducedSuspension (A : Type) [TopologicalSpace A] (a₀ : A) :
    TopologicalSpace (ReducedSuspension A a₀) :=
  instTopologicalSpaceQuot

/-- Basepoint of `ReducedSuspension A a₀`. -/
def suspBase (A : Type) [TopologicalSpace A] (a₀ : A) : ReducedSuspension A a₀ :=
  Quot.mk (reducedSuspRel A a₀) (a₀, 0)

/-- Generating relation for the reduced cone `CA`, collapsing `(A × {0}) ∪ ({a₀} × I)` to a
single point. -/
def reducedConeRel (A : Type) (a₀ : A) (p q : A × unitInterval) : Prop :=
  (p.1 = a₀ ∨ p.2 = 0) ∧ (q.1 = a₀ ∨ q.2 = 0)

/-- The reduced cone `CA` on a pointed topological space `(A, a₀)`. -/
def ReducedCone (A : Type) [TopologicalSpace A] (a₀ : A) : Type :=
  Quot (reducedConeRel A a₀)

/-- Quotient topology on `ReducedCone A a₀`. -/
instance instTopologicalSpaceReducedCone (A : Type) [TopologicalSpace A] (a₀ : A) :
    TopologicalSpace (ReducedCone A a₀) :=
  instTopologicalSpaceQuot

/-- Generating relation for the reduced mapping cone `B ∪_α CA`, attaching the base `A × {1}` of
`CA` to `B` along `α : A → B`. -/
def mappingConeRel (A : Type) [TopologicalSpace A] (a₀ : A) (B : Type) (α : A → B)
    (u v : B ⊕ ReducedCone A a₀) : Prop :=
  ∃ a : A, u = Sum.inl (α a) ∧ v = Sum.inr (Quot.mk (reducedConeRel A a₀) (a, 1))

/-- The reduced mapping cone `B ∪_α CA` of a pointed map `α : (A, a₀) → (B, b₀)`. -/
def MappingCone (A : Type) [TopologicalSpace A] (a₀ : A)
    (B : Type) [TopologicalSpace B] (α : A → B) : Type :=
  Quot (mappingConeRel A a₀ B α)

/-- Quotient topology on `MappingCone A a₀ B α`. -/
instance instTopologicalSpaceMappingCone (A : Type) [TopologicalSpace A] (a₀ : A)
    (B : Type) [TopologicalSpace B] (α : A → B) :
    TopologicalSpace (MappingCone A a₀ B α) :=
  instTopologicalSpaceQuot

/-- For every pair of pointed CW complexes `(X, x₀)` and `(Y, y₀)` (with `0`-cell basepoints),
does there exist a pointed continuous map `α : X ∧ Y → Σ(X ∨ Y)` whose reduced mapping cone
`Σ(X ∨ Y) ∪_α C(X ∧ Y)` is homeomorphic to `Σ(X × Y)`? -/
theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [CWComplex (Set.univ : Set X)] [CWComplex (Set.univ : Set Y)]
      (x₀ : X) (y₀ : Y),
      IsZeroCell X x₀ → IsZeroCell Y y₀ →
      ∃ α : Smash X Y x₀ y₀ →
          ReducedSuspension (Wedge X Y x₀ y₀) (wedgeBase X Y x₀ y₀),
        Continuous α ∧
        α (smashBase X Y x₀ y₀) =
          suspBase (Wedge X Y x₀ y₀) (wedgeBase X Y x₀ y₀) ∧
        Nonempty
          (ReducedSuspension (X × Y) (x₀, y₀) ≃ₜ
            MappingCone (Smash X Y x₀ y₀) (smashBase X Y x₀ y₀)
              (ReducedSuspension (Wedge X Y x₀ y₀) (wedgeBase X Y x₀ y₀)) α) := by
  sorry

end OMA.S_mo_337414
