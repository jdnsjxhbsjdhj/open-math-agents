import Mathlib

/-!
# Shapes of cores of symmetric monoidal categories with duals

Source: https://mathoverflow.net/questions/348542

By the cobordism hypothesis the space of framed fully extended field theories with values in a
symmetric monoidal (infinity, n)-category C with duals is the core of C. The post asks which
homotopy types arise. The statement treats homotopy 1-types, given by groupoids, for the
trivial structure group (framed theories).

1. The case n = 0, complete answer for 1-types. Here C is a symmetric monoidal groupoid in which
   every object has a dual. A groupoid S is equivalent to the core of such a C (which is C itself)
   if and only if S is nonempty, all its automorphism groups are commutative, and any two of
   them are isomorphic, whether or not the two objects are. In terms of the space A: it is
   nonempty, pi_1(A, a) is abelian, and it does not depend on a.
2. The case n = 1, necessary conditions. For a symmetric monoidal category C with duals, the
   automorphism group of the unit is commutative, and every tensor-invertible object has
   the same automorphism group as the unit. So the core has a component with abelian pi_1, and
   the components of invertible field theories all have that same pi_1.
3. The case n = 1 allows more shapes than n = 0: there is a symmetric monoidal category with
   duals whose core has a component with noncommutative pi_1 (finite dimensional vector spaces).

Conventions: a dual of X is an object Y with an exact pairing (evaluation and coevaluation
satisfying the triangle identities). For n = 0 the condition that objects have duals is part of
the hypothesis with duals; in a groupoid it says that every object is invertible. Homotopy
classes of maps between objects of the core are isomorphisms in C, so pi_1 of the core at X is
the group Aut X.

Scope: homotopy types with higher homotopy groups, n at least 2, sufficient conditions for
n = 1, and nontrivial structure groups with their homotopy fixed points are not treated. The
cobordism hypothesis is quoted, not used in the formal statement.
-/

open CategoryTheory MonoidalCategory

namespace OMA.S_mo_348542

/-- Every object has a dual. -/
def HasDuals (C : Type*) [Category C] [MonoidalCategory C] : Prop :=
  ∀ X : C, ∃ Y : C, Nonempty (ExactPairing X Y)

theorem main :
    (∀ (S : Type) [Groupoid.{0} S],
      (∃ (C : Type) (_ : Groupoid.{0} C) (_ : MonoidalCategory C) (_ : SymmetricCategory C),
        HasDuals C ∧ Nonempty (Core C ≌ S)) ↔
      Nonempty S ∧ (∀ (x : S) (f g : Aut x), f * g = g * f) ∧
        ∀ x y : S, Nonempty (Aut x ≃* Aut y)) ∧
    (∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C], HasDuals C →
      (∀ f g : Aut (𝟙_ C), f * g = g * f) ∧
      ∀ X Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) → Nonempty (Aut X ≃* Aut (𝟙_ C))) ∧
    (∃ (C : Type 1) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : SymmetricCategory C),
      HasDuals C ∧ ∃ (X : C) (f g : Aut X), f * g ≠ g * f) := by
  sorry

end OMA.S_mo_348542
