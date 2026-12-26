import Mathlib

/-!
# Commuting cubes of every dimension unfold into their square faces

Source: https://mathoverflow.net/questions/497534

The question asks for a methodology translating a commutative higher dimensional diagram into
the family of 0-dimensional symbolic equations it encodes. main treats the basic shape, the
n-cube in an arbitrary category: vertices are the subsets S of Fin n and the edge in direction i
is a morphism f S i from X S to X (insert i S). A path from S adds distinct new indices one at a
time, given by a list l, and pathComp composes it. main states that all paths with the same
endpoints compose to the same morphism (up to the canonical identification of the endpoints)
if and only if every square face commutes. So the n! symbolic expressions of a maximal path
reduce to the square face equations, uniformly in n.
-/

namespace OMA.S_mo_497534

open CategoryTheory

/-- The vertex reached from S by adding the indices of l one at a time. -/
def pathEnd {n : ℕ} : Finset (Fin n) → List (Fin n) → Finset (Fin n)
  | S, [] => S
  | S, i :: l => pathEnd (insert i S) l

/-- The composite of the edges of the cube along the path from S given by l. -/
def pathComp {C : Type} [Category.{0} C] {n : ℕ} (X : Finset (Fin n) → C)
    (f : ∀ (S : Finset (Fin n)) (i : Fin n), X S ⟶ X (insert i S)) :
    ∀ (S : Finset (Fin n)) (l : List (Fin n)), X S ⟶ X (pathEnd S l)
  | S, [] => 𝟙 (X S)
  | S, i :: l => f S i ≫ pathComp X f (insert i S) l

theorem main : ∀ (C : Type) [Category.{0} C] (n : ℕ) (X : Finset (Fin n) → C)
    (f : ∀ (S : Finset (Fin n)) (i : Fin n), X S ⟶ X (insert i S)),
    (∀ (S : Finset (Fin n)) (i j : Fin n), i ∉ S → j ∉ S → i ≠ j →
      f S i ≫ f (insert i S) j ≫ eqToHom (congrArg X (Finset.insert_comm j i S)) =
        f S j ≫ f (insert j S) i) ↔
    (∀ (S : Finset (Fin n)) (l₁ l₂ : List (Fin n)) (h : pathEnd S l₁ = pathEnd S l₂),
      l₁.Perm l₂ → l₁.Nodup → (∀ i ∈ l₁, i ∉ S) →
      pathComp X f S l₁ ≫ eqToHom (congrArg X h) = pathComp X f S l₂) := by
  sorry

end OMA.S_mo_497534
