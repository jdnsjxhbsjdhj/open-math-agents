import Mathlib

/-!
# The random graph is simple and unstable

Source: https://mathoverflow.net/questions/306421
Credit: @Kay0k1

The post asks for the significance of unstable theories, in particular simple ones, and what can be said to other
mathematicians about a given simple theory.  main treats the basic example, the random graph.  It is characterised by its
extension property: for disjoint finite sets A and B of vertices some new vertex is joined to all of A and to none of B.

* Holds G φ c b says that the first-order formula φ in the language of graphs holds in G at the tuples c and b.
* TreeProperty is the property of Shelah whose absence, for all formulas, characterises simple theories.  A tree of parameters
  has the branches of ℕ → ℕ.  Along each branch the instances are finitely satisfiable, and any k instances at the
  children of one node are inconsistent.
* IndependenceProperty says that all patterns on finite sets of parameters occur.  It implies the order property, so a
  theory which has a formula with this property is not stable.
-/

namespace OMA.S_mo_306421

open FirstOrder

/-- The extension property of the random graph. -/
def IsRandom {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ A B : Finset V, Disjoint A B → ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, G.Adj a z) ∧ ∀ b ∈ B, ¬ G.Adj b z

/-- The formula φ(x; y) holds in G at x = c and y = b. -/
def Holds {V : Type} (G : SimpleGraph V) {n m : ℕ} (φ : Language.graph.Formula (Fin n ⊕ Fin m))
    (c : Fin n → V) (b : Fin m → V) : Prop :=
  @Language.Formula.Realize Language.graph V G.structure (Fin n ⊕ Fin m) φ (Sum.elim c b)

/-- The tree property of a relation between n-tuples and m-tuples. -/
def TreeProperty {V : Type} {n m : ℕ} (R : (Fin n → V) → (Fin m → V) → Prop) : Prop :=
  ∃ (k : ℕ) (a : List ℕ → Fin m → V),
    (∀ (s : List ℕ) (F : Finset ℕ), F.card = k → ¬ ∃ c, ∀ j ∈ F, R c (a (s ++ [j]))) ∧
    ∀ (g : ℕ → ℕ) (N : ℕ), ∃ c, ∀ i < N, R c (a ((List.range (i + 1)).map g))

/-- The independence property of a relation between n-tuples and m-tuples. -/
def IndependenceProperty {V : Type} {n m : ℕ} (R : (Fin n → V) → (Fin m → V) → Prop) : Prop :=
  ∃ b : ℕ → Fin m → V, ∀ F S : Finset ℕ, ∃ c, ∀ j ∈ F, (R c (b j) ↔ j ∈ S)

theorem main :
    -- there is a random graph on the natural numbers
    (∃ G : SimpleGraph ℕ, IsRandom G) ∧
    ∀ (V : Type) (G : SimpleGraph V), IsRandom G →
      -- no formula has the tree property: the theory is simple
      (∀ (n m : ℕ) (φ : Language.graph.Formula (Fin n ⊕ Fin m)), ¬ TreeProperty (Holds G φ)) ∧
      -- some formula has the independence property: the theory is not stable
      ∃ φ : Language.graph.Formula (Fin 1 ⊕ Fin 1), IndependenceProperty (Holds G φ) := by
  sorry

end OMA.S_mo_306421
