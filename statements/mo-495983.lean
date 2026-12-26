import Mathlib

/-!
# Kripke-Platek set theory without collection

Source: https://mathoverflow.net/questions/495983
Credit: @Kay0k1

The post asks which principle of KP plays the role of the axioms of ID_1, suggests Sigma-collection, and
asks what remains when Sigma-collection is removed, noting that it is usually derivable and that one may
need a version of KP in which it is not.

Bounded formulas are given by a deep embedding with variables indexed by the natural numbers.

1. In every structure with pairing and union, Delta_0-collection and Sigma_1-collection are equivalent.
   So removing Sigma-collection from KP means removing the axiom of Delta_0-collection.
2. The sets of rank below omega + omega satisfy all other axioms of KP with infinity, in the strong form
   with separation and foundation for arbitrary predicates, and also the power set axiom.
3. In this structure Delta_0-collection fails, and so does Sigma_1-collection.
-/

namespace OMA.S_mo_495983

universe u

/-- Bounded formulas in the language of set theory. -/
inductive D0 : Type
  | mem (i j : ℕ) : D0
  | eq (i j : ℕ) : D0
  | neg (φ : D0) : D0
  | and (φ ψ : D0) : D0
  /-- For all x_i in x_j. -/
  | all (i j : ℕ) (φ : D0) : D0

/-- Satisfaction in a structure with one binary relation. -/
def D0.sat {M : Type u} (E : M → M → Prop) : D0 → (ℕ → M) → Prop
  | .mem i j, v => E (v i) (v j)
  | .eq i j, v => v i = v j
  | .neg φ, v => ¬ φ.sat E v
  | .and φ ψ, v => φ.sat E v ∧ ψ.sat E v
  | .all i j φ, v => ∀ x, E x (v j) → φ.sat E (Function.update v i x)

section schemes
variable {M : Type u} (E : M → M → Prop)

def Extensionality : Prop := ∀ a b, (∀ x, E x a ↔ E x b) → a = b

def Pairing : Prop := ∀ a b, ∃ c, ∀ x, E x c ↔ x = a ∨ x = b

def Union : Prop := ∀ a, ∃ c, ∀ x, E x c ↔ ∃ y, E y a ∧ E x y

/-- There is a set containing the empty set and closed under x ↦ x ∪ {x}. -/
def Infinity : Prop := ∃ w, (∃ e, E e w ∧ ∀ x, ¬ E x e) ∧
  ∀ x, E x w → ∃ s, E s w ∧ ∀ z, E z s ↔ E z x ∨ z = x

def PowerSet : Prop := ∀ a, ∃ c, ∀ x, E x c ↔ ∀ z, E z x → E z a

/-- Separation for arbitrary predicates. -/
def FullSeparation : Prop := ∀ (P : M → Prop) a, ∃ c, ∀ x, E x c ↔ E x a ∧ P x

/-- Foundation, as induction along E for arbitrary predicates. -/
def FullFoundation : Prop := ∀ P : M → Prop, (∀ x, (∀ y, E y x → P y) → P x) → ∀ x, P x

/-- Delta_0-collection: variable 0 ranges over a, variable 1 is collected, the others are parameters. -/
def D0Collection : Prop := ∀ (φ : D0) (v : ℕ → M) (a : M),
  (∀ x, E x a → ∃ y, φ.sat E (Function.update (Function.update v 0 x) 1 y)) →
  ∃ b, ∀ x, E x a → ∃ y, E y b ∧ φ.sat E (Function.update (Function.update v 0 x) 1 y)

/-- Sigma_1-collection: the same for formulas ∃ x_2, φ with φ bounded. -/
def S1Collection : Prop := ∀ (φ : D0) (v : ℕ → M) (a : M),
  (∀ x, E x a → ∃ y z, φ.sat E
    (Function.update (Function.update (Function.update v 0 x) 1 y) 2 z)) →
  ∃ b, ∀ x, E x a → ∃ y, E y b ∧ ∃ z, φ.sat E
    (Function.update (Function.update (Function.update v 0 x) 1 y) 2 z)

end schemes

/-- The sets of rank below omega + omega. -/
def H : Type 1 := {x : ZFSet.{0} // x.rank < Ordinal.omega0 + Ordinal.omega0}

/-- Membership on H. -/
def H.E (x y : H) : Prop := x.1 ∈ y.1

theorem main :
    (∀ (M : Type u) (E : M → M → Prop), Pairing E → Union E → (D0Collection E ↔ S1Collection E)) ∧
    (Extensionality H.E ∧ Pairing H.E ∧ Union H.E ∧ Infinity H.E ∧ PowerSet H.E ∧
      FullSeparation H.E ∧ FullFoundation H.E) ∧
    ¬ D0Collection H.E ∧ ¬ S1Collection H.E := by
  sorry

end OMA.S_mo_495983
