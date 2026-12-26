import Mathlib

/-!
# The full satisfaction class is a new second-order object (Tarski, with parameters)

Source: https://mathoverflow.net/questions/351575

The post asks what second-order set theory gives that first-order ZFC does not, and singles
out the full truth predicate: one expects it to exist as a class, although by the theorem of
Tarski it cannot be defined in any first-order way. main makes this precise.

Conventions. A formula with one free variable and n parameters is a formula with free
variables Fin (n + 1): variable 0 is the free variable, variables 1 .. n are the parameter
slots. A coding is an arbitrary function from such formulas to elements of the structure.
A candidate truth definition is a formula with free variables Fin (n + 2): variable 0 holds
the code, variable 1 the object, the remaining ones the parameters.

1. In every structure, for every coding and every choice of parameters, no formula with those
   parameters defines satisfaction for formulas with those parameters.
2. If the coding is injective, the satisfaction relation nevertheless exists as a relation on
   the structure (a second-order object, a class).
3. Any such satisfaction class yields, by comprehension, a class that is not first-order
   definable with parameters: the diagonal class of all a such that a is not satisfied by a.
4. Item 1 for the universe of sets (ZFSet with membership) in the language of set theory.

Scope: this is the semantic Tarski theorem and the existence of the truth class. It does not
exhibit a specific first-order sentence about sets that is independent of ZFC, and class
theories such as Kelley-Morse and their consistency strength are not formalized.
-/

namespace OMA.S_mo_351575

/-- Relation symbols of the language of set theory: a single binary symbol for membership. -/
inductive SetRel : ℕ → Type
  | mem : SetRel 2

/-- The language of set theory: no function symbols and one binary relation symbol. -/
def setLang : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := SetRel

/-- The interpretation of the membership symbol in the universe of sets. -/
def memRel : {n : ℕ} → SetRel n → (Fin n → ZFSet.{0}) → Prop
  | _, SetRel.mem, x => x 0 ∈ x 1

/-- The universe of sets with membership, as a structure for the language of set theory. -/
instance setStructure : setLang.Structure ZFSet.{0} where
  funMap := fun f _ => Empty.elim f
  RelMap := fun r x => memRel r x

theorem main :
    (∀ (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] (n : ℕ)
        (code : L.Formula (Fin (n + 1)) → M) (q : Fin n → M),
        ¬ ∃ ψ : L.Formula (Fin (n + 2)), ∀ (φ : L.Formula (Fin (n + 1))) (a : M),
          ψ.Realize (Fin.cons (code φ) (Fin.cons a q : Fin (n + 1) → M) : Fin (n + 2) → M) ↔
            φ.Realize (Fin.cons a q : Fin (n + 1) → M)) ∧
    (∀ (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] (n : ℕ)
        (code : L.Formula (Fin (n + 1)) → M), Function.Injective code →
        ∃ S : M → (Fin (n + 1) → M) → Prop,
          ∀ (φ : L.Formula (Fin (n + 1))) (v : Fin (n + 1) → M),
            S (code φ) v ↔ φ.Realize v) ∧
    (∀ (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] (n : ℕ)
        (code : L.Formula (Fin (n + 1)) → M) (S : M → (Fin (n + 1) → M) → Prop),
        (∀ (φ : L.Formula (Fin (n + 1))) (v : Fin (n + 1) → M),
          S (code φ) v ↔ φ.Realize v) →
        ∀ q : Fin n → M, ¬ ∃ θ : L.Formula (Fin (n + 1)), ∀ a : M,
          θ.Realize (Fin.cons a q : Fin (n + 1) → M) ↔
            ¬ S a (Fin.cons a q : Fin (n + 1) → M)) ∧
    (∀ (n : ℕ) (code : setLang.Formula (Fin (n + 1)) → ZFSet.{0}) (q : Fin n → ZFSet.{0}),
        ¬ ∃ ψ : setLang.Formula (Fin (n + 2)),
          ∀ (φ : setLang.Formula (Fin (n + 1))) (a : ZFSet.{0}),
            ψ.Realize (Fin.cons (code φ) (Fin.cons a q : Fin (n + 1) → ZFSet.{0}) :
                Fin (n + 2) → ZFSet.{0}) ↔
              φ.Realize (Fin.cons a q : Fin (n + 1) → ZFSet.{0})) := by
  sorry

end OMA.S_mo_351575
