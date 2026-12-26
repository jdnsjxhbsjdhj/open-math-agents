import Mathlib

/-!
# Reflective Set Theory: Counter-Reflection follows from Reflection

Source: https://mathoverflow.net/questions/319127
Credit: @Kay0k1

A model of the language of RfST is a type M with a membership relation E and a constant v (the
class V of all sets). Formulas of the V-free language with equality and membership are coded with
de Bruijn indices, and Sat E D env f is satisfaction with every quantifier bounded by D.
Taking D to be everything gives f, and taking D to be membership in v gives the relativization of f.

Part 1 uses only the Reflection schema (with V nonempty, which is its parameter-free instance for
y = y): every V-free formula with parameters in V is absolute between V and the universe.
In particular every instance of Counter-Reflection holds, so that schema is redundant.

Part 2 adds Extensionality, Super-Transitivity, Foundation and two instances of Class
Comprehension: V is transitive, V is not a member of V, some member of a class is not a set, and
every object (including V) is a member of some object.
-/

namespace OMA.S_mo_319127

inductive Fml : Type
  | eq (i j : ℕ) : Fml
  | mem (i j : ℕ) : Fml
  | neg (f : Fml) : Fml
  | conj (f g : Fml) : Fml
  | ex (f : Fml) : Fml

def cons {M : Type} (y : M) (env : ℕ → M) : ℕ → M
  | 0 => y
  | n + 1 => env n

def Sat {M : Type} (E : M → M → Prop) (D : M → Prop) : Fml → (ℕ → M) → Prop
  | .eq i j, env => env i = env j
  | .mem i j, env => E (env i) (env j)
  | .neg f, env => ¬ Sat E D f env
  | .conj f g, env => Sat E D f env ∧ Sat E D g env
  | .ex f, env => ∃ y, D y ∧ Sat E D f (cons y env)

def Reflection {M : Type} (E : M → M → Prop) (v : M) : Prop :=
  ∀ (f : Fml) (env : ℕ → M), (∀ i, E (env i) v) →
    (∃ y, Sat E (fun _ => True) f (cons y env)) →
    ∃ y, E y v ∧ Sat E (fun _ => True) f (cons y env)

theorem main :
    (∀ (M : Type) (E : M → M → Prop) (v : M),
      Reflection E v → (∃ a, E a v) →
      ∀ (f : Fml) (env : ℕ → M), (∀ i, E (env i) v) →
        (Sat E (fun y => E y v) f env ↔ Sat E (fun _ => True) f env)) ∧
    (∀ (M : Type) (E : M → M → Prop) (v : M),
      Reflection E v → (∃ a, E a v) →
      (∀ a b : M, (∀ x, E x a ↔ E x b) → a = b) →
      (∀ x y : M, (∀ z, E z y → E z x) → E x v → E y v) →
      (∀ x : M, (∃ m, E m x) → ∃ y, E y x ∧ ∀ z, E z x → ¬ E z y) →
      (∀ a : M, ∃ t, ∀ y, E y t ↔ E y v ∧ E y a) →
      (∀ a : M, ∃ s, ∀ y, E y s ↔ E y v ∧ y = a) →
      (∀ x z : M, E x v → E z x → E z v) ∧
      ¬ E v v ∧
      (∃ c d : M, E c d ∧ ¬ E c v) ∧
      (∀ x : M, ∃ y, E x y)) := by
  sorry

end OMA.S_mo_319127
