import Mathlib

/-!
# Antichains of cardinals in ZF without choice

Source: https://mathoverflow.net/questions/82972 (asked by Asher M. Kach)
Credit: @Pampasgras

Question: is there, for every set `S` of natural numbers with `1 ∈ S` and `0 ∉ S`, a model of ZF in which, for
every natural number `n`, there is a maximal antichain of cardinals of size `n` if and only if `n ∈ S`?
`main` states the positive answer.

Models. A model of ZF is a type `M` with a binary relation `E` (read `E x a` as: `x` is an element of `a`)
satisfying the axioms of ZF. It need not be well-founded or transitive. For fixed `S` the conditions on the
model are a set of first-order sentences in a countable language, so if there is any model there is a
countable one (Löwenheim–Skolem), and nothing is lost by taking `M` in `Type`. Lean itself has the
axiom of choice, so cardinals of the model must not be confused with Lean's cardinals: injections below are
elements of the model, and `ModelsZF` does not contain the axiom of choice.

Cardinals. As usual in ZF, cardinals are compared by `|a| ≤ |b|` if and only if there is an injection
from `a` to `b`. An antichain of size `n` is given by `n` sets representing its members, no two of which
are comparable. Such sets have distinct cardinals, so the antichain has exactly `n` members. It is
maximal if every set of the model is comparable with one of its members. Finite sets are included, as the source
intends: any single finite cardinal is then a maximal antichain, which is why `1 ∈ S` is
required, and the empty antichain is never maximal, which is why `0 ∉ S` is required (see the
comments of J. D. Hamkins and the asker). The number `n` is an actual natural number, also when the
model has nonstandard natural numbers.

Which sets `S`. The source writes: for each (infinite) subset. In the comments the asker is also interested in
finite sets such as `{1, 2}`, and here `S` is arbitrary. The version for infinite `S` only is
equivalent, by the compactness theorem: for each `n` the existence of a maximal antichain of size `n`
is a single first-order sentence, and finitely many of these conditions cannot tell `S` from the infinite set `S ∪ {n | n > N}`
for large `N`.
-/

namespace OMA.S_mo_82972

open FirstOrder

universe u

/-- The only non-logical symbol of set theory is the binary membership relation. -/
inductive MemSymbol : ℕ → Type
  | mem : MemSymbol 2

/-- The first-order language of set theory. Equality is a logical symbol. -/
def setLanguage : Language where
  Functions := fun _ => Empty
  Relations := MemSymbol

section Model

/- `M` is the domain of the structure and `E x a` is read as: `x` is an element of `a`. -/
variable {M : Type u} (E : M → M → Prop)

/-- The structure `(M, E)` for the language of set theory. -/
abbrev setStructure : setLanguage.Structure M where
  funMap := fun f _ => Empty.elim f
  RelMap := fun r v => match r with
    | .mem => E (v 0) (v 1)

/-- The formula `φ` with free variables `0, …, n - 1` is true in `(M, E)` under the assignment `v`. -/
def Satisfies {n : ℕ} (φ : setLanguage.Formula (Fin n)) (v : Fin n → M) : Prop :=
  letI := setStructure E
  φ.Realize v

/-! ### Basic notions inside the model -/

/-- `a` has no elements. -/
def IsEmptySet (a : M) : Prop := ∀ x, ¬ E x a

/-- `a ⊆ b`. -/
def IsSubset (a b : M) : Prop := ∀ x, E x a → E x b

/-- `p = {a, b}`. -/
def IsPair (p a b : M) : Prop := ∀ x, E x p ↔ x = a ∨ x = b

/-- `s = a ∪ {a}`. -/
def IsSuccessor (s a : M) : Prop := ∀ x, E x s ↔ E x a ∨ x = a

/-- `a` contains the empty set and is closed under `x ↦ x ∪ {x}`. -/
def IsInductive (a : M) : Prop :=
  (∃ e, IsEmptySet E e ∧ E e a) ∧ ∀ x, E x a → ∃ s, IsSuccessor E s x ∧ E s a

/-- `p` is the Kuratowski ordered pair `(a, b) = {{a}, {a, b}}`. -/
def IsOrderedPair (p a b : M) : Prop :=
  ∃ l r, IsPair E l a a ∧ IsPair E r a b ∧ IsPair E p l r

/-- `(a, b) ∈ r`: the elements `a` and `b` are related by the binary relation `r` of the model. -/
def Related (r a b : M) : Prop := ∃ p, IsOrderedPair E p a b ∧ E p r

/-- `f` is a function with domain `a`: a set of ordered pairs with first coordinate in `a`, and every
element of `a` has exactly one value. -/
def IsFunctionOn (f a : M) : Prop :=
  (∀ p, E p f → ∃ x y, E x a ∧ IsOrderedPair E p x y) ∧ ∀ x, E x a → ∃! y, Related E f x y

/-- `f` is an injective function from `a` to `b`. -/
def IsInjection (f a b : M) : Prop :=
  IsFunctionOn E f a ∧ (∀ x y, Related E f x y → E y b) ∧
    ∀ x x' y, Related E f x y → Related E f x' y → x = x'

/-! ### The axioms of ZF -/

/-- Sets with the same elements are equal. -/
def Extensionality : Prop := ∀ a b, (∀ x, E x a ↔ E x b) → a = b

/-- There is a set without elements. -/
def EmptySet : Prop := ∃ a, IsEmptySet E a

/-- `{a, b}` exists. -/
def Pairing : Prop := ∀ a b, ∃ p, IsPair E p a b

/-- The union of the elements of `a` exists. -/
def Union : Prop := ∀ a, ∃ b, ∀ x, E x b ↔ ∃ y, E y a ∧ E x y

/-- The set of all subsets of `a` exists. -/
def PowerSet : Prop := ∀ a, ∃ b, ∀ x, E x b ↔ IsSubset E x a

/-- There is an inductive set. -/
def Infinity : Prop := ∃ a, IsInductive E a

/-- Every nonempty set has an element disjoint from it. -/
def Foundation : Prop := ∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y a → ¬ E y x

/-- For every first-order formula `φ`, all parameters `v` and every set `a`, the set
`{x ∈ a | φ(x, v)}` exists. Variable `0` of `φ` is the element, the other variables are parameters. -/
def Separation : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) (v : Fin n → M) (a : M),
    ∃ b, ∀ x, E x b ↔ E x a ∧ Satisfies E φ (Fin.cons x v)

/-- For every first-order formula `φ`, all parameters `v` and every set `a`: if for every `x ∈ a`
there is exactly one `y` with `φ(x, y, v)`, then the set of all these `y` exists. Variable `0` of `φ` is
the argument, variable `1` the value, the other variables are parameters. -/
def Replacement : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2))) (v : Fin n → M) (a : M),
    (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y v))) →
      ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y v))

/-- `(M, E)` is a model of ZF. The axiom of choice is not among the axioms. -/
def ModelsZF : Prop :=
  Extensionality E ∧ EmptySet E ∧ Pairing E ∧ Union E ∧ PowerSet E ∧ Infinity E ∧ Foundation E ∧
    Separation E ∧ Replacement E

/-! ### Cardinals inside the model -/

/-- `|a| ≤ |b|`: some element of the model is an injection from `a` to `b`. -/
def CardLE (a b : M) : Prop := ∃ f, IsInjection E f a b

/-- In `(M, E)` there is a maximal antichain of cardinals with exactly `n` members, represented by the
sets `A 0, …, A (n - 1)`: they are pairwise incomparable, and every set is comparable with one of them. -/
def HasMaximalAntichainOfSize (n : ℕ) : Prop :=
  ∃ A : Fin n → M, (∀ i j, i ≠ j → ¬ CardLE E (A i) (A j)) ∧
    ∀ b, ∃ i, CardLE E b (A i) ∨ CardLE E (A i) b

end Model

/-- For every set `S` of natural numbers containing `1` but not `0` there is a model of ZF in which the sizes
of the finite maximal antichains of cardinals are exactly the elements of `S`. -/
theorem main : ∀ S : Set ℕ, 1 ∈ S → 0 ∉ S →
    ∃ (M : Type) (E : M → M → Prop), ModelsZF E ∧
      ∀ n : ℕ, HasMaximalAntichainOfSize E n ↔ n ∈ S := by
  sorry

end OMA.S_mo_82972
