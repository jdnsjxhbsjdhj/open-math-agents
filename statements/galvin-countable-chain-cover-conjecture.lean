import Mathlib

/-!
# Galvin's conjecture on countable chain covers

Source: https://arxiv.org/abs/1110.6563 (F. G. Dorais, A note on conjectures of F. Galvin and R. Rado;
the conjecture is property C* of Definition 1.6 for the class of comparability graphs, and the open
question is stated on page 1 and before Question 1.9). Posed by F. Galvin, 1968.
Credit: @Pampasgras

Galvin's principle: for every uncountable partially ordered set `P`, if every subset of `P` of
cardinality `ℵ₁` is a union of countably many chains, then `P` is a union of countably many chains.
The question is whether this principle is consistent with ZFC.

What consistent means here. `ZFC + principle` is consistent if and only if it has a model (Gödel's
completeness theorem), and a consistent theory in a countable language has a countable model, so a
model on a type in `Type` exists as soon as any model exists. `main` therefore says: there are a type
`M` and a binary relation `E` on `M` (read `E x a` as: `x` is an element of `a`) such that `(M, E)`
satisfies every axiom of ZFC and satisfies Galvin's principle. The model need not be well-founded or
transitive. This is the form used on this site for other consistency questions (`erdos-1170`).

Everything in the principle is interpreted inside the model: posets, subsets, chains, functions, `ω`
and `ℵ₁` are elements of `M`, and all quantifiers range over `M`. Lean's own sets, cardinals and choice
axiom play no role in it. So `GalvinPrinciple E` is the truth in `(M, E)` of one first-order sentence
of the language of set theory. The axiom schemes of Separation and Replacement range over all
first-order formulas of that language (Mathlib's `FirstOrder.Language.Formula`), with parameters.

Large cardinals. `main` is an absolute consistency claim: no large cardinal is assumed in it, because
the question asks for consistency with ZFC. A positive answer is expected to need large cardinals, for this
reason: Galvin's principle for posets of dimension two is equivalent to Rado's Conjecture (Theorem 1.8 of
the source, due to Todorcevic), so the principle implies Rado's Conjecture. That conjecture is consistent
relative to a supercompact cardinal (S. Todorcevic, On a conjecture of R. Rado, J. London Math. Soc. 27 (1983)
1-8), and large cardinals are necessary for its consistency (the same paper, and S. Todorcevic, Conjectures of Rado and Chang
and cardinal arithmetic, 1993; see the introduction of the source). So `main` is not a statement that Lean's own
axioms are expected to prove. A relative consistency proof would give `main` from an extra hypothesis, for
example that ZFC with a supercompact cardinal has a model. A refutation of the principle in ZFC would give
the negation of `main`.
-/

namespace OMA.S_galvin_countable_chain_cover_conjecture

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

/-- `f` is a bijective function from `a` to `b`. -/
def IsBijection (f a b : M) : Prop :=
  IsInjection E f a b ∧ ∀ y, E y b → ∃ x, Related E f x y

/-! ### The axioms of ZFC -/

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

/-- Every set of nonempty sets has a choice function. -/
def Choice : Prop :=
  ∀ a, (∀ x, E x a → ∃ y, E y x) →
    ∃ f, IsFunctionOn E f a ∧ ∀ x y, Related E f x y → E y x

/-- `(M, E)` is a model of ZFC. -/
def ModelsZFC : Prop :=
  Extensionality E ∧ EmptySet E ∧ Pairing E ∧ Union E ∧ PowerSet E ∧ Infinity E ∧ Foundation E ∧
    Separation E ∧ Replacement E ∧ Choice E

/-! ### Galvin's principle inside the model -/

/-- `w = ω`: the least inductive set. -/
def IsOmega (w : M) : Prop := IsInductive E w ∧ ∀ b, IsInductive E b → IsSubset E w b

/-- There is an injection from `a` to `ω`. Finite sets are countable. -/
def IsCountable (a : M) : Prop := ∃ w f, IsOmega E w ∧ IsInjection E f a w

/-- `a` is a transitive set. -/
def IsTransitive (a : M) : Prop := ∀ x, E x a → IsSubset E x a

/-- `a` is a von Neumann ordinal: a transitive set of transitive sets (in the presence of Foundation
this is equivalent to: transitive and well-ordered by membership). -/
def IsOrdinal (a : M) : Prop := IsTransitive E a ∧ ∀ x, E x a → IsTransitive E x

/-- `a = ℵ₁`: an uncountable ordinal all of whose elements are countable. -/
def IsAlephOne (a : M) : Prop :=
  IsOrdinal E a ∧ ¬ IsCountable E a ∧ ∀ b, E b a → IsCountable E b

/-- `q` has cardinality `ℵ₁`. -/
def HasCardAlephOne (q : M) : Prop := ∃ a f, IsAlephOne E a ∧ IsBijection E f a q

/-- `r` is a (reflexive) partial order on the set `P`. -/
def IsPartialOrderOn (r P : M) : Prop :=
  (∀ p, E p r → ∃ x y, E x P ∧ E y P ∧ IsOrderedPair E p x y) ∧
  (∀ x, E x P → Related E r x x) ∧
  (∀ x y, Related E r x y → Related E r y x → x = y) ∧
  ∀ x y z, Related E r x y → Related E r y z → Related E r x z

/-- Any two elements of `c` are comparable for the order `r`. -/
def IsChainFor (r c : M) : Prop :=
  ∀ x y, E x c → E y c → Related E r x y ∨ Related E r y x

/-- `q` is a union of countably many chains of `r`: there is a sequence `f` with domain `ω` whose
values are subsets of `q`, are chains for `r`, and cover `q`. Repetitions and empty values are allowed, so finitely
many chains suffice. -/
def IsUnionOfCountablyManyChains (r q : M) : Prop :=
  ∃ w f, IsOmega E w ∧ IsFunctionOn E f w ∧
    (∀ n c, Related E f n c → IsSubset E c q ∧ IsChainFor E r c) ∧
    ∀ x, E x q → ∃ n c, Related E f n c ∧ E x c

/-- Galvin's principle in `(M, E)`: for every uncountable partially ordered set `(P, r)`, if every
subset of `P` of cardinality `ℵ₁` is a union of countably many chains, then so is `P`. -/
def GalvinPrinciple : Prop :=
  ∀ P r, IsPartialOrderOn E r P → ¬ IsCountable E P →
    (∀ q, IsSubset E q P → HasCardAlephOne E q → IsUnionOfCountablyManyChains E r q) →
      IsUnionOfCountablyManyChains E r P

end Model

/-- Galvin's principle is consistent with ZFC: some model of ZFC satisfies it. -/
theorem main : ∃ (M : Type) (E : M → M → Prop), ModelsZFC E ∧ GalvinPrinciple E := by
  sorry

end OMA.S_galvin_countable_chain_cover_conjecture
