import Mathlib

/-!
# Sigma^2_1 statements about the reals that are decided by the Continuum Hypothesis

Source: https://mathoverflow.net/questions/353286

The post asks for Sigma^2_1 statements about the real line, that is statements of the form: there is a set A of reals with
ψ(A), where the quantifiers of ψ range over reals, whose status under CH is unknown. This file treats the other side:
classical Sigma^2_1 statements whose status under CH is known.

As usual in this context, a real is a function from the natural numbers to the natural numbers in parts 1 and 2. `join x y`
is the real coding a pair of reals, and `row c n` is the n-th member of the sequence of reals coded by c. All quantifiers in
`Sierpinski` range over reals and natural numbers, so that `∃ A, Sierpinski A` is a Sigma^2_1 statement.

`main` states:
1. CH is equivalent to a Sigma^2_1 statement, the decomposition of the plane of Sierpinski: there is a set A of pairs of reals
   such that each vertical section of A is countable and each horizontal section of the complement of A is countable.
2. (A scheme of Sigma^2_1 consequences of CH.) Let F x, for x a real, be sets of reals such that every real is in some F x and
   no countable number of the sets F x covers the reals. Under CH there is an uncountable set of reals which meets every
   F x in a countable set.
3. An instance, for the real line: under CH there is a Luzin set, that is an uncountable set of real numbers which meets every
   meagre set in a countable set.
-/

namespace OMA.S_mo_353286

/-- The real coding the pair `(x, y)`. -/
def join (x y : ℕ → ℕ) : ℕ → ℕ := fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)

/-- The `n`-th member of the sequence of reals coded by `c`. -/
def row (c : ℕ → ℕ) (n : ℕ) : ℕ → ℕ := fun k => c (Nat.pair n k)

/-- The set of pairs coded in `A` has countable vertical sections, and its complement has countable horizontal sections. -/
def Sierpinski (A : Set (ℕ → ℕ)) : Prop :=
  (∀ x : ℕ → ℕ, ∃ c : ℕ → ℕ, ∀ y : ℕ → ℕ, join x y ∈ A → ∃ n : ℕ, y = row c n) ∧
  (∀ y : ℕ → ℕ, ∃ c : ℕ → ℕ, ∀ x : ℕ → ℕ, join x y ∉ A → ∃ n : ℕ, x = row c n)

/-- The Continuum Hypothesis. -/
def CH : Prop := (Cardinal.aleph 1 : Cardinal.{0}) = Cardinal.continuum

theorem main :
    -- 1. CH is a Sigma^2_1 statement
    (CH ↔ ∃ A : Set (ℕ → ℕ), Sierpinski A) ∧
    -- 2. a scheme of consequences
    (CH → ∀ F : (ℕ → ℕ) → Set (ℕ → ℕ), (∀ y, ∃ x, y ∈ F x) → (∀ c : ℕ → ℕ → ℕ, ∃ y, ∀ n, y ∉ F (c n)) →
      ∃ A : Set (ℕ → ℕ), ¬ A.Countable ∧ ∀ x, (A ∩ F x).Countable) ∧
    -- 3. Luzin sets
    (CH → ∃ A : Set ℝ, ¬ A.Countable ∧ ∀ N : Set ℝ, IsMeagre N → (A ∩ N).Countable) := by
  sorry

end OMA.S_mo_353286
