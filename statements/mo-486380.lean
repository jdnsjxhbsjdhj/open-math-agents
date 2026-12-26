import Mathlib

/-!
# A full support product of length ω that adds a real although no finite stage does

Source: https://mathoverflow.net/questions/486380

The post asks whether a full support iteration of length ω of proper (or semiproper) forcings can add
reals when no finite stage adds reals. `main` shows what happens without properness: there are
forcings Q_0, Q_1, … in the ground model such that no finite product Q_0 × … × Q_(n-1) adds reals, but
the full support product of all Q_n adds a real. A product is the iteration in which each step uses a
forcing from the ground model. The forcings shoot clubs through a decreasing sequence of stationary
subsets of ω₁. In contrast, countably closed forcings never give such an example.

A stronger condition is a smaller one.
-/

namespace OMA.S_mo_486380

open Cardinal

/-- The first uncountable ordinal, as a well-ordered type. -/
abbrev W1 : Type := (ℵ₁ : Cardinal.{0}).ord.ToType

/-- A name for a function from `ℕ` to `Bool`, that is for a real: for every `n` two disjoint downward
closed sets of conditions, those that decide the value at `n` to be `true` and `false`, with dense
union. -/
structure RealName (P : Type*) [Preorder P] where
  A : ℕ → Bool → Set P
  lower : ∀ n b, IsLowerSet (A n b)
  disjoint : ∀ n p, p ∈ A n true → p ∈ A n false → False
  dense : ∀ n p, ∃ q ≤ p, ∃ b, q ∈ A n b

/-- `p` forces that the value of the name `τ` at `n` is `b`. -/
def Forces {P : Type*} [Preorder P] (τ : RealName P) (p : P) (n : ℕ) (b : Bool) : Prop :=
  ∀ q ≤ p, ∃ r ≤ q, r ∈ τ.A n b

/-- `p` forces that the name `τ` equals the ground model real `x`. -/
def ForcesEq {P : Type*} [Preorder P] (τ : RealName P) (p : P) (x : ℕ → Bool) : Prop :=
  ∀ n, Forces τ p n (x n)

/-- `P` adds no reals: for every name for a real, the conditions that force it to be equal to a ground
model real are dense. -/
def AddsNoReals (P : Type*) [Preorder P] : Prop :=
  ∀ τ : RealName P, ∀ p, ∃ q ≤ p, ∃ x, ForcesEq τ q x

/-- `P` adds a real: some name for a real is not forced by any condition to be equal to a ground model
real. -/
def AddsReal (P : Type*) [Preorder P] : Prop :=
  ∃ τ : RealName P, ∀ p, ∀ x, ¬ ForcesEq τ p x

/-- `P` is countably closed: every decreasing sequence of conditions has a lower bound. -/
def CountablyClosed (P : Type*) [Preorder P] : Prop :=
  ∀ s : ℕ → P, Antitone s → ∃ q, ∀ n, q ≤ s n

/-- The forcing that shoots a club through `S ⊆ ω₁`: the conditions are the countable closed subsets of
`S`. -/
structure ClubShooting (S : Set W1) where
  carrier : Set W1
  sub : carrier ⊆ S
  countable : carrier.Countable
  closed : ∀ t ⊆ carrier, t.Nonempty → ∀ x, IsLUB t x → x ∈ carrier

/-- A condition is stronger if it is an end extension. -/
instance (S : Set W1) : Preorder (ClubShooting S) where
  le d c := c.carrier ⊆ d.carrier ∧ ∀ x ∈ d.carrier, ∀ y ∈ c.carrier, x ≤ y → x ∈ c.carrier
  le_refl c := ⟨subset_rfl, fun _ hx _ _ _ => hx⟩
  le_trans a b c hab hbc := ⟨hbc.1.trans hab.1, fun x hx y hy hxy =>
    hbc.2 x (hab.2 x hx y (hbc.1 hy) hxy) y hy hxy⟩

theorem main :
    -- club shooting forcings: no finite stage adds reals, the full support limit does
    (∃ S : ℕ → Set W1,
      (∀ n, S (n + 1) ⊆ S n) ∧ (∀ n, IsStationary (S n)) ∧ (∀ n, IsStationary (S n \ S (n + 1))) ∧
      (∀ n : ℕ, AddsNoReals (∀ i : Fin n, ClubShooting (S i))) ∧
      AddsReal (∀ i : ℕ, ClubShooting (S i))) ∧
    -- countably closed forcings: the full support limit adds no reals
    (∀ (Q : ℕ → Type) [∀ i, Preorder (Q i)], (∀ i, CountablyClosed (Q i)) →
      AddsNoReals (∀ i, Q i)) := by
  sorry

end OMA.S_mo_486380
