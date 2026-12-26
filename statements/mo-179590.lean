import Mathlib

/-!
# Regular ordinals in countably closed classes

Source: https://mathoverflow.net/questions/179590

The post considers models M_n of ZFC with the same ordinals, closed under countable sequences, and ordinals α_n that are
regular cardinals in M_n. It asks for one countably closed model M of ZFC in which all the α_n are regular, first for
countably many models, then for two.

Here a model enters only through the class of its functions on ordinals, a class M of functions from ordinals to ordinals.
`CountablyClosed M` says that every countable sequence of ordinals, taken in the universe, is in M. `RegularIn M α` says that
no function of M maps some β < α to an unbounded subset of α.

`main` states:
1. If M is countably closed and α > ω is regular in M, then α has uncountable cofinality in the universe.
2. (The remark of the post on the Chang model.) If N is contained in all the M n, for instance the functions on ordinals in
   L(On^ω), then all the α n are regular in N.
3. (A case with a positive answer.) If all the α n are at most ω₁, then they are regular in the universe itself, so the universe
   is a countably closed class in which all of them are regular.
4. (An obstruction to amalgamation.) Let P be a preorder, in which κ indexes a cofinal family f and λ indexes a cofinal
   family g, such that no member of either family is below an earlier member. If κ and λ are regular in M, and M contains
   functions that compare the two families, then κ = λ.

In part 4, P can be any preorder on which the countably closed models agree, for instance the functions from ω to ω with
eventual domination, or the countable subsets of an ordinal with inclusion. If M_0 has such a family of length α_0, and M_1 has
one of length α_1 ≠ α_0, then no model of ZFC that contains both families can keep both ordinals regular, since it contains
the comparison functions.
-/

namespace OMA.S_mo_179590

open Ordinal

/-- Every countable sequence of ordinals of the universe is given by a function in `M`. -/
def CountablyClosed (M : Set (Ordinal.{0} → Ordinal.{0})) : Prop :=
  ∀ s : ℕ → Ordinal.{0}, ∃ f ∈ M, ∀ n : ℕ, f n = s n

/-- No function in `M` maps an ordinal `β < α` to an unbounded subset of `α`. -/
def RegularIn (M : Set (Ordinal.{0} → Ordinal.{0})) (α : Ordinal.{0}) : Prop :=
  ∀ β < α, ∀ f ∈ M, (∀ γ < β, f γ < α) → ∃ δ < α, ∀ γ < β, f γ < δ

theorem main :
    -- 1. uncountable cofinality in the universe
    (∀ (M : Set (Ordinal.{0} → Ordinal.{0})) (α : Ordinal.{0}), CountablyClosed M → ω < α → RegularIn M α →
      ∀ s : ℕ → Ordinal.{0}, (∀ n, s n < α) → ∃ δ < α, ∀ n, s n < δ) ∧
    -- 2. smaller classes, such as the Chang model
    (∀ (M : ℕ → Set (Ordinal.{0} → Ordinal.{0})) (α : ℕ → Ordinal.{0}), (∀ n, RegularIn (M n) (α n)) →
      ∀ N : Set (Ordinal.{0} → Ordinal.{0}), (∀ n, N ⊆ M n) → ∀ n, RegularIn N (α n)) ∧
    -- 3. ordinals up to the first uncountable one
    (∀ (M : ℕ → Set (Ordinal.{0} → Ordinal.{0})) (α : ℕ → Ordinal.{0}), (∀ n, CountablyClosed (M n)) →
      (∀ n, RegularIn (M n) (α n)) → (∀ n, ω ≤ α n ∧ α n ≤ ω_ 1) →
      CountablyClosed Set.univ ∧ ∀ n, RegularIn Set.univ (α n)) ∧
    -- 4. cofinal families of different regular lengths cannot be amalgamated
    (∀ (P : Type) [Preorder P] (M : Set (Ordinal.{0} → Ordinal.{0})) (κ l : Ordinal.{0}) (f g : Ordinal.{0} → P),
      (∀ ξ < κ, ∀ ξ' < ξ, ¬ f ξ ≤ f ξ') → (∀ ζ < l, ∀ ζ' < ζ, ¬ g ζ ≤ g ζ') →
      (∃ h ∈ M, ∀ ξ < κ, h ξ < l ∧ f ξ ≤ g (h ξ)) → (∃ h ∈ M, ∀ ζ < l, h ζ < κ ∧ g ζ ≤ f (h ζ)) →
      RegularIn M κ → RegularIn M l → κ = l) := by
  sorry

end OMA.S_mo_179590
