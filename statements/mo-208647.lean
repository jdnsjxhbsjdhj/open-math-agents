import Mathlib

/-!
MathOverflow 208647: Adding a saturated ideal.

An ideal I on omega_1 is kappa-saturated when there is no family of kappa many
I-positive sets with pairwise intersections in I (an antichain of P(omega_1)/I).
The post asks about omega_2-saturated ideals. Scope: Ulam's theorem, which explains
why omega_2 is the strongest saturation one can ask for: every countably complete
ideal on omega_1 that contains the singletons and is proper admits omega_1 many
pairwise disjoint positive sets, so it is never omega_1-saturated. Consequences
formalized: (1) the abstract Ulam matrix theorem for any linear order whose initial
segments are countable and which is itself uncountable; (2) for omega_1 itself, an
antichain of disjoint positive sets indexed by all of omega_1; (3) no such ideal on
omega_1 is prime, i.e. omega_1 carries no countably complete nonprincipal ultrafilter.
Caveat: forcing, closed posets and the consistency question of the post are not
formalized.
-/

namespace OMA.S_mo_208647

/-- A countably complete ideal of subsets of X. -/
structure SigmaIdeal (X : Type) where
  carrier : Set (Set X)
  empty_mem : ∅ ∈ carrier
  down : ∀ s t : Set X, t ∈ carrier → s ⊆ t → s ∈ carrier
  iUnion_mem : ∀ f : ℕ → Set X, (∀ n, f n ∈ carrier) → (⋃ n, f n) ∈ carrier

/-- The ideal contains every singleton and is proper. -/
def Nontrivial {X : Type} (I : SigmaIdeal X) : Prop :=
  (∀ x : X, ({x} : Set X) ∈ I.carrier) ∧ (Set.univ : Set X) ∉ I.carrier

/-- The first uncountable ordinal, as a well ordered type. -/
abbrev Omega1 : Type := (Cardinal.aleph 1).ord.ToType

theorem main :
    (∀ (X : Type) [LinearOrder X], (∀ x : X, (Set.Iio x).Countable) →
      ¬ (Set.univ : Set X).Countable → ∀ I : SigmaIdeal X, Nontrivial I →
      ∃ S : Set X, ¬ S.Countable ∧ ∃ A : X → Set X,
        (∀ ξ ∈ S, A ξ ∉ I.carrier) ∧
        (∀ ξ ∈ S, ∀ η ∈ S, ξ ≠ η → Disjoint (A ξ) (A η))) ∧
    (∀ I : SigmaIdeal Omega1, Nontrivial I →
      ∃ A : Omega1 → Set Omega1, (∀ ξ, A ξ ∉ I.carrier) ∧
        (∀ ξ η, ξ ≠ η → Disjoint (A ξ) (A η))) ∧
    (∀ I : SigmaIdeal Omega1, Nontrivial I →
      ¬ (∀ s : Set Omega1, s ∈ I.carrier ∨ sᶜ ∈ I.carrier)) := by
  sorry

end OMA.S_mo_208647
