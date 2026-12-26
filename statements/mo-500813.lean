import Mathlib

/-!
# The combinatorial core of the Kunen inconsistency: omega-Jonsson functions

Source: https://mathoverflow.net/questions/500813
Credit: @Kay0k1

Kunen showed that ZFC refutes a nontrivial elementary embedding j : V -> V (a Reinhardt
cardinal). The combinatorial ingredient of the proof is the Erdos-Hajnal theorem: for the
supremum lambda of the critical sequence there is a function f on the countably infinite subsets
of lambda such that every A of size lambda realises every value of lambda on its countably
infinite subsets. This file states that theorem in the case used by Kunen.

1. If 2 ^ lambda <= lambda ^ aleph_0, such a function exists.
2. The hypothesis of (1) holds whenever lambda is covered by countably many sets whose power
   sets have size at most lambda (strong limits of countable cofinality).
3. Such a lambda exists, so (1) and (2) are not vacuous.

Scope: this is the infinitary combinatorics only. Elementary embeddings, the class V and the
derivation of the contradiction from f are not formalised.
-/

namespace OMA.S_mo_500813

theorem main :
    (∀ (α : Type) [Infinite α], Cardinal.mk (Set α) ≤ Cardinal.mk (ℕ → α) →
      ∃ f : Set α → α, ∀ A : Set α, Cardinal.mk A = Cardinal.mk α → ∀ ξ : α,
        ∃ s : Set α, s ⊆ A ∧ s.Countable ∧ s.Infinite ∧ f s = ξ) ∧
    (∀ (α : Type) (B : ℕ → Set α), (⋃ n, B n) = Set.univ →
      (∀ n, Cardinal.mk (Set (B n)) ≤ Cardinal.mk α) →
      Cardinal.mk (Set α) ≤ Cardinal.mk (ℕ → α)) ∧
    (∃ (α : Type) (B : ℕ → Set α), Infinite α ∧ (⋃ n, B n) = Set.univ ∧
      ∀ n, Cardinal.mk (Set (B n)) ≤ Cardinal.mk α) := by
  sorry

end OMA.S_mo_500813
