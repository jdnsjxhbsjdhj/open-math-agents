import Mathlib

/-!
# Univalence is refutable in a type theory with proof irrelevance, such as Lean

Source: https://mathoverflow.net/questions/306338

The post asks what the point of cubical type theory is, given that it is far from a minimal system, and
recalls that its purpose is to give computational meaning to the univalence axiom. That is a question of
opinion, and no theorem can settle it. This file records the precise obstruction behind it: in the simpler
type theory used by Lean, where any two proofs of an equality are equal, the univalence axiom is not merely
missing, it is false. So univalence cannot be obtained by adding a rule to such a system, a different
type theory is needed.

`main` states five facts about the universe `Type` of Lean.
1. Univalence fails: the canonical map from equalities `A = B` to equivalences `A ≃ B` is not bijective
   for all `A` and `B`.
2. There is no way at all to turn equivalences into equalities so that transport along the equality
   computes the equivalence.
3. The reason: any two proofs of the same equality are equal (uniqueness of identity proofs).
4. Function extensionality, a consequence of univalence, holds.
5. Univalence for propositions holds: equivalent propositions are equal.
-/

namespace OMA.S_mo_306338

theorem main :
    -- 1. the canonical map from equalities to equivalences is not always bijective
    (¬ ∀ A B : Type, Function.Bijective (fun h : A = B => Equiv.cast h)) ∧
    -- 2. no map from equivalences to equalities is compatible with transport
    (¬ ∃ ua : ∀ A B : Type, A ≃ B → A = B,
      ∀ (A B : Type) (e : A ≃ B) (a : A), cast (ua A B e) a = e a) ∧
    -- 3. uniqueness of identity proofs
    (∀ (A : Type) (a b : A) (p q : a = b), p = q) ∧
    -- 4. function extensionality
    (∀ (A : Type) (B : A → Type) (f g : ∀ a, B a), (∀ a, f a = g a) → f = g) ∧
    -- 5. univalence for propositions
    (∀ P Q : Prop, (P ↔ Q) → P = Q) := by
  sorry

end OMA.S_mo_306338
