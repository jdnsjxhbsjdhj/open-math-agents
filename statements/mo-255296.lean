import Mathlib

/-!
# The first step of the standard argument: a finitely axiomatizable union of a chain collapses

Source: https://mathoverflow.net/questions/255296

The post asks whether finite axiomatizability of IDelta_0 has a consequence for the linear time hierarchy
like the one finite axiomatizability of T_2 has for the polynomial hierarchy, and why the standard proof does
not carry over. That proof starts from the fact that T_2 is the union of the increasing chain of its
fragments, so that if T_2 is finitely axiomatizable then it is equal to one of the fragments. The same holds
for IDelta_0, the union of the increasing chain IE_0, IE_1, IE_2, ... of its fragments.

This file proves this first step in general, by the compactness theorem, for any first order language and any
increasing chain of theories `T 0`, `T 1`, ... with union `U`. Theories are compared by the sentences they
imply (semantic consequence, which equals provability by the completeness theorem).

`main` states:
1. If `U` implies the same sentences as a finite set `F` of sentences, then `U` implies the same sentences as
   one of the theories `T i`.
2. Equivalently: if for every i some consequence of `U` is not a consequence of `T i` (the chain does not
   collapse), then `U` is not finitely axiomatizable.
-/

namespace OMA.S_mo_255296

open FirstOrder FirstOrder.Language

theorem main : ∀ (L : FirstOrder.Language.{0, 0}) (T : ℕ → L.Theory), Monotone T →
    (∀ F : Finset L.Sentence,
      (∀ φ : L.Sentence, (⋃ i, T i) ⊨ᵇ φ ↔ (F : L.Theory) ⊨ᵇ φ) →
      ∃ i : ℕ, ∀ φ : L.Sentence, (⋃ j, T j) ⊨ᵇ φ ↔ T i ⊨ᵇ φ) ∧
    ((∀ i : ℕ, ∃ φ : L.Sentence, (⋃ j, T j) ⊨ᵇ φ ∧ ¬ T i ⊨ᵇ φ) →
      ¬ ∃ F : Finset L.Sentence, ∀ φ : L.Sentence, (⋃ i, T i) ⊨ᵇ φ ↔ (F : L.Theory) ⊨ᵇ φ) := by
  sorry

end OMA.S_mo_255296
