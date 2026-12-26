import Mathlib

/-!
Source: https://mathoverflow.net/questions/420709
Credit: @Kay0k1

Degree −1 algebra of the localized logarithm. Given localization q, the comparison equivalence e and logarithm L, compute the kernel as a pullback and the full image when q is surjective. No spectrum construction or calculation of q is assumed available from Lean.
-/

namespace OMA.S_mo_420709

theorem main :
  ∀ (P U V R : Type) [AddCommGroup P] [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup R] (q : P →+ V) (e : U ≃+ V) (L : U →+ R),
    ∃! f : P →+ R, (∀ x u, q x = e u → f x = L u) ∧
      (∀ x, f x = 0 ↔ ∃ u, L u = 0 ∧ e u = q x) ∧
      (Function.Surjective q → Set.range f = Set.range L) := by
  sorry

end OMA.S_mo_420709
