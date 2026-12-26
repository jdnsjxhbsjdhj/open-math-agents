import Mathlib

/-!
# Addresses of recursive well-orderings: a non-recursive transition map at order type omega

Source: https://mathoverflow.net/questions/282437

Part (3) of the post attaches to a recursive well-ordering of the naturals of order type alpha
its address function, the unique order preserving bijection from alpha onto the naturals with
that ordering, and to a function F on ordinals its representation f, defined by
f (address x) = address (F x). Part (c) asks for two address-like bijections A1, A2 from alpha
to the naturals whose transition map P, with P (A1 x) = A2 x, is not recursive.

main (case alpha = omega, A1 the identity, i.e. the address of the standard ordering): there is
a computable strict well-ordering lt of the naturals of order type omega such that its address
function A (unique by well-orderedness, here quantified universally) is not computable, so the
transition map P = A is not recursive; moreover the representation of the successor function
x + 1 with respect to lt is not computable either, although its representation in the standard
ordering is the successor itself.
-/

namespace OMA.S_mo_282437

theorem main :
    ∃ lt : ℕ → ℕ → Bool, Computable₂ lt ∧
      IsWellOrder ℕ (fun a b => lt a b = true) ∧
      (∃ A : ℕ ≃ ℕ, ∀ x y : ℕ, x < y ↔ lt (A x) (A y) = true) ∧
      ∀ A : ℕ ≃ ℕ, (∀ x y : ℕ, x < y ↔ lt (A x) (A y) = true) →
        ¬ Computable (⇑A) ∧
        ∀ f : ℕ → ℕ, (∀ x : ℕ, f (A x) = A (x + 1)) → ¬ Computable f := by
  sorry

end OMA.S_mo_282437
