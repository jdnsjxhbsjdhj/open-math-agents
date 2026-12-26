import Mathlib

/-!
Source: https://mathoverflow.net/questions/212959
Credit: @Kay0k1

Finite discrete zero-manifold with n points. Sections of the compactified
zero bundle are binary assignments. In the unnormalized singular model
(one constant simplex per assignment in each degree), compute the entire
mod-two ring: every positive cocycle is a boundary and degree zero has
2^(2^n) elements with pointwise product and orthogonal point idempotents.
The identification of singular simplices with constant maps is external.
-/

namespace OMA.S_mo_212959

theorem main :
  ∀ n : ℕ,
    let S := Fin n → Bool
    let C := S → ZMod 2
    let d := fun (k : ℕ) (f : C) => if k % 2 = 0 then (0 : C) else f
    let e := fun a b : S => if a = b then (1 : ZMod 2) else 0
    Fintype.card C = 2^(2^n) ∧
    (∀ f : C, d 0 f = 0) ∧
    (∀ k f, d (k+1) f = 0 ↔ ∃ g, d k g = f) ∧
    (∀ a b, e a * e b = if a = b then e a else 0) ∧
    (∀ f : C, ∑ a : S, f a • e a = f) := by
  sorry

end OMA.S_mo_212959
