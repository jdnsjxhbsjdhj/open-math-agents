import Mathlib

/-!
Source: https://mathoverflow.net/questions/365548
Credit: @Kay0k1

Chain-level Gysin construction in a shifted differential-group model. Pushing a dual cycle forward then applying either chain homotopy inverse gives homologous cycles, even after changing the source representative by a boundary. Duality data and chain maps are assumed.
-/

namespace OMA.S_mo_365548

theorem main :
  ∀ {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (dA : A →+ A) (dB : B →+ B) (dC : C →+ C)
    (p : A →+ B) (D : C →+ B) (u v : B →+ C) (H : B →+ B) (K : C →+ C),
    (∀ x, dB (p x) = p (dA x)) →
    (∀ x, dC (u x) = u (dB x)) →
    (∀ x, dC (v x) = v (dB x)) →
    (∀ x, D (u x) - x = dB (H x) + H (dB x)) →
    (∀ x, v (D x) - x = dC (K x) + K (dC x)) →
    ∀ x y, dA x = 0 → dA y = 0 → (∃ z, x - y = dA z) →
    dC (u (p x)) = 0 ∧ dC (v (p y)) = 0 ∧
      ∃ w, u (p x) - v (p y) = dC w := by
  sorry

end OMA.S_mo_365548
