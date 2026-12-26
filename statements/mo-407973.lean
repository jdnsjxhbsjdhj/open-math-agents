import Mathlib

/-!
Source: https://mathoverflow.net/questions/407973
Credit: @Kay0k1

Scoped step: Maurer-Cartan twisting squares to zero. In an associative ring with a parity
automorphism s (Koszul signs), an odd s-derivation d with d d = 0 and an odd Maurer-Cartan
element a (d a + a a = 0), the twisted operator D x = d x + a x - s(x) a satisfies D D = 0.
This is the classical dg algebraic twisting only; nothing is proved about operads in spectra.
-/

namespace OMA.S_mo_407973

theorem main :
  ∀ (A : Type) [Ring A] (s : A →+* A) (d : A →+ A) (a : A),
    (∀ x, s (s x) = x) → (∀ x, d (s x) = -s (d x)) →
    (∀ x y, d (x * y) = d x * y + s x * d y) → (∀ x, d (d x) = 0) →
    s a = -a → d a + a * a = 0 →
    ∀ x, d (d x + a * x - s x * a) + a * (d x + a * x - s x * a)
      - s (d x + a * x - s x * a) * a = 0 := by
  sorry

end OMA.S_mo_407973
