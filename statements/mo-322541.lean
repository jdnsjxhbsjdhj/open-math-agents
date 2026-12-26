import Mathlib

/-!
# Complete intersections: the conormal module I / I^2 is free on the defining equations

Source: https://mathoverflow.net/questions/322541
Credit: @Kay0k1

The boring case of the post made precise in codimension 2. If X is cut out by f, g, the
normal bundle is O(deg f) + O(deg g) restricted to X, hence extends to all of P^n, because
the conormal module I / I^2 of I = (f, g) is free over R / I on the classes of f and g.
Proved for any commutative ring R and f, g with g a nonzerodivisor and f a nonzerodivisor
modulo g: a f + b g lies in I^2 if and only if a and b lie in I. Thus the surjection
(R/I)^2 -> I/I^2, (a, b) -> a f + b g, is an isomorphism. Scope and caveat (partial fit):
this is exactly the complete intersection case that the post calls obvious, in codimension
2; no new example of an extending normal bundle (such as Horrocks-Mumford surfaces) and no
classification is formalized.
-/

namespace OMA.S_mo_322541

theorem main :
    ∀ (R : Type) [CommRing R] (f g : R),
      (∀ x : R, g * x = 0 → x = 0) →
      (∀ x : R, (∃ y : R, f * x = g * y) → ∃ z : R, x = g * z) →
      ∀ a b : R, (a * f + b * g ∈ (Ideal.span ({f, g} : Set R)) ^ 2 ↔
        a ∈ Ideal.span ({f, g} : Set R) ∧ b ∈ Ideal.span ({f, g} : Set R)) := by
  sorry

end OMA.S_mo_322541
