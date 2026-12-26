import Mathlib

/-!
Source: https://mathoverflow.net/questions/487349
Credit: @Kay0k1

Genus one, rank one, zero twist. For abelian holonomies the surface
relation is automatic and conjugation trivial. Given the torus exterior
algebra presentation over a commutative coefficient ring (in particular
the circle representation ring), compute the product and characterize
units by the scalar term using an explicit inverse. The topological
Kunneth identification and nonzero twists are outside this calculation.
-/

namespace OMA.S_mo_487349

theorem main :
  ∀ (G : Type) [CommGroup G] (R : Type) [CommRing R],
    let E := R × R × R × R
    let m := fun a b : E =>
      (a.1*b.1, a.1*b.2.1+a.2.1*b.1, a.1*b.2.2.1+a.2.2.1*b.1,
       a.1*b.2.2.2+a.2.2.2*b.1+a.2.1*b.2.2.1-a.2.2.1*b.2.1)
    (∀ a b g : G, a*b*a⁻¹*b⁻¹ = 1 ∧ g*a*g⁻¹ = a) ∧
    (∀ a b c, m (m a b) c = m a (m b c)) ∧
    (∀ a, (∃ b, m a b = (1,0,0,0) ∧ m b a = (1,0,0,0)) ↔ IsUnit a.1) := by
  sorry

end OMA.S_mo_487349
