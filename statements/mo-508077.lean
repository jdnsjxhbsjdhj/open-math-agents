import Mathlib

/-!
Source: https://mathoverflow.net/questions/508077
Credit: @Kay0k1

Support lemma for the Milnor commutator construction on a 4 + 3 dimensional chart. Two fiber rotations preserving the separate radii have commutator supported in the product of closed unit balls. This gives a chart homeomorphism for continuous rotation families packaged as homeomorphisms. Smoothness and a nonzero mapping class are not proved.
-/

namespace OMA.S_mo_508077

def twist {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (A B : (E × F) ≃ₜ (E × F)) :=
  ((A.trans B).trans A.symm).trans B.symm

theorem main :
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
    (A B : (E × F) ≃ₜ (E × F)),
    (∀ p, ‖(A p).2‖ = ‖p.2‖) → (∀ p, ‖(B p).1‖ = ‖p.1‖) →
    (∀ p, 1 ≤ ‖p.1‖ → A p = p) → (∀ p, 1 ≤ ‖p.2‖ → B p = p) →
    ∀ p, twist A B p ≠ p → ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 := by
  sorry

end OMA.S_mo_508077
