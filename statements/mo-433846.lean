import Mathlib

/-!
Source: https://mathoverflow.net/questions/433846
Credit: @Kay0k1

Schreier rewriting for the stabilizer approach to handlebody groups. For a transitive action with a chosen transversal, consider edge labels satisfying the triangle relations. Every normalized system of such relations factors uniquely through the stabilizer in the sense of the displayed formula. No geometric disk-set identification or finite list of surface moves.
-/

namespace OMA.S_mo_433846

theorem main :
  ∀ {G X H : Type} [Group G] [MulAction G X] [Group H]
    (o : X) (r : X → G), r o = 1 → (∀ x, r x • o = x) →
    ∀ F : G → X → H, (∀ g h x, F (g*h) x = F g (h • x) * F h x) →
    (∀ x, F (r x) o = 1) →
    ∃! f : MulAction.stabilizer G o →* H,
      ∀ g x, ∀ h : MulAction.stabilizer G o,
        h.val = (r (g • x))⁻¹ * g * r x → f h = F g x := by
  sorry

end OMA.S_mo_433846
