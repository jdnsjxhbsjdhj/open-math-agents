import Mathlib

/-!
Source: https://mathoverflow.net/questions/143778
Credit: @Kay0k1

Group-theoretic core of the Andre maximality result quoted in the question: if a normal subgroup H (the connected monodromy group) together with a commutative subgroup T (the Mumford-Tate torus of a CM point) generates G (the generic Mumford-Tate group), then the derived group of G lies in H; so if also H lies in the derived group, then H equals it (monodromy is maximal). Abstract groups only; algebraic groups, variations of Hodge structure, existence of CM points and the other maximality phenomena asked about are not formalized.
-/

namespace OMA.S_mo_143778

theorem main :
  ∀ (G : Type) [Group G] (H T : Subgroup G), H.Normal →
    (∀ a ∈ T, ∀ b ∈ T, a * b = b * a) → H ⊔ T = ⊤ →
    commutator G ≤ H ∧ (H ≤ commutator G → H = commutator G) := by
  sorry

end OMA.S_mo_143778
