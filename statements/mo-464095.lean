import Mathlib

/- Split principal bundle model for indexed families. A section and simple transitivity on fibers give a product equivalence over the base, hence reindexing all families of objects by base and group. No categorical descent or nonsplit IndCoh reconstruction is asserted. -/
namespace OMA.S_mo_464095



theorem main : ∀ (B E G C : Type) [Group G] [MulAction G E] (π : E → B) (s : B → E),
    (∀ b, π (s b) = b) → (∀ (g : G) x, π (g • x) = π x) →
    (∀ x y, π x = π y → ∃! g : G, g • x = y) →
    ∃ e : B × G ≃ E, (∀ b g, e (b,g) = g • s b) ∧
      (∀ p, π (e p) = p.1) ∧
      ∀ F : B → G → C, ∃! H : E → C, ∀ b g, H (e (b,g)) = F b g := by
  sorry

end OMA.S_mo_464095
