import Mathlib

/- Finite quotient transfer for cycle classes. For an equivariant additive map and a finite group, every invariant class in the image has an invariant preimage after multiplication by the group order. An invariant divisible target with surjective cycle map therefore has surjectivity on invariants. No arithmetic comparison or infinite Galois descent is assumed proved. -/
namespace OMA.S_mo_455114

theorem main : ∀ (G C H : Type) [Group G] [Fintype G] [AddCommGroup C]
    [AddCommGroup H] [DistribMulAction G C] [DistribMulAction G H]
    (cl : C →+ H), (∀ (g : G) c, cl (g • c) = g • cl c) →
    (∀ h : H, (∀ g : G, g • h = h) → (∃ c, cl c = h) →
      ∃ c : C, (∀ g : G, g • c = c) ∧ cl c = Fintype.card G • h) ∧
    (Function.Surjective cl →
      (∀ h : H, (∀ g : G, g • h = h) → ∃ k : H, (∀ g : G, g • k = k) ∧ Fintype.card G • k = h) →
      ∀ h : H, (∀ g : G, g • h = h) → ∃ c : C, (∀ g : G, g • c = c) ∧ cl c = h) := by
  sorry

end OMA.S_mo_455114
