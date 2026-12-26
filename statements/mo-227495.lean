import Mathlib

/- Dimension estimate for spaces of morphisms to a family, in the form of the obstruction theory lemma. Locally the space of relative morphisms is P / J, where P is the local ring of a smooth germ over the base of dimension h0 + dim S and the equations J carry an injective obstruction map: a residue field semilinear map from J to the obstruction space V = H1 with kernel inside m J. Then J needs at most dim V generators and dim P is at most dim P / J + dim V, so the space of morphisms has dimension at least h0 - h1 + dim S. If V vanishes then J = 0 (the smooth case of Namba). A single regular equation attains the bound. The construction of the germ and of its obstruction map from the analytic deformation problem is a hypothesis and is not formalised. -/
namespace OMA.S_mo_227495

open IsLocalRing

theorem main :
    (∀ (P : Type) [CommRing P] [IsNoetherianRing P] [IsLocalRing P]
      (J : Ideal P), J ≤ maximalIdeal P →
      ∀ (V : Type) [AddCommGroup V] [Module (ResidueField P) V] [Module.Finite (ResidueField P) V]
      (ob : J →ₛₗ[residue P] V),
      (∀ x : J, ob x = 0 → (x : P) ∈ maximalIdeal P * J) →
        Submodule.spanFinrank J ≤ Module.finrank (ResidueField P) V ∧
        ringKrullDim P ≤ ringKrullDim (P ⧸ J) + Module.finrank (ResidueField P) V ∧
        (∀ h0 dS : ℕ, ringKrullDim P = (h0 + dS : ℕ) →
          ((h0 + dS : ℕ) : WithBot ℕ∞) ≤
            ringKrullDim (P ⧸ J) + Module.finrank (ResidueField P) V) ∧
        (Module.finrank (ResidueField P) V = 0 → J = ⊥)) ∧
    (∀ (P : Type) [CommRing P] [IsNoetherianRing P] [IsLocalRing P] (x : P),
      IsSMulRegular P x → x ∈ maximalIdeal P →
        ringKrullDim (QuotSMulTop x P) + 1 = ringKrullDim P) := by
  sorry

end OMA.S_mo_227495
