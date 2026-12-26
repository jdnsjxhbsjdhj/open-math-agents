import Mathlib

/- Degree zero descent in the monodromy model for locally constant sheaves. Invariants under the geometric subgroup are stable under arithmetic monodromy by normality. Arithmetic invariants are recovered by testing coset representatives on geometric invariants. No comparison for derived categories or higher cohomology. -/
namespace OMA.S_mo_456559

def fixedBy {G X : Type} [Group G] [MulAction G X] (H : Subgroup G) (x : X) :=
  ∀ h ∈ H, h • x = x

theorem main : ∀ (G X : Type) [Group G] [MulAction G X] (H : Subgroup G) [H.Normal]
    (R : Set G), (∀ g : G, ∃ r ∈ R, ∃ h ∈ H, g = r * h) →
    (∀ x : X, fixedBy H x → ∀ g : G, fixedBy H (g • x)) ∧
    ∀ x : X, (∀ g : G, g • x = x) ↔ fixedBy H x ∧ ∀ r ∈ R, r • x = x := by
  sorry

end OMA.S_mo_456559
