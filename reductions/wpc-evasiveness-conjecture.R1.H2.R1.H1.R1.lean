import OMAReductions.R_wpc_evasiveness_conjecture_R1_H2_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_wpc_evasiveness_conjecture_R1_H2_R1_H1_R1

open OMA.S_wpc_evasiveness_conjecture
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ q r : ℕ, q ≤ 300 → Nat.Prime q → Nat.Prime r → 2 < r → r < q →
    (∃ a : ℕ, q - 1 = 2 ^ a) → (∃ b : ℕ, r - 1 = 2 ^ b) →
    ∀ P : SimpleGraph (Fin (q * r)) → Prop, NontrivialMonotoneProperty (q * r) P →
      (∃ G : SimpleGraph (Fin (q * r)), ¬ P G ∧ q * r * (q + r - 2) / 2 ≤ G.edgeSet.ncard) →
      (∃ G : SimpleGraph (Fin (q * r)), P G ∧ G.edgeSet.ncard ≤ q * r * (q - 1) * (r - 1) / 2) →
      ∀ t : DTree (q * r), (∀ G, t.eval G = true ↔ P G) → (q * r).choose 2 ≤ t.depth

def H2 : Prop :=
  ∀ q r : ℕ, 300 < q → Nat.Prime q → Nat.Prime r → 2 < r → r < q →
    (∃ a : ℕ, q - 1 = 2 ^ a) → (∃ b : ℕ, r - 1 = 2 ^ b) →
    ∀ P : SimpleGraph (Fin (q * r)) → Prop, NontrivialMonotoneProperty (q * r) P →
      (∃ G : SimpleGraph (Fin (q * r)), ¬ P G ∧ q * r * (q + r - 2) / 2 ≤ G.edgeSet.ncard) →
      (∃ G : SimpleGraph (Fin (q * r)), P G ∧ G.edgeSet.ncard ≤ q * r * (q - 1) * (r - 1) / 2) →
      ∀ t : DTree (q * r), (∀ G, t.eval G = true ↔ P G) → (q * r).choose 2 ≤ t.depth

theorem main : H1 → H2 → OMA.R_wpc_evasiveness_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 q r
  by_cases hle : q ≤ 300
  · exact h1 q r hle
  · exact h2 q r (by omega)

end OMA.R_wpc_evasiveness_conjecture_R1_H2_R1_H1_R1
