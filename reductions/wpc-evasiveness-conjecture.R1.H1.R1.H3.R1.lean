import OMAReductions.R_wpc_evasiveness_conjecture_R1_H1_R1

/-!
Split H3 interval 12 ≤ n at n = 312.
-/

namespace OMA.R_wpc_evasiveness_conjecture_R1_H1_R1_H3_R1

open OMA.S_wpc_evasiveness_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 312 → Even n → ¬ IsPrimePow n →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      ∀ t : DTree n, (∀ G, t.eval G = true ↔ P G) → n.choose 2 ≤ t.depth

def H2 : Prop :=
  ∀ n : ℕ, 312 < n → Even n → ¬ IsPrimePow n →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      ∀ t : DTree n, (∀ G, t.eval G = true ↔ P G) → n.choose 2 ≤ t.depth

theorem main : H1 → H2 → OMA.R_wpc_evasiveness_conjecture_R1_H1_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 312
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_wpc_evasiveness_conjecture_R1_H1_R1_H3_R1
