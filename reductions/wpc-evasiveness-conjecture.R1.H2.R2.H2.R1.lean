import OMAReductions.R_wpc_evasiveness_conjecture_R1_H2_R2

/-!
Split tail 21 ≤ n at n = 321.
-/

namespace OMA.R_wpc_evasiveness_conjecture_R1_H2_R2_H2_R1

open OMA.S_wpc_evasiveness_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n ≤ 321 → Odd n → ¬ IsPrimePow n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      ∀ t : DTree n, (∀ G, t.eval G = true ↔ P G) → n.choose 2 ≤ t.depth

def H2 : Prop :=
  ∀ n : ℕ, 321 < n → Odd n → ¬ IsPrimePow n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      ∀ t : DTree n, (∀ G, t.eval G = true ↔ P G) → n.choose 2 ≤ t.depth

theorem main : H1 → H2 → OMA.R_wpc_evasiveness_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 321
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_wpc_evasiveness_conjecture_R1_H2_R2_H2_R1
