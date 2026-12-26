import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1

/-!
Split H1 interval 268435456 < q at q = 285212672.
-/

namespace OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, 268435456 < q → q ≤ 285212672 → q ≤ 301989888 → q.Prime → (q % 8 = 1 ∨ q % 8 = 7) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

def H2 : Prop :=
  ∀ q : ℕ, 285212672 < q → q ≤ 301989888 → q.Prime → (q % 8 = 1 ∨ q % 8 = 7) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

theorem main : H1 → H2 → OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 q hlo
  by_cases hle : q ≤ 285212672
  · exact h1 q hlo hle
  · exact h2 q (by omega)

end OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
