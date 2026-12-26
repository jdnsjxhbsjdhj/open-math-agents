import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1

/-!
Split H1 interval 67108864 < q at q = 83886080.
-/

namespace OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, 67108864 < q → q ≤ 83886080 → q ≤ 100663296 → q.Prime → (q % 8 = 1 ∨ q % 8 = 7) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

def H2 : Prop :=
  ∀ q : ℕ, 83886080 < q → q ≤ 100663296 → q.Prime → (q % 8 = 1 ∨ q % 8 = 7) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

theorem main : H1 → H2 → OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 q hlo
  by_cases hle : q ≤ 83886080
  · exact h1 q hlo hle
  · exact h2 q (by omega)

end OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
