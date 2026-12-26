import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R2

/-!
Split tail 1 ≤ C at C = 301.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → C ≤ 301 → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    C * (r + 1)^3 ≤ (∏ p ∈ ((r + 1) * (2*r + 1) * (2*r + 3)).primeFactors, p) ^ 2

def H2 : Prop :=
  ∀ C : ℕ, 301 < C → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    C * (r + 1)^3 ≤ (∏ p ∈ ((r + 1) * (2*r + 1) * (2*r + 3)).primeFactors, p) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 C hlo
  by_cases hle : C ≤ 301
  · exact h1 C hlo hle
  · exact h2 C (by omega)

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R2_H2_R1
