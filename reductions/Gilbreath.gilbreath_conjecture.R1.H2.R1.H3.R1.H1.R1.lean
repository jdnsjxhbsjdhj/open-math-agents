import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1

/-!
Split H1 interval 8 ≤ n at n = 308.
-/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1_H1_R1

open Gilbreath

def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 308 → ∀ j : ℕ, 2 ≤ j → j ≤ 2 ^ (n + 1) →
    Gilbreath.d 1 j ≤ 4 + 2 * ((2 ^ n - 1) / (2 * n))

def H2 : Prop :=
  ∀ n : ℕ, 308 < n → ∀ j : ℕ, 2 ≤ j → j ≤ 2 ^ (n + 1) →
    Gilbreath.d 1 j ≤ 4 + 2 * ((2 ^ n - 1) / (2 * n))

theorem main : H1 → H2 → OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 308
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R1_H1_R1
