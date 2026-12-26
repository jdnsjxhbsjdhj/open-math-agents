import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R2_H2_R1

/-!
Split H2 at H = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R2_H2_R1_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3

def H1 : Prop :=
  ∀ H : ℕ, H ≤ 300 → ∃ K : ℕ, ∀ a j h : ℕ, ∀ U : Finset ℕ,
    7 ≤ h → h ≤ H → (∀ p ∈ U, p.Prime ∧ p % 3 = 1) → a % 4 = 2 →
    (∀ d, d ∣ a → Odd d → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({9, 17, 19, 41, 43, 59, 67, 73, 97, 107, 139} : Finset ℕ), ¬ d ∣ a) →
    (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p) →
    4 * 5 ^ h < 3 * 2 ^ j → 2 ^ j < 2 * 5 ^ h →
    1 + (∏ p ∈ U, (p + 1)).factorization 5 = h →
    (U.filter (fun p => ¬ 5 ∣ p + 1)).card ≤ K

def H2 : Prop :=
  ∀ H : ℕ, 300 < H → ∃ K : ℕ, ∀ a j h : ℕ, ∀ U : Finset ℕ,
    7 ≤ h → h ≤ H → (∀ p ∈ U, p.Prime ∧ p % 3 = 1) → a % 4 = 2 →
    (∀ d, d ∣ a → Odd d → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({9, 17, 19, 41, 43, 59, 67, 73, 97, 107, 139} : Finset ℕ), ¬ d ∣ a) →
    (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p) →
    4 * 5 ^ h < 3 * 2 ^ j → 2 ^ j < 2 * 5 ^ h →
    1 + (∏ p ∈ U, (p + 1)).factorization 5 = h →
    (U.filter (fun p => ¬ 5 ∣ p + 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R2_H2_R1.H2 := by
  intro h1 h2 H
  by_cases hle : H ≤ 300
  · exact h1 H hle
  · exact h2 H (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R2_H2_R1_H2_R1
