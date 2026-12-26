import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1

/-!
Split H2 at H = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1

def H1 : Prop :=
  ∀ H : ℕ, H ≤ 300 → ∃ D : ℕ, ∀ a j h : ℕ, ∀ U : Finset ℕ,
    7 ≤ h → h ≤ H → (∀ p ∈ U, p.Prime ∧ p % 3 = 1) → a % 4 = 2 → ¬ 5 ∣ a →
    (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p) →
    4 * 5 ^ h < 3 * 2 ^ j → 2 ^ j < 2 * 5 ^ h →
    1 + (∏ p ∈ U, (p + 1)).factorization 5 = h →
    a % 36 ≠ 18 → a % 348 ≠ 174 → a % 1516 ≠ 758 →
    ∃ depth : ℕ → ℕ, (∀ p ∈ U, depth p < D) ∧
      (∀ p ∈ U, ∀ q ∈ U, q ∣ p + 1 → depth q < depth p)

-- Combining width and height is elementary; the main proof discharges the forest bookkeeping.

def H2 : Prop :=
  ∀ H : ℕ, 300 < H → ∃ D : ℕ, ∀ a j h : ℕ, ∀ U : Finset ℕ,
    7 ≤ h → h ≤ H → (∀ p ∈ U, p.Prime ∧ p % 3 = 1) → a % 4 = 2 → ¬ 5 ∣ a →
    (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p) →
    4 * 5 ^ h < 3 * 2 ^ j → 2 ^ j < 2 * 5 ^ h →
    1 + (∏ p ∈ U, (p + 1)).factorization 5 = h →
    a % 36 ≠ 18 → a % 348 ≠ 174 → a % 1516 ≠ 758 →
    ∃ depth : ℕ → ℕ, (∀ p ∈ U, depth p < D) ∧
      (∀ p ∈ U, ∀ q ∈ U, q ∣ p + 1 → depth q < depth p)

-- Combining width and height is elementary; the main proof discharges the forest bookkeeping.

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 H
  by_cases hle : H ≤ 300
  · exact h1 H hle
  · exact h2 H (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1_H2_R1_H2_R1
