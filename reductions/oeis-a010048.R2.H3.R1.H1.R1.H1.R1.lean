import OMAReductions.R_oeis_a010048_R2_H3_R1_H1_R1

/-!
Split H1 interval 10 < m at m = 310.
-/

namespace OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H1_R1

open Finset Polynomial OMA.S_oeis_a010048 OMA.R_oeis_a010048_R2_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, 10 < m → m ≤ 310 → (∀ r : ℕ, 2 * m ≠ 2 ^ r) → ∀ a : ℤ,
    (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) * dickson 1 (1 : ℤ) (i + 1)).eval a ≠ 0

def H2 : Prop :=
  ∀ m : ℕ, 310 < m → (∀ r : ℕ, 2 * m ≠ 2 ^ r) → ∀ a : ℤ,
    (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) * dickson 1 (1 : ℤ) (i + 1)).eval a ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a010048_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 310
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H1_R1
