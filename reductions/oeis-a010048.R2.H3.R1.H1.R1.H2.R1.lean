import OMAReductions.R_oeis_a010048_R2_H3_R1_H1_R1

/-!
Split tail 10 < m at m = 310.
-/

namespace OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R1

open Finset Polynomial OMA.S_oeis_a010048 OMA.R_oeis_a010048_R2_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, 10 < m → m ≤ 310 → (∀ r : ℕ, 2 * m ≠ 2 ^ r) → ∀ f g : ℤ[X],
    (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) * dickson 1 (1 : ℤ) (i + 1)) = f * g →
    2 ≤ f.natDegree → 2 ≤ g.natDegree → False

def H2 : Prop :=
  ∀ m : ℕ, 310 < m → (∀ r : ℕ, 2 * m ≠ 2 ^ r) → ∀ f g : ℤ[X],
    (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) * dickson 1 (1 : ℤ) (i + 1)) = f * g →
    2 ≤ f.natDegree → 2 ≤ g.natDegree → False

theorem main : H1 → H2 → OMA.R_oeis_a010048_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 310
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R1
