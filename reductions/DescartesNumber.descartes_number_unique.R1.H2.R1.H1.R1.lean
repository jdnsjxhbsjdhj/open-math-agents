import OMAReductions.R_DescartesNumber_descartes_number_unique_R1_H2_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H1_R1

open ArithmeticFunction Finset DescartesNumber

def H1 : Prop :=
  ∀ m w : ℕ, m ≤ 300 → IsDescartesFactorization m w → IsSquare m → w % 4 = 1 →
    3 ∣ m → 5 ∣ m → 25 ≤ w → 3 ≤ m.primeFactors.card →
    sigma 1 m < 2 * m → (2 * m - sigma 1 m) * w = sigma 1 m →
    False

def H2 : Prop :=
  ∀ m w : ℕ, 300 < m → IsDescartesFactorization m w → IsSquare m → w % 4 = 1 →
    3 ∣ m → 5 ∣ m → 25 ≤ w → 3 ≤ m.primeFactors.card →
    sigma 1 m < 2 * m → (2 * m - sigma 1 m) * w = sigma 1 m →
    False

theorem main : H1 → H2 → OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1.H1 := by
  intro h1 h2 m w
  by_cases hle : m ≤ 300
  · exact h1 m w hle
  · exact h2 m w (by omega)

end OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H1_R1
