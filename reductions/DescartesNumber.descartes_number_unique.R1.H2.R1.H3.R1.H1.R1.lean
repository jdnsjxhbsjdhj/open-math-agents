import OMAReductions.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H1_R1

open ArithmeticFunction Finset DescartesNumber

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → IsDescartesFactorization m 9 → IsSquare m →
    ¬ 3 ∣ m → 5 ∣ m → 5 * sigma 1 m = 9 * m →
    9 ∣ sigma 1 m → ¬ 27 ∣ sigma 1 m →
    6 ≤ m.primeFactors.card → 2613444058225 ≤ m →
    False

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → IsDescartesFactorization m 9 → IsSquare m →
    ¬ 3 ∣ m → 5 ∣ m → 5 * sigma 1 m = 9 * m →
    9 ∣ sigma 1 m → ¬ 27 ∣ sigma 1 m →
    6 ≤ m.primeFactors.card → 2613444058225 ≤ m →
    False

theorem main : H1 → H2 → OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1_H1_R1
