import OMAReductions.R_oeis_a309268_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a309268_R1_H2_R1_H2_R1

open OMA.S_oeis_a309268

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → IsCarmichael m → 4 ≤ m.primeFactors.card →
    ∀ P : ℕ, P.Prime → P ∣ m → ¬ P ∣ (m / P - 1) →
      ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ P ∧ ¬ q ∣ (m / q - 1)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → IsCarmichael m → 4 ≤ m.primeFactors.card →
    ∀ P : ℕ, P.Prime → P ∣ m → ¬ P ∣ (m / P - 1) →
      ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ P ∧ ¬ q ∣ (m / q - 1)

theorem main : H1 → H2 → OMA.R_oeis_a309268_R1_H2_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a309268_R1_H2_R1_H2_R1
