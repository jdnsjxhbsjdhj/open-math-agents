import OMAReductions.R_oeis_a269304_R3_H2_R1

/-!
Split H1 interval 4 ≤ m at m = 304.
-/

namespace OMA.R_oeis_a269304_R3_H2_R1_H1_R1

open OMA.S_oeis_a269304

def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → m ≤ 304 → m % 4 = 2 → 3 ∣ m →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 ∧ 7 ≤ p) →
    (∃ d : ℕ, d ∣ m ∧ max 1 (m.primeFactors.sup id) < d ∧ (d - 1).Prime) →
    ∃ i j : ℕ, (step^[i]) m = (step^[j]) (m + 1)

def H2 : Prop :=
  ∀ m : ℕ, 304 < m → m % 4 = 2 → 3 ∣ m →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 ∧ 7 ≤ p) →
    (∃ d : ℕ, d ∣ m ∧ max 1 (m.primeFactors.sup id) < d ∧ (d - 1).Prime) →
    ∃ i j : ℕ, (step^[i]) m = (step^[j]) (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a269304_R3_H2_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 304
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a269304_R3_H2_R1_H1_R1
