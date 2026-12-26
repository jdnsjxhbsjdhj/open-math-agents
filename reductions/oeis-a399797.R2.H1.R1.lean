import OMAReductions.R_oeis_a399797_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a399797_R2_H1_R1

open OMA.S_oeis_a399797

def H1 : Prop :=
  ∀ p r : ℕ, p ≤ 300 → 840 ≤ p → 9 ≤ r → r < p →
    (∀ j < r, (2 ^ j * (p + 1) - 1).Prime) →
    ¬ (2 ^ r * (p + 1) - 1).Prime →
    (∀ d : ℕ, 0 < d → d ∣ 2 ^ r * (p + 1) - 1 →
      24 * p ≤ 576 + d + (2 ^ r * (p + 1) - 1) / d) →
    ∃ t : ℕ, 2 ≤ (step 2)^[t] p ∧ (step 2)^[t] p < p

def H2 : Prop :=
  ∀ p r : ℕ, 300 < p → 840 ≤ p → 9 ≤ r → r < p →
    (∀ j < r, (2 ^ j * (p + 1) - 1).Prime) →
    ¬ (2 ^ r * (p + 1) - 1).Prime →
    (∀ d : ℕ, 0 < d → d ∣ 2 ^ r * (p + 1) - 1 →
      24 * p ≤ 576 + d + (2 ^ r * (p + 1) - 1) / d) →
    ∃ t : ℕ, 2 ≤ (step 2)^[t] p ∧ (step 2)^[t] p < p

theorem main : H1 → H2 → OMA.R_oeis_a399797_R2.H1 := by
  intro h1 h2 p r
  by_cases hle : p ≤ 300
  · exact h1 p r hle
  · exact h2 p r (by omega)

end OMA.R_oeis_a399797_R2_H1_R1
