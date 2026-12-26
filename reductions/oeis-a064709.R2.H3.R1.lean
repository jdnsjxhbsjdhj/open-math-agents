import OMAReductions.R_oeis_a064709_R2

/-!
Split H3 at a = 300.
-/

namespace OMA.R_oeis_a064709_R2_H3_R1

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → a % 12 = b % 12 → (a % 12 = 1 ∨ a % 12 = 7) →
    2304 < 2^a * 3^b → ∃ i : ℕ, i < 9 ∧ (2^a * 3^b - 5 + i).primeFactors.card ≠ 2

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → a % 12 = b % 12 → (a % 12 = 1 ∨ a % 12 = 7) →
    2304 < 2^a * 3^b → ∃ i : ℕ, i < 9 ∧ (2^a * 3^b - 5 + i).primeFactors.card ≠ 2

theorem main : H1 → H2 → OMA.R_oeis_a064709_R2.H3 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_oeis_a064709_R2_H3_R1
