import OMAReductions.R_oeis_a111677_R1_H1_R1

/-!
Split tail 3 ≤ m at m = 303.
-/

namespace OMA.R_oeis_a111677_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → m ≤ 303 → (m % 10 = 1 ∨ m % 10 = 9) → m.Prime →
    let q := 10 ^ (Nat.digits 10 m).length
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ % q = m ∧ p₂ % q = m ∧
      p₁ < p₂ ∧ p₂ < m * q

def H2 : Prop :=
  ∀ m : ℕ, 303 < m → (m % 10 = 1 ∨ m % 10 = 9) → m.Prime →
    let q := 10 ^ (Nat.digits 10 m).length
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ % q = m ∧ p₂ % q = m ∧
      p₁ < p₂ ∧ p₂ < m * q

theorem main : H1 → H2 → OMA.R_oeis_a111677_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 303
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a111677_R1_H1_R1_H2_R1
