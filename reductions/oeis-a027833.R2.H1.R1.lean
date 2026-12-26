import OMAReductions.R_oeis_a027833_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a027833_R2_H1_R1

open OMA.S_oeis_a027833

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → (p + 2).Prime →
    ∃ r : ℕ, p < r ∧ r.Prime ∧ (r + 2).Prime ∧
      ((Nat.count Nat.Prime r - Nat.count Nat.Prime p : ℕ) : ℝ) < Real.log (p + 1 : ℕ) ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → (p + 2).Prime →
    ∃ r : ℕ, p < r ∧ r.Prime ∧ (r + 2).Prime ∧
      ((Nat.count Nat.Prime r - Nat.count Nat.Prime p : ℕ) : ℝ) < Real.log (p + 1 : ℕ) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a027833_R2.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a027833_R2_H1_R1
