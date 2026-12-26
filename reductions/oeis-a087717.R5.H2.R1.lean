import OMAReductions.R_oeis_a087717_R5

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a087717_R5_H2_R1

open OMA.S_oeis_a087717

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 3 →
    ∀ k : ℕ, ((∀ i, i < k → ((2 ^ i * (p - 1) + 1)).Prime) ∧ ¬ ((2 ^ k * (p - 1) + 1)).Prime ∧ ((2 ^ k * (p - 1) + 1)).minFac ≤ 2 ^ k) → ∃ j : ℕ, (step^[j]) p = 3 ∨ (step^[j]) p = 19

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 3 →
    ∀ k : ℕ, ((∀ i, i < k → ((2 ^ i * (p - 1) + 1)).Prime) ∧ ¬ ((2 ^ k * (p - 1) + 1)).Prime ∧ ((2 ^ k * (p - 1) + 1)).minFac ≤ 2 ^ k) → ∃ j : ℕ, (step^[j]) p = 3 ∨ (step^[j]) p = 19

theorem main : H1 → H2 → OMA.R_oeis_a087717_R5.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a087717_R5_H2_R1
