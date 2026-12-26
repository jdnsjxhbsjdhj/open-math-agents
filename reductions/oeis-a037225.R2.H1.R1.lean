import OMAReductions.R_oeis_a037225_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a037225_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (∃ d : ℕ, d ∣ 2 * n + 1 ∧ 1 < d ∧ d < 2 * n + 1) →
    ¬ (2 * n + 1).totient ∣ 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (∃ d : ℕ, d ∣ 2 * n + 1 ∧ 1 < d ∧ d < 2 * n + 1) →
    ¬ (2 * n + 1).totient ∣ 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a037225_R2.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a037225_R2_H1_R1
