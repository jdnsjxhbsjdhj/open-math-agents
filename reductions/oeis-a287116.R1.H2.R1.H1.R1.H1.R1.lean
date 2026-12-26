import OMAReductions.R_oeis_a287116_R1_H2_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a287116_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a287116

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 32 = 1 → ¬ IsSquare n → n ≠ 4545 →
    (∀ a q : ℕ, 0 < a → a ≤ 100 → q ∣ n + a → ¬ 4 * a ∣ q + 1) →
    (∀ a k q : ℕ, 0 < a → 0 < k → a * k ≤ 100 → q ∣ n + 4 * a * a * k → ¬ 4 * a * k ∣ q + 1) →
    Rep n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 32 = 1 → ¬ IsSquare n → n ≠ 4545 →
    (∀ a q : ℕ, 0 < a → a ≤ 100 → q ∣ n + a → ¬ 4 * a ∣ q + 1) →
    (∀ a k q : ℕ, 0 < a → 0 < k → a * k ≤ 100 → q ∣ n + 4 * a * a * k → ¬ 4 * a * k ∣ q + 1) →
    Rep n

theorem main : H1 → H2 → OMA.R_oeis_a287116_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a287116_R1_H2_R1_H1_R1_H1_R1
