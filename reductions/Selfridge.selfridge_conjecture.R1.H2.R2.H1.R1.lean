import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R2

/-!
Split H1 at prime = 300.
-/

namespace OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1

open QuadraticAlgebra

def H1 : Prop :=
  ∀ prime : ℕ, prime ≤ 300 → prime.Prime → prime ≠ 2 → (prime ≡ 2 [MOD 5] ∨ prime ≡ 3 [MOD 5]) →
    (2 ^ (prime - 1) ≡ 1 [MOD prime ^ 3]) → ¬ prime ^ 3 ∣ (prime + 1).fib

def H2 : Prop :=
  ∀ prime : ℕ, 300 < prime → prime.Prime → prime ≠ 2 → (prime ≡ 2 [MOD 5] ∨ prime ≡ 3 [MOD 5]) →
    (2 ^ (prime - 1) ≡ 1 [MOD prime ^ 3]) → ¬ prime ^ 3 ∣ (prime + 1).fib

theorem main : H1 → H2 → OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 prime
  by_cases hle : prime ≤ 300
  · exact h1 prime hle
  · exact h2 prime (by omega)

end OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1
