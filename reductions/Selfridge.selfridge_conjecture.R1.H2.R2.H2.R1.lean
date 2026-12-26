import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R2

/-!
Split tail 10000 < candidate at candidate = 11000.
-/

namespace OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2_H2_R1

open QuadraticAlgebra

def H1 : Prop :=
  ∀ candidate : ℕ, 10000 < candidate → candidate ≤ 11000 → ¬ IsPrimePow candidate → Odd candidate →
    (candidate ≡ 2 [MOD 5] ∨ candidate ≡ 3 [MOD 5]) →
    (∀ index : ℕ, index.Prime → 2 < index →
      candidate.Coprime (2 ^ index - 1) ∨ candidate.Coprime index.fib) →
    ∃ prime exponent : ℕ, prime.Prime ∧ prime ^ (exponent + 1) ∣ candidate ∧
      (¬ (2 ^ (Nat.gcd (prime - 1) (candidate - 1)) ≡ 1 [MOD prime ^ (exponent + 1)]) ∨
        ¬ prime ^ (exponent + 1) ∣ (Nat.gcd (prime ^ 2 - 1) (candidate + 1)).fib)

def H2 : Prop :=
  ∀ candidate : ℕ, 11000 < candidate → ¬ IsPrimePow candidate → Odd candidate →
    (candidate ≡ 2 [MOD 5] ∨ candidate ≡ 3 [MOD 5]) →
    (∀ index : ℕ, index.Prime → 2 < index →
      candidate.Coprime (2 ^ index - 1) ∨ candidate.Coprime index.fib) →
    ∃ prime exponent : ℕ, prime.Prime ∧ prime ^ (exponent + 1) ∣ candidate ∧
      (¬ (2 ^ (Nat.gcd (prime - 1) (candidate - 1)) ≡ 1 [MOD prime ^ (exponent + 1)]) ∨
        ¬ prime ^ (exponent + 1) ∣ (Nat.gcd (prime ^ 2 - 1) (candidate + 1)).fib)

theorem main : H1 → H2 → OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 candidate hlo
  by_cases hle : candidate ≤ 11000
  · exact h1 candidate hlo hle
  · exact h2 candidate (by omega)

end OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2_H2_R1
