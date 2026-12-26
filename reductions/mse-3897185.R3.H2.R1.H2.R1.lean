import OMAReductions.R_mse_3897185_R3_H2_R1

/-!
Split tail 512 < n at n = 812.
-/

namespace OMA.R_mse_3897185_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 512 < n → n ≤ 812 → n % 3 ≠ 2 → ¬ IsPrimePow (n + 1) →
    (∀ y r : ℕ, 1 < r → Odd r → r ∣ n → y ^ r ≠ n) →
    (∀ b : ℕ, n ≠ 4 * b ^ 4) → ¬ Nat.Prime ((n - 1)^n + n)

def H2 : Prop :=
  ∀ n : ℕ, 812 < n → n % 3 ≠ 2 → ¬ IsPrimePow (n + 1) →
    (∀ y r : ℕ, 1 < r → Odd r → r ∣ n → y ^ r ≠ n) →
    (∀ b : ℕ, n ≠ 4 * b ^ 4) → ¬ Nat.Prime ((n - 1)^n + n)

theorem main : H1 → H2 → OMA.R_mse_3897185_R3_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 812
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mse_3897185_R3_H2_R1_H2_R1
