import OMAReductions.R_mse_3219050_R1_H3_R1_H1_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_mse_3219050_R1_H3_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 12 = 3 → n % 9 = 6 → n % 5 ≠ 2 → n % 5 ≠ 3 → n % 7 ≠ 1 → n % 7 ≠ 6 →
    n % 13 ≠ 5 → n % 13 ≠ 8 → n % 17 ≠ 8 → n % 17 ≠ 9 → n % 19 ≠ 7 → n % 19 ≠ 12 →
    n % 73 ≠ 9 → n % 73 ≠ 64 → n % 241 ≠ 8 → n % 241 ≠ 233 →
    (2 ^ n - n).Prime → (2 ^ n + n).Prime → False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 12 = 3 → n % 9 = 6 → n % 5 ≠ 2 → n % 5 ≠ 3 → n % 7 ≠ 1 → n % 7 ≠ 6 →
    n % 13 ≠ 5 → n % 13 ≠ 8 → n % 17 ≠ 8 → n % 17 ≠ 9 → n % 19 ≠ 7 → n % 19 ≠ 12 →
    n % 73 ≠ 9 → n % 73 ≠ 64 → n % 241 ≠ 8 → n % 241 ≠ 233 →
    (2 ^ n - n).Prime → (2 ^ n + n).Prime → False

theorem main : H1 → H2 → OMA.R_mse_3219050_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_mse_3219050_R1_H3_R1_H1_R1_H3_R1
