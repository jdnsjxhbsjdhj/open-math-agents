import OMAReductions.R_oeis_a217500_R2

/-!
Split H1 interval 51 ≤ n at n = 351.
-/

namespace OMA.R_oeis_a217500_R2_H1_R1

open OMA.S_oeis_a217500

def H1 : Prop :=
  ∀ n : ℕ, 51 ≤ n → n ≤ 351 → (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime → f n % 8 = 3 →
    ¬ (2 ^ f n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 351 < n → (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime → f n % 8 = 3 →
    ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a217500_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 351
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a217500_R2_H1_R1
