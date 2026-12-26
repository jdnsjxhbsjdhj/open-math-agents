import OMAReductions.R_oeis_a286885_R1_H2_R1_H2_R1

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_oeis_a286885_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ¬ (6 * n + 1).Prime → 2200 < n → ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ (6 * n + 1).Prime → 2200 < n → ∃ x y z : ℕ, x ^ 2 + 3 * y ^ 2 + 54 * z ^ 2 = 6 * n + 1

theorem main : H1 → H2 → OMA.R_oeis_a286885_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a286885_R1_H2_R1_H2_R1_H2_R1
