import OMAReductions.R_oeis_a060464_R2

/-!
Split H1 interval 74 < n at n = 374.
-/

namespace OMA.R_oeis_a060464_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 74 < n → n ≤ 374 → n % 3 = 0 → ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 374 < n → n % 3 = 0 → ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a060464_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 374
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a060464_R2_H1_R1
