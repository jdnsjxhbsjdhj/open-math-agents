import OMAReductions.R_oeis_a060464_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a060464_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 3 = 0 → ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 3 = 0 → ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a060464_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a060464_R1_H1_R1
