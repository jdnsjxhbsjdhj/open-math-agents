import OMAReductions.R_oeis_a060464_R1_H2_R1

/-!
Split H3 interval 360 < n at n = 660.
-/

namespace OMA.R_oeis_a060464_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 360 < n → n ≤ 660 → n % 9 = 7 →
    (∀ d : ℕ, 2 ≤ d → ¬ d ^ 3 ∣ n) →
    (∀ a : ℤ, 2 < |(n : ℤ) - a ^ 3|) →
    (∀ a b : ℤ, |(n : ℤ) - a ^ 3| ≠ 6 * b ^ 2 + 2) →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 660 < n → n % 9 = 7 →
    (∀ d : ℕ, 2 ≤ d → ¬ d ^ 3 ∣ n) →
    (∀ a : ℤ, 2 < |(n : ℤ) - a ^ 3|) →
    (∀ a b : ℤ, |(n : ℤ) - a ^ 3| ≠ 6 * b ^ 2 + 2) →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a060464_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 660
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a060464_R1_H2_R1_H3_R1
