import OMAReductions.R_oeis_a050412_R1_H2_R2

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a050412_R1_H2_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n < 509203 → Odd n → n % 3 = 0 → n ≠ 3 →
    ∃ j r : ℕ, r < 4 ∧ 1 ≤ 4 * j + r ∧ (n * 2 ^ r) % 5 ≠ 1 ∧
      Nat.Prime (n * (16 ^ j * 2 ^ r) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n < 509203 → Odd n → n % 3 = 0 → n ≠ 3 →
    ∃ j r : ℕ, r < 4 ∧ 1 ≤ 4 * j + r ∧ (n * 2 ^ r) % 5 ≠ 1 ∧
      Nat.Prime (n * (16 ^ j * 2 ^ r) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a050412_R1_H2_R2.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a050412_R1_H2_R2_H3_R1
