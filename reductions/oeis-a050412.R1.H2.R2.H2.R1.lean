import OMAReductions.R_oeis_a050412_R1_H2_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a050412_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n < 509203 → Odd n → n % 3 = 2 →
    ∃ j : ℕ, 1 ≤ j ∧ Nat.Prime (n * 4 ^ j - 1)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n < 509203 → Odd n → n % 3 = 2 →
    ∃ j : ℕ, 1 ≤ j ∧ Nat.Prime (n * 4 ^ j - 1)

theorem main : H1 → H2 → OMA.R_oeis_a050412_R1_H2_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a050412_R1_H2_R2_H2_R1
