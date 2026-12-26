import OMAReductions.R_oeis_a050412_R1_H2_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a050412_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n < 509203 → Odd n → n % 3 = 1 → n ≠ 1 →
    ∃ j : ℕ, Nat.Prime (n * (4 ^ j * 2) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n < 509203 → Odd n → n % 3 = 1 → n ≠ 1 →
    ∃ j : ℕ, Nat.Prime (n * (4 ^ j * 2) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a050412_R1_H2_R2.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a050412_R1_H2_R2_H1_R1
