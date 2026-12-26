import OMAReductions.R_oeis_a303401_R1_H2_R1

/-!
Split tail 350 < n at n = 650.
-/

namespace OMA.R_oeis_a303401_R1_H2_R1_H2_R1

open OMA.S_oeis_a303401

def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 650 → 1 < n →
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n

def H2 : Prop :=
  ∀ n : ℕ, 650 < n → 1 < n →
    ∃ a b c d : ℕ, a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n

theorem main : H1 → H2 → OMA.R_oeis_a303401_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a303401_R1_H2_R1_H2_R1
