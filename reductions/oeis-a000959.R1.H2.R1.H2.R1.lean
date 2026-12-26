import OMAReductions.R_oeis_a000959_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a000959_R1_H2_R1_H2_R1

open OMA.S_oeis_a000959

def H1 : Prop :=
  ∀ m i : ℕ, m ≤ 300 → 9 ≤ m → 1 ≤ i → i ≤ 2 →
    ∃ j ≤ 2 ^ (m + 1), b 2 (i + j + 2 ^ (m + 1)) % 4 ≠ b 2 (i + j) % 4

def H2 : Prop :=
  ∀ m i : ℕ, 300 < m → 9 ≤ m → 1 ≤ i → i ≤ 2 →
    ∃ j ≤ 2 ^ (m + 1), b 2 (i + j + 2 ^ (m + 1)) % 4 ≠ b 2 (i + j) % 4

theorem main : H1 → H2 → OMA.R_oeis_a000959_R1_H2_R1.H2 := by
  intro h1 h2 m i
  by_cases hle : m ≤ 300
  · exact h1 m i hle
  · exact h2 m i (by omega)

end OMA.R_oeis_a000959_R1_H2_R1_H2_R1
