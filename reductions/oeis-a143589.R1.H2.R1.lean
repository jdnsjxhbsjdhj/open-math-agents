import OMAReductions.R_oeis_a143589_R1

/-!
Split tail 1 ≤ n at n = 301.
-/

namespace OMA.R_oeis_a143589_R1_H2_R1

open OMA.S_oeis_a143589

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → |((row n).count 2 : ℝ) - ((row n).count 1 : ℝ)| ≤ 3 * (4 / 3 : ℝ) ^ n

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → |((row n).count 2 : ℝ) - ((row n).count 1 : ℝ)| ≤ 3 * (4 / 3 : ℝ) ^ n

theorem main : H1 → H2 → OMA.R_oeis_a143589_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a143589_R1_H2_R1
