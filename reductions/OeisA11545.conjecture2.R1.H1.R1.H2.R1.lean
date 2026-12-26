import OMAReductions.R_OeisA11545_conjecture2_R1_H1_R1

/-!
Split tail 511 ≤ n at n = 811.
-/

namespace OMA.R_OeisA11545_conjecture2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 511 ≤ n → n ≤ 811 → let m : ℤ := 10 ^ n
    let y : ℝ := Real.pi * (m : ℝ) ^ 2
    ⌊y⌋ % m = m - 2 → ⌊10000000 * Int.fract y⌋ < 9528025

def H2 : Prop :=
  ∀ n : ℕ, 811 < n → let m : ℤ := 10 ^ n
    let y : ℝ := Real.pi * (m : ℝ) ^ 2
    ⌊y⌋ % m = m - 2 → ⌊10000000 * Int.fract y⌋ < 9528025

theorem main : H1 → H2 → OMA.R_OeisA11545_conjecture2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 811
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA11545_conjecture2_R1_H1_R1_H2_R1
