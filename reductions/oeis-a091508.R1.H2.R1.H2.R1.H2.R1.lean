import OMAReductions.R_oeis_a091508_R1_H2_R1_H2_R1

/-!
Split tail 300 < n at n = 600.
-/

namespace OMA.R_oeis_a091508_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a091508

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → n % 4 = 0 →
    (n < 924 ∨ (n % 36 ≠ 12 ∧ n % 36 ≠ 24)) → ∃ j, b n j = 1

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n % 4 = 0 →
    (n < 924 ∨ (n % 36 ≠ 12 ∧ n % 36 ≠ 24)) → ∃ j, b n j = 1

theorem main : H1 → H2 → OMA.R_oeis_a091508_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a091508_R1_H2_R1_H2_R1_H2_R1
