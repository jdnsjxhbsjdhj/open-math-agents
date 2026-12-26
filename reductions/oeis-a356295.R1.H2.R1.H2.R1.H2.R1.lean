import OMAReductions.R_oeis_a356295_R1_H2_R1_H2_R1

/-!
Split tail 78526534 < n at n = 78527534.
-/

namespace OMA.R_oeis_a356295_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 78526534 < n → n ≤ 78527534 → (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p

def H2 : Prop :=
  ∀ n : ℕ, 78527534 < n → (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p

theorem main : H1 → H2 → OMA.R_oeis_a356295_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 78527534
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a356295_R1_H2_R1_H2_R1_H2_R1
