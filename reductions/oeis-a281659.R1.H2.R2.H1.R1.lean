import OMAReductions.R_oeis_a281659_R1_H2_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a281659_R1_H2_R2_H1_R1

open OMA.S_oeis_a281659

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → Squarefree n → n ≠ 71 → n ≠ 85 → ∃ x y z w : ℕ, P n x y z w

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → Squarefree n → n ≠ 71 → n ≠ 85 → ∃ x y z w : ℕ, P n x y z w

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1_H2_R2.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a281659_R1_H2_R2_H1_R1
