import OMAReductions.R_oeis_a265196_R1

/-!
Split H1 interval 5 ≤ n at n = 305.
-/

namespace OMA.R_oeis_a265196_R1_H1_R1

open Finset Polynomial OMA.S_oeis_a265196

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 305 → ∀ k : ℕ, 2 * k ≤ (n + 1) ^ 2 - 1 → T n (3 * k + 1) ≤ 0

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → ∀ k : ℕ, 2 * k ≤ (n + 1) ^ 2 - 1 → T n (3 * k + 1) ≤ 0

theorem main : H1 → H2 → OMA.R_oeis_a265196_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a265196_R1_H1_R1
