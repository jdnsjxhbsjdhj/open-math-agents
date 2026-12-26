import OMAReductions.R_oeis_a324965_R1

/-!
Split H1 interval 32 ≤ n at n = 332.
-/

namespace OMA.R_oeis_a324965_R1_H1_R1

open OMA.S_oeis_a324965

def H1 : Prop :=
  ∀ n : ℕ, 32 ≤ n → n ≤ 332 → Nat.fib (Nat.log 2 n + 1) ≤ A324918 n

def H2 : Prop :=
  ∀ n : ℕ, 332 < n → Nat.fib (Nat.log 2 n + 1) ≤ A324918 n

theorem main : H1 → H2 → OMA.R_oeis_a324965_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 332
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a324965_R1_H1_R1
