import OMAReductions.R_oeis_a393273_R1

/-!
Split H2 (n ≥ 128) at n = 428.
-/

namespace OMA.R_oeis_a393273_R1_H2_R1

open OMA.S_oeis_a393273

def H1 : Prop :=
  ∀ n : ℕ, n ≥ 128 → n ≤ 428 → ∀ j≤n, (Nat.nth Nat.Prime (j+2) - Nat.nth Nat.Prime (j+1))/2 ≤ n / Nat.sqrt (Nat.sqrt n)

def H2 : Prop :=
  ∀ n : ℕ, 428 < n → ∀ j≤n, (Nat.nth Nat.Prime (j+2) - Nat.nth Nat.Prime (j+1))/2 ≤ n / Nat.sqrt (Nat.sqrt n)

theorem main : H1 → H2 → OMA.R_oeis_a393273_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 428
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a393273_R1_H2_R1
