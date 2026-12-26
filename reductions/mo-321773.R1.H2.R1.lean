import OMAReductions.R_mo_321773_R1

/-!
Split H2 at N = 300.
-/

namespace OMA.R_mo_321773_R1_H2_R1

open OMA.S_mo_321773 (op period1 rows)

def H1 : Prop :=
  ∀ N B : ℕ, N ≤ 300 → N < 3 → 4 ≤ B → ∃ k : ℕ, B < period1 (2 ^ N * (2 * k + 1))

def H2 : Prop :=
  ∀ N B : ℕ, 300 < N → N < 3 → 4 ≤ B → ∃ k : ℕ, B < period1 (2 ^ N * (2 * k + 1))

theorem main : H1 → H2 → OMA.R_mo_321773_R1.H2 := by
  intro h1 h2 N B
  by_cases hle : N ≤ 300
  · exact h1 N B hle
  · exact h2 N B (by omega)

end OMA.R_mo_321773_R1_H2_R1
