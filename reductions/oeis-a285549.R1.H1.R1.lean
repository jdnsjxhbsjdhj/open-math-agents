import OMAReductions.R_oeis_a285549_R1

/-!
Split H1 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_oeis_a285549_R1_H1_R1

open Finset
open OMA.S_oeis_a285549

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → ∃ k : ℕ, isTerm k n

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → ∃ k : ℕ, isTerm k n

theorem main : H1 → H2 → OMA.R_oeis_a285549_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a285549_R1_H1_R1
