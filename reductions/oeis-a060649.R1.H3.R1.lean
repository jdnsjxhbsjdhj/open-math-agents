import OMAReductions.R_oeis_a060649_R1

/-!
Split H3 interval 1 ≤ n at n = 301.
-/

namespace OMA.R_oeis_a060649_R1_H3_R1

open Polynomial
open Asymptotics Filter
open OMA.S_oeis_a060649

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → Even n → 0 < a n → 0 < b (n / 2) → a n < b (n / 2)

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → Even n → 0 < a n → 0 < b (n / 2) → a n < b (n / 2)

theorem main : H1 → H2 → OMA.R_oeis_a060649_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a060649_R1_H3_R1
