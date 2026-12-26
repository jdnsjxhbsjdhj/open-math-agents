import OMAReductions.R_oeis_a265733_R1_H2_R1

/-!
Split tail 720 ≤ n at n = 1020.
-/

namespace OMA.R_oeis_a265733_R1_H2_R1_H2_R1

open Finset
open OMA.S_oeis_a265733 (a)
open private rep raw rep_formula rep_add ofDigits_almost_ones from OMAReductions.R_oeis_a265733_R1
open private period bound surviving covered from OMAReductions.R_oeis_a265733_R1

def H1 : Prop :=
  ∀ n : ℕ, 720 ≤ n → n ≤ 1020 → 6 ∣ n → 4 * n < bound n → a n ≤ 4 * n

def H2 : Prop :=
  ∀ n : ℕ, 1020 < n → 6 ∣ n → 4 * n < bound n → a n ≤ 4 * n

theorem main : H1 → H2 → OMA.R_oeis_a265733_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1020
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a265733_R1_H2_R1_H2_R1
