import OMAReductions.R_oeis_a265437_R1

/-!
Split H1 interval 63 ≤ n at n = 88921795169690811711568646148209.
-/

namespace OMA.R_oeis_a265437_R1_H1_R1

open OMA.S_oeis_a265437

def H1 : Prop :=
  ∀ n : ℕ, 63 ≤ n → n ≤ 88921795169690811711568646148209 → n < 177843590339381623423137292296355 → ¬ 3 ∣ n → ∃ p : ℕ, p.Prime ∧ ds p = n

def H2 : Prop :=
  ∀ n : ℕ, 88921795169690811711568646148209 < n → n < 177843590339381623423137292296355 → ¬ 3 ∣ n → ∃ p : ℕ, p.Prime ∧ ds p = n

theorem main : H1 → H2 → OMA.R_oeis_a265437_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 88921795169690811711568646148209
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a265437_R1_H1_R1
