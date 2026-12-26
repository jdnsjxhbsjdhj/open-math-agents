import OMAReductions.R_oeis_a341037_R1

/-!
Split H1 interval 1 ≤ s at s = 301.
-/

namespace OMA.R_oeis_a341037_R1_H1_R1

open OMA.S_oeis_a341037

def H1 : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ 301 → (∀ z : ℕ, 1 ≤ z → z*(10^(Nat.digits 10 z).length-3) ≠ s) →
    ∃ j n : ℕ, 1 ≤ n ∧ a n=((fun y : ℕ => y*(10^(Nat.digits 10 y).length-3))^[j]) s

def H2 : Prop :=
  ∀ s : ℕ, 301 < s → (∀ z : ℕ, 1 ≤ z → z*(10^(Nat.digits 10 z).length-3) ≠ s) →
    ∃ j n : ℕ, 1 ≤ n ∧ a n=((fun y : ℕ => y*(10^(Nat.digits 10 y).length-3))^[j]) s

theorem main : H1 → H2 → OMA.R_oeis_a341037_R1.H1 := by
  intro h1 h2 s hlo
  by_cases hle : s ≤ 301
  · exact h1 s hlo hle
  · exact h2 s (by omega)

end OMA.R_oeis_a341037_R1_H1_R1
