import OMAReductions.R_oeis_a341037_R1

/-!
Split tail 1 ≤ m at m = 301.
-/

namespace OMA.R_oeis_a341037_R1_H2_R1

open OMA.S_oeis_a341037

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 301 → (∃ n : ℕ, 1 ≤ n ∧ a n=m) →
    ∃ j n : ℕ, 1 ≤ j ∧ 1 ≤ n ∧ a n=((fun y : ℕ => y*(10^(Nat.digits 10 y).length-3))^[j]) m

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → (∃ n : ℕ, 1 ≤ n ∧ a n=m) →
    ∃ j n : ℕ, 1 ≤ j ∧ 1 ≤ n ∧ a n=((fun y : ℕ => y*(10^(Nat.digits 10 y).length-3))^[j]) m

theorem main : H1 → H2 → OMA.R_oeis_a341037_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 301
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a341037_R1_H2_R1
