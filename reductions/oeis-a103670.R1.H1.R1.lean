import OMAReductions.R_oeis_a103670_R1

/-!
Split H1 interval 8 ≤ n at n = 308.
-/

namespace OMA.R_oeis_a103670_R1_H1_R1

open OMA.S_oeis_a103670

def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 308 → ∃ m : ℕ, f m = n

def H2 : Prop :=
  ∀ n : ℕ, 308 < n → ∃ m : ℕ, f m = n

theorem main : H1 → H2 → OMA.R_oeis_a103670_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 308
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a103670_R1_H1_R1
