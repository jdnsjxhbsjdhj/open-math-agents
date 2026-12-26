import OMAReductions.R_oeis_a345877_R1

/-!
Split H1 interval 1 ≤ q at q = 301.
-/

namespace OMA.R_oeis_a345877_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, 1 ≤ q → q ≤ 301 → Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a 1 n = 8 * q}

def H2 : Prop :=
  ∀ q : ℕ, 301 < q → Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a 1 n = 8 * q}

theorem main : H1 → H2 → OMA.R_oeis_a345877_R1.H1 := by
  intro h1 h2 q hlo
  by_cases hle : q ≤ 301
  · exact h1 q hlo hle
  · exact h2 q (by omega)

end OMA.R_oeis_a345877_R1_H1_R1
