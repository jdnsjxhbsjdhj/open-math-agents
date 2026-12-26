import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1

/-!
Split H2 at t = 300.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → Odd t → ¬ 3 ∣ t → ¬ 13 ∣ t → sigma 1 (61 * t) ≠ 78 * t

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → Odd t → ¬ 3 ∣ t → ¬ 13 ∣ t → sigma 1 (61 * t) ≠ 78 * t

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 t
  by_cases hle : t ≤ 300
  · exact h1 t hle
  · exact h2 t (by omega)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1_H2_R1
