import OMAReductions.R_oeis_a099019_R1_H2_R1

/-!
Split H1 at n = 0.
-/

namespace OMA.R_oeis_a099019_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℤ, n ≤ 0 → 0 < n →
    ∃ a : ℤ, (6 * a + 1).natAbs.Prime ∧ (6 * (a + 2 * n + 1) + 1).natAbs.Prime

def H2 : Prop :=
  ∀ n : ℤ, 0 < n → 0 < n →
    ∃ a : ℤ, (6 * a + 1).natAbs.Prime ∧ (6 * (a + 2 * n + 1) + 1).natAbs.Prime

theorem main : H1 → H2 → OMA.R_oeis_a099019_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 0
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a099019_R1_H2_R1_H1_R1
