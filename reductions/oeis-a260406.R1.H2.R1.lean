import OMAReductions.R_oeis_a260406_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a260406_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Even m → (¬ ∃ e : ℕ, m = 2 ^ e) →
    ¬ (m ^ 2 - 1 ∣ 2 ^ m - 1 ∧ m ^ 4 - 1 ∣ 2 ^ m - 1)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Even m → (¬ ∃ e : ℕ, m = 2 ^ e) →
    ¬ (m ^ 2 - 1 ∣ 2 ^ m - 1 ∧ m ^ 4 - 1 ∣ 2 ^ m - 1)

theorem main : H1 → H2 → OMA.R_oeis_a260406_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a260406_R1_H2_R1
