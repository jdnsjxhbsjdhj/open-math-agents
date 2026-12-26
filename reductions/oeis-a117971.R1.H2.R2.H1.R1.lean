import OMAReductions.R_oeis_a117971_R1_H2_R2

/-!
Split H1 at t = 300.
-/

namespace OMA.R_oeis_a117971_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → 3 ^ 45 < 3 * t + 1 →
    2 ∈ Nat.digits 3 ((4 ^ (3 * t + 1) - 1) / 9)

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → 3 ^ 45 < 3 * t + 1 →
    2 ∈ Nat.digits 3 ((4 ^ (3 * t + 1) - 1) / 9)

theorem main : H1 → H2 → OMA.R_oeis_a117971_R1_H2_R2.H1 := by
  intro h1 h2 t
  by_cases hle : t ≤ 300
  · exact h1 t hle
  · exact h2 t (by omega)

end OMA.R_oeis_a117971_R1_H2_R2_H1_R1
