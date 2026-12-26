import OMAReductions.R_oeis_a187714_R1_H2_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a187714_R1_H2_R1_H1_R1

open OMA.S_oeis_a187714

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → m < 3574347584857104403 → 3 ∣ m → m % 4 = 3 → ¬ IsRiesel m

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → m < 3574347584857104403 → 3 ∣ m → m % 4 = 3 → ¬ IsRiesel m

theorem main : H1 → H2 → OMA.R_oeis_a187714_R1_H2_R1.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a187714_R1_H2_R1_H1_R1
