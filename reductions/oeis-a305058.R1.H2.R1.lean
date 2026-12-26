import OMAReductions.R_oeis_a305058_R1

/-!
Split H2 at t = 300.
-/

namespace OMA.R_oeis_a305058_R1_H2_R1

open OMA.S_oeis_a305058 (IsTerm)

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → 4 ∣ t → IsTerm t → ∃ u : ℕ, t < u ∧ t ∣ u ∧ IsTerm u

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → 4 ∣ t → IsTerm t → ∃ u : ℕ, t < u ∧ t ∣ u ∧ IsTerm u

theorem main : H1 → H2 → OMA.R_oeis_a305058_R1.H2 := by
  intro h1 h2 t
  by_cases hle : t ≤ 300
  · exact h1 t hle
  · exact h2 t (by omega)

end OMA.R_oeis_a305058_R1_H2_R1
