import OMAReductions.R_oeis_a364654_R1_H2_R1

/-!
Split tail 25 < t at t = 325.
-/

namespace OMA.R_oeis_a364654_R1_H2_R1_H2_R1

open OMA.S_oeis_a364654

def H1 : Prop :=
  ∀ t : ℕ, 25 < t → t ≤ 325 → 29 ∣ t →
    t % 43 ∈ ([0, 2, 12, 14, 29, 31, 41] : List ℕ) →
    t % 49 ∈ ([12, 17, 20, 29, 32, 37] : List ℕ) →
    IsTerm t → ¬ IsTerm (3*t)

def H2 : Prop :=
  ∀ t : ℕ, 325 < t → 29 ∣ t →
    t % 43 ∈ ([0, 2, 12, 14, 29, 31, 41] : List ℕ) →
    t % 49 ∈ ([12, 17, 20, 29, 32, 37] : List ℕ) →
    IsTerm t → ¬ IsTerm (3*t)

theorem main : H1 → H2 → OMA.R_oeis_a364654_R1_H2_R1.H2 := by
  intro h1 h2 t hlo
  by_cases hle : t ≤ 325
  · exact h1 t hlo hle
  · exact h2 t (by omega)

end OMA.R_oeis_a364654_R1_H2_R1_H2_R1
