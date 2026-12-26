import OMAReductions.R_oeis_a005479_R1_H2_R1_H1_R1

/-!
Split H3 interval 10 ≤ t at t = 310.
-/

namespace OMA.R_oeis_a005479_R1_H2_R1_H1_R1_H3_R1

open OMA.S_oeis_a005479

def H1 : Prop :=
  ∀ t : ℕ, 10 ≤ t → t ≤ 310 → t % 4 = 2 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 7 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

def H2 : Prop :=
  ∀ t : ℕ, 310 < t → t % 4 = 2 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 7 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a005479_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 t hlo
  by_cases hle : t ≤ 310
  · exact h1 t hlo hle
  · exact h2 t (by omega)

end OMA.R_oeis_a005479_R1_H2_R1_H1_R1_H3_R1
