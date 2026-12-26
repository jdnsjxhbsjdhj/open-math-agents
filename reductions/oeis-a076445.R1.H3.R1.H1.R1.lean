import OMAReductions.R_oeis_a076445_R1_H3_R1

/-!
Split H1 at t = 300.
-/

namespace OMA.R_oeis_a076445_R1_H3_R1_H1_R1

open OMA.S_oeis_a076445 (Powerful)

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → Powerful (6 * t + 5) → Powerful (6 * t + 7) →
    ¬ Powerful (36 * (t + 1) ^ 2 + 1)

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → Powerful (6 * t + 5) → Powerful (6 * t + 7) →
    ¬ Powerful (36 * (t + 1) ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_oeis_a076445_R1_H3_R1.H1 := by
  intro h1 h2 t
  by_cases hle : t ≤ 300
  · exact h1 t hle
  · exact h2 t (by omega)

end OMA.R_oeis_a076445_R1_H3_R1_H1_R1
