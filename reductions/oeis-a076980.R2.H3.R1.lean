import OMAReductions.R_oeis_a076980_R2

/-!
Split H3 at u = 300.
-/

namespace OMA.R_oeis_a076980_R2_H3_R1

open OMA.S_oeis_a076980

def H1 : Prop :=
  ∀ u v : ℕ, u ≤ 300 → IsLeyland u → IsLeyland v → u < v → ¬ (u = 54 ∧ v = 57) →
    ∃ z : ℕ, u < z ∧ z < v ∧ Nat.Prime z

def H2 : Prop :=
  ∀ u v : ℕ, 300 < u → IsLeyland u → IsLeyland v → u < v → ¬ (u = 54 ∧ v = 57) →
    ∃ z : ℕ, u < z ∧ z < v ∧ Nat.Prime z

theorem main : H1 → H2 → OMA.R_oeis_a076980_R2.H3 := by
  intro h1 h2 u v
  by_cases hle : u ≤ 300
  · exact h1 u v hle
  · exact h2 u v (by omega)

end OMA.R_oeis_a076980_R2_H3_R1
