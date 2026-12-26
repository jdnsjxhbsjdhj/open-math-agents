import OMAReductions.R_oeis_a088251_R1

/-!
Split H1 interval 0 < t at t = 300.
-/

namespace OMA.R_oeis_a088251_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ t : ℕ, 0 < t → t ≤ 300 → ∃ N k : ℕ, 0 < k ∧ t ≤ N ∧
    t * ((Icc 1 N).filter fun r => ¬ (r*k+1).Prime).card < N

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → ∃ N k : ℕ, 0 < k ∧ t ≤ N ∧
    t * ((Icc 1 N).filter fun r => ¬ (r*k+1).Prime).card < N

theorem main : H1 → H2 → OMA.R_oeis_a088251_R1.H1 := by
  intro h1 h2 t hlo
  by_cases hle : t ≤ 300
  · exact h1 t hlo hle
  · exact h2 t (by omega)

end OMA.R_oeis_a088251_R1_H1_R1
