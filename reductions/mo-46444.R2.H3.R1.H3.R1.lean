import OMAReductions.R_mo_46444_R2_H3_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_mo_46444_R2_H3_R1_H3_R1

open Subgroup
open scoped BigOperators
open Matrix Subgroup

def H1 : Prop :=
  ∀ p k : ℕ, p ≤ 300 → p.Prime → (k = 6 ∨ (k = 7 ∧ 3 ≤ p)) → ¬ OMA.S_mo_46444.HasGnu (p ^ k) (p ^ k)

def H2 : Prop :=
  ∀ p k : ℕ, 300 < p → p.Prime → (k = 6 ∨ (k = 7 ∧ 3 ≤ p)) → ¬ OMA.S_mo_46444.HasGnu (p ^ k) (p ^ k)

theorem main : H1 → H2 → OMA.R_mo_46444_R2_H3_R1.H3 := by
  intro h1 h2 p k
  by_cases hle : p ≤ 300
  · exact h1 p k hle
  · exact h2 p k (by omega)

end OMA.R_mo_46444_R2_H3_R1_H3_R1
