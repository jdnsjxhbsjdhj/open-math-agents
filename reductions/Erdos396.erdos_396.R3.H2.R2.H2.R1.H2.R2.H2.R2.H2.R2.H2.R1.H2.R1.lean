import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1

/-!
Split H2 at R = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ R : ℕ, R ≤ 300 → ∃ v : ℕ, ∀ j < R, v + j + 1 ∣ (v + j + 1).centralBinom

def H2 : Prop :=
  ∀ R : ℕ, 300 < R → ∃ v : ℕ, ∀ j < R, v + j + 1 ∣ (v + j + 1).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 R
  by_cases hle : R ≤ 300
  · exact h1 R hle
  · exact h2 R (by omega)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1
