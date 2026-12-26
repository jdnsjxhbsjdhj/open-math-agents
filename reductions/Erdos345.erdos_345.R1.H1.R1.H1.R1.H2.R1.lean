import OMAReductions.R_Erdos345_erdos_345_R1_H1_R1_H1_R1

/-!
Split H2 at B = 300.
-/

namespace OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1

open Finset Filter
open scoped Topology

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ k ≥ B,
    Real.exp ((23 / 50 : ℝ) * Real.log k / Real.log (Real.log k)) <
      (((Nat.primesLE (k + 1)).filter (fun p => p - 1 ∣ k)).card : ℝ)

set_option maxHeartbeats 1600000 in

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ k ≥ B,
    Real.exp ((23 / 50 : ℝ) * Real.log k / Real.log (Real.log k)) <
      (((Nat.primesLE (k + 1)).filter (fun p => p - 1 ∣ k)).card : ℝ)

set_option maxHeartbeats 1600000 in

theorem main : H1 → H2 → OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1
