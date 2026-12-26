import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H1_R1

/-!
Split H1 at b = 300.
-/

namespace OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1

open Filter Topology SimpleGraph Finset

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → ∃ l : ℝ, Tendsto (fun a : ℕ =>
    Real.log (diagonalRamsey (3^b * 2^a)) / ((3:ℝ)^b * 2^a)) atTop (𝓝 l)

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → ∃ l : ℝ, Tendsto (fun a : ℕ =>
    Real.log (diagonalRamsey (3^b * 2^a)) / ((3:ℝ)^b * 2^a)) atTop (𝓝 l)

theorem main : H1 → H2 → OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 b
  by_cases hle : b ≤ 300
  · exact h1 b hle
  · exact h2 b (by omega)

end OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1
