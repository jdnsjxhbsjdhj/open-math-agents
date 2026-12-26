import OMAReductions.R_oeis_a379151_R2

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a379151_R2_H1_R1

open Finset Filter Asymptotics

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Tendsto
      (fun n : ℕ =>
        (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
            ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) / (n : ℝ) ^ 2)
      atTop (nhds 0)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Tendsto
      (fun n : ℕ =>
        (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
            ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) / (n : ℝ) ^ 2)
      atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_oeis_a379151_R2.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a379151_R2_H1_R1
