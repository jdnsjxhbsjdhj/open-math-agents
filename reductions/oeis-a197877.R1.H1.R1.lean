import OMAReductions.R_oeis_a197877_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a197877_R1_H1_R1

open OMA.S_oeis_a197877

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ((k : ℝ) + 1 - ε) * Real.log (N : ℝ) ≤
      (((Finset.Icc 2 N).filter (fun i => A096535 i ≤ k)).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ((k : ℝ) + 1 - ε) * Real.log (N : ℝ) ≤
      (((Finset.Icc 2 N).filter (fun i => A096535 i ≤ k)).card : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a197877_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a197877_R1_H1_R1
