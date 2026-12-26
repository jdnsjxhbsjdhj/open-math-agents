import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1

/-!
Split H2 at h = 300.
-/

namespace OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1_H2_R1

open Filter
open scoped Topology

def H1 : Prop :=
  ∀ h k : ℕ, h ≤ 300 → 0 < h → ¬ 2 ∣ h → ¬ 3 ∣ h → 1 ≤ k →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (k : ℝ) * |∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| ≤
        (N : ℝ) ∧
      (k : ℝ) * |∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| ≤
        (N : ℝ)

def H2 : Prop :=
  ∀ h k : ℕ, 300 < h → 0 < h → ¬ 2 ∣ h → ¬ 3 ∣ h → 1 ≤ k →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (k : ℝ) * |∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| ≤
        (N : ℝ) ∧
      (k : ℝ) * |∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| ≤
        (N : ℝ)

theorem main : H1 → H2 → OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1.H2 := by
  intro h1 h2 h k
  by_cases hle : h ≤ 300
  · exact h1 h k hle
  · exact h2 h k (by omega)

end OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1_H2_R1
