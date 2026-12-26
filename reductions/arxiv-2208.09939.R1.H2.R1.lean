import OMAReductions.R_arxiv_2208_09939_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_2208_09939_R1_H2_R1

open OMA.S_arxiv_2208_09939
open scoped ContDiff

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 2 ≤ n → ∀ (U : Set (Coordinates n)) (f : Coordinates n → ℝ)
      (x₀ : Coordinates n),
      IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f x₀ = 0 →
      (∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) →
      ∃ H : Set (Coordinates n), IsCylindricalBall U f x₀ H

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 2 ≤ n → ∀ (U : Set (Coordinates n)) (f : Coordinates n → ℝ)
      (x₀ : Coordinates n),
      IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f x₀ = 0 →
      (∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) →
      ∃ H : Set (Coordinates n), IsCylindricalBall U f x₀ H

theorem main : H1 → H2 → OMA.R_arxiv_2208_09939_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2208_09939_R1_H2_R1
