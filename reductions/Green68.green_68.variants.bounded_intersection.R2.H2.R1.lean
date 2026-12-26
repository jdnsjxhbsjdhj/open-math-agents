import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1

open Green68 MvPolynomial

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A →
      (¬ (∀ a ∈ A, ∀ t : ZMod p, ![a 0 + t, a 1 + 2 * t * a 0 + t ^ 2] ∈ A)) →
      ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ d ∧
        (numOffCurve F A : ℝ) ≤ ε * p

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A →
      (¬ (∀ a ∈ A, ∀ t : ZMod p, ![a 0 + t, a 1 + 2 * t * a 0 + t ^ 2] ∈ A)) →
      ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ d ∧
        (numOffCurve F A : ℝ) ≤ ε * p

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_bounded_intersection_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1
