import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1

open Green68

def H1 : Prop :=
  ∀ k d : ℕ, k ≤ 300 → ∃ M : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A →
        ∀ S : Finset (MvPolynomial (Fin 2) (ZMod p)),
          (S : Set (MvPolynomial (Fin 2) (ZMod p))).Pairwise (fun F G ↦ ¬ Associated F G) →
          (∀ F ∈ S, Irreducible F ∧ F.totalDegree ≤ d ∧
            ∃ B ⊆ A, δ * p ≤ (B.card : ℝ) ∧ ∀ a ∈ B, MvPolynomial.eval a F = 0) →
          S.card ≤ M

def H2 : Prop :=
  ∀ k d : ℕ, 300 < k → ∃ M : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A →
        ∀ S : Finset (MvPolynomial (Fin 2) (ZMod p)),
          (S : Set (MvPolynomial (Fin 2) (ZMod p))).Pairwise (fun F G ↦ ¬ Associated F G) →
          (∀ F ∈ S, Irreducible F ∧ F.totalDegree ≤ d ∧
            ∃ B ⊆ A, δ * p ≤ (B.card : ℝ) ∧ ∀ a ∈ B, MvPolynomial.eval a F = 0) →
          S.card ≤ M

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_bounded_intersection_R1.H2 := by
  intro h1 h2 k d
  by_cases hle : k ≤ 300
  · exact h1 k d hle
  · exact h2 k d (by omega)

end OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1
