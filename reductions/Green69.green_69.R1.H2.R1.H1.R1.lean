import OMAReductions.R_Green69_green_69_R1_H2_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Green69_green_69_R1_H2_R1_H1_R1

open Finset Green69
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∀ δ : ℝ, 0 < δ →
    ∃ β K : ℝ, 0 < β ∧ 0 < K ∧ ∃ N : ℕ,
    ∀ (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
      (p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ),
      N ≤ A.card → AtMostOnLine k A → δ * (A.card : ℝ)^2 ≤ T.card →
      (∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1]) →
      ∃ S ⊆ T, β * (A.card : ℝ)^2 ≤ S.card ∧
        ∃ (j : Fin 3) (f : AffineSubspace ℝ (ℝ × ℝ) → AffineSubspace ℝ (ℝ × ℝ)),
          Set.InjOn f (↑S) ∧ (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
          ∀ i, ((S.image fun u => (p u i, p (f u) i)).card : ℝ) ≤ K * A.card

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∀ δ : ℝ, 0 < δ →
    ∃ β K : ℝ, 0 < β ∧ 0 < K ∧ ∃ N : ℕ,
    ∀ (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
      (p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ),
      N ≤ A.card → AtMostOnLine k A → δ * (A.card : ℝ)^2 ≤ T.card →
      (∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1]) →
      ∃ S ⊆ T, β * (A.card : ℝ)^2 ≤ S.card ∧
        ∃ (j : Fin 3) (f : AffineSubspace ℝ (ℝ × ℝ) → AffineSubspace ℝ (ℝ × ℝ)),
          Set.InjOn f (↑S) ∧ (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
          ∀ i, ((S.image fun u => (p u i, p (f u) i)).card : ℝ) ≤ K * A.card

theorem main : H1 → H2 → OMA.R_Green69_green_69_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Green69_green_69_R1_H2_R1_H1_R1
