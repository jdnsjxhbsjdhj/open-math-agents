import OMAReductions.R_arxiv_2108_13277_R1_H2_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_arxiv_2108_13277_R1_H2_R2_H1_R1

open Set Metric
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (¬ ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      AffineIndependent ℝ v ∧ K = convexHull ℝ (Set.range v)) →
    (K.extremePoints ℝ).Finite →
    ∃ r : ℝ, 0 < r ∧
      ∃ c : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n),
          ∀ i : Fin (2 ^ n), ∀ G : Finset (EuclideanSpace ℝ (Fin n)),
            (∀ x ∈ G, x ∈ K.extremePoints ℝ ∧ c x = i) → G.card ≤ n + 1 →
              ∃ t : EuclideanSpace ℝ (Fin n),
                ∀ x ∈ G, ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r → x + (t + z) ∈ K

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (¬ ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      AffineIndependent ℝ v ∧ K = convexHull ℝ (Set.range v)) →
    (K.extremePoints ℝ).Finite →
    ∃ r : ℝ, 0 < r ∧
      ∃ c : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n),
          ∀ i : Fin (2 ^ n), ∀ G : Finset (EuclideanSpace ℝ (Fin n)),
            (∀ x ∈ G, x ∈ K.extremePoints ℝ ∧ c x = i) → G.card ≤ n + 1 →
              ∃ t : EuclideanSpace ℝ (Fin n),
                ∀ x ∈ G, ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < r → x + (t + z) ∈ K

theorem main : H1 → H2 → OMA.R_arxiv_2108_13277_R1_H2_R2.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2108_13277_R1_H2_R2_H1_R1
