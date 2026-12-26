import OMAReductions.R_arxiv_2511_03668_R3_H2_R1

/-!
Split tail 4 ≤ d at d = 304.
-/

namespace OMA.R_arxiv_2511_03668_R3_H2_R1_H2_R1

open Matrix Polynomial

def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 304 → d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    2*d + 3 ≤ X.card → X.card ≤ (d + 2).choose 2 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 6 →
      (X.card - (d + 2)) * (2*k - 1)^2 ≤ (d + 2) * (X.card - 1) →
    ∀ a b : ℝ, 0 < a → a < b → (k : ℝ) * a^2 + b^2 = k * b^2 →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      ∃ c : X → Fin (d + 1), ∀ x y : X, dist x.1 y.1 = b → c x ≠ c y

def H2 : Prop :=
  ∀ d : ℕ, 304 < d → d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    2*d + 3 ≤ X.card → X.card ≤ (d + 2).choose 2 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 6 →
      (X.card - (d + 2)) * (2*k - 1)^2 ≤ (d + 2) * (X.card - 1) →
    ∀ a b : ℝ, 0 < a → a < b → (k : ℝ) * a^2 + b^2 = k * b^2 →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      ∃ c : X → Fin (d + 1), ∀ x y : X, dist x.1 y.1 = b → c x ≠ c y

theorem main : H1 → H2 → OMA.R_arxiv_2511_03668_R3_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 304
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_arxiv_2511_03668_R3_H2_R1_H2_R1
