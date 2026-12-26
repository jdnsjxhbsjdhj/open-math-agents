import OMAReductions.R_arxiv_2511_03668_R1

/-!
Split tail 3 ≤ d at d = 303.
-/

namespace OMA.R_arxiv_2511_03668_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → d ≤ 303 → d ≤ 63 →
    ∀ X : Finset (EuclideanSpace ℝ (Fin d)), d + 4 ≤ X.card →
      ∀ a b : ℝ, 0 < a → a < b → b ≤ 2 * a →
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
        ∃ f : EuclideanSpace ℝ (Fin d) → Fin (d + 1),
          ∀ x ∈ X, ∀ y ∈ X, dist x y = b → f x ≠ f y

def H2 : Prop :=
  ∀ d : ℕ, 303 < d → d ≤ 63 →
    ∀ X : Finset (EuclideanSpace ℝ (Fin d)), d + 4 ≤ X.card →
      ∀ a b : ℝ, 0 < a → a < b → b ≤ 2 * a →
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
        ∃ f : EuclideanSpace ℝ (Fin d) → Fin (d + 1),
          ∀ x ∈ X, ∀ y ∈ X, dist x y = b → f x ≠ f y

theorem main : H1 → H2 → OMA.R_arxiv_2511_03668_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 303
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_arxiv_2511_03668_R1_H2_R1
