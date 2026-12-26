import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1_H2_R1

/-!
Split tail 4 ≤ n at n = 304.
-/

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.S_wp_hadwiger_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty →
    ¬ IsParallelepiped K →
    ¬ ((∃ p : Fin (n + 1) → (Fin n → ℝ), K = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
        K = f '' {x : Fin n → ℝ | ∑ i : Fin n, (x i) ^ 2 ≤ 1})) →
    (∀ P : Finset (Fin n → ℝ), K ≠ convexHull ℝ (P : Set (Fin n → ℝ))) →
    CoveredBy K (2 ^ n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty →
    ¬ IsParallelepiped K →
    ¬ ((∃ p : Fin (n + 1) → (Fin n → ℝ), K = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
        K = f '' {x : Fin n → ℝ | ∑ i : Fin n, (x i) ^ 2 ≤ 1})) →
    (∀ P : Finset (Fin n → ℝ), K ≠ convexHull ℝ (P : Set (Fin n → ℝ))) →
    CoveredBy K (2 ^ n - 1)

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1
