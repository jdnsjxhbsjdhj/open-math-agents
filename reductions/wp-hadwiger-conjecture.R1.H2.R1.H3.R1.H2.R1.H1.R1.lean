import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1_H2_R1

/-!
Split H1 interval 4 ≤ n at n = 304.
-/

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1

open OMA.S_wp_hadwiger_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → ∀ P : Finset (Fin n → ℝ), 2 ^ n ≤ P.card →
    (interior (convexHull ℝ (P : Set (Fin n → ℝ)))).Nonempty →
    ¬ IsParallelepiped (convexHull ℝ (P : Set (Fin n → ℝ))) →
    ¬ ((∃ p : Fin (n + 1) → (Fin n → ℝ),
          convexHull ℝ (P : Set (Fin n → ℝ)) = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
        convexHull ℝ (P : Set (Fin n → ℝ)) = f '' {x : Fin n → ℝ | ∑ i : Fin n, (x i) ^ 2 ≤ 1})) →
    (∀ Q : Finset (Fin n → ℝ), Q.card ≤ 2 ^ n - 1 →
      convexHull ℝ (P : Set (Fin n → ℝ)) ≠ convexHull ℝ (Q : Set (Fin n → ℝ))) →
    ∃ (s : Fin (2 ^ n - 1) → ℝ) (v : Fin (2 ^ n - 1) → Fin n → ℝ), (∀ i, 0 < s i ∧ s i < 1) ∧
      (P : Set (Fin n → ℝ)) ⊆
        ⋃ i, (fun x => s i • x + v i) '' convexHull ℝ (P : Set (Fin n → ℝ))

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → ∀ P : Finset (Fin n → ℝ), 2 ^ n ≤ P.card →
    (interior (convexHull ℝ (P : Set (Fin n → ℝ)))).Nonempty →
    ¬ IsParallelepiped (convexHull ℝ (P : Set (Fin n → ℝ))) →
    ¬ ((∃ p : Fin (n + 1) → (Fin n → ℝ),
          convexHull ℝ (P : Set (Fin n → ℝ)) = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
        convexHull ℝ (P : Set (Fin n → ℝ)) = f '' {x : Fin n → ℝ | ∑ i : Fin n, (x i) ^ 2 ≤ 1})) →
    (∀ Q : Finset (Fin n → ℝ), Q.card ≤ 2 ^ n - 1 →
      convexHull ℝ (P : Set (Fin n → ℝ)) ≠ convexHull ℝ (Q : Set (Fin n → ℝ))) →
    ∃ (s : Fin (2 ^ n - 1) → ℝ) (v : Fin (2 ^ n - 1) → Fin n → ℝ), (∀ i, 0 < s i ∧ s i < 1) ∧
      (P : Set (Fin n → ℝ)) ⊆
        ⋃ i, (fun x => s i • x + v i) '' convexHull ℝ (P : Set (Fin n → ℝ))

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1_H2_R1_H1_R1
