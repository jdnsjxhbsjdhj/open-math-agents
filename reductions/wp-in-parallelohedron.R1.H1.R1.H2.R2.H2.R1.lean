import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1_H2_R2

/-!
Split tail 2 ≤ d at d = 302.
-/

namespace OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R2_H2_R1

open Set Module OMA.S_wp_in_parallelohedron
open scoped RealInnerProductSpace

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 302 → d ≤ 3 → ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsParallelohedron P →
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
    ¬ (∃ A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      P = A '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ 1}) →
    ∀ (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)),
      c ∈ interior P → (∀ x, c+x ∈ P ↔ c-x ∈ P) →
      (∀ x, ∃ t ∈ lattice b, x - t ∈ P) →
      (∀ t ∈ lattice b, t ≠ 0 → Disjoint ((fun x => t + x) '' interior P) (interior P)) →
      (∀ t ∈ lattice b, t ≠ 0 → IsExposed ℝ P {y ∈ P | y-t ∈ P}) →
      ∀ k : ℕ, k ≤ Nat.choose (d+1) 2 →
      ∀ y t : Fin k → EuclideanSpace ℝ (Fin d),
      (∀ i, t i ∈ lattice b ∧ t i ≠ 0 ∧ y i ∈ P ∧ y i - t i ∈ P) →
      ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
        ∀ i, ‖L (y i - c)‖ = ‖L (y i - c - t i)‖

-- Adapted final affine change of coordinates from the sibling reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/242d8533ea22b83160b08e55f8c59cafee71a67d/reductions/wp-in-parallelohedron.R1.H1.R1.H3.R1.lean#L249-L289 (via LTS Wiki)

def H2 : Prop :=
  ∀ d : ℕ, 302 < d → d ≤ 3 → ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsParallelohedron P →
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
    ¬ (∃ A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      P = A '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ 1}) →
    ∀ (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)),
      c ∈ interior P → (∀ x, c+x ∈ P ↔ c-x ∈ P) →
      (∀ x, ∃ t ∈ lattice b, x - t ∈ P) →
      (∀ t ∈ lattice b, t ≠ 0 → Disjoint ((fun x => t + x) '' interior P) (interior P)) →
      (∀ t ∈ lattice b, t ≠ 0 → IsExposed ℝ P {y ∈ P | y-t ∈ P}) →
      ∀ k : ℕ, k ≤ Nat.choose (d+1) 2 →
      ∀ y t : Fin k → EuclideanSpace ℝ (Fin d),
      (∀ i, t i ∈ lattice b ∧ t i ≠ 0 ∧ y i ∈ P ∧ y i - t i ∈ P) →
      ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
        ∀ i, ‖L (y i - c)‖ = ‖L (y i - c - t i)‖

-- Adapted final affine change of coordinates from the sibling reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/242d8533ea22b83160b08e55f8c59cafee71a67d/reductions/wp-in-parallelohedron.R1.H1.R1.H3.R1.lean#L249-L289 (via LTS Wiki)

theorem main : H1 → H2 → OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 302
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_wp_in_parallelohedron_R1_H1_R1_H2_R2_H2_R1
