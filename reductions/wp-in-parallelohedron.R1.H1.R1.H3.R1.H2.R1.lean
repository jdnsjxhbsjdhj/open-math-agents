import OMAReductions.R_wp_in_parallelohedron_R1_H1_R1_H3_R1

/-!
Split tail 4 ≤ d at d = 304.
-/

namespace OMA.R_wp_in_parallelohedron_R1_H1_R1_H3_R1_H2_R1

open Set OMA.S_wp_in_parallelohedron
open scoped RealInnerProductSpace

def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 304 → d ≤ 5 → ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsParallelohedron P →
    ∀ (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
      (F : Finset (EuclideanSpace ℝ (Fin d)))
      (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (e : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      (
      (∀ x, ∃ t ∈ lattice b, x - t ∈ P) ∧
      (∀ t ∈ lattice b, t ≠ 0 → Disjoint ((fun x => t + x) '' interior P) (interior P)) ∧
      (∀ x, x ∈ P ↔ ∀ v ∈ F, 2 * ⟪n v, x - c⟫ ≤ 1) ∧
      (∀ x, c + x ∈ P ↔ c - x ∈ P) ∧
      ∀ v ∈ F, v ∈ lattice b ∧ ⟪n v, v⟫ = 1 ∧
        (∀ u ∈ F, u ≠ v → ⟪n u, v⟫ < 1) ∧
        ∀ x ∈ P, 2 * ⟪n v, x - c⟫ = 1 → x - v ∈ P) → (∀ j, e j ∈ F) →
      ∀ (i : Fin d) (S : Finset (EuclideanSpace ℝ (Fin d))), S ⊆ F → S.card ≤ d →
        ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d), ⟪L (e i), L (e i)⟫ = 1 ∧
          (∀ j, (∀ x, ⟪L (e j), L x⟫ = ⟪L (e j), L (e j)⟫ * ⟪n (e j), x⟫)) ∧
          ∀ v ∈ S, (∀ x, ⟪L v, L x⟫ = ⟪L v, L v⟫ * ⟪n v, x⟫)

def H2 : Prop :=
  ∀ d : ℕ, 304 < d → d ≤ 5 → ∀ P : Set (EuclideanSpace ℝ (Fin d)), IsParallelohedron P →
    ∀ (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
      (F : Finset (EuclideanSpace ℝ (Fin d)))
      (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (e : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      (
      (∀ x, ∃ t ∈ lattice b, x - t ∈ P) ∧
      (∀ t ∈ lattice b, t ≠ 0 → Disjoint ((fun x => t + x) '' interior P) (interior P)) ∧
      (∀ x, x ∈ P ↔ ∀ v ∈ F, 2 * ⟪n v, x - c⟫ ≤ 1) ∧
      (∀ x, c + x ∈ P ↔ c - x ∈ P) ∧
      ∀ v ∈ F, v ∈ lattice b ∧ ⟪n v, v⟫ = 1 ∧
        (∀ u ∈ F, u ≠ v → ⟪n u, v⟫ < 1) ∧
        ∀ x ∈ P, 2 * ⟪n v, x - c⟫ = 1 → x - v ∈ P) → (∀ j, e j ∈ F) →
      ∀ (i : Fin d) (S : Finset (EuclideanSpace ℝ (Fin d))), S ⊆ F → S.card ≤ d →
        ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d), ⟪L (e i), L (e i)⟫ = 1 ∧
          (∀ j, (∀ x, ⟪L (e j), L x⟫ = ⟪L (e j), L (e j)⟫ * ⟪n (e j), x⟫)) ∧
          ∀ v ∈ S, (∀ x, ⟪L v, L x⟫ = ⟪L v, L v⟫ * ⟪n v, x⟫)

theorem main : H1 → H2 → OMA.R_wp_in_parallelohedron_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 304
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_wp_in_parallelohedron_R1_H1_R1_H3_R1_H2_R1
