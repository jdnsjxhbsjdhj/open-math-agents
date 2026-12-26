import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H2_R1

/-!
Split H1 interval 5 ≤ n at n = 305.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H2_R1_H1_R1

open Set Metric

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 305 → ∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [ContractibleSpace X],
  (∀ K : Set X, IsCompact K → ∃ U : Set X, IsOpen U ∧ IsCompact Uᶜ ∧ Disjoint K U ∧
    ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ Nonempty (U ≃ₜ ↥(ball c r \ {c}))) →
  ∃ V : ℕ → Set X,
    (∀ i, IsOpen (V i)) ∧
    (∀ i, Nonempty (V i ≃ₜ EuclideanSpace ℝ (Fin n))) ∧
    (∀ i, V i ⊆ V (i+1)) ∧
    (⋃ i, V i) = univ

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → ∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [ContractibleSpace X],
  (∀ K : Set X, IsCompact K → ∃ U : Set X, IsOpen U ∧ IsCompact Uᶜ ∧ Disjoint K U ∧
    ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧ Nonempty (U ≃ₜ ↥(ball c r \ {c}))) →
  ∃ V : ℕ → Set X,
    (∀ i, IsOpen (V i)) ∧
    (∀ i, Nonempty (V i ≃ₜ EuclideanSpace ℝ (Fin n))) ∧
    (∀ i, V i ⊆ V (i+1)) ∧
    (⋃ i, V i) = univ

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R1_H4_R1_H1_R1_H2_R1_H1_R1
