import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1

open Set Topology TopologicalSpace

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X] [Nonempty X],
    HasLebesgueCoveringDimensionEq X n →
    ∃ f : ℕ → (Fin n → ℝ) → X, (∀ i, Continuous (f i)) ∧
      (∀ i, Function.Injective (f i)) ∧ (interior (⋃ i, range (f i))).Nonempty

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X] [Nonempty X],
    HasLebesgueCoveringDimensionEq X n →
    ∃ f : ℕ → (Fin n → ℝ) → X, (∀ i, Continuous (f i)) ∧
      (∀ i, Function.Injective (f i)) ∧ (interior (⋃ i, range (f i))).Nonempty

theorem main : H1 → H2 → OMA.R_BingBorsuk_bing_borsuk_conjecture_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1
