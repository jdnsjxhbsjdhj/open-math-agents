import OMAReductions.R_arxiv_2609_19038_R2

/-!
Split H4 at n = 300.
-/

namespace OMA.R_arxiv_2609_19038_R2_H4_R1

open OMA.S_arxiv_2609_19038 Filter

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 0 < n →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      ∃ (A : Set X) (d : X → Fin (2*n+1)), A ∈ residual X ∧
        (∀ x ∈ A, ∀ i, F i x ∈ A) ∧
        (∀ x ∈ A, ∀ i, x ≠ F i x → d x ≠ d (F i x)) ∧
        ∀ a, BaireMeasurableSet {x | d x = a}

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 0 < n →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      ∃ (A : Set X) (d : X → Fin (2*n+1)), A ∈ residual X ∧
        (∀ x ∈ A, ∀ i, F i x ∈ A) ∧
        (∀ x ∈ A, ∀ i, x ≠ F i x → d x ≠ d (F i x)) ∧
        ∀ a, BaireMeasurableSet {x | d x = a}

theorem main : H1 → H2 → OMA.R_arxiv_2609_19038_R2.H4 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2609_19038_R2_H4_R1
