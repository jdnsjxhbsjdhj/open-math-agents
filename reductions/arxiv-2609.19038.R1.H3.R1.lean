import OMAReductions.R_arxiv_2609_19038_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_arxiv_2609_19038_R1_H3_R1

open OMA.S_arxiv_2609_19038

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 0 < n →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      ¬ (∃ k, OMA.S_arxiv_2609_19038.admitsBorelColoring
        (OMA.S_arxiv_2609_19038.generatedGraph F) k) →
      ∃ c : (OMA.S_arxiv_2609_19038.generatedGraph F).Coloring (Fin (2 * n + 1)),
        ∀ a, BaireMeasurableSet {x | c x = a}

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 0 < n →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      ¬ (∃ k, OMA.S_arxiv_2609_19038.admitsBorelColoring
        (OMA.S_arxiv_2609_19038.generatedGraph F) k) →
      ∃ c : (OMA.S_arxiv_2609_19038.generatedGraph F).Coloring (Fin (2 * n + 1)),
        ∀ a, BaireMeasurableSet {x | c x = a}

theorem main : H1 → H2 → OMA.R_arxiv_2609_19038_R1.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2609_19038_R1_H3_R1
