import OMAReductions.R_arxiv_2609_19038_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_2609_19038_R1_H2_R1

open OMA.S_arxiv_2609_19038

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 2 ≤ n →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      (∃ k, OMA.S_arxiv_2609_19038.admitsBorelColoring
        (OMA.S_arxiv_2609_19038.generatedGraph F) k) →
      OMA.S_arxiv_2609_19038.admitsBorelColoring
        (OMA.S_arxiv_2609_19038.generatedGraph F) (2 * n + 1)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 2 ≤ n →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      (∃ k, OMA.S_arxiv_2609_19038.admitsBorelColoring
        (OMA.S_arxiv_2609_19038.generatedGraph F) k) →
      OMA.S_arxiv_2609_19038.admitsBorelColoring
        (OMA.S_arxiv_2609_19038.generatedGraph F) (2 * n + 1)

theorem main : H1 → H2 → OMA.R_arxiv_2609_19038_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2609_19038_R1_H2_R1
