import OMAReductions.R_arxiv_2204_04299_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_arxiv_2204_04299_R1_H2_R1_H1_R1

open OMA.S_arxiv_2204_04299
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Even n → ∀ d : Fin n → ℕ, IsGraphic d → (∃ v, d v ≠ 2) →
    ∀ k : ℕ, 2 ≤ k → k ≤ 5 → (∀ v, k ≤ d v) → (∃ v, d v ≠ k) → IsGraphic (fun v => d v - k) →
      ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G k

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Even n → ∀ d : Fin n → ℕ, IsGraphic d → (∃ v, d v ≠ 2) →
    ∀ k : ℕ, 2 ≤ k → k ≤ 5 → (∀ v, k ≤ d v) → (∃ v, d v ≠ k) → IsGraphic (fun v => d v - k) →
      ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G k

theorem main : H1 → H2 → OMA.R_arxiv_2204_04299_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2204_04299_R1_H2_R1_H1_R1
