import OMAReductions.R_arxiv_2609_06717_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_2609_06717_R1_H2_R1

open OMA.S_arxiv_2609_06717

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 1 ≤ n → 2 * n + 6 < k →
    (({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t})).ncard ≤
      ({w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
          (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)}).ncard

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 1 ≤ n → 2 * n + 6 < k →
    (({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t})).ncard ≤
      ({w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
          (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)}).ncard

theorem main : H1 → H2 → OMA.R_arxiv_2609_06717_R1.H2 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_arxiv_2609_06717_R1_H2_R1
