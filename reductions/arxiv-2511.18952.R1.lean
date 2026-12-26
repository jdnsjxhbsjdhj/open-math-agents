-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2511_18952

namespace OMA.R_arxiv_2511_18952_R1

/-- Resolved infinite families of Conjecture 3 of arXiv:2511.18952:
all `k = 0` (every `n ≥ 2`, `d ≥ 1`), all `n = 2` (every `k`, `d ≥ 1`),
and all `k = 1, d = 1` (every `n ≥ 2`). -/
def H1 : Prop :=
  ∀ (n e a k d : ℕ) (G : OMA.S_arxiv_2511_18952.MixedGraph n e a),
    2 ≤ n → 1 ≤ d → (k = 0 ∨ n = 2 ∨ (k = 1 ∧ d = 1)) →
    (∀ parts : Finset (Finset (Fin n)),
      OMA.S_arxiv_2511_18952.subpartition parts → 2 ≤ parts.card →
      (k * d + (d - 1)) * (parts.card - 1) < d * OMA.S_arxiv_2511_18952.crossing G parts) →
    ∃ (T : Fin k → OMA.S_arxiv_2511_18952.Links e a)
      (F : OMA.S_arxiv_2511_18952.Links e a),
      (∀ i, OMA.S_arxiv_2511_18952.spanningTree G (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ i, Disjoint (T i) F) ∧ OMA.S_arxiv_2511_18952.branching G F ∧
      (d - 1) * (n - 1) < d * F.card ∧
      (¬ OMA.S_arxiv_2511_18952.spanningTree G F →
        ∃ x, d ≤ OMA.S_arxiv_2511_18952.componentSize G F x)

/-- Remaining open core of Conjecture 3 of arXiv:2511.18952:
`3 ≤ n`, `1 ≤ k`, `1 ≤ d`, and `¬ (k = 1 ∧ d = 1)`. -/
def H2 : Prop :=
  ∀ (n e a k d : ℕ) (G : OMA.S_arxiv_2511_18952.MixedGraph n e a),
    3 ≤ n → 1 ≤ k → 1 ≤ d → ¬ (k = 1 ∧ d = 1) →
    (∀ parts : Finset (Finset (Fin n)),
      OMA.S_arxiv_2511_18952.subpartition parts → 2 ≤ parts.card →
      (k * d + (d - 1)) * (parts.card - 1) < d * OMA.S_arxiv_2511_18952.crossing G parts) →
    ∃ (T : Fin k → OMA.S_arxiv_2511_18952.Links e a)
      (F : OMA.S_arxiv_2511_18952.Links e a),
      (∀ i, OMA.S_arxiv_2511_18952.spanningTree G (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ i, Disjoint (T i) F) ∧ OMA.S_arxiv_2511_18952.branching G F ∧
      (d - 1) * (n - 1) < d * F.card ∧
      (¬ OMA.S_arxiv_2511_18952.spanningTree G F →
        ∃ x, d ≤ OMA.S_arxiv_2511_18952.componentSize G F x)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2511_18952.main := by
  intro h1 h2 n e a k d G hn hd hG
  by_cases hk : k = 0
  · exact h1 n e a k d G hn hd (Or.inl hk) hG
  · by_cases hn2 : n = 2
    · exact h1 n e a k d G hn hd (Or.inr (Or.inl hn2)) hG
    · by_cases hkd : k = 1 ∧ d = 1
      · exact h1 n e a k d G hn hd (Or.inr (Or.inr hkd)) hG
      · exact h2 n e a k d G (by omega) (by omega) hd hkd hG

end OMA.R_arxiv_2511_18952_R1
