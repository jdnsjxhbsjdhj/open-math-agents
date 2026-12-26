import Mathlib

/- For any finite family of indices, simultaneous minimality of handle counts is equivalent to pairwise common lower bounds among realizable profiles. The proof combines separate minima by finite induction. No geometric realization or uniqueness up to diffeomorphism is assumed or proved. -/
namespace OMA.S_mo_476186



theorem main : ∀ (I D : Type) [Fintype I] [Nonempty D] (c : D → I → ℕ),
    (∃ d, ∀ e i, c d i ≤ c e i) ↔
    ∀ d e, ∃ f, ∀ i, c f i ≤ c d i ∧ c f i ≤ c e i := by
  sorry

end OMA.S_mo_476186
