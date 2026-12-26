import FormalConjectures.Wikipedia.ErdosUlamProblem

/-!
# Countable Open-Ball Basis Reduction for the Erdős–Ulam Problem (`R2`)

Reduces `ErdosUlamProblem.erdos_ulam_problem` to:
- `H1`: existence of a countable sequence of nonempty open balls in `ℝ²` such that any subset
  intersecting every ball in the sequence is dense in `ℝ²` (second-countability of `ℝ²`),
- `H2`: for any countable sequence of nonempty open balls in `ℝ²`, there exists a
  `PairwiseRationalDistances` subset intersecting every ball in the sequence.
-/

namespace OMA.R_ErdosUlamProblem_erdos_ulam_problem_R2

open ErdosUlamProblem

/-- Existence of a countable basis of open balls witnessing density in `ℝ²`. -/
def H1 : Prop :=
  ∃ (c : ℕ → EuclideanSpace ℝ (Fin 2)) (r : ℕ → ℝ),
    (∀ n, 0 < r n) ∧
    ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
      (∀ n, (S ∩ Metric.ball (c n) (r n)).Nonempty) → Dense S

/-- Any countable family of open balls in `ℝ²` is met by some pairwise rational-distance set. -/
def H2 : Prop :=
  ∀ (c : ℕ → EuclideanSpace ℝ (Fin 2)) (r : ℕ → ℝ),
    (∀ n, 0 < r n) →
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      PairwiseRationalDistances S ∧ ∀ n, (S ∩ Metric.ball (c n) (r n)).Nonempty

theorem main : H1 → H2 → type_of% @ErdosUlamProblem.erdos_ulam_problem := by
  rintro ⟨c, r, hr, hbasis⟩ h2
  obtain ⟨S, hrat, hhit⟩ := h2 c r hr
  exact ⟨S, hbasis S hhit, hrat⟩

end OMA.R_ErdosUlamProblem_erdos_ulam_problem_R2
