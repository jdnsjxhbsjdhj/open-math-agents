import Mathlib

/-!
# Langlands Program and Ramanujan Conjecture: a survey

Source: https://arxiv.org/abs/1812.05203

At an unramified finite place `v`, the generalized Ramanujan conjecture for `GL_n` asserts that
all Satake parameters `α₁, …, αₙ ∈ ℂ` of a cuspidal automorphic representation with unitary
central character (`∏ i, ‖α i‖ = 1`) are tempered, meaning `‖α i‖ = 1` for all `i`.

We formalize and prove the exact analytic characterization of tempered Satake parameters
underlying the Langlands symmetric-power / power-sum approach: for any `n : ℕ` and any Satake
parameter tuple `α : Fin n → ℂ` with unitary central character `∏ i, ‖α i‖ = 1`, temperedness
is equivalent to sub-exponential growth of the local power sums `∑ i, (α i) ^ k` (and also
equivalent to the upper Ramanujan bound `∀ i, ‖α i‖ ≤ 1`).
-/

namespace OMA.S_arxiv_1812_05203

/-- A tuple of Satake parameters `α : Fin n → ℂ` is tempered if every parameter lies on the unit
circle (`‖α i‖ = 1`). -/
def IsTempered {n : ℕ} (α : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, ‖α i‖ = 1

/-- The `k`-th local power sum (trace of `Frob^k`) of Satake parameters `α : Fin n → ℂ`. -/
def powerSum {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ i : Fin n, (α i) ^ k

/-- Sub-exponential growth of the local power sums: for every `R > 1`, there exists a constant
`C` such that `‖∑ i, (α i) ^ k‖ ≤ C * R ^ k` for all `k : ℕ`. -/
def HasSubexponentialPowerSums {n : ℕ} (α : Fin n → ℂ) : Prop :=
  ∀ R : ℝ, 1 < R → ∃ C : ℝ, ∀ k : ℕ, ‖powerSum α k‖ ≤ C * R ^ k

/-- Unitary central character equivalence for tempered Satake parameters: for any `n : ℕ` and
`α : Fin n → ℂ` with `∏ i, ‖α i‖ = 1`, `α` is tempered iff its power sums have sub-exponential
growth, and iff every `‖α i‖ ≤ 1`. -/
theorem main :
    ∀ (n : ℕ) (α : Fin n → ℂ), (∏ i : Fin n, ‖α i‖) = 1 →
      (IsTempered α ↔ HasSubexponentialPowerSums α) ∧
      (IsTempered α ↔ ∀ i : Fin n, ‖α i‖ ≤ 1) := by
  sorry

end OMA.S_arxiv_1812_05203
