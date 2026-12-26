import OMAStatements.S_mo_419523

/-!
# Universal Sub-Series Summability and Strict Positivity `0 < x A` for Factorial Reciprocals (mo-419523)

The factorial reciprocal series `n ↦ 1 / n!` is summable over every subset `A : Set ℕ`, and
`0 < x A` holds whenever `A.Infinite`.
-/

namespace OMA.R_mo_419523_R1

open OMA.S_mo_419523

/-- Summability of `(1 : ℝ) / n!` on every `A : Set ℕ` and strict positivity `0 < x A` for `A.Infinite`. -/
def H1 : Prop :=
  (∀ A : Set ℕ, Summable (fun n : A => (1 : ℝ) / ((n : ℕ).factorial : ℝ))) ∧
  ∀ A : Set ℕ, A.Infinite → 0 < x A

/-- Existence of an infinite `A : Set ℕ` with positive algebraic reciprocal-factorial sum `x A`. -/
def H2 : Prop :=
  (∀ A : Set ℕ, Summable (fun n : A => (1 : ℝ) / ((n : ℕ).factorial : ℝ))) →
  (∀ A : Set ℕ, A.Infinite → 0 < x A) →
  ∃ A : Set ℕ, A.Infinite ∧ 0 < x A ∧ IsAlgebraic ℚ (x A)

theorem main : H1 → H2 → type_of% @OMA.S_mo_419523.main := by
  rintro ⟨hsum, hpos⟩ h2
  obtain ⟨A, hinf, _, halg⟩ := h2 hsum hpos
  exact ⟨A, hinf, halg⟩

end OMA.R_mo_419523_R1
