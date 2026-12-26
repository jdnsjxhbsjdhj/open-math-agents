import OMAReductions.R_oeis_a208059_R1

namespace OMA.R_oeis_a208059_R1_H2_R1

open OMA.S_oeis_a208059

/-- Quiet-block property for starting values `0 ≤ n ≤ 10`, discharged unconditionally because each orbit reaches `0` within at most `3` steps. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 10 → ∃ M : ℕ, ∀ T : ℕ, ∃ t ≥ T,
    ∀ i ≤ (state n t).2.length,
      (∀ j ≤ t + i, (state n j).1 ≠ 0) → (state n (t + i)).1.natAbs ≤ M

/-- Remaining starting values `10 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 < n → ∃ M : ℕ, ∀ T : ℕ, ∃ t ≥ T,
    ∀ i ≤ (state n t).2.length,
      (∀ j ≤ t + i, (state n j).1 ≠ 0) → (state n (t + i)).1.natAbs ≤ M

theorem main : H1 → H2 → OMA.R_oeis_a208059_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 10
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a208059_R1_H2_R1
