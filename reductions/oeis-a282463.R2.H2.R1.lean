import OMAReductions.R_oeis_a282463_R2

namespace OMA.R_oeis_a282463_R2_H2_R1

open OMA.S_oeis_a282463

/-- Infinite paired zero-coordinate families `n = 16 * m^4 + z^2 + w^2` (`1 ≤ m`) and `n = 4 * k^2 + 4 * l^2 + w^2` (`k < l`), each yielding at least two distinct valid representations in `P n`. -/
def H1 : Prop :=
  ∀ n : ℕ,
    ((∃ m z w : ℕ, 1 ≤ m ∧ n = 16 * m ^ 4 + z ^ 2 + w ^ 2) ∨
      (∃ k l w : ℕ, k < l ∧ n = 4 * k ^ 2 + 4 * l ^ 2 + w ^ 2)) →
    1 < a n

/-- Remaining integers `3911 < n` (`¬ 16 ∣ n`) outside both paired families and outside `R2`'s diagonal fourth-power family. -/
def H2 : Prop :=
  ∀ n : ℕ, 3911 < n → ¬ 16 ∣ n →
    (∀ u v r s w : ℕ, u < v → 2 * u ^ 4 + r ^ 2 = 2 * v ^ 4 + s ^ 2 → n ≠ 2 * u ^ 4 + r ^ 2 + w ^ 2) →
    ¬ ((∃ m z w : ℕ, 1 ≤ m ∧ n = 16 * m ^ 4 + z ^ 2 + w ^ 2) ∨
        (∃ k l w : ℕ, k < l ∧ n = 4 * k ^ 2 + 4 * l ^ 2 + w ^ 2)) →
    1 < a n

theorem main : H1 → H2 → OMA.R_oeis_a282463_R2.H2 := by
  intro h1 h2 n hn h16 hdiag
  by_cases hfam : (∃ m z w : ℕ, 1 ≤ m ∧ n = 16 * m ^ 4 + z ^ 2 + w ^ 2) ∨
      (∃ k l w : ℕ, k < l ∧ n = 4 * k ^ 2 + 4 * l ^ 2 + w ^ 2)
  · exact h1 n hfam
  · exact h2 n hn h16 hdiag hfam

end OMA.R_oeis_a282463_R2_H2_R1
