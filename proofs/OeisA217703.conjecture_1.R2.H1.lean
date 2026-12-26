import OMAReductions.R_OeisA217703_conjecture_1_R2

/-! Factorial-square evaluations and positivity for the A217703 polynomials. -/

open OeisA217703 Polynomial

private theorem eval_step (x : ℤ) (k : ℕ) :
    (polyS (k + 2)).eval x =
      (x + 2 * ((k : ℤ) + 1) * ((k : ℤ) + 1 + 1)) * (polyS (k + 1)).eval x -
        ((k : ℤ) + 1) ^ 4 * (polyS k).eval x := by
  rw [polyS]
  simp

theorem OMA.solution : OMA.R_OeisA217703_conjecture_1_R2.H1 := by
  constructor
  · intro n
    induction n using Nat.twoStepInduction with
    | zero | one => simp [polyS]
    | more k h₀ h₁ =>
      rw [eval_step, h₀, h₁, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
      push_cast
      ring
  · intro n x hx
    have h : ∀ k : ℕ, 0 < (polyS k).eval x ∧
        ((k : ℤ) + 1) ^ 2 * (polyS k).eval x ≤ (polyS (k + 1)).eval x := by
      intro k
      induction k with
      | zero => simpa [polyS] using hx
      | succ k ih =>
        have hpos : 0 < (polyS (k + 1)).eval x :=
          lt_of_lt_of_le (mul_pos (by positivity) ih.1) ih.2
        refine ⟨hpos, ?_⟩
        rw [Nat.cast_succ, eval_step]
        nlinarith [mul_le_mul_of_nonneg_left ih.2 (sq_nonneg ((k : ℤ) + 1)),
          mul_nonneg (sub_nonneg.mpr hx) hpos.le]
    exact (h n).1
