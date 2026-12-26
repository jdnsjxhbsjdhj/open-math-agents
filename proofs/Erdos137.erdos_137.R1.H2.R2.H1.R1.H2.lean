import OMAReductions.R_Erdos137_erdos_137_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos137_erdos_137_R1_H2_R2_H1_R1.H2 := by
  intro t ht y hy0 hy1 recY n
  have step (k : ℕ) : y (k + 1) + y (k + 1) ≤ 2 * t * y (k + 1) := by
    rw [← two_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have mono (k : ℕ) : y k ≤ y (k + 1) := by
    induction k with
    | zero => simp [hy0]
    | succ k ih =>
      rw [recY k]
      have := step k
      omega
  induction n with
  | zero => simp [hy0, hy1]
  | succ n ih =>
    have h : y (n + 2) + y n = 2 * t * y (n + 1) := by
      rw [recY n]
      exact Nat.sub_add_cancel ((mono n).trans ((Nat.le_add_right _ _).trans (step n)))
    linear_combination ih + y (n + 2) * h - y n * h
