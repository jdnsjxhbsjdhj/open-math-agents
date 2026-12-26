import OMAStatements.S_mo_169126

open OMA.S_mo_169126

theorem OMA.solution : type_of% @OMA.S_mo_169126.main := by
  intro K _ _
  have dim (m n : ℕ) : sdim K m n = (m : K) - (n : K) := by
    simp [sdim, Matrix.trace, Matrix.diag, Fintype.sum_sum_type, sub_eq_add_neg]
  refine ⟨dim, ?_, ?_, ?_⟩
  · intro m n m' n'
    simp only [dim, Nat.cast_add, Nat.cast_mul]
    ring
  · intro z
    cases z with
    | ofNat m => exact ⟨m, 0, by simp [dim]⟩
    | negSucc n => exact ⟨0, n + 1, by simp [dim, Int.cast_negSucc]⟩
  · intro m n h hn
    subst n
    have hm : ((m : ℤ) : K) = ((-1 : ℤ) : K) := by simpa [dim] using h
    have hz : (m : ℤ) = -1 := Int.cast_injective hm
    omega
