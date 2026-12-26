import OMAStatements.S_mo_151329
open scoped InnerProductSpace
theorem OMA.solution : type_of% @OMA.S_mo_151329.main := by
  intro E F G _ _ _ _ _ _ A A' B B' C C' hA hB hC w hw x L
  refine (and_iff_left_of_imp fun h => ⟨fun hz => ?_, fun ⟨a, b, c⟩ => by simp [L, a, b, c]⟩).2
    (by simp only [L, inner_add_left, real_inner_smul_left, hA, hB, hC, real_inner_self_eq_norm_sq])
  rw [hz, inner_zero_left] at h
  have := mul_nonneg hw.le (sq_nonneg ‖B x‖)
  have := mul_nonneg hw.le (sq_nonneg ‖C x‖)
  refine ⟨?_, ?_, ?_⟩ <;> rw [← norm_eq_zero, ← sq_eq_zero_iff] <;> nlinarith [sq_nonneg ‖A' x‖]
