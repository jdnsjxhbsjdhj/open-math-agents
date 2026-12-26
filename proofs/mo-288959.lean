import OMAStatements.S_mo_288959

theorem OMA.solution : type_of% @OMA.S_mo_288959.main := by
  refine ⟨fun p hp Np => ?_, fun p hp => ?_, fun p c N0 _ => by push_cast; ring, fun K _ p a T hp hT => by field_simp; ring⟩ <;>
  have : (p:ℚ) ≠ 0 := by positivity
  · constructor <;> push_cast <;> field_simp <;> ring
  · simp [mul_add, mul_sub, this]
