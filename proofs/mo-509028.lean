import OMAStatements.S_mo_509028


theorem OMA.solution : type_of% @OMA.S_mo_509028.main := by
  refine ⟨fun dF dQ rF rQ hF hQ => ?_, by simp +contextual [neg_div], fun ι s deg rk μ0 hs hr hd => ?_, fun dF dQ rF rQ hF hQ h0 h => ?_⟩
  · have a : (0:ℚ) < rF := Nat.cast_pos.2 hF
    have b : (0:ℚ) < rQ := Nat.cast_pos.2 hQ
    have c : (0:ℚ) < (rF + rQ : ℕ) := Nat.cast_pos.2 (by omega)
    simp only [div_le_div_iff₀ a c, div_le_div_iff₀ c b, div_lt_div_iff₀ a c, div_lt_div_iff₀ c b, div_eq_div_iff a.ne' c.ne', div_eq_div_iff c.ne' b.ne']
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith
  · rw [Finset.sum_congr rfl hd, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ _ (Finset.sum_pos (fun i hi => Nat.cast_pos.2 (hr i hi)) hs).ne'
  · have q : dQ < 0 := by linarith [(div_pos_iff_of_pos_right (Nat.cast_pos.2 hF)).1 h]
    exact ⟨q, div_neg_of_neg_of_pos q (Nat.cast_pos.2 hQ)⟩
