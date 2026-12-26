import OMAStatements.S_mo_451120
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451120.main := by
  unfold S_mo_451120.slope
  refine ⟨fun a b c e h k => ?_, fun r d l hr => ⟨by field_simp, by ring⟩, fun n d hn hd => ?_⟩
  · have s := add_pos h k
    rw [div_lt_div_iff₀ h s, div_lt_div_iff₀ s k, div_eq_div_iff h.ne' s.ne', div_eq_div_iff s.ne' k.ne']
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro <;> linarith
  · have h1 : (1:ℚ) ≤ n := mod_cast hn
    have h2 : (2:ℚ) ≤ d := mod_cast hd
    refine ⟨?_, ?_, ?_, by ring, by push_cast; ring, ?_, ?_⟩ <;> first
      | rw [div_lt_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith [sq_nonneg (d - 2 : ℚ)]
      | push_cast; simp only [div_neg_iff, div_pos_iff, div_eq_zero_iff, mul_neg_iff, mul_pos_iff, mul_eq_zero, sub_sub,
          sub_pos, sub_neg, sub_eq_zero]; norm_cast; omega
