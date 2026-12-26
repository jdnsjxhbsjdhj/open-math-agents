import OMAStatements.S_mo_195421

open OMA.S_mo_195421 CategoryTheory

/- Special reducible quintic in projective three-space. Take w²abc with a=x-y, b=y-z, c=z-x. Every line in w=0 has multiplicity at least two. Points on the diagonal a=b=c=0 and points on any of the three traces in that plane have multiplicity at least three. Proved as ideal-power tests for nonzero factors, without general position or identification of the historical problem. -/

theorem OMA.solution : type_of% @OMA.S_mo_195421.main := by
  intro R _ _ w a b c hw ha hb hc
  refine ⟨by exact mul_ne_zero (pow_ne_zero 2 hw) (mul_ne_zero (mul_ne_zero ha hb) hc), ?_, ?_⟩
  · intro I h
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h 2)
  intro I h
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
  rcases h with ⟨ha', hb', hc'⟩ | ⟨hw', h'⟩
  · apply Ideal.mul_mem_left
    apply Ideal.mul_mem_mul _ hc'
    rw [pow_two]
    exact Ideal.mul_mem_mul ha' hb'
  · apply Ideal.mul_mem_mul (Ideal.pow_mem_pow hw' 2)
    rcases h' with h | h | h
    · exact I.mul_mem_right _ (I.mul_mem_right _ h)
    · exact I.mul_mem_right _ (I.mul_mem_left _ h)
    · exact I.mul_mem_left _ h
