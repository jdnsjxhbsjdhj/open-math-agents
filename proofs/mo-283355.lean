import OMAStatements.S_mo_283355

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_283355.main := by
  refine (fun m => ⟨m, ?_, fun e1 e2 z1 z2 h => by linear_combination (z1.im * z2.im * (e1 * e2 + 1)) * h, ?_⟩) ?_
  · intro a b c d z h hz
    have hne : (c : ℂ) * z + d ≠ 0 := by
      intro h0
      obtain ⟨hr, rfl | hc⟩ := by simpa [Complex.ext_iff] using h0
      · simp_all
      · linarith
    have him : (((a : ℂ) * z + b) / (c * z + d)).im = z.im / ‖(c : ℂ) * z + d‖ ^ 2 := by
      rw [div_im, Complex.sq_norm, div_sub_div_same]
      congr 1
      simp
      linear_combination z.im * h
    exact ⟨hne, him, him ▸ div_pos hz (pow_pos (norm_pos_iff.2 hne) 2)⟩
  · intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ z₁ z₂ h1 h2 hz1 hz2
    obtain ⟨n1, e1, _⟩ := m a₁ b₁ c₁ d₁ z₁ h1 hz1
    obtain ⟨n2, e2, _⟩ := m a₂ b₂ c₂ d₂ z₂ h2 hz2
    have := norm_pos_iff.2 n1
    have := norm_pos_iff.2 n2
    rw [e1, e2, div_mul_div_comm, div_le_iff₀ (by positivity)]
    exact le_mul_iff_one_le_right (mul_pos hz1 hz2)
  · intro z1 z2 h1 h2
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    have n1 : 0 ≤ z1.re^2 * z2.re^2 := by positivity
    have n2 : 0 ≤ z1.re^2 * z2.im^2 := by positivity
    have n3 : 0 ≤ z2.re^2 * z1.im^2 := by positivity
    refine ⟨by linarith, fun h => ?_, by rintro ⟨r1, r2⟩; rw [r1, r2]; ring⟩
    have q2 : z1.re^2 * z2.im^2 = 0 := by linarith
    have q3 : z2.re^2 * z1.im^2 = 0 := by linarith
    exact ⟨by simpa [h2.ne'] using q2, by simpa [h1.ne'] using q3⟩
