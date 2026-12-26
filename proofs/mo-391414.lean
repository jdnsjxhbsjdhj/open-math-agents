import OMAStatements.S_mo_391414

open OMA.S_mo_391414

theorem OMA.solution : type_of% @OMA.S_mo_391414.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro N y₀ y R H
    have h (t : ℝ) : H (t, y₀) = y₀ := by
      simp only [H, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    refine ⟨by unfold H; fun_prop, fun z _ => by simp [H], h, ?_⟩
    intro t z ht ht' hz
    rcases hz with rfl | ⟨i,s,hs,hs',rfl⟩
    · exact Or.inl (h t)
    · refine Or.inr ⟨i,(1-t)*s,mul_nonneg (by linarith) hs,
        mul_le_one₀ (by linarith) hs hs',?_⟩
      simp only [H, Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul]
      ring
  · intro z hz r
    have hn := norm_pos_iff.mpr hz
    refine ⟨by simp [r,norm_div,hn.ne'], fun e => by simp [r,e],?_⟩
    intro t ht ht'
    have h : 0 < 1 - t + t / ‖z‖ := by
      rcases lt_or_eq_of_le ht' with h|rfl
      · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (by positivity)
      · simp [hn]
    have he : ((1-t:ℝ):ℂ)*z + (t:ℂ)*r = ((1-t+t/‖z‖:ℝ):ℂ)*z := by
      simp only [r, Complex.ofReal_add, Complex.ofReal_div]
      ring
    rw [he]
    exact mul_ne_zero (by exact_mod_cast h.ne') hz
  · intro V _ _ ω δ h
    have z : ω δ δ = 0 := by linarith [h δ δ]
    refine ⟨by simp [plTwist,z], ?_, ?_⟩
    · intro x y
      simp only [plTwist,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul,z,h y δ]
      ring
    · intro x
      simp [plTwist,z]
  · intro χ
    exact ⟨by rfl,by rfl,by intro g N; unfold χ; ring⟩
