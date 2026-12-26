import OMAStatements.S_mo_481178
theorem OMA.solution : type_of% @OMA.S_mo_481178.main := by
  refine ⟨fun R _ => ?_, fun Cl _ Cart K r hr hK hmin m => ?_, fun ι a => ⟨fun h i => (h i).le, fun h i => lt_of_lt_of_le (by norm_num) (h i), fun h i => (h i).le, by norm_num⟩, fun r x hr => ?_⟩
  · have h : ∀ f : Module.Dual ℤ (ZMod 2), f = 0 := fun f => LinearMap.ext fun x => by
      have := congrArg f (by revert x; decide : x + x = 0)
      rw [map_add, map_zero] at this
      show f x = 0
      omega
    exact ⟨fun d => (Module.evalEquiv R _).bijective, h, fun e he => absurd (he (LinearMap.ext fun f => by rw [h f, map_zero, map_zero] : e 1 = e 0)) (by decide)⟩
  · have hK' : (r : ℤ) • K ∈ Cart := by rwa [natCast_zsmul]
    refine ⟨fun hm => ?_, ?_⟩
    · have h1 : (m % (r:ℤ)) • K ∈ Cart := by
        rw [Int.emod_def, sub_zsmul, mul_comm, mul_zsmul]
        exact Cart.add_mem hm (Cart.neg_mem (Cart.zsmul_mem hK' _))
      by_contra h4
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg m (by omega : (r : ℤ) ≠ 0))
      have h3 := Int.emod_lt_of_pos m (by omega : (0:ℤ) < r)
      rw [hk, natCast_zsmul] at h1
      exact hmin k (by omega) (by omega) h1
    · rintro ⟨c, rfl⟩
      rw [mul_comm, mul_zsmul]
      exact Cart.zsmul_mem hK' _
  · have h : (0:ℚ) < r := by exact_mod_cast hr
    exact ⟨mul_pos_iff_of_pos_left h, by simp [h.ne'], fun hh => by nlinarith, mul_neg_of_pos_of_neg h⟩
