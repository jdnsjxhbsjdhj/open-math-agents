import OMAStatements.S_mo_184327

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_184327.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro N g h hg hh
    have hg0 : (g.1 1 0 : ZMod N) = 0 := by
      obtain ⟨k, hk⟩ := hg
      rw [hk, Int.cast_mul]
      simp
    change (N : ℤ) ∣ (g.1 * h.1) 1 0 ∧
      ((g.1 * h.1) 1 1 : ZMod N) =
        (g.1 1 1 : ZMod N) * (h.1 1 1 : ZMod N) ∧ _
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_right hh _), ?_, ?_⟩
    · simp [Int.cast_add, Int.cast_mul, hg0]
    · have hd := g.2
      rw [Matrix.det_fin_two] at hd
      have hmod := congrArg (fun x : ℤ => (x : ZMod N)) hd
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hg0, mul_zero, sub_zero] at hmod
      exact isUnit_iff_exists_inv'.mpr ⟨_, hmod⟩
  · intro α φ ε hε hφ z
    have hz := hφ z
    rw [hε] at hz
    linear_combination hz / 2
  · intro v C F hC hF
    let a := v / (4 * Real.pi)
    have hlog : Tendsto (fun t : ℝ => Real.log t / t ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hbound : Tendsto (fun t : ℝ => C * (Real.log t / t ^ (1 / 2 : ℝ)))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul hlog
    have hz : Tendsto (fun t : ℝ => F t / t - a) atTop (nhds 0) := by
      apply squeeze_zero_norm' _ hbound
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hp : 0 < t := by linarith
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 hp
      rw [Real.norm_eq_abs, ← Real.sqrt_eq_rpow]
      have he : F t / t - a = (F t - a * t) / t := by field_simp
      rw [he, abs_div, abs_of_pos hp]
      apply (div_le_iff₀ hp).2
      calc
        |F t - a * t| ≤ C * Real.sqrt t * Real.log t := hF t ht
        _ = C * (Real.log t / Real.sqrt t) * t := by
          field_simp
          rw [Real.sq_sqrt hp.le]
          ring
    simpa using hz.add (tendsto_const_nhds (x := a))
