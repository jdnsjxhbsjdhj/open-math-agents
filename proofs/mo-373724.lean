import OMAStatements.S_mo_373724

theorem OMA.solution : type_of% @OMA.S_mo_373724.main := by
  intro z L hz h
  let t := fun n : ℕ => z^n + z⁻¹^n
  change Filter.Tendsto t _ _ at h
  have hd : L = L * L - 2 := by
    have he : (fun n => t (n+n)) = fun n => t n * t n - 2 := by
      funext n
      simp only [t, pow_add, inv_pow]
      field_simp
      ring
    have ht := h.comp (show Filter.Tendsto (fun n : ℕ => n+n) Filter.atTop Filter.atTop from
      Filter.tendsto_atTop_mono (fun n => Nat.le_add_right n n) Filter.tendsto_id)
    rw [Function.comp_def, he] at ht
    exact tendsto_nhds_unique ht ((h.mul h).sub tendsto_const_nhds)
  have hn : L ≠ 0 := by
    intro h0
    rw [h0] at hd
    norm_num at hd
  have hs : ∀ k : ℕ, Filter.Tendsto (fun n => t (n+k)) Filter.atTop (nhds L) :=
    fun k => h.comp (Filter.tendsto_atTop_mono (fun n => Nat.le_add_right n k) Filter.tendsto_id)
  have he : (fun n => t (n+2) + t n) = fun n => (z + z⁻¹) * t (n+1) := by
    funext n
    simp only [t, pow_add]
    field_simp
    ring
  have ht := (hs 2).add h
  rw [he] at ht
  have hh : L + L = (z + z⁻¹) * L :=
    tendsto_nhds_unique ht (tendsto_const_nhds.mul (hs 1))
  rw [← two_mul] at hh
  have eq := mul_right_cancel₀ hn hh
  field_simp at eq
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination -eq
