import OMAStatements.S_mo_128024

theorem OMA.solution : type_of% @OMA.S_mo_128024.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V0 V1 V2 _ _ _ _ _ _ _ _ _ d0 d1 hd
    let e := d0.codRestrict (LinearMap.ker d1)
      (fun x => LinearMap.mem_ker.mpr (congr_arg (fun f : V0 →ₗ[ℝ] V2 => f x) hd))
    change (Module.finrank ℝ (LinearMap.ker d0) : ℤ) -
      (Module.finrank ℝ (LinearMap.ker d1 ⧸ LinearMap.range e) : ℤ) +
      (Module.finrank ℝ (V2 ⧸ LinearMap.range d1) : ℤ) = _
    have hk : LinearMap.ker e = LinearMap.ker d0 := by
      ext x
      simp [e, LinearMap.mem_ker, Subtype.ext_iff]
    have h0 := LinearMap.finrank_range_add_finrank_ker e
    rw [hk] at h0
    have h1 := LinearMap.finrank_range_add_finrank_ker d1
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range e)
    have h3 := Submodule.finrank_quotient_add_finrank (LinearMap.range d1)
    omega
  · intro a b
    dsimp only
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · apply Prod.ext <;> funext i <;> change _ = _ <;> simp <;> ring
    · apply Prod.ext <;> funext i <;> change _ = _ <;> simp <;> ring
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i hi
      ring
  · intro V _ _ inner Δ c R v hinner hΔ hc hR he hzero hv
    have h := hzero hv
    rw [hv, h] at he
    have hp : 0 < c * R := mul_pos hc hR
    have hn := (hinner v).1
    have hz : inner v v = 0 := by
      by_contra hne
      have hpos := mul_pos hp (lt_of_le_of_ne hn (Ne.symm hne))
      linarith
    exact (hinner v).2 hz
  · intro k hk
    constructor
    · ring
    · intro h
      norm_num [h]
