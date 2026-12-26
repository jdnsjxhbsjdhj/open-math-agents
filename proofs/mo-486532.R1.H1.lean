import OMAReductions.R_mo_486532_R1

-- Credit: @longvvy

open OMA.S_mo_486532

private lemma interior_points_eq {n : ℕ} (K : StarBody n) :
    interior K.points = {x | K.gauge x < 1} := by
  apply Set.Subset.antisymm
  · intro x hx
    change K.gauge x < 1
    by_contra hge
    push Not at hge
    have hcont : ContinuousAt (fun t : ℝ => t • x) 1 :=
      (continuous_id.smul continuous_const).continuousAt
    have h1 : (1 : ℝ) • x ∈ interior K.points := by simpa using hx
    have hmem : (fun t : ℝ => t • x) ⁻¹' interior K.points ∈ nhds (1 : ℝ) :=
      hcont.preimage_mem_nhds (isOpen_interior.mem_nhds h1)
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hmem
    have ht_mem : 1 + δ / 2 ∈ Metric.ball (1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : |(1 + δ / 2) - 1| = δ / 2 := by
        rw [add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith
    have hpt : (1 + δ / 2) • x ∈ K.points := interior_subset (hball ht_mem)
    have hle : K.gauge ((1 + δ / 2) • x) ≤ 1 := hpt
    rw [K.homogeneous, abs_of_pos (by linarith)] at hle
    nlinarith
  · refine interior_maximal ?_ (isOpen_lt K.continuous continuous_const)
    intro x hx
    exact le_of_lt (show K.gauge x < 1 from hx)

private lemma gauge_le_of_points_subset {n : ℕ} (K H : StarBody n)
    (hsub : H.points ⊆ K.points) (x : Fin n → ℝ) :
    K.gauge x ≤ H.gauge x := by
  by_cases hH : 0 < H.gauge x
  · let t : ℝ := (H.gauge x)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hH
    have hmemH : t • x ∈ H.points := by
      change H.gauge (t • x) ≤ 1
      rw [H.homogeneous, abs_of_pos ht_pos]
      dsimp [t]
      rw [inv_mul_cancel₀ (ne_of_gt hH)]
    have hmemK : K.gauge (t • x) ≤ 1 := hsub hmemH
    rw [K.homogeneous, abs_of_pos ht_pos] at hmemK
    have hmul := mul_le_mul_of_nonneg_left hmemK (le_of_lt hH)
    dsimp [t] at hmul
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hH), one_mul, mul_one] at hmul
    exact hmul
  · have hH0 : H.gauge x = 0 := le_antisymm (not_lt.mp hH) (H.nonnegative x)
    rw [hH0]
    by_contra hKpos
    push Not at hKpos
    let t : ℝ := 2 / K.gauge x
    have ht_pos : 0 < t := div_pos (by norm_num) hKpos
    have hmemH : t • x ∈ H.points := by
      change H.gauge (t • x) ≤ 1
      rw [H.homogeneous, hH0, mul_zero]
      norm_num
    have hmemK : K.gauge (t • x) ≤ 1 := hsub hmemH
    rw [K.homogeneous, abs_of_pos ht_pos] at hmemK
    dsimp [t] at hmemK
    rw [div_mul_cancel₀ _ (ne_of_gt hKpos)] at hmemK
    linarith

theorem OMA.solution : OMA.R_mo_486532_R1.H1 := by
  intro n K
  exact ⟨interior_points_eq K, fun H hsub x => gauge_le_of_points_subset K H hsub x⟩
