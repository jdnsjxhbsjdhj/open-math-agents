import OMAStatements.S_mo_410812

open OMA.S_mo_410812
open Filter Set Real
open scoped Topology Interval

private theorem green2_first (r : ℝ) (hr : r ≠ 0) :
    deriv green2 r = -(1 / (2 * π)) * r⁻¹ :=
  ((Real.hasDerivAt_log hr).const_mul _).deriv

private theorem green2_second (r : ℝ) (hr : 0 < r) :
    deriv (deriv green2) r = -(1 / (2 * π)) * (-1 / r ^ 2) := by
  have he : deriv green2 =ᶠ[𝓝 r] (fun x => -(1 / (2 * π)) * x⁻¹) := by
    filter_upwards [eventually_ne_nhds hr.ne'] with x hx
    exact green2_first x hx
  rw [he.deriv_eq]
  simpa only [neg_div, one_div] using
    ((hasDerivAt_inv hr.ne').const_mul (-(1 / (2 * π)))).deriv

private theorem greenD_first (d : ℕ) (r : ℝ) (hr : r ≠ 0) :
    deriv (greenD d) r = ((2 - (d : ℤ) : ℤ) : ℝ) * r ^ (2 - (d : ℤ) - 1) :=
  (hasDerivAt_zpow (2 - (d : ℤ)) r (Or.inl hr)).deriv

theorem OMA.solution : type_of% @OMA.S_mo_410812.main := by
  have hp : 0 < π := Real.pi_pos
  have hcoef : -(1 / (2 * π)) < 0 := neg_lt_zero.mpr (by positivity)
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro r hr
    refine ⟨?_, ?_, ?_⟩
    · rw [green2_first r hr.ne']
      field_simp
    · rw [green2_second r hr, green2_first r hr.ne']
      field_simp
      <;> ring
    · rw [intervalIntegral.integral_const, green2_first r hr.ne']
      simp only [sub_zero, smul_eq_mul]
      field_simp
      <;> ring
  · exact Tendsto.const_mul_atBot_of_neg hcoef Real.tendsto_log_nhdsGT_zero
  · exact Tendsto.const_mul_atTop_of_neg hcoef Real.tendsto_log_atTop
  · intro d hd
    let n : ℤ := 2 - (d : ℤ)
    have hn : n < 0 := by dsimp [n]; omega
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      have h₁ : deriv (greenD d) r = (n : ℝ) * r ^ (n - 1) :=
        greenD_first d r hr.ne'
      have he : deriv (greenD d) =ᶠ[𝓝 r] (fun x => (n : ℝ) * x ^ (n - 1)) := by
        filter_upwards [eventually_ne_nhds hr.ne'] with x hx
        exact greenD_first d x hx
      rw [he.deriv_eq, h₁, ((hasDerivAt_zpow (n - 1) r (Or.inl hr.ne')).const_mul
        (n : ℝ)).deriv]
      have hw : r ^ (n - 1) = r ^ (n - 1 - 1) * r := by
        calc
          r ^ (n - 1) = r ^ ((n - 1 - 1) + 1) := by congr 1 <;> omega
          _ = r ^ (n - 1 - 1) * r := by rw [zpow_add₀ hr.ne', zpow_one]
      rw [hw]
      have hnR : (n : ℝ) = 2 - (d : ℝ) := by dsimp [n]; push_cast; ring
      push_cast
      rw [hnR]
      field_simp
      <;> ring
    · change Tendsto (fun r : ℝ => r ^ n) (𝓝[>] 0) atTop
      simpa only [Real.rpow_intCast] using
        (tendsto_rpow_neg_nhdsGT_zero (show (n : ℝ) < 0 by exact_mod_cast hn))
    · exact tendsto_zpow_atTop_zero hn
  · intro x0 x1 lam a u h01 hlam ha hu0 hu1 hd _ _ x hx
    let f : ℝ → ℝ := fun t => a t * deriv u t
    have hdu : ∀ t ∈ Icc x0 x1, DifferentiableAt ℝ u t := by
      intro t ht
      exact (hd t (by rwa [uIcc_of_le h01])).1
    have hdf : ∀ t ∈ Icc x0 x1, DifferentiableAt ℝ f t := by
      intro t ht
      exact (hd t (by rwa [uIcc_of_le h01])).2.1
    have hflux : ∀ t ∈ Icc x0 x1, f t = f x0 := by
      intro t ht
      rcases ht.1.eq_or_lt with he | he
      · rw [← he]
      · obtain ⟨c, hc, hs⟩ := exists_deriv_eq_slope f he
          (fun y hy => (hdf y ⟨hy.1, hy.2.trans ht.2⟩).continuousAt.continuousWithinAt)
          (fun y hy => (hdf y ⟨hy.1.le, hy.2.le.trans ht.2⟩).differentiableWithinAt)
        have hz : deriv f c = 0 :=
          (hd c (by rw [uIcc_of_le h01]; exact ⟨hc.1.le, hc.2.le.trans ht.2⟩)).2.2
        rw [hz, eq_comm, div_eq_zero_iff] at hs
        exact sub_eq_zero.mp (hs.resolve_right (sub_ne_zero.mpr he.ne'))
    rcases h01.eq_or_lt with he | he
    · rw [le_antisymm (hx.2.trans he.ge) hx.1, hu0]
    · obtain ⟨c, hc, hs⟩ := exists_deriv_eq_slope u he
        (fun y hy => (hdu y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hdu y ⟨hy.1.le, hy.2.le⟩).differentiableWithinAt)
      have hf0 : f x0 = 0 := by
        rw [← hflux c ⟨hc.1.le, hc.2.le⟩]
        dsimp [f]
        rw [hs, hu0, hu1, sub_self, zero_div, mul_zero]
      rcases hx.1.eq_or_lt with hxe | hxe
      · rw [← hxe, hu0]
      · obtain ⟨y, hy, hyu⟩ := exists_deriv_eq_slope u hxe
          (fun t ht => (hdu t ⟨ht.1, ht.2.trans hx.2⟩).continuousAt.continuousWithinAt)
          (fun t ht => (hdu t ⟨ht.1.le, ht.2.le.trans hx.2⟩).differentiableWithinAt)
        have hyI : y ∈ Icc x0 x1 := ⟨hy.1.le, hy.2.le.trans hx.2⟩
        have hay : 0 < a y := hlam.trans_le (ha y (by rwa [uIcc_of_le h01]))
        have hfy := (hflux y hyI).trans hf0
        change a y * deriv u y = 0 at hfy
        have hy0 := (mul_eq_zero.mp hfy).resolve_left hay.ne'
        rw [hy0, eq_comm, div_eq_zero_iff, hu0, sub_zero] at hyu
        exact hyu.resolve_right (sub_ne_zero.mpr hxe.ne')
