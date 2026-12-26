import OMAReductions.R_Erdos238_erdos_238_R1_H1_R1_H2_R1

open Finset Filter Topology

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R1_H1_R1_H2_R1.H2 := by
  intro A hA η hη
  let L := fun x : ℝ => (Real.log x)^2
  have hi : Tendsto (fun x => (L x)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop).inv_tendsto_atTop
  have hr : Tendsto (fun x => L x / x) atTop (𝓝 0) := by
    simpa [L, Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hl := (((hi.const_add A).pow 2).const_mul (1 + η / 2))
  have hu := ((hr.const_mul (4*A)).const_sub 1).const_mul ((1+η)*A^2)
  have he := hl.eventually_lt hu (by
    simp only [add_zero, mul_zero, sub_zero, mul_one]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity))
  filter_upwards [he, eventually_gt_atTop (2 : ℝ)] with x hx hx2
  let N := ⌊x⌋₊
  let T := ⌊A * L x⌋₊
  let C : ℝ := (Ico (N / 2) N).card
  let D : ℝ := (Ico (N / 2) (N - T)).card
  have hp : 0 < x := by linarith
  have hL : 0 < L x := pow_pos (Real.log_pos (by linarith)) _
  have ht : (T : ℝ) ≤ A * L x := Nat.floor_le (by positivity)
  have hc : x ≤ 4 * C := by
    have hn : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hn' : (N : ℝ) ≤ 2 * C := by
      unfold C
      rw [Nat.card_Ico]
      exact_mod_cast (show N ≤ 2 * (N - N / 2) by omega)
    linarith
  have hc' : 0 < C := by linarith
  have hd : (1 - 4*A*(L x / x)) * C ≤ D := by
    have hcd : C ≤ D + T := by
      unfold C D
      rw [Nat.card_Ico, Nat.card_Ico]
      exact_mod_cast (show N - N / 2 ≤ N - T - N / 2 + T by omega)
    have hb : A * L x ≤ 4*A*(L x / x)*C := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ A * L x by positivity)]
    linarith
  change (1 + η / 2) * (T + 1 : ℝ)^2 * (C / L x) < (1 + η) * (A * Real.log x)^2 * D
  calc
    _ ≤ (1 + η / 2) * (A * L x + 1)^2 * (C / L x) := by gcongr
    _ = (1 + η / 2) * (A + (L x)⁻¹)^2 * (L x * C) := by field_simp
    _ < (1+η)*A^2 * (1 - 4*A*(L x / x)) * (L x * C) :=
      mul_lt_mul_of_pos_right hx (by positivity)
    _ = (1+η)*(A * Real.log x)^2 * ((1 - 4*A*(L x / x)) * C) := by unfold L; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
