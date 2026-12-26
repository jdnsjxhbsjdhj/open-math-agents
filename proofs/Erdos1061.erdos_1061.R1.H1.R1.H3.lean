import OMAReductions.R_Erdos1061_erdos_1061_R1_H1_R1

open Filter Finset

theorem OMA.solution : OMA.R_Erdos1061_erdos_1061_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos1061_erdos_1061_R1_H1_R1.H3
  intro count m hm
  let C (n : ℕ) := ((Ico 1 (1 + n)).filter (Nat.Coprime m)).card
  have blocks (k : ℕ) : C (m * k) = m.totient * k := by
    induction k with
    | zero => simp [C]
    | succ k ih =>
      unfold C at ih ⊢
      rw [Nat.mul_succ, Nat.mul_succ, ← add_assoc,
        ← Ico_union_Ico_eq_Ico (Nat.le_add_right 1 (m * k)) (Nat.le_add_right _ m),
        filter_union, card_union_of_disjoint, ih, Nat.filter_coprime_Ico_eq_totient]
      exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
        (Ico_disjoint_Ico_consecutive _ _ _)
  have lower (n : ℕ) : m.totient * (n / m) ≤ C n := by
    rw [← blocks]
    unfold C
    gcongr
    exact Nat.mul_div_le n m
  have eqC (y : ℝ) : count m y = (C ⌊y⌋₊ : ℝ) := by
    unfold count C
    congr 2
    ext d
    simp only [mem_filter, mem_Icc, mem_Ico, Nat.coprime_comm (n := d)]
    omega
  have h : Tendsto (fun y : ℝ => (m.totient : ℝ) * ((↑(⌊y⌋₊ / m) : ℝ) / y))
      atTop (nhds ((m.totient : ℝ) / m)) := by
    simpa only [one_div, inv_mul_eq_div, Nat.floor_div_natCast, ← div_eq_mul_inv] using
      (tendsto_nat_floor_mul_div_atTop (show 0 ≤ (1 : ℝ) / m by positivity)).const_mul
        (m.totient : ℝ)
  have hu := h.add (tendsto_const_nhds (x := (m.totient : ℝ)) |>.div_atTop tendsto_id)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [eqC, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hy.le
    exact_mod_cast lower ⌊y⌋₊
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [Pi.add_apply, id_eq, eqC, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ hy.le
    rw [← mul_add_one]
    exact_mod_cast Nat.Ico_filter_coprime_le 1 ⌊y⌋₊ hm.ne'
