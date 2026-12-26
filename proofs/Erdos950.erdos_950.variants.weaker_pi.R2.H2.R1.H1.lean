import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R1

open Filter Finset Real
open scoped Nat.Prime

private lemma log_increment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log b - log a ≤ (b - a) / a := by
  rw [← log_div hb.ne' ha.ne', sub_div, div_self ha.ne']
  exact log_le_sub_one_of_pos (by positivity)

private lemma step_bound (t : ℕ) (ht : 1000 ≤ t) :
    6 / 5 * (log (log ((t : ℝ) + 2)) - log (log ((t : ℝ) + 1))) ≤
      2 * (π (t + 1) : ℝ) * (1 / ((t : ℝ) + 1) - 1 / ((t : ℝ) + 2)) := by
  have ht' : (1000 : ℝ) ≤ t := by exact_mod_cast ht
  have ha : 0 < log ((t : ℝ) + 1) := log_pos (by linarith)
  have hb : 0 < log ((t : ℝ) + 2) := log_pos (by linarith)
  have hπ := Chebyshev.pi_ge (t + 1)
  push_cast at hπ
  rw [add_assoc, one_add_one_eq_two, div_le_iff₀ ha] at hπ
  have low : 3 / 5 * ((t : ℝ) + 2) ≤ (π (t + 1) : ℝ) * log ((t : ℝ) + 1) := by
    linarith [log_increment (a := 16) (b := (t : ℝ) + 2) (by norm_num) (by positivity),
      log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num),
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ (t : ℝ) + 1 by positivity)]
  have h := log_increment ha hb
  have h' := log_increment (a := (t : ℝ) + 1) (b := (t : ℝ) + 2) (by positivity) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left
    (h.trans (div_le_div_of_nonneg_right h' ha.le)) (by norm_num : (0 : ℝ) ≤ 6 / 5)) ?_
  field_simp
  linarith

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R1.H1 := by
  let L (x : ℕ) := log (log ((x : ℝ) + 1))
  let S (x : ℕ) := ∑ t ∈ range x, (π (t + 1) : ℝ) *
    (1 / ((t : ℝ) + 1) - 1 / ((t : ℝ) + 2))
  have h (x : ℕ) (hx : 1000 ≤ x) :
      6 / 5 * (L x - L 1000) ≤ 2 * (S x - S 1000) := by
    induction x, hx using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hs : L (n + 1) = log (log ((n : ℝ) + 2)) := by
        simp [L, add_assoc, one_add_one_eq_two]
      rw [hs]
      unfold S at *
      rw [sum_range_succ]
      unfold L at ih ⊢
      linarith [step_bound n hn]
  have hl : Tendsto L atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop 1000, hl.eventually
    (eventually_ge_atTop (6 * L 1000 - 10 * S 1000))] with x hx hb
  change L x ≤ 2 * S x
  change 6 * L 1000 - 10 * S 1000 ≤ L x at hb
  linarith [h x hx]
