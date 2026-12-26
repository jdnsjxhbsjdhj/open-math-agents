import OMAStatements.S_mo_375731
import Mathlib

-- ID: mo-375731
-- UTC: 2026-12-25T12:08:46Z
-- SHA: d6da922500a9ac9904c6ed905a09b63f536e55c1
-- Upstream main: 2af9aa43b6946428e541d624d8a68fbce99f2a64
-- Model: GPT-6

open Filter Topology Real OMA.S_mo_375731

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_375731.main := by
  intro T inst D
  have hc := D.hc₀
  have hj := D.hj₁
  have hj' := hj.trans_le D.hj₁₂
  have formula : ∀ t : ℝ, 0 ≤ t →
      halfLogDilatation (D.H t) (D.L t) =
        1 / 2 * arsinh (2 * (D.c₀ * t) / (D.H t - D.L t)) := by
    intro t ht
    have hl := D.hL_nonneg t ht
    have h := D.hH_gt_L t ht
    have hh := hl.trans h.le
    have hd := sub_pos.mpr h
    have hs := sub_pos.mpr (Real.sqrt_lt_sqrt hl h)
    have hp : √(D.H t) * √(D.L t) = D.c₀ * t := by
      rw [← Real.sqrt_mul hh, D.hHL t ht, Real.sqrt_sq (by positivity)]
    have he : √(1 + (2 * (D.c₀ * t) / (D.H t - D.L t)) ^ 2) =
        (D.H t + D.L t) / (D.H t - D.L t) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      field_simp
      nlinarith [D.hHL t ht]
    unfold halfLogDilatation arsinh
    rw [he]
    congr 2
    rw [← hp]
    field_simp
    generalize ha : √(D.H t) = a
    generalize hb : √(D.L t) = b
    rw [← Real.sq_sqrt hh, ← Real.sq_sqrt hl, ha, hb]
    ring
  have bounds : ∀ t : ℝ, 0 ≤ t →
      1 / 2 * arsinh (2 * D.c₀ * t / D.j₂) - D.A₁ ≤ dist D.X (D.Y' t) ∧
      dist D.X (D.Y' t) ≤ 1 / 2 * arsinh (2 * D.c₀ * t / D.j₁) + D.A₂ := by
    intro t ht
    have lo := D.hdist_lo t ht
    have hi := D.hdist_hi t ht
    rw [formula t ht, ← mul_assoc] at lo hi
    constructor
    · exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (arsinh_le_arsinh.mpr (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr (D.hH_gt_L t ht)) (D.hJ_hi t ht))) (by norm_num)) le_rfl) lo
    · exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left (arsinh_le_arsinh.mpr (div_le_div_of_nonneg_left (by positivity) hj (D.hJ_lo t ht))) (by norm_num)) le_rfl)
  have tri (t : ℝ) (ht : 0 ≤ t) :
      t - dist D.X (D.Y' t) ≤ dist (D.Y t) (D.Y' t) ∧
      dist (D.Y t) (D.Y' t) ≤ t + dist D.X (D.Y' t) := by
    have e := D.hY_dist t ht
    rw [dist_comm] at e
    have a := dist_triangle (D.Y t) (D.Y' t) D.X
    rw [dist_comm (D.Y' t) D.X] at a
    constructor <;> linarith [dist_triangle (D.Y t) D.X (D.Y' t)]
  refine ⟨formula, bounds, ?_, ?_⟩
  · intro t ht
    obtain ⟨a,b⟩ := tri t ht
    constructor <;> linarith [(bounds t ht).2]
  have aux (C : ℝ) : Tendsto (fun t : ℝ => 1/2 + C / log t) atTop (𝓝 (1/2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1/2 : ℝ))).add (tendsto_log_atTop.const_div_atTop C)
  have lim : Tendsto (fun t : ℝ => dist D.X (D.Y' t) / log t) atTop (𝓝 (1/2 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (aux (1/2 * log (2 * D.c₀ / D.j₂) - D.A₁))
      (aux (1/2 * log (2 * (2 * D.c₀ / D.j₁) + 1) + D.A₂))
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht' : 0 < t := by linarith
      have p := log_pos ht
      have h : log (2 * D.c₀ / D.j₂) + log t ≤ arsinh (2 * D.c₀ * t / D.j₂) := by
        rw [← log_mul (by positivity) ht'.ne', div_mul_eq_mul_div]
        unfold arsinh
        exact log_le_log (by positivity) (le_add_of_nonneg_right (by positivity))
      field_simp
      linarith [(bounds t ht'.le).1]
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht' : 0 < t := by linarith
      have p := log_pos ht
      have h : arsinh (2 * D.c₀ * t / D.j₁) ≤ log (2 * (2 * D.c₀ / D.j₁) + 1) + log t := by
        rw [← log_mul (by positivity) ht'.ne', add_mul, mul_assoc 2 (2 * D.c₀ / D.j₁) t, div_mul_eq_mul_div]
        unfold arsinh
        apply log_le_log (by positivity)
        have u : 0 ≤ 2 * D.c₀ * t / D.j₁ := by positivity
        have v : √(1 + (2 * D.c₀ * t / D.j₁)^2) ≤ 2 * D.c₀ * t / D.j₁ + 1 :=
          sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        linarith
      rw [div_le_iff₀ p, add_mul, div_mul_cancel₀ _ p.ne']
      linarith [(bounds t ht'.le).2]
  refine ⟨lim, ?_⟩
  have small : Tendsto (fun t : ℝ => dist D.X (D.Y' t) / t) atTop (𝓝 0) := by
    have a : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have b := lim.mul a
    rw [mul_zero] at b
    apply b.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact div_mul_div_cancel₀ (log_pos ht).ne'
  have one := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℝ))
  have a := one.sub small
  have b := one.add small
  rw [sub_zero] at a
  rw [add_zero] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simpa [sub_div, ht.ne'] using div_le_div_of_nonneg_right (tri t ht.le).1 ht.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simpa [add_div, ht.ne'] using div_le_div_of_nonneg_right (tri t ht.le).2 ht.le
