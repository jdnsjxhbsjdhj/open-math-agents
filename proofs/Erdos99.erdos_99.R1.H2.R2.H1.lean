import OMAReductions.R_Erdos99_erdos_99_R1_H2_R2

open Filter
open scoped InnerProductSpace Topology

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R1_H2_R2.H1 := by
  intro x u a s h
  let q (t : ℝ) := s * (‖u + t • a‖ ^ 2 + 2 * ⟪x, a⟫_ℝ)
  have cq : Continuous q := by unfold q; fun_prop
  have expansion (t : ℝ) :
      s * (‖x + t • u + t ^ 2 • a‖ ^ 2 - ‖x‖ ^ 2) =
        t * (2 * (s * ⟪x, u⟫_ℝ) + t * q t) := by
    have path : x + t • u + t ^ 2 • a = x + t • (u + t • a) := by
      rw [smul_add, smul_smul, sq, add_assoc]
    rw [path, norm_add_sq_real, real_inner_smul_right, inner_add_right,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    unfold q
    ring
  have pos (f : ℝ → ℝ) (cf : Continuous f) (hf : 0 < f 0) :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < f t :=
    eventually_nhdsWithin_of_eventually_nhds
      (continuousAt_const.eventually_lt cf.continuousAt hf)
  rcases h with h | ⟨hz, h⟩
  · have hp := pos (fun t => 2 * (s * ⟪x, u⟫_ℝ) + t * q t)
      (by fun_prop) (by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) h)
    filter_upwards [hp, self_mem_nhdsWithin] with t ht ht0
    rw [expansion]
    exact mul_pos ht0 ht
  · filter_upwards [pos q cq (by simpa [q] using h), self_mem_nhdsWithin] with t ht ht0
    rw [expansion, hz, mul_zero, mul_zero, zero_add]
    exact mul_pos ht0 (mul_pos ht0 ht)
