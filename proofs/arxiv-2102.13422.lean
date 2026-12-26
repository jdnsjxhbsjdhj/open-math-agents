import OMAStatements.S_arxiv_2102_13422
import Mathlib

open Filter Real in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13422.main := by
  rintro p μ f - hp6 hμ hf - ⟨C, hC⟩ hf3
  refine ⟨hμ, not_lt.1 fun hlt => ?_, hp6⟩
  obtain ⟨F, hFd, hf3⟩ : ∃ F, (∀ u, HasDerivAt F (f u) u) ∧ ∀ u ≠ 0, u * f u ≥ μ * F u ∧ μ * F u > 0 :=
    ⟨_, fun u => (hf.integral_hasStrictDerivAt 0 u).hasDerivAt, hf3⟩
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => F x * x ^ (-μ)) _ x := fun x hx =>
    (hFd x).mul (hasDerivAt_rpow_const (Or.inl hx.ne'))
  have hm : MonotoneOn (fun x => F x * x ^ (-μ)) (Set.Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) (HasDerivAt.continuousOn hd)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx => by
        have hx : 0 < x := interior_subset hx
        rw [show x ^ (-μ) = x ^ (-μ - 1) * x by simp [← rpow_add_one hx.ne']]
        nlinarith [(hf3 x hx.ne').1, rpow_pos_of_pos hx (-μ - 1)]
  obtain ⟨u, ⟨hb, hu⟩, hk⟩ := ((((eventually_map.1 hC).filter_mono atTop_le_cocompact).and
    (eventually_gt_atTop 1)).and (((tendsto_rpow_atTop (sub_pos.2 hlt)).const_mul_atTop
    (hf3 1 one_ne_zero).2).eventually_gt_atTop C)).exists
  have hu0 : 0 < u := by linarith
  have I : u ^ (-μ) = (u ^ (μ - p) * (u ^ (p - 1) * u))⁻¹ := by
    rw [← rpow_add_one hu0.ne', ← rpow_add hu0, ← rpow_neg hu0.le]; ring_nf
  have h1 := hm (by simp) hu0 hu.le
  simp only [one_rpow, mul_one, I, ← div_eq_mul_inv] at h1
  rw [le_div_iff₀ (by positivity)] at h1
  rw [abs_of_pos hu0, div_le_iff₀ (by positivity)] at hb
  nlinarith [le_abs_self (f u), (hf3 u hu0.ne').1, mul_pos (rpow_pos_of_pos hu0 (p - 1)) hu0]
