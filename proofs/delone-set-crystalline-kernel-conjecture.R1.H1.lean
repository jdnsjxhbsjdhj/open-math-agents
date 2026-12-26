import OMAReductions.R_delone_set_crystalline_kernel_conjecture_R1

-- Credit: @zebramaster
open OMA.S_delone_set_crystalline_kernel_conjecture

private lemma separated {X : Set E3} {r : ℝ} (hr : 1 ≤ r)
    (hp : IsPackingRadius X r) {x y : E3} (hx : x ∈ X) (hy : y ∈ X)
    (hne : y ≠ x) : 2 ≤ ‖y - x‖ := by
  rw [← dist_eq_norm]
  by_contra! h
  apply hne
  apply hp.2 (midpoint ℝ y x)
  · refine ⟨hy, Metric.mem_ball.mpr ?_⟩
    rw [dist_left_midpoint]
    norm_num
    linarith
  · refine ⟨hx, Metric.mem_ball.mpr ?_⟩
    rw [dist_right_midpoint]
    norm_num
    linarith

-- A site covering x + u + d must lie in the open ball about x + 2u.
private lemma coverProbe {X : Set E3} {r : ℝ} (hr : 1 ≤ r)
    (hp : IsPackingRadius X r) (hc : IsCoveringRadius X 1)
    {x : E3} (hx : x ∈ X) {u d : E3} (hd : ‖d‖ = 1 / 4)
    (hprobe : ‖u + d‖ ^ 2 = 17 / 16) :
    ∃ y ∈ X, 2 ≤ ‖y - x‖ ∧ ‖y - x - u - d‖ ≤ 1 ∧ y ∈ Metric.ball (x + u + u) r := by
  obtain ⟨y, hy, h⟩ := hc (x + u + d)
  rw [Metric.mem_closedBall, dist_eq_norm, ← sub_sub, ← sub_sub] at h
  have hne : y ≠ x := by
    rintro rfl
    rw [sub_self, zero_sub, ← neg_add', norm_neg] at h
    nlinarith [norm_nonneg (u + d)]
  have hsep := separated hr hp hx hy hne
  refine ⟨y, hy, hsep, h, Metric.mem_ball.mpr ?_⟩
  let t := y - x - u - d
  have hlaw := parallelogram_law_with_norm ℝ t (u + d)
  rw [show t + (u + d) = y - x by unfold t; abel, hprobe] at hlaw
  have ht : ‖t‖ ≤ 1 := h
  have hsmall : ‖t - (u + d)‖ < 1 / 2 := by
    nlinarith only [ht, norm_nonneg t, hlaw, hsep]
  rw [dist_eq_norm, show y - (x + u + u) = t - (u + d) + (d + d) by unfold t; abel]
  apply lt_of_le_of_lt (norm_add_le _ _)
  linarith [norm_add_le d d]

theorem OMA.solution : OMA.R_delone_set_crystalline_kernel_conjecture_R1.H1 := by
  refine ⟨1, ?_⟩
  intro X r hr _ hp hc _ _
  obtain ⟨x, hx, _⟩ := hc 0
  let u : E3 := EuclideanSpace.single (0 : Fin 3) 1
  let v : E3 := EuclideanSpace.single (1 : Fin 3) (1 / 4)
  have hu : ‖u‖ = 1 := by simp [u]
  have hv : ‖v‖ = 1 / 4 := by norm_num [v]
  have huv : inner ℝ u v = 0 := by
    simp [u, v, EuclideanSpace.inner_single_left]
  have hplus : ‖u + v‖ ^ 2 = 17 / 16 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real huv, hu, hv]
    norm_num
  have hminus : ‖u + -v‖ ^ 2 = 17 / 16 := by
    rw [← sub_eq_add_neg]
    linarith [parallelogram_law_with_norm ℝ u v, show ‖u‖ ^ 2 = 1 by rw [hu, one_pow],
      show ‖v‖ ^ 2 = 1 / 16 by rw [hv]; norm_num]
  obtain ⟨y, hy, hsep, h₁, hyb⟩ := coverProbe hr hp hc hx hv hplus
  obtain ⟨z, hz, _, h₂, hzb⟩ := coverProbe hr hp hc hx ((norm_neg v).trans hv) hminus
  -- Both probes have the same covering site. It is too close to x.
  have he : z = y := hp.2 (x + u + u) ⟨hz, hzb⟩ ⟨hy, hyb⟩
  rw [he, sub_neg_eq_add] at h₂
  have hnear : ‖y - x - u‖ < 1 := by
    have hsum := parallelogram_law_with_norm ℝ (y - x - u) v
    rw [hv] at hsum
    nlinarith only [hsum, h₁, h₂, norm_nonneg (y - x - u - v), norm_nonneg (y - x - u + v)]
  have htri := norm_add_le (y - x - u) u
  rw [sub_add_cancel, hu] at htri
  exfalso
  linarith only [htri, hnear, hsep]
