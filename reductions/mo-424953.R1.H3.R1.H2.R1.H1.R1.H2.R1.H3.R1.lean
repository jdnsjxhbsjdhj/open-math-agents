import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Metric Topology

namespace OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev disk := closedBall (0 : E) 1
private abbrev boundary := sphere (0 : E) 1

private def boundaryInclusion : boundary → disk := Set.inclusion sphere_subset_closedBall

/-- Parametrized planar Schoenflies for a Jordan curve. -/
def H1 : Prop :=
  ∀ j : boundary → E, IsEmbedding j → ∃ A : E ≃ₜ E, ∀ z : boundary, A z.val = j z

/-- The closed disk does not retract onto its boundary. -/
def H2 : Prop :=
  ¬ ∃ r : disk → boundary, Continuous r ∧
    ∀ x : disk, ‖x.val‖ = 1 → (r x).val = x.val

section

-- A missing interior point gives a retraction by projection along rays from that point.
private lemma disk_subset_range (h : H2) (f : disk → E) (hf : Continuous f)
    (hfix : ∀ x : disk, ‖x.val‖ = 1 → f x = x.val) : disk ⊆ range f := by
  intro q hq
  by_contra hmiss
  have hq' : ‖q‖ < 1 := by
    have hle : ‖q‖ ≤ 1 := by simpa [disk, Metric.mem_closedBall, dist_zero_right] using hq
    exact lt_of_le_of_ne hle fun he => hmiss ⟨⟨q, hq⟩, hfix ⟨q, hq⟩ he⟩
  let s : Set E := closedBall (-q) 1
  have hb : (0 : E) ∈ ball (-q) 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hq'
  have hs : s ∈ 𝓝 0 :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hb) ball_subset_closedBall
  have hc : Convex ℝ s := convex_closedBall _ _
  have hbounded : Bornology.IsVonNBounded ℝ s :=
    (NormedSpace.isVonNBounded_iff ℝ).mpr Metric.isBounded_closedBall
  have hscalar (x : disk) : 0 < gauge s (f x - q) :=
    (gauge_pos (absorbent_nhds_zero hs) hbounded).mpr
      (sub_ne_zero.mpr fun he => hmiss ⟨x, he⟩)
  have hsphere (v : E) : gauge s v = 1 ↔ ‖q + v‖ = 1 := by
    rw [gauge_eq_one_iff_mem_frontier hc hs, frontier_closedBall _ one_ne_zero]
    simp only [Metric.mem_sphere, dist_eq_norm, sub_neg_eq_add, add_comm v q]
  let r (x : disk) : E := q + (gauge s (f x - q))⁻¹ • (f x - q)
  have hr (x : disk) : ‖r x‖ = 1 := by
    apply (hsphere _).mp
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr (hscalar x).le),
      smul_eq_mul, inv_mul_cancel₀ (hscalar x).ne']
  have hrcont : Continuous r :=
    continuous_const.add
      (((continuous_gauge hc hs).comp (hf.sub continuous_const)).inv₀
        (fun x => (hscalar x).ne') |>.smul (hf.sub continuous_const))
  refine h ⟨fun x => ⟨r x, mem_sphere_zero_iff_norm.mpr (hr x)⟩, hrcont.subtype_mk _, ?_⟩
  intro x hx
  change r x = x.val
  have hsum : q + (x.val - q) = x.val := by abel
  have hg : gauge s (x.val - q) = 1 := (hsphere _).mpr (by rw [hsum, hx])
  simp only [r, hfix x hx, hg, inv_one, one_smul, hsum]

-- Injectivity and the intermediate value theorem prevent the open disk from crossing the boundary.
private lemma range_eq_disk (h : H2) (f : disk → E) (hf : IsEmbedding f)
    (hfix : ∀ x : disk, ‖x.val‖ = 1 → f x = x.val) : range f = disk := by
  have hsub := disk_subset_range h f hf.continuous hfix
  refine subset_antisymm ?_ hsub
  rintro _ ⟨x, rfl⟩
  by_contra hx
  have hx' : 1 < ‖f x‖ := by simpa [disk, Metric.mem_closedBall, dist_zero_right] using hx
  have hxb : ‖x.val‖ < 1 := by
    have hle : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
    exact lt_of_le_of_ne hle fun he => (hx'.not_ge) (by rw [hfix x he, he])
  obtain ⟨y, hy⟩ := hsub (show (0 : E) ∈ disk by simp [disk])
  have hyb : ‖y.val‖ < 1 := by
    have hle : ‖y.val‖ ≤ 1 := mem_closedBall_zero_iff.mp y.property
    exact lt_of_le_of_ne hle fun he => by
      have hh := hfix y he
      rw [hy] at hh
      simp [← hh] at he
  let B := ball (0 : E) 1
  have : PreconnectedSpace B :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : E) 1).isPreconnected
  let ix : B := ⟨x.val, by simpa [B, Metric.mem_ball, dist_zero_right] using hxb⟩
  let iy : B := ⟨y.val, by simpa [B, Metric.mem_ball, dist_zero_right] using hyb⟩
  let i : B → disk := Set.inclusion ball_subset_closedBall
  have hi : Continuous i := continuous_inclusion _
  have hcont : Continuous (fun z : B => ‖f (i z)‖) := (hf.continuous.comp hi).norm
  have hzrange := intermediate_value_univ iy ix hcont
  obtain ⟨z, hz⟩ := hzrange (show (1 : ℝ) ∈ Icc ‖f (i iy)‖ ‖f (i ix)‖ from
    ⟨by change ‖f y‖ ≤ 1; rw [hy, norm_zero]; norm_num, hx'.le⟩)
  have hzz := hf.injective (show f ⟨f (i z), sphere_subset_closedBall
      (mem_sphere_zero_iff_norm.mpr hz)⟩ = f (i z) from hfix _ hz)
  have hb : ‖z.val‖ < 1 := mem_ball_zero_iff.mp z.property
  exact hb.ne ((congrArg (fun a : disk => ‖a.val‖) hzz).symm.trans hz)

private noncomputable def patch (e : disk ≃ₜ disk) (x : E) : E := by
  classical
  exact if hx : x ∈ disk then (e ⟨x, hx⟩).val else x

private lemma continuous_patch (e : disk ≃ₜ disk)
    (he : ∀ x : disk, ‖x.val‖ = 1 → e x = x) : Continuous (patch e) := by
  classical
  have hform : patch e = disk.piecewise (patch e) id := by
    funext x
    by_cases hx : x ∈ disk <;> simp [Set.piecewise, patch, hx]
  rw [hform]
  apply continuous_piecewise
  · intro x hx
    have hxball : x ∈ disk := Metric.isClosed_closedBall.frontier_subset hx
    have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (frontier_closedBall_subset_sphere hx)
    simp [patch, hxball, he ⟨x, hxball⟩ hxnorm]
  · rw [isClosed_closedBall.closure_eq]
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he' : Continuous (fun x : disk => (e x).val) := continuous_subtype_val.comp e.continuous
    convert he' using 1
    funext x
    simp [patch, x.property]
  · exact continuous_id.continuousOn

private lemma patch_left_inv (e : disk ≃ₜ disk) (x : E) :
    patch e.symm (patch e x) = x := by
  classical
  by_cases hx : x ∈ disk
  · have hy : (e ⟨x, hx⟩).val ∈ disk := (e ⟨x, hx⟩).property
    simp only [patch, dif_pos hx, dif_pos hy]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  · simp [patch, hx]

-- Glue the disk homeomorphism to the identity on the exterior.
private noncomputable def patchHomeomorph (e : disk ≃ₜ disk)
    (he : ∀ x : disk, ‖x.val‖ = 1 → e x = x) : E ≃ₜ E where
  toFun := patch e
  invFun := patch e.symm
  left_inv := patch_left_inv e
  right_inv := patch_left_inv e.symm
  continuous_toFun := continuous_patch e he
  continuous_invFun := continuous_patch e.symm fun x hx => e.symm_apply_eq.mpr (he x hx).symm

end

theorem main : H1 → H2 → OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 φ hφ
  let j := φ ∘ boundaryInclusion
  have hj : IsEmbedding j := hφ.comp (IsEmbedding.inclusion sphere_subset_closedBall)
  obtain ⟨A, hA⟩ := h1 j hj
  let f := A.symm ∘ φ
  have hf : IsEmbedding f := A.symm.isEmbedding.comp hφ
  have hfix (x : disk) (hx : ‖x.val‖ = 1) : f x = x.val := by
    apply A.injective
    rw [hA ⟨x.val, mem_sphere_zero_iff_norm.mpr hx⟩]
    exact A.apply_symm_apply (φ x)
  have hr := range_eq_disk h2 f hf hfix
  let e : disk ≃ₜ disk := hf.toHomeomorph.trans (Homeomorph.setCongr hr)
  have he (x : disk) : (e x).val = f x := rfl
  let P := patchHomeomorph e (fun x hx => Subtype.ext (hfix x hx))
  refine ⟨P.trans A, fun x => ?_⟩
  change A (patch e x.val) = φ x
  classical
  rw [show patch e x.val = f x by simpa [patch, x.property] using he x]
  exact A.apply_symm_apply (φ x)

end OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
