import OMAReductions.R_mo_451421_R1
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Set Filter Metric
open scoped NNReal Topology

namespace CompactLipschitz451421

/-- A locally Lipschitz map on a compact metric space has a global Lipschitz constant. -/
theorem exists_global {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    {f : X → Y} (hf : LocallyLipschitz f) : ∃ K : ℝ≥0, LipschitzWith K f := by
  classical
  let hball (x : X) : ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith K f (ball x r) := by
    obtain ⟨K, t, ht, h⟩ := hf x
    obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨K, r, hr, h.mono hrt⟩
  choose K r hr hLip using hball
  obtain ⟨cover, hCover⟩ := isCompact_univ.elim_finite_subcover (fun x => ball x (r x))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (hr x)⟩)
  let U (x : ↥cover) := ball x.val (r x.val)
  have hSub : (univ : Set X) ⊆ ⋃ x : ↥cover, U x := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (hCover hx)
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hxb⟩
  obtain ⟨δ, hδ, hNear⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (c := U) (fun _ => isOpen_ball) hSub
  let M := diam (range f)
  have hM : 0 ≤ M := diam_nonneg
  have hBound (x y : X) : dist (f x) (f y) ≤ M :=
    dist_le_diam_of_mem (isCompact_range hf.continuous).isBounded (mem_range_self _) (mem_range_self _)
  let C := cover.sup K
  let D : ℝ≥0 := ⟨M / δ, div_nonneg hM hδ.le⟩
  refine ⟨C + D, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases hxy : dist x y < δ
  · obtain ⟨z, hz⟩ := hNear x (mem_univ x)
    have hx : x ∈ U z := hz (mem_ball_self hδ)
    have hy : y ∈ U z := hz (by rwa [mem_ball, dist_comm])
    have hc : K z.val ≤ C := Finset.le_sup z.property
    have hk : (K z.val : ℝ) ≤ ((C + D : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr (hc.trans (le_add_of_nonneg_right D.property))
    exact ((hLip z.val).dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right hk dist_nonneg)
  · calc
      dist (f x) (f y) ≤ M := hBound x y
      _ = (D : ℝ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ (D : ℝ) * dist x y := mul_le_mul_of_nonneg_left (le_of_not_gt hxy) D.property
      _ ≤ ((C + D : ℝ≥0) : ℝ) * dist x y :=
        mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_add_of_nonneg_left C.property)) dist_nonneg

end CompactLipschitz451421

theorem OMA.solution : OMA.R_mo_451421_R1.H2 := by
  intro X Y _ _ _ _ e he heInv
  obtain ⟨K, hK⟩ := CompactLipschitz451421.exists_global heInv
  exact ⟨CompactLipschitz451421.exists_global he, ⟨K, fun x y => by
    simpa only [e.symm_apply_apply] using hK (e x) (e y)⟩⟩
