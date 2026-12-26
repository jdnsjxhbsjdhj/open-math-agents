import OMAStatements.S_mo_317195
import Mathlib.Tactic.Linarith
open OMA.S_mo_317195 Set Metric
namespace ClearHull
variable {d : ℕ} {B S H : Set (Space d)}

theorem descent (hne : S.Nonempty) (hc : IsCompact S) (hs : Convex ℝ S)
    {p t b : Space d} (hp : p ∉ S) (ht : t ∈ S) (hb : b ∈ openSegment ℝ p t) :
    infDist b S < infDist p S := by
  obtain ⟨z, hz, he⟩ := hc.exists_infDist_eq_dist hne p
  obtain ⟨u, v, hu, hv, h, rfl⟩ := hb
  have hd : 0 < dist p z := dist_pos.mpr (fun e => hp (e.symm ▸ hz))
  refine lt_of_le_of_lt (infDist_le_dist_of_mem (hs hz ht hu.le hv.le h)) ?_
  rw [dist_add_right, dist_smul₀, Real.norm_of_nonneg hu.le, he]
  exact mul_lt_of_lt_one_left hd (by linarith)

theorem noBlocker (hf : B.Finite) (hdis : Disjoint B S) (hne : S.Nonempty)
    (hc : IsCompact S) (hs : Convex ℝ S) (hH : Convex ℝ H) (hSH : S ⊆ H)
    (hV : {p ∈ B | Clear B S p} ⊆ H.extremePoints ℝ) :
    ∀ p ∈ H, Clear B S p := by
  let D := {b ∈ B | ∃ p ∈ H, ∃ t ∈ S, b ∈ openSegment ℝ p t}
  intro p hp t ht b hb hbt
  have hD : D.Finite := hf.subset (fun _ h => h.1)
  obtain ⟨x, ⟨hx, a, ha, z, hz, hxaz⟩, hmin⟩ :=
    Set.exists_min_image D (fun x => infDist x S) hD ⟨b, hb, p, hp, t, ht, hbt⟩
  have hxS := Set.disjoint_left.mp hdis hx
  have hxH := hH.openSegment_subset ha (hSH hz) hxaz
  have clear : Clear B S x := by
    intro u hu y hy hyu
    exact (hmin y ⟨hy, x, hxH, u, hu, hyu⟩).not_gt (descent hne hc hs hxS hu hyu)
  have hex := mem_extremePoints.mp (hV ⟨hx, clear⟩)
  exact hxS ((hex.2 a ha z (hSH hz) hxaz).2 ▸ hz)
end ClearHull

theorem OMA.solution : type_of% @OMA.S_mo_317195.main := by
  intro d B S C hf hC _ hdis hne hc hs V H
  constructor
  · rintro ⟨hSH, hint, hV⟩
    have hH : Convex ℝ H := convex_convexHull ℝ V
    have hfV : V.Finite := (hf.subset (show {p ∈ B | Clear B S p} ⊆ B from
      fun _ hp => hp.1)).union hC
    have comp : IsCompact H := hfV.isCompact_convexHull ℝ
    have clear := ClearHull.noBlocker hf hdis hne hc hs hH hSH
      (fun _ hp => hV (Or.inl hp))
    refine ⟨hSH, hint, Set.Subset.antisymm hV extremePoints_convexHull_subset, comp,
      ?_, clear, ?_⟩
    · exact Set.Subset.antisymm (fun p hp => ⟨hp.1, clear p hp.2⟩)
        (fun _ hp => ⟨hp.1, subset_convexHull ℝ V (Or.inl hp)⟩)
    · obtain ⟨f, _, _, he⟩ :=
        exists_homeomorph_image_interior_closure_frontier_eq_unitBall hH hint comp.isBounded
      exact ⟨f, he⟩
  · rintro ⟨hSH, hint, he, _⟩
    exact ⟨hSH, hint, he.subset⟩


