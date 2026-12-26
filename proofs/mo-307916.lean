import OMAStatements.S_mo_307916
import Mathlib

-- Problem: mo-307916
-- Upstream: https://mathoverflow.net/questions/307916
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_307916.main := by
  intro X Y _ _ _ D hD f hf hnc
  rw [Set.preimage_iUnion]
  apply isMeagre_iUnion
  intro n
  apply IsNowhereDense.isMeagre
  rw [isNowhereDense_iff_disjoint, Set.disjoint_left]
  intro y hy hi
  obtain ⟨U, hU, he⟩ := discreteTopology_subtype_iff'.mp (hD n) (f y) hy
  have huy : f y ∈ U := by
    have h : f y ∈ U ∩ D n := by rw [he]; exact Set.mem_singleton _
    exact h.1
  have hc : closure ((f ⁻¹' U) ∩ (f ⁻¹' D n)) ⊆ f ⁻¹' {f y} := by
    rw [← Set.preimage_inter, he]
    exact (isClosed_singleton.preimage hf).closure_subset
  have hconst : ∀ z ∈ (f ⁻¹' U) ∩ interior (closure (f ⁻¹' D n)), f z = f y := by
    intro z hz
    exact hc ((hU.preimage hf).inter_closure ⟨hz.1, interior_subset hz.2⟩)
  obtain ⟨a, ha, b, hb, hab⟩ :=
    hnc _ ((hU.preimage hf).inter isOpen_interior) ⟨y, huy, hi⟩
  exact hab ((hconst a ha).trans (hconst b hb).symm)
