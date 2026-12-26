import OMAStatements.S_mo_471635
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471635.main := by
  constructor
  · intro M _ _ _ _ u
    exact CStarRing.norm_coe_unitary u
  · intro 𝕜 E _ _ _ _ S r hS hbound
    refine (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) r).of_isClosed_subset hS ?_
    intro f hf
    simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hbound f hf
