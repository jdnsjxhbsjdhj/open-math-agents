import OMAStatements.S_mo_291564
import Mathlib

open UniversalEnvelopingAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_291564.main := by
  intro L V _ _ _ _ d X Y Z S hc
  refine ⟨lift ℝ d, fun W => lift_ι_apply ℝ d W, fun v hv => ?_⟩
  have h : lift ℝ d (ι ℝ X * ι ℝ Y + ι ℝ Z) = d X * d Y + d Z := by
    rw [map_add, map_mul]
    erw [lift_ι_apply, lift_ι_apply, lift_ι_apply]
  rw [h]
  refine ⟨rfl, ?_⟩
  have h2 := congrArg (fun f : Module.End ℝ V => f v) hc.eq
  change S ((d X * d Y + d Z) v) = (d X * d Y + d Z) (S v) at h2
  rw [h2, hv]
