import OMAStatements.S_mo_480829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_480829.main := by
  refine ⟨fun M N _ _ φ u => u.isUnit.map φ, fun M _ L w hw a b h => ?_,
    fun M _ χ u => Int.isUnit_iff.1 (u.isUnit.map χ), fun M _ χ x h u => ?_,
    fun M _ p _ χ u => (u.isUnit.map χ).ne_zero,
    fun M _ p d _ χ x h e u => (u.map χ).ne_zero (e.trans ((ZMod.natCast_eq_zero_iff _ _).2 h)),
    mul_comm⟩
  · simpa [hw] using congrArg (fun x => (Units.map w x).1.toAdd) h
  · have := Int.isUnit_iff.1 (u.map χ)
    omega
