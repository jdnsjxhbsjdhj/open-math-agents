import OMAStatements.S_mo_430411
import Mathlib

open OMA.S_mo_430411

theorem OMA.solution : type_of% @OMA.S_mo_430411.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ Vm1 V0 V1 _ _ _ _ _ _ dprev di hcomp
    let dbar : Vm1 →ₗ[k] LinearMap.ker di :=
      { toFun := fun x => ⟨dprev x, by
          change di (dprev x) = 0
          have := congrArg (fun φ => φ x) hcomp
          simpa using this⟩
        map_add' := fun a b => Subtype.ext (map_add dprev a b)
        map_smul' := fun r a => Subtype.ext (map_smul dprev r a) }
    have hrng : LinearMap.range dbar = (LinearMap.range dprev).comap (LinearMap.ker di).subtype := by
      ext ⟨v, hv⟩
      simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype, dbar]
      constructor
      · rintro ⟨x, hx⟩; exact ⟨x, congrArg Subtype.val hx⟩
      · rintro ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩
    refine ⟨dbar, fun _ => rfl, ⟨Submodule.quotEquivOfEq _ _ hrng⟩⟩
  · intro H i c k
    refine ⟨?_, ?_, ?_⟩
    · unfold truncLe cShift
      by_cases hk : k ≤ i + c
      · have hk' : k + -2 * c ≤ i - c := by omega
        simp only [hk, hk', ↓reduceIte]
      · have hk' : ¬ k + -2 * c ≤ i - c := by omega
        simp only [hk, hk', ↓reduceIte]
    · intro hik
      unfold truncLe
      have hnot : ¬ k ≤ i := by omega
      simp only [hnot, ↓reduceIte]
      infer_instance
    · intro hvan m hm
      exact hvan (m + -2 * c) (by omega)
  · intro i c1 c2
    constructor <;> ring
