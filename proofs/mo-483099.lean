import OMAStatements.S_mo_483099
import Mathlib

open OMA.S_mo_483099

theorem OMA.solution : type_of% @OMA.S_mo_483099.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d p; apply Prod.ext <;> unfold pdIdx <;> ring
  · intro d b p q tw; exact ⟨by ring, by ring⟩
  · intro c e d i j; unfold pdIdx; exact ⟨by ring, by ring, by ring, by ring⟩
  · intro K A B C _ _ _ _ _ _ _ _ _ _ d1 d2 _ hle
    let e : LinearMap.range d1 ≃ₗ[K] (LinearMap.range d1).comap (LinearMap.ker d2).subtype :=
      { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hq := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range d1).comap (LinearMap.ker d2).subtype)
    have hr := LinearMap.finrank_range_add_finrank_ker d2
    rw [← e.finrank_eq] at hq
    omega
