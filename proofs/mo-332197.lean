import OMAStatements.S_mo_332197
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332197.main := by
  constructor
  · intro A B _ _ e hnat
    let g : B →+* A := e A (RingHom.id A)
    let f : A →+* B := (e B).symm (RingHom.id B)
    have hfg : f.comp g = RingHom.id B := by
      have h := hnat A B f (RingHom.id A)
      simp only [RingHom.comp_id] at h
      exact h.trans ((e B).apply_symm_apply _)
    have hgf : g.comp f = RingHom.id A := by
      have h := hnat B A g f
      rw [show e B f = RingHom.id B from (e B).apply_symm_apply _, RingHom.comp_id] at h
      exact (e A).injective h.symm
    exact ⟨RingEquiv.mk ⟨f, g, fun x ↦ congrArg (fun h : A →+* A ↦ h x) hgf,
      fun y ↦ congrArg (fun h : B →+* B ↦ h y) hfg⟩ (map_mul f) (map_add f)⟩
  · intro R S _ _ _ _ φ _
    have hmap : ∀ x ∈ IsLocalRing.maximalIdeal R, φ x ∈ IsLocalRing.maximalIdeal S :=
      fun x hx ↦ by
        rw [IsLocalRing.mem_maximalIdeal] at hx ⊢
        exact fun hunit ↦ hx (isUnit_of_map_unit φ x hunit)
    exact ⟨hmap, IsLocalRing.ResidueField.map φ, fun _ ↦ rfl⟩
