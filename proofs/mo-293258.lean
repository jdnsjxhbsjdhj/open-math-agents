import OMAStatements.S_mo_293258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293258.main := by
  intro G X _ _ _ _ H hH
  refine ⟨fun g x hx => ?_, fun x hx hfin => ⟨?_, ?_⟩⟩
  · have himg : (Homeomorph.smul g : X ≃ₜ X) '' H = H := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hH g z hz
      · intro hy
        exact ⟨g⁻¹ • y, hH g⁻¹ y hy, smul_inv_smul g y⟩
    have h := (Homeomorph.smul g : X ≃ₜ X).image_connectedComponentIn hx
    rw [himg] at h
    have h' : (fun y ↦ g • y) '' connectedComponentIn H x = connectedComponentIn H (g • x) := h
    exact ⟨h', h' ▸ connectedComponentIn_subset H (g • x)⟩
  · have : Finite (MulAction.orbit G x) :=
      Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G x).symm
    exact Set.toFinite _
  · rintro _ ⟨g, rfl⟩
    exact hH g x hx
