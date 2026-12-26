import OMAStatements.S_mo_313305
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313305.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X W M π ν ρ h γ hγ x
    rw [← h, hγ]
  · intro X W M ν γ T Lform η Θ h h0 x t
    rw [h, h0, add_zero]
  · intro L Lv dt dq v
    unfold OMA.S_mo_313305.poincareCartan OMA.S_mo_313305.contactForm
    refine ⟨by ring, fun h => ?_⟩
    rw [h]
    ring
  · intro q L Lv t _
    unfold OMA.S_mo_313305.poincareCartan OMA.S_mo_313305.contactForm
    constructor <;> ring
  · intro dt dq v
    unfold OMA.S_mo_313305.poincareCartan
    ring
