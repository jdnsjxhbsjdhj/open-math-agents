import OMAStatements.S_mo_324293
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324293.main := by
  intro K C _ _ s t x hx
  constructor
  · intro Φ P hp hcurve hdiag
    refine ⟨P, hp, ?_⟩
    rw [← hdiag]
    simpa only [← hx] using hcurve x
  · intro _ _ he hu
    apply IntermediateField.mem_bot.mp
    apply (IsGalois.mem_bot_iff_fixed (F := ℚ) (s x)).mpr
    intro σ
    obtain ⟨z, hs, ht⟩ := he σ x
    exact hs.symm.trans (hu z (by rw [hs, ht, hx]))
