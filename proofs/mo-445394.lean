import OMAStatements.S_mo_445394
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_445394.main := by
  constructor
  · intro R _ _ _ S hInt s hs
    exact (IsIntegrallyClosed.isIntegral_iff).mp (hInt s hs)
  · intro R S T _ _ _ f g hf hg hsurj
    refine ⟨⟨hf, fun s ↦ ?_⟩, ⟨hg, fun t ↦ ?_⟩⟩
    · obtain ⟨r, hr⟩ := hsurj (g s)
      exact ⟨r, hg hr⟩
    · obtain ⟨r, hr⟩ := hsurj t
      exact ⟨f r, hr⟩
