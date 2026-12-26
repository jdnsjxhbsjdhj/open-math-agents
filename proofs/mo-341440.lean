import OMAStatements.S_mo_341440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_341440.main := by
  intro C D _ _ F _ _ G _ X ρ hρ
  obtain ⟨h1, h2⟩ := hρ
  refine ⟨fun g => F.preimage (ρ g), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply F.map_injective
    simp [h1]
  · intro g h
    apply F.map_injective
    simp [h2]
  · intro g
    simp
  · rintro τ ⟨_, hτ⟩
    funext g
    apply F.map_injective
    simp [hτ]
