import OMAStatements.S_mo_354764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354764.main := by
  intro V W T _ _ _ _ _ _ p q A B hp hq
  constructor
  · intro h
    refine ⟨p '' A, ⟨?_, ?_⟩, ?_⟩
    · ext v
      constructor
      · rintro ⟨v', hv', e⟩
        obtain ⟨w, hw⟩ := hq (p v)
        exact (h v w hw.symm).2 ((h v' w (e.trans hw.symm)).1 hv')
      · intro hv
        exact ⟨v, hv, rfl⟩
    · ext w
      constructor
      · rintro ⟨v, hv, e⟩
        exact (h v w e).1 hv
      · intro hw
        obtain ⟨v, hv⟩ := hp (q w)
        exact ⟨v, (h v w hv).2 hw, hv⟩
    · rintro S ⟨hS, _⟩
      rw [← hS, Set.image_preimage_eq S hp]
  · rintro ⟨S, ⟨rfl, rfl⟩, _⟩ v w e
    change p v ∈ S ↔ q w ∈ S
    rw [e]
