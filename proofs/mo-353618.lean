import OMAStatements.S_mo_353618
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_353618.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k πA πB πC f g
    refine ⟨⟨fun i _ => Function.bijective_id, Function.surjective_id⟩, ?_, ?_⟩
    · rintro ⟨hf, hf'⟩ ⟨hg, hg'⟩
      exact ⟨fun i hi => (hg i hi).comp (hf i hi), hg'.comp hf'⟩
    · rintro l hl ⟨hf, hf'⟩
      refine ⟨fun i hi => hf i (lt_of_lt_of_le hi hl), ?_⟩
      rcases Nat.lt_or_eq_of_le hl with h | h
      · exact (hf l h).2
      · subst h
        exact hf'
  · intro F A B _ _ _ ι f δ h1 h2 h3
    refine ⟨fun h0 => ?_, ?_⟩
    · have inj : ∀ i ≤ 2, Function.Injective (f i) := by
        intro i hi
        rw [injective_iff_map_eq_zero]
        intro a ha
        obtain ⟨x, hx⟩ := (h1 i a).1 ha
        rw [← hx, h0 i hi x, map_zero]
      have surj : ∀ i ≤ 2, Function.Surjective (f (i + 1)) := by
        intro i hi b
        exact (h2 i b).1 (h0 i hi _)
      refine ⟨inj 0 (by omega), ?_, surj 2 le_rfl⟩
      intro i hi1 hi2
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact ⟨inj _ hi2, surj j (by omega)⟩
    · intro i hs hi x
      have hx : ι i x = 0 := by
        apply hi
        rw [map_zero]
        exact (h1 i _).2 ⟨x, rfl⟩
      obtain ⟨b, hb⟩ := (h3 i x).1 hx
      rw [← hb]
      exact (h2 i b).2 (hs b)
  · intro j hj
    omega
