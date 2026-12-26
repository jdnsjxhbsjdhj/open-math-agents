import OMAStatements.S_mo_103387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_103387.main := by
  refine ⟨fun h0t h00 h1t h10 h1pos h1z _ h1 he ↦ ⟨by omega, by omega⟩, ?_, ?_⟩
  · rintro P₀ P₁ hle ⟨m, hm, hp⟩
    exact ⟨m, hm, lt_of_lt_of_le hp (hle m hm)⟩
  · intro g h0 h1 hrr
    refine ⟨?_, ?_, ?_⟩
    · intro hg h0z m hm
      have h := hrr m hm; subst hg; rw [h0z m hm] at h; push_cast at h; linarith
    · intro hg h1o m hm
      have h := hrr m hm; subst hg; rw [h1o m hm] at h; push_cast at h; linarith
    · intro hg h1z m hm
      have h := hrr m (by omega)
      have h' := hrr (m + 1) (by omega)
      rw [h1z m hm] at h
      rw [h1z (m + 1) (by omega)] at h'
      refine ⟨by linarith, by nlinarith, by push_cast at h'; nlinarith⟩
