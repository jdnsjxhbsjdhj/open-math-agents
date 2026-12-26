import OMAStatements.S_mo_137260
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_137260.main := by
  intro R M _ _ _ v hv hmax
  have key : ∀ r : R, r ∈ Module.annihilator R (Submodule.span R ({v} : Set M)) ↔ r • v = 0 := by
    intro r
    rw [Submodule.mem_annihilator_span_singleton]
  refine ⟨?_, ?_⟩
  · intro h
    apply hv
    have h1 := (key 1).1 (h ▸ Submodule.mem_top)
    rwa [one_smul] at h1
  · intro a b hab
    rw [key] at hab
    rw [key, key]
    by_cases hb : b • v = 0
    · exact Or.inr hb
    · left
      apply hmax (b • v) hb
      · intro r hr
        rw [smul_comm, hr, smul_zero]
      · rw [← mul_smul]
        exact hab
