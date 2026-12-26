import OMAStatements.S_mo_424481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424481.main := by
  refine ⟨?_, ?_⟩
  · intro 𝔽 G _ _ n hn ρ H0
    have hs : ∀ c : 𝔽, c • (1 : Matrix (Fin n) (Fin n) 𝔽) ∈ H0 := by
      intro c g
      simp
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨hs, ?_, ?_⟩
    · have h1 : (1 : Matrix (Fin n) (Fin n) 𝔽) ∈ H0 := by
        have h := hs 1
        rwa [one_smul] at h
      haveI : Nontrivial H0 := by
        refine ⟨⟨⟨1, h1⟩, 0, ?_⟩⟩
        intro h
        exact one_ne_zero (congrArg Subtype.val h)
      exact Module.finrank_pos
    · constructor
      · rintro ⟨c, hc, h⟩
        rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h
        exact (mul_eq_zero.mp h).resolve_left hc
      · intro h
        refine ⟨1, one_ne_zero, ?_⟩
        rw [one_smul, Matrix.trace_one, Fintype.card_fin, h]
  · intro h0 h1 h2 χ h hh
    subst hh
    constructor
    · push_cast at h
      linarith
    · intro h
      simp [h]
