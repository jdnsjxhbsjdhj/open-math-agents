import OMAStatements.S_mo_473810
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473810.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K T _ _ _ f hf
    have hb : Function.Bijective f :=
      ⟨LinearMap.ker_eq_bot.mp hf.1, LinearMap.range_eq_top.mp hf.2⟩
    refine ⟨hb, ?_⟩
    let e := LinearEquiv.ofBijective f hb
    refine ⟨e.symm.toLinearMap, ?_, ?_⟩
    · ext x
      exact e.apply_symm_apply x
    · ext x
      exact e.symm_apply_apply x
  · intro E T _ _ _ _ _ _ _ h
    have := Module.finrank_mul_finrank ℚ E T
    rw [h, mul_one] at this
    exact this.symm
  · intro ρ h
    simp only [Nat.even_iff]
    omega
