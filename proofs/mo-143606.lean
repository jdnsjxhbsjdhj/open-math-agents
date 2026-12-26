import OMAStatements.S_mo_143606
import Mathlib

theorem OMA_Helpers.range_mul (R : Type) [CommRing R] (e : R) :
    LinearMap.range (LinearMap.mulLeft R e) = Ideal.span {e} := by
  ext x
  rw [LinearMap.mem_range, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [mul_comm]; exact hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [LinearMap.mulLeft_apply, mul_comm]; exact hy⟩

theorem OMA.solution : type_of% @OMA.S_mo_143606.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R A B C A' B' _ _ _ _ _ _ _ _ _ _ _ α β δ α' h1 h2 h3 h4
    have hd : δ = 0 := by
      rw [← LinearMap.range_eq_bot, h3]
      exact LinearMap.ker_eq_bot.mpr h4
    refine ⟨hd, ?_, h1⟩
    rw [← LinearMap.range_eq_top, h2, hd]
    exact LinearMap.ker_zero
  · intro R _ e
    exact injective_iff_map_eq_zero (LinearMap.mulLeft R e)
  · intro R _ e
    refine ⟨OMA_Helpers.range_mul R e, Submodule.mkQ_surjective _, ?_⟩
    exact (OMA_Helpers.range_mul R e).trans (Submodule.ker_mkQ _).symm
