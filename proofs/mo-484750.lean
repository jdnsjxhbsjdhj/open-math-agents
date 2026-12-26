import OMAStatements.S_mo_484750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484750.main := by
  intro R M N _ _ _ _ _ φ
  have key : ∀ f : M →ₗ[R] N, Function.Bijective f ↔
      Subsingleton (LinearMap.ker f) ∧ Subsingleton (N ⧸ LinearMap.range f) := by
    intro f
    rw [Submodule.subsingleton_iff_eq_bot, Submodule.Quotient.subsingleton_iff,
      LinearMap.ker_eq_bot, LinearMap.range_eq_top]
    rfl
  refine ⟨key φ, fun P h f hf => (key f).2 (h f hf), ?_⟩
  rw [LinearMap.ker_zero]
  exact (Submodule.topEquiv (R := R) (M := M)).toEquiv.subsingleton_congr
