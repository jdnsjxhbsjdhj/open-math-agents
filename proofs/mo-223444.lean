import OMAStatements.S_mo_223444
import Mathlib

-- Problem: a basis of a scalar tower from bases of the two steps
-- Upstream: formal-conjectures statements/mo-223444.lean:0 (declaration OMA.S_mo_223444.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- `Module.Basis.smulTower` gives the `W`-basis `(j, i) ↦ v j • u i` of `U`; reindexing by
-- `κ × ι ≃ ι × κ` and using that `algebraMap V U (v j)` is central in `U` gives the claim.

theorem OMA.solution : type_of% @OMA.S_mo_223444.main := by
  intro W V U _ _ _ _ _ _ _ ι κ u v
  refine ⟨v.smulTower' u, ?_⟩
  intro i j
  rw [Module.Basis.smulTower'_apply, Algebra.smul_def, Algebra.commutes]
