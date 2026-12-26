import OMAStatements.S_mo_416070
import Mathlib

open AlgebraicGeometry CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_416070.main := by
  refine ⟨?a, fun φ => (?a _ inferInstance).trans ((Scheme.Etale.forget _ ⋙ Over.forget _).mono_map_iff_mono φ),
    fun f hf => propext (pullback.isIso_diagonal_iff f) ▸ ?a f hf⟩
  exact fun f _ => ⟨fun _ => inferInstance, fun _ => .of_flat_of_mono f⟩
