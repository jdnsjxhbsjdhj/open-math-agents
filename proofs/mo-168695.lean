import OMAStatements.S_mo_168695
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_168695.main := by
  intro I H K V W red eta d₀ d₁ sq low high hsep heta hd hrow
  have key : ∀ x ∈ Set.range red, ∀ v, low (d₁ x) v = high x (sq v) := by
    rintro _ ⟨y, rfl⟩ v
    rw [hd, heta, hrow]
  refine ⟨key, fun hs => ⟨d₁, fun x v => key x (hs x) v, ?_⟩⟩
  intro d h
  funext x
  apply hsep
  intro v
  rw [h x v, key x (hs x) v]
