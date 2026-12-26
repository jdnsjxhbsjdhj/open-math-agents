import OMAStatements.S_mo_488558
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488558.main := by
  refine ⟨⟨fun α _ P => Classical.epsilon P, ?_⟩, ?_⟩
  · intro α _ P x hx
    exact Classical.epsilon_spec (p := P) ⟨x, hx⟩
  · intro ε h
    have h1 := h Bool Bool Equiv.boolNot (fun _ => True)
    have h2 : ∀ b : Bool, Equiv.boolNot b ≠ b := by decide
    exact h2 _ h1
