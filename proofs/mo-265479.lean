import OMAStatements.S_mo_265479
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265479.main := by
  intro R A _ _ _ D
  constructor
  · intro a b x
    simp only [Derivation.smul_apply, smul_eq_mul, Derivation.leibniz]
    ring
  · intro G _ ρ hcomm
    dsimp only
    intro x hx g
    rw [hcomm g x, hx g]
