import OMAStatements.S_mo_292178
import Mathlib

open OMA.S_mo_292178

theorem OMA.solution : type_of% @OMA.S_mo_292178.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d₁ d₂ g₁ g₂ h0 h1
    unfold hilbPoly at h0 h1
    omega
  · intro g d
    unfold bnNum
    constructor <;> [ring; omega]
  · intro g₁ g₂ r d₁ d₂ hr hg hd
    unfold bnNum
    nlinarith
  · decide
  · intro a b n; ring
