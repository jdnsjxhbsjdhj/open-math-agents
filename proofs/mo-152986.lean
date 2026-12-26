import OMAStatements.S_mo_152986
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_152986.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G R S _ _ _ σ φ f h
    rw [← h]
    simp [OMA.S_mo_152986.drinfeldPoly, Polynomial.map_prod]
  · intro G R _ _ _ φ f h hs
    rw [← h] at hs
    exact Polynomial.Separable.injective_of_prod_X_sub_C hs
  · intro G K _ _ N φ hN h
    have hs : (Polynomial.X ^ N - Polynomial.C (1 : K)).Separable :=
      Polynomial.separable_X_pow_sub_C 1 hN one_ne_zero
    rw [Polynomial.C_1, ← h] at hs
    exact Polynomial.Separable.injective_of_prod_X_sub_C hs
  · intro p hp
    refine ⟨?_, ?_⟩
    · simp [OMA.S_mo_152986.drinfeldPoly, ZMod.card]
    · intro h
      exact zero_ne_one (h (a₁ := (0 : ZMod p)) (a₂ := 1) rfl)
