import OMAStatements.S_mo_187589

/-!
Source: https://mathoverflow.net/questions/187589
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Hirzebruch surfaces P(O + O(k)) over CP^1: the intersection form [[0,1],[1,-k]] is even iff k is even and is unimodular. This is the parity invariant separating the two diffeomorphism types; full symplectic rigidity is not formalized.
-/

theorem helper_187589 (k : ℤ) :
    ((∀ x y : ℤ, Even (2*x*y - k*y^2)) ↔ Even k) ∧
    Matrix.det !![(0:ℤ), 1; 1, -k] = -1 := by
  refine ⟨⟨fun h => ?_, fun ⟨r, hr⟩ x y => ⟨x*y - r*y^2, by rw [hr]; ring⟩⟩, ?_⟩
  · simpa using h 0 1
  · simp [Matrix.det_fin_two]

theorem OMA.solution : type_of% @OMA.S_mo_187589.main := @helper_187589
