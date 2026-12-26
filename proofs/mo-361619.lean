import OMAStatements.S_mo_361619

/-!
Source: https://mathoverflow.net/questions/361619
Credit: @Kay0k1

Graph disks in standard contact space with form dz + x dy - y dx.
For any smooth height, the explicit quadratic perturbation fixes the unit
circle and preserves its contact evaluation. Vertical translation preserves
the form and its generator has determinant one against the graph tangent
frame everywhere. This proves convexity in this graph chart only.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_361619.main := by
  intro f ε g α
  refine ⟨?_,?_,?_⟩
  · intro x y h
    have e : 1 - x^2 - y^2 = 0 := by linarith
    constructor
    · simp [g,e]
    · intro a b
      unfold α
      linarith
  · intro x y t u v w
    exact ⟨((hasDerivAt_id' t).const_add (g x y)).deriv, by
      simp [deriv_add_const,deriv_const_mul_field]⟩
  · intro a b
    simp [Matrix.det_fin_three]
