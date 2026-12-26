import OMAStatements.S_mo_392894

/-!
Source: https://mathoverflow.net/questions/392894
Credit: @Kay0k1

Discrete coarse geometry comparison of finite-propagation kernel operators
on N under the linear metric d1(i, j) = |i - j| and the quadratic metric
d2(i, j) = |i^2 - j^2|. Proves the right shift operator has finite propagation
for d1 but not for d2, separating the two metrics coarsely.
-/

-- Shorter proof by KoaOkano.
open OMA.S_mo_392894

theorem OMA.solution : type_of% @OMA.S_mo_392894.main := by
  constructor
  · refine ⟨1, ?_⟩
    intro i j h
    unfold d1 at h
    exact if_neg (by omega)
  · rintro ⟨R,h⟩
    have hR := h R (R+1) (by
      unfold d2
      push_cast
      rw [show (R:ℤ)^2 - (R+1:ℤ)^2 = -(2*R+1) by ring]
      omega)
    simp [shiftOp] at hR
