import OMAStatements.S_mo_53852

/-!
Source: https://mathoverflow.net/questions/53852
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Circular billiard caustic. A chord direction v with unit norm hitting
the boundary circle at q is reflected to v - 2 (v.q) q. The impact parameter
q x v is preserved up to sign by reflection, and every point of the line through
q with direction v has norm at least |q x v|. Hence the open disc of radius
below |q x v| is never visited: a concrete orbit-avoided region. Scope: circular
billiard only, not genericity of incompatible regions.
-/

open OMA.S_mo_53852

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_53852.main := by
  intro x y a b h k
  refine ⟨⟨?_,?_⟩,?_⟩
  · linear_combination k + 4*(a*x+b*y)^2*h
  · congr 1
    ring
  · intro t
    linear_combination sq_nonneg (x*a+y*b+t) - (t^2-x^2-y^2)*k
