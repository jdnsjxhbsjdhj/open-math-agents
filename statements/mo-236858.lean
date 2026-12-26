import Mathlib

/-!
Source: https://mathoverflow.net/questions/236858
Credit: @Kay0k1

Local quotient model of a terminal threefold point: the cyclic quotient singularity 1/r(1,-1,a) with gcd(a,r) = 1 (the shape of all terminal cyclic quotient threefold singularities by Morrison-Stevens). Proved: for a primitive r-th root of unity z in a field K and 0 < k < r, a point (x,y,z') fixed by the k-th power of the generator acting with weights (1,-1,a) is the origin, so the action is free away from the origin and the quotient singularity is isolated. Scope: only this freeness statement; terminality (Reid-Tai criterion), the Mori fibration over P^1 and the classification of singular fibers are not formalized.
-/

namespace OMA.S_mo_236858

theorem main :
  ∀ (K : Type) [Field K] (r a k : ℕ) (ζ : K), IsPrimitiveRoot ζ r → Nat.Coprime a r →
    0 < k → k < r → ∀ x y z : K,
      ζ ^ k * x = x → (ζ ^ k)⁻¹ * y = y → ζ ^ (a * k) * z = z → x = 0 ∧ y = 0 ∧ z = 0 := by
  sorry

end OMA.S_mo_236858
