import Mathlib

namespace OMA.S_mo_482508

/- Fibrewise rank two Higgs calculation. A nonzero traceless matrix with zero determinant has a basis consisting of a kernel vector and a preimage of that vector. Two such nilpotent directions in one pencil must be proportional if their sum is nilpotent. No global map or sextic is constructed. -/

theorem main :
    ∀ (K : Type) [Field K] (a b c : K), a^2 + b*c = 0 →
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      (∃ x y u v : K, x*v - y*u ≠ 0 ∧ a*x+b*y = 0 ∧ c*x-a*y = 0 ∧
        a*u+b*v = x ∧ c*u-a*v = y) ∧
      (∀ t : K, t ≠ 0 → a^2 + (b+t)*c = 0 → a = 0 ∧ c = 0) := by
  sorry

end OMA.S_mo_482508
