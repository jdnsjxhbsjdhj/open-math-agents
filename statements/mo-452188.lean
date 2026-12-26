import Mathlib

/-!
Source: https://mathoverflow.net/questions/452188
Credit: @Kay0k1

Cyclic order-two stabilizer at odd coefficients. The periodic cochain model with trivial rational coefficients is exact in positive degrees, while the rational representation ring has a nonzero dimension-zero idempotent. This isolates a rank obstruction for BC₂, conditional on geometric comparisons and convergence.
-/

namespace OMA.S_mo_452188

def differential (n : ℕ) (x : ℚ) : ℚ := if Even n then 0 else 2*x

def tensorRep (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1*y.1 + x.2*y.2, x.1*y.2 + x.2*y.1)

theorem main :
  (∀ n : ℕ, ∀ x : ℚ, differential (n+1) x = 0 ↔ ∃ y, differential n y = x) ∧
  (∃ e : ℚ × ℚ, e ≠ 0 ∧ tensorRep e e = e ∧
    ∀ x : ℚ × ℚ, x.1 + x.2 = 0 ↔ tensorRep e x = x) := by
  sorry

end OMA.S_mo_452188
