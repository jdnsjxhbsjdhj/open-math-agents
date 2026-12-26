import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.Defs

/-!
Source: https://mathoverflow.net/questions/364650
Credit: @Kay0k1

The question asks in particular whether two-torsion can salvage an
exhaustion argument for the integral Bockstein. In the cellular cochain
model of the degree-three mapping telescope of spheres of dimension
2k-2, the differential from sphere to cylinder coordinates is
Dx(n) = x(n) - 3x(n+1), with no higher cells. Coefficients are products,
not sums. A mod-two cocycle is represented by an integral x with Dx = 2b,
and its Bockstein is b modulo the image of D.

We exhibit a nonzero order-two Bockstein vanishing on every finite
initial segment, and show that the original cocycle lifts on each such
segment but not globally. This rules out deduction from local vanishing
and two-torsion alone. It does not identify this class with a tangent
characteristic class or decide vanishing for all open manifolds.
-/

namespace OMA.S_mo_364650

def D (x : ℕ → ℤ) (n : ℕ) : ℤ := x n - 3 * x (n+1)

def ExactUpTo (b : ℕ → ℤ) (m : ℕ) : Prop :=
  ∃ x, ∀ n < m, D x n = b n

theorem main :
    ∃ w b : ℕ → ℤ, (∀ n, D w n = 2 * b n) ∧
      (¬ ∃ x, ∀ n, D x n = b n) ∧
      (∀ m, ExactUpTo b m) ∧
      (∀ m : ℕ, ∃ z : ℕ → ℤ, (∀ n, z n % 2 = w n % 2) ∧
        ∀ n < m, D z n = 0) ∧
      (¬ ∃ z : ℕ → ℤ, (∀ n, z n % 2 = w n % 2) ∧ ∀ n, D z n = 0) := by
  sorry

end OMA.S_mo_364650
