import Mathlib

/-!
# The state space of the Fermat Landau-Ginzburg model has the dimension of the cohomology of the Calabi-Yau hypersurface

Source: https://mathoverflow.net/questions/331325

The post recalls the theorem of Orlov (graded matrix factorizations of a homogeneous polynomial W of degree d in
d variables are equivalent to the derived category of the Calabi-Yau hypersurface W = 0 in projective space of
dimension d - 2) and the closed string version of it on the A side (FJRW theory), and asks whether there is an
analogous equivalence for Fukaya categories. That question is open and is not answered here. This file proves
the numerical shadow of the correspondence for the Fermat polynomial W = x_1^d + ... + x_d^d.

The Jacobian ring of W has the basis of monomials x^a with 0 ≤ a_i ≤ d - 2. The diagonal group of d-th roots of
unity multiplies the form x^a dx_1 ... dx_d by the root of unity to the power `∑ i, (a i + 1)`. `invariantCount d` is
the number of invariant forms, and `gradedCount d q` is the number of those with `∑ i, (a i + 1) = d * (q + 1)`.

`main`: 1. `d * invariantCount d = (d - 1) ^ d + (-1) ^ d * (d - 1)`, which is d times the primitive middle Betti
number of a smooth hypersurface of degree d in projective space of dimension d - 1. 2. The invariant forms are
graded by q from 0 to d - 2. 3. For d = 3, 4, 5 the graded pieces are 1, 1 (elliptic curve), 1, 19, 1 (quartic K3
surface, primitive part) and 1, 101, 101, 1 (quintic threefold).
-/

namespace OMA.S_mo_331325

/-- The number of exponent vectors a with 0 ≤ a_i ≤ d - 2 such that d divides the sum of the a_i + 1. -/
def invariantCount (d : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin d → Fin (d - 1) => d ∣ ∑ i, ((a i : ℕ) + 1)).card

/-- The number of exponent vectors a with 0 ≤ a_i ≤ d - 2 such that the sum of the a_i + 1 is d (q + 1). -/
def gradedCount (d q : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin d → Fin (d - 1) => ∑ i, ((a i : ℕ) + 1) = d * (q + 1)).card

theorem main :
    -- 1. the dimension of the invariant part
    (∀ d : ℕ, 2 ≤ d →
      (d : ℤ) * invariantCount d = ((d : ℤ) - 1) ^ d + (-1) ^ d * ((d : ℤ) - 1)) ∧
    -- 2. the grading
    (∀ d : ℕ, 2 ≤ d → invariantCount d = ∑ q ∈ Finset.range (d - 1), gradedCount d q) ∧
    -- 3. cubic curve, quartic surface, quintic threefold
    (gradedCount 3 0 = 1 ∧ gradedCount 3 1 = 1) ∧
    (gradedCount 4 0 = 1 ∧ gradedCount 4 1 = 19 ∧ gradedCount 4 2 = 1) ∧
    (gradedCount 5 0 = 1 ∧ gradedCount 5 1 = 101 ∧ gradedCount 5 2 = 101 ∧ gradedCount 5 3 = 1) := by
  sorry

end OMA.S_mo_331325
