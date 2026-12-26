import OMAStatements.S_mo_435196

-- Reduction mo-435196.R1 of "What is the supremum of the 1-dimensional Hausdorff measure of the
-- nodal set of the first Neumann eigenfunction for planar convex domains?".
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_435196_R1

open OMA.S_mo_435196
open scoped ENNReal

/-- **The nodal length is uniformly bounded.** There is a finite `C` bounding the nodal
length of the first Neumann eigenfunction of every admissible domain.

This half is the one with an available tool. Logunov's theorem bounds the nodal set of a
Laplace eigenfunction by `c λ^α` for an absolute `α > 1`, and the eigenvalue here is
uniformly bounded over admissible domains, so the two combine to a bound independent of the
domain. The eigenvalue bound is elementary: for a convex `Ω` of diameter `2`, testing the
Rayleigh quotient with the coordinate along a diameter direction, centred to have mean zero,
gives `λ₁ ≤ |Ω| / ∫ (x₁ - c)²`, and convexity forces that variance to be at least a constant
multiple of `|Ω|` times the squared diameter, so `λ₁` is bounded above by an absolute
constant - while Payne and Weinberger's inequality `λ₁ ≥ π²/d²` pins it from below. The
brief's remark that Logunov's method does not give a SHARP bound is about the value of the
supremum, not about finiteness, which is all this step needs. Formalising it is still
substantial, since Mathlib has neither nodal set estimates nor Neumann eigenvalue theory,
but no open problem stands in the way. -/
def H1 : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (D : Set Plane) (v : Plane → ℝ), admissible D →
    isFirstNeumannEigenfunction D v → nodalLength D v ≤ C

/-- **The bound is attained.** Granted a uniform finite bound, some admissible domain and
first Neumann eigenfunction achieve the maximum nodal length.

This is where the problem lives: the target asks not for the value of the supremum but for a
MAXIMISER, so the content is compactness plus semicontinuity. Compactness is available -
convex bodies of diameter `2`, up to translation, are compact in the Hausdorff distance by
Blaschke's selection theorem, and along a maximising sequence one extracts a limit. Two
things can go wrong, and both are the real difficulty. The limit can degenerate to a segment,
with empty interior, which is not admissible; this is expected to be harmless, because for a
convex domain of width `ε` the first Neumann mode oscillates along the long direction and its
nodal line is a short transversal cut, so degenerating sequences have nodal length tending to
zero and cannot be maximising - but that argument has to be made. More seriously, nodal
length is not continuous under Hausdorff convergence of domains; only upper semicontinuity is
expected from Logunov-type estimates, whereas attainment needs the opposite inequality in the
limit, that the limiting eigenfunction's nodal set is at least as long as the limit of the
lengths. For convex planar domains the structure of the first Neumann nodal set helps - it is
a single curve crossing the domain - so the comparison is about curves rather than arbitrary
sets, which is the route an attacker should take. -/
def H2 : Prop :=
  (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (D : Set Plane) (v : Plane → ℝ), admissible D →
    isFirstNeumannEigenfunction D v → nodalLength D v ≤ C) →
  ∃ (Ω : Set Plane) (u : Plane → ℝ),
    admissible Ω ∧ isFirstNeumannEigenfunction Ω u ∧ nodalLength Ω u < ⊤ ∧
    ∀ (D : Set Plane) (v : Plane → ℝ), admissible D →
      isFirstNeumannEigenfunction D v → nodalLength D v ≤ nodalLength Ω u

theorem main : H1 → H2 → type_of% @OMA.S_mo_435196.main := by
  intro h1 h2
  exact h2 h1

end OMA.R_mo_435196_R1
