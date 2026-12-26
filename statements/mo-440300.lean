import Mathlib

/-!
# Counting planes tangent to a cubic surface by an Euler characteristic of a Koszul complex

Source: https://mathoverflow.net/questions/440300

The post asks for enumerative questions, such as the number of planes that contain a given line
and are tangent to a given cubic surface in P^3, that can be answered with derived categories.

The K-theoretic recipe: the points of tangency of planes through a line L are cut out on P^3 by
the cubic and its two polar quadrics along L, so their number is the Euler characteristic of the
derived tensor product of O_D1, O_D2, O_D3 with degrees 3, 2, 2. Resolving by the Koszul complex
turns this into an alternating sum of the numbers chi(O(-d_S)), where d_S is the sum of the
degrees in a subset S.

* chi n m is the Hilbert polynomial (m+1)...(m+n)/n!, the Euler characteristic of O(m) on P^n.
* koszulChi n d is the alternating sum over the subsets S of the n hypersurfaces.
* tangentPlanes is the set of planes a in the dual projective space that contain
  L = {x + 4y = 0, z + 9w = 0} and are tangent to the Fermat cubic x^3 + y^3 + z^3 + w^3 = 0,
  that is, a is proportional to the gradient of the cubic at one of its points.

main states:
1. koszulChi n d is the product of the degrees, for every n and all integers d_1, ..., d_n;
2. the Fermat cubic has exactly koszulChi 3 (3, 2, 2) tangent planes through L;
3. this number is 12.

Scope: the count is proved directly for this cubic and this line. The identification of chi n m
with a sheaf Euler characteristic, and of koszulChi with the class of the derived tensor product,
is standard and is explained here but not formalized. The number 12 is also classical (degree of
the dual surface), so this illustrates the method and is not a count out of reach of the Chow
ring, which is what the post would like to see.
-/

open scoped LinearAlgebra.Projectivization

namespace OMA.S_mo_440300

/-- The Euler characteristic of O(m) on P^n. -/
noncomputable def chi (n : ℕ) (m : ℤ) : ℚ := ∏ i ∈ Finset.range n, ((m : ℚ) + i + 1) / (i + 1)

/-- The Euler characteristic of the Koszul complex of n hypersurfaces of degrees d in P^n. -/
noncomputable def koszulChi (n : ℕ) (d : Fin n → ℤ) : ℚ :=
  ∑ S : Finset (Fin n), (-1) ^ S.card * chi n (-∑ i ∈ S, d i)

/-- The plane a contains the line x + 4y = 0, z + 9w = 0. -/
def ContainsLine (a : Fin 4 → ℂ) : Prop :=
  ∀ p : Fin 4 → ℂ, p 0 + 4 * p 1 = 0 → p 2 + 9 * p 3 = 0 → ∑ i, a i * p i = 0

/-- The plane a is the tangent plane of the Fermat cubic at one of its points p. -/
def TangentToFermat (a : Fin 4 → ℂ) : Prop :=
  ∃ p : Fin 4 → ℂ, p ≠ 0 ∧ ∑ i, p i ^ 3 = 0 ∧ ∃ c : ℂ, ∀ i, a i = c * (3 * p i ^ 2)

/-- Planes through the line that are tangent to the Fermat cubic. -/
def tangentPlanes : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  {H | ContainsLine H.rep ∧ TangentToFermat H.rep}

theorem main : (∀ (n : ℕ) (d : Fin n → ℤ), koszulChi n d = ∏ i, (d i : ℚ)) ∧
    (tangentPlanes.ncard : ℚ) = koszulChi 3 ![3, 2, 2] ∧ tangentPlanes.ncard = 12 := by
  sorry

end OMA.S_mo_440300
