import Mathlib

/-!
# Drinfeld type spaces attached to the line bundles O(d) on projective space

Source: https://mathoverflow.net/questions/60251

The post defines the Drinfeld symmetric space as the complement in projective space over the closure of K of all
K-rational hyperplanes, and proposes the generalization: for a variety X over K with a line bundle, remove the zero loci
of all K-rational sections. This file treats X the projective space of dimension r with the line bundles O(d), whose
sections are the homogeneous forms of degree d. `Omega K L r d` is the set of nonzero coordinate vectors over the
extension L of K (for example an algebraic closure) on which no nonzero K-rational form of degree d vanishes.

`main` states, for all fields K and L with L an algebra over K:
1. For d = 1 this is the Drinfeld space: a point is in it iff its coordinates are linearly independent over K.
2. The spaces decrease with d.
3. On the projective line, the point (1 : t) with t algebraic over K lies in the space for O(d) iff d is smaller than
   the degree of t over K. So the chain is strictly decreasing at every degree in which K has an extension, as for
   local fields.
4. If L is algebraic over K (the case of the algebraic closure) and r is at least 1, the intersection over all d is
   empty.
-/

namespace OMA.S_mo_60251

/-- Points of projective space of dimension `r` over `L`, in homogeneous coordinates, outside the zero loci of all
nonzero `K`-rational sections of `O(d)`. -/
def Omega (K L : Type) [Field K] [Field L] [Algebra K L] (r d : ℕ) : Set (Fin (r + 1) → L) :=
  {v | v ≠ 0 ∧ ∀ F : MvPolynomial (Fin (r + 1)) K, F.IsHomogeneous d → F ≠ 0 → MvPolynomial.aeval v F ≠ 0}

theorem main :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L],
      (∀ (r : ℕ) (v : Fin (r + 1) → L), v ∈ Omega K L r 1 ↔ LinearIndependent K v) ∧
      (∀ r d : ℕ, Omega K L r (d + 1) ⊆ Omega K L r d) ∧
      (∀ t : L, IsIntegral K t → ∀ d : ℕ,
        (![1, t] ∈ Omega K L 1 d ↔ d < (minpoly K t).natDegree)) ∧
      (Algebra.IsAlgebraic K L → ∀ r : ℕ, 1 ≤ r → ⋂ d, Omega K L r d = ∅) := by
  sorry

end OMA.S_mo_60251
