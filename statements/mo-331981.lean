import Mathlib.Computability.Halting
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Mahowald uncertainty outside of homotopy theory

Source: https://mathoverflow.net/questions/331981 (user138661, CC BY-SA)
Credit: @PianothShaveck

An example as requested. Take complexity in the uniform sense for a graded
abelian group: a fixed elementary E₂, even primitive recursive finite pages and
differentials, but undecidable vanishing in the stable page.

We use the elementary homology definition of a spectral sequence of abelian
groups, in sparse coordinates. Index the nonnegative integers by the standard
denumeration of partial recursive codes. Write e for the number of code c.
On page r+2 we allow only the following nonzero bidegrees (filtration, total):
  L r c    at (0, 2e),
  R r p c  at (p+2, 2e+1).
All other groups and arrows are zero. The only possible nonzero differential
goes from L r c to R r r c, of bidegree (r+2,1-(r+2)) in ordinary coordinates.
Hence its square is zero. At its source the next group is the kernel, at its
target the cokernel (exhibited by a surjection with kernel the image), and
every other group is unchanged. No bounded-quadrant condition is imposed.
-/

namespace OMA.S_mo_331981

open Nat.Partrec (Code)
open scoped Classical

/-- A rank-zero or rank-one free abelian group, as a subgroup of ℤ. -/
noncomputable def term (P : Prop) : AddSubgroup ℤ := if P then ⊤ else ⊥

/-- The arrow is restricted to the indicated subgroups in the page law. -/
noncomputable def arrow (P : Prop) : ℤ →+ ℤ := if P then AddMonoidHom.id ℤ else 0

def pageLaw (L : ℕ → Code → Prop) (R : ℕ → ℕ → Code → Prop)
    (D : ℕ → Code → Prop) : Prop :=
  ∀ r c,
    (∀ x ∈ term (L r c), arrow (D r c) x ∈ term (R r r c)) ∧
    (∀ x, x ∈ term (L (r+1) c) ↔ x ∈ term (L r c) ∧ arrow (D r c) x = 0) ∧
    (∃ π : ℤ →+ ℤ,
      (∀ y, y ∈ term (R (r+1) r c) ↔ ∃ z ∈ term (R r r c), π z = y) ∧
      (∀ z ∈ term (R r r c), π z = 0 ↔ ∃ x ∈ term (L r c), arrow (D r c) x = z)) ∧
    (∀ p, p ≠ r → term (R (r+1) p c) = term (R r p c))

theorem main :
    ∃ (L : ℕ → Code → Prop) (R : ℕ → ℕ → Code → Prop) (D : ℕ → Code → Prop)
      (A : Code → AddSubgroup ℤ) (B : ℕ → Code → AddSubgroup ℤ),
      (∀ c, L 0 c) ∧ (∀ p c, R 0 p c) ∧
      PrimrecRel L ∧ PrimrecPred (fun a : ℕ × ℕ × Code => R a.1 a.2.1 a.2.2) ∧
      PrimrecRel D ∧ pageLaw L R D ∧
      (∀ c, ∃ n, ∀ r ≥ n, term (L r c) = A c) ∧
      (∀ p c, ∃ n, ∀ r ≥ n, term (R r p c) = B p c) ∧
      ¬ComputablePred (fun c => A c = ⊥) := by
  sorry

end OMA.S_mo_331981
