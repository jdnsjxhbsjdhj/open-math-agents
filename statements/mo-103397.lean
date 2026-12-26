import Mathlib

/-!
# Homological extensions of the Jones polynomial to singular knots are not of finite type

Source: https://mathoverflow.net/questions/103397

The question asks what a categorification of a finite type invariant should be, and what happens when Khovanov homology is
extended to singular tangles.

In the statement a knot projection enters through the number of circles of each of its smoothings, which determines the Jones polynomial
by the state sum of Kauffman. A categorification assigns objects of a triangulated category to the diagrams, has the Jones polynomial
as Euler characteristic, and is extended to double points by the cone of a morphism from the negative
to the positive crossing.

The theorem has two parts. The Euler characteristic of a singular diagram with n double points is divisible by (A ^ 4 - 1) ^ n, that is, by
(1 - t) ^ n up to a unit, where t = A ^ (-4). So all truncations at powers of 1 - t are of finite type. The invariant itself is not: for every m there
is a singular knot with m double points for which the object is nonzero, whatever categorification and whatever
crossing change morphisms are used.
-/

open CategoryTheory Limits Pretriangulated

namespace OMA.S_mo_103397

/-- The ring of Laurent polynomials in the variable A of the Kauffman bracket; the variable of the Jones polynomial is A ^ (-4). -/
abbrev R : Type := LaurentPolynomial ℤ

/-- The variable A to the power n. -/
noncomputable abbrev A (n : ℤ) : R := LaurentPolynomial.T n

/-- The value of a circle. -/
noncomputable def δ : R := -A 2 - A (-2)

/-- A crossing of an oriented singular diagram: positive, negative, or a double point. -/
inductive Cross
  | pos
  | neg
  | dbl
deriving DecidableEq

/-- The coefficients of the two smoothings of a crossing (false: the smoothing that respects the orientation,
true: the other one) in the Kauffman bracket, normalized by the writhe factor -A ^ (-3) or -A ^ 3. Double points get no weight here. -/
noncomputable def wt : Bool → Bool → R
  | true, false => -A (-3) * A 1
  | true, true => -A (-3) * A (-1)
  | false, false => -A 3 * A (-1)
  | false, true => -A 3 * A 1

/-- The Jones polynomial (normalized so that the circle has value δ) of an oriented diagram with N crossings. The sign of
crossing i is sgn i, with true for positive, and loops s is the number of circles in the smoothing s. -/
noncomputable def jones {N : ℕ} (loops : (Fin N → Bool) → ℕ) (sgn : Fin N → Bool) : R :=
  ∑ s : Fin N → Bool, (∏ i, wt (sgn i) (s i)) * δ ^ loops s

/-- The crossing with the given sign. -/
def Cross.ofSign : Bool → Cross
  | true => .pos
  | false => .neg

/-- The number of circles in the smoothings of the closure of a 2-braid with N crossings: two if all smoothings
respect the orientation, otherwise the number of the others. -/
def braidLoops (N : ℕ) (s : Fin N → Bool) : ℕ :=
  if ∀ i, s i = false then 2 else (Finset.univ.filter fun i => s i = true).card

/-- The singular knot with m double points that is the closure of the 2-braid with 2 m + 1 crossings, the first m of which are double points and
the others positive. -/
def singularKnot (m : ℕ) (i : Fin (2 * m + 1)) : Cross := if i.1 < m then .dbl else .pos

variable (C : Type) [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- A categorification of the Jones polynomial for the diagrams with a given underlying projection, extended to singular diagrams: objects K
of a triangulated category with an additive Euler characteristic χ, equal to the Jones polynomial for diagrams
without double points, such that a double point is the cone of a morphism from the negative to the positive crossing. -/
structure Categorification (χ : C → R) {N : ℕ} (loops : (Fin N → Bool) → ℕ) where
  K : (Fin N → Cross) → C
  euler : ∀ sgn : Fin N → Bool, χ (K fun i => Cross.ofSign (sgn i)) = jones loops sgn
  cone : ∀ (σ : Fin N → Cross) (i : Fin N), σ i = .dbl →
    ∃ (f : K (Function.update σ i .neg) ⟶ K (Function.update σ i .pos)) (g : K (Function.update σ i .pos) ⟶ K σ)
      (h : K σ ⟶ (K (Function.update σ i .neg))⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C

theorem main : ∀ (C : Type) [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (χ : C → R),
    (∀ T ∈ distTriang C, χ T.obj₂ = χ T.obj₁ + χ T.obj₃) →
    -- the Euler characteristic of a singular diagram with n double points is divisible by (A ^ 4 - 1) ^ n
    (∀ (N : ℕ) (loops : (Fin N → Bool) → ℕ) (Q : Categorification C χ loops) (σ : Fin N → Cross),
      (A 4 - 1) ^ (Finset.univ.filter fun i => σ i = .dbl).card ∣ χ (Q.K σ)) ∧
    -- but for every m there is a singular knot with m double points on which no categorification is acyclic
    (∀ m : ℕ, (Finset.univ.filter fun i => singularKnot m i = .dbl).card = m ∧
      ∀ Q : Categorification C χ (braidLoops (2 * m + 1)),
        χ (Q.K (singularKnot m)) ≠ 0 ∧ ¬ IsZero (Q.K (singularKnot m))) := by
  sorry

end OMA.S_mo_103397
