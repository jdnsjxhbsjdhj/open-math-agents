/-
Infinitesimal lifting of morphisms (SGA I, III.5.6) as a derivation torsor

Source: https://mathoverflow.net/questions/421454
The question asks about lifting a finite separable morphism f_k : X -> Y of
smooth projective curves over the residue field k of a complete DVR R along a
smooth lift Y_cal / R, referring to SGA I, III.5.6 (infinitesimal lifting of
morphisms across square-zero extensions).

We formalize the exact infinitesimal lifting theorem (SGA I, III.5.6 local/affine
core), smooth polynomial lifting, and a non-smooth obstruction counterexample:
1. Square-zero lifting torsor: for any commutative rings A, R', R and any ring
   homomorphism pi : R' ->+* R whose kernel I = RingHom.ker pi satisfies
   I^2 = 0 (forall x y in I, x * y = 0), let f : A ->+* R and suppose
   g : A ->+* R' is a fixed lift (pi.comp g = f).
   Define LiftDer g as additive maps d : A ->+ R' with image in I satisfying
   the Leibniz rule d (a * b) = g a * d b + g b * d a (notice g a * x is
   independent of the chosen lift g because I^2 = 0). Then:
   - the fiber of lifts { h : A ->+* R' // pi.comp h = f } is in exact
     bijection with LiftDer g via h ↦ (h - g) and d ↦ (g + d).
2. Smooth lifting (affine line A^1_k): for any commutative ring k, any
   k-algebras R', R, and any surjective k-algebra map pi : R' ->ₐ[k] R,
   every k-algebra map f : Polynomial k ->ₐ[k] R lifts to g : Polynomial k ->ₐ[k] R'
   with pi.comp g = f.
3. Non-smooth obstruction: let A = Z[X] / (X^2 - 2) and pi : ZMod 4 ->+* ZMod 2
   be the canonical square-zero reduction (with (ker pi)^2 = 0). The ring map
   f : A ->+* ZMod 2 sending X ↦ 0 exists, yet NO ring homomorphism
   g : A ->+* ZMod 4 lifts f (indeed, no ring homomorphism A ->+* ZMod 4 exists
   at all, since 2 is not a square in ZMod 4).

Not formalized: global sheaf cohomology gluing into H^1(X, f^* T_Y) and
patching theory over a complete DVR.

Conventions: Explicit universes u, v, w; square-zero kernel via RingHom.ker.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_421454

universe u v w

/-- Derivations A -> ker(pi) along a lift g : A ->+* R' of f = pi.comp g. -/
structure LiftDer {A : Type u} {R' : Type v} {R : Type w}
    [CommRing A] [CommRing R'] [CommRing R]
    (π : R' →+* R) (g : A →+* R') where
  toAddMonoidHom : A →+ R'
  mem_ker : ∀ a : A, toAddMonoidHom a ∈ RingHom.ker π
  leibniz : ∀ a b : A, toAddMonoidHom (a * b) = g a * toAddMonoidHom b + g b * toAddMonoidHom a

/-- Ramified quadratic algebra Z[X] / (X^2 - 2). -/
abbrev RamAlg : Type := Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 2 - Polynomial.C 2}

theorem main : (∀ (A : Type u) (R' : Type v) (R : Type w) [CommRing A] [CommRing R'] [CommRing R] (π : R' →+* R), (∀ x y : R', x ∈ RingHom.ker π → y ∈ RingHom.ker π → x * y = 0) → ∀ (f : A →+* R) (g : A →+* R'), π.comp g = f → (∀ (g' : A →+* R'), π.comp g' = f → ∀ (a : A) (x : R'), x ∈ RingHom.ker π → g' a * x = g a * x) ∧ Nonempty ({ h : A →+* R' // π.comp h = f } ≃ LiftDer π g)) ∧ (∀ (k : Type u) (R' : Type v) (R : Type w) [CommRing k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R), Function.Surjective π → ∀ (f : Polynomial k →ₐ[k] R), ∃ g : Polynomial k →ₐ[k] R', π.comp g = f) ∧ ((∀ x y : ZMod 4, x ∈ RingHom.ker (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) → y ∈ RingHom.ker (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) → x * y = 0) ∧ (∃ f : RamAlg →+* ZMod 2, f (Ideal.Quotient.mk _ Polynomial.X) = 0) ∧ IsEmpty (RamAlg →+* ZMod 4)) := by sorry

end OMA.S_mo_421454
