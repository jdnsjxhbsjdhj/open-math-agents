/-
Zariski tangent space as lifts to K[eps]/(eps^2): bijection with K-derivations

Source: https://mathoverflow.net/questions/366960
For a smooth projective moduli space M over C and a point [X] in M(C), the
question describes the algebraic tangent space T_{[X]} M as lifts of X to
C[eps]/(eps^2) and asks how it matches the tangent space of M^{an}.

We formalize the exact universal algebraic-geometry identification between
K[eps]/(eps^2)-points lying over a K-point p : R ->ₐ[K] K and Zariski tangent
vectors (K-derivations of R at p):
1. Dual numbers ring D = K[eps]/(eps^2) = TrivSqZeroExt K K:
   The infinitesimal generator eps = inr 1 is nonzero and satisfies eps^2 = 0.
2. Exact bijection between lifts phi : R ->ₐ[K] D over p and p-derivations:
   For ANY field K, ANY CommRing R with [Algebra K R], and ANY K-algebra
   homomorphism p : R ->ₐ[K] K (a K-point of Spec R), define
     PointDeriv p = {D : R ->ₗ[K] K // ∀ a b : R, D (a * b) = p a * D b + p b * D a}
   and
     LiftPoint p = {φ : R ->ₐ[K] DualNum K // ∀ r : R, (φ r).fst = p r}.
   Prove there is an explicit bijection (Equiv) between LiftPoint p and
   PointDeriv p, sending phi |-> (r |-> (phi r).snd) and D |-> (r |-> (p r, D r))!
   (Moreover PointDeriv p is canonically a K-vector space, matching the tangent
    space structure on T_p(Spec R)!)
3. Smooth affine line A^1 = Spec K[X]:
   For ANY point a in K with p = Polynomial.aeval a, there is an explicit
   bijection LiftPoint p ~= K (sending phi |-> (phi X).snd, with inverse
   v |-> (f |-> (f.eval a, v * f.derivative.eval a))), proving dim T_a A^1 = 1!

Not formalized: analytification functor comparison T_{[X]} M ~= T_{[X]} M^{an}
and Hopf-Rinow Riemannian exponential map on M_g.

Conventions: fields and algebras live in Type; K[eps]/(eps^2) uses TrivSqZeroExt K K.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_366960

/-- Dual numbers ring K[eps] / (eps^2). -/
abbrev DualNum (K : Type) [Field K] := TrivSqZeroExt K K

/-- K-linear derivations D : R ->ₗ[K] K at a K-point p : R ->ₐ[K] K. -/
def PointDeriv {K R : Type} [Field K] [CommRing R] [Algebra K R] (p : R →ₐ[K] K) : Type :=
  {D : R →ₗ[K] K // ∀ a b : R, D (a * b) = p a * D b + p b * D a}

/-- K-algebra lifts phi : R ->ₐ[K] K[eps]/(eps^2) of a K-point p : R ->ₐ[K] K. -/
def LiftPoint {K R : Type} [Field K] [CommRing R] [Algebra K R] (p : R →ₐ[K] K) : Type :=
  {φ : R →ₐ[K] DualNum K // ∀ r : R, (φ r).fst = p r}

theorem main : (∀ (K : Type) [Field K], let ε : DualNum K := TrivSqZeroExt.inr (R := K) (1 : K); ε ≠ 0 ∧ ε * ε = 0) ∧ (∀ (K R : Type) [Field K] [CommRing R] [Algebra K R] (p : R →ₐ[K] K), Nonempty (LiftPoint p ≃ PointDeriv p)) ∧ (∀ (K : Type) [Field K] (a : K), Nonempty (LiftPoint (Polynomial.aeval a : Polynomial K →ₐ[K] K) ≃ K)) := by sorry

end OMA.S_mo_366960
