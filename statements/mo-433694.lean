import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Algebra.Algebra.Hom

/-!
# Equations for a conformal factor independent of the vector field

Source https://mathoverflow.net/questions/433694
Question by Katerina. Argument and formalization by @siddsg7.

Work at an arbitrary point of a smooth pseudo-Riemannian manifold of
dimension n+1. Use the algebra A of germs of smooth functions, with
evaluation ev and differential D at the point. V is the cotangent
space, B the nondegenerate symmetric inverse metric there, and pair
takes two germs to the inverse metric pairing of their differentials.
Write lap for the trace of the Hessian, S for scalar curvature.

The standard geometric inputs are explicit. For a vector field X with
Lie derivative of g equal to w g, X acts on scalars by differentiation,
the inverse metric has Lie derivative -w times itself, and
X(S) = -n lap(w) - S w by the scalar curvature variation formula.
Indeed, the divergence twice, minus the Laplacian of the trace, minus
contraction against Ricci, applied to w g gives this expression.
These identities and the elementary rules of calculus below are the
bridge from smooth geometry. No curvature constancy is needed.

For n positive we construct a nonzero scalar linear differential
equation of order at most n+3 at each point. All its coefficients
are determined before quantifying over w and X. More intrinsically,
every dependence among differentials of the scalar invariants gives a
corresponding equation among the responses. This formulation needs no
regularity of the rank locus. Taking the first dependence gives smooth
coefficients locally wherever the corresponding ranks are constant.
For constant scalar curvature the first equation is n lap(w) + S w = 0.
We also address dimension one in an arclength coordinate, where every
smooth w occurs, so there can be no nontrivial universal restriction.
-/

namespace OMA.S_mo_433694

open Module
open scoped ContDiff

structure Calculus (A V : Type) [CommRing A] [Algebra ℝ A]
    [AddCommGroup V] [Module ℝ V] where
  ev : A →ₐ[ℝ] ℝ
  D : A → V
  B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  pair : A →ₗ[ℝ] A →ₗ[ℝ] A
  lap : A →ₗ[ℝ] A
  symm : ∀ u v, B u v = B v u
  regular : Function.Injective B
  coordinates : ∀ v, ∃ z, ev z = 0 ∧ D z = v
  atPoint : ∀ u v, ev (pair u v) = B (D u) (D v)
  swap : ∀ u v, pair u v = pair v u
  product : ∀ u v w, pair u (v*w) = pair u v * w + v * pair u w
  lapProduct : ∀ u v, lap (u*v) = lap u * v + u * lap v + 2 * pair u v

variable {A V : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module ℝ V]

def scalar (C : Calculus A V) (S : A) : ℕ → A
  | 0 => S
  | i+1 => C.pair (scalar C S i) (scalar C S i)

def response (C : Calculus A V) (n : ℕ) (S w : A) : ℕ → A
  | 0 => -(n : A) * C.lap w - S*w
  | i+1 => 2 * C.pair (scalar C S i) (response C n S w i) - w * scalar C S (i+1)

def ConformalData (C : Calculus A V) (n : ℕ) (S w : A) : Prop :=
  ∃ (X : A → A) (x : V →ₗ[ℝ] ℝ), (∀ u, C.ev (X u) = x (C.D u)) ∧
    X S = -(n : A) * C.lap w - S*w ∧
    ∀ u, X (C.pair u u) = 2 * C.pair u (X u) - w * C.pair u u

def Equation (C : Calculus A V) (n : ℕ) (S : A) {m : ℕ} (a : Fin m → ℝ)
    (w : A) : Prop :=
  ∑ i, a i * C.ev (response C n S w i.val) = C.ev (response C n S w m)

def Elimination : Prop :=
  ∀ (R W : Type) [CommRing R] [Algebra ℝ R] [AddCommGroup W] [Module ℝ W]
    [Module.Finite ℝ W] (C : Calculus R W) (n : ℕ),
    0 < n → finrank ℝ W = n+1 → ∀ S : R,
    (∀ (m : ℕ) (a : Fin m → ℝ),
      ∑ i, a i • C.D (scalar C S i.val) = C.D (scalar C S m) →
      ∀ w, ConformalData C n S w → Equation C n S a w) ∧
    ∃ (m : ℕ) (a : Fin m → ℝ), m ≤ n+1 ∧
      LinearIndependent ℝ (fun i : Fin m => C.D (scalar C S i.val)) ∧
      ∑ i, a i • C.D (scalar C S i.val) = C.D (scalar C S m) ∧
      (∀ w, ConformalData C n S w → Equation C n S a w) ∧
      ∃ z, C.ev z = 0 ∧ ¬ Equation C n S a (z^(m+2))

def Claim : Prop := Elimination ∧
  ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → ∃ X : ℝ → ℝ, ContDiff ℝ ∞ X ∧ ∀ t, 2 * deriv X t = w t

theorem main : Claim := by
  sorry

end OMA.S_mo_433694
