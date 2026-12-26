import Mathlib

/-!
# Purity over a punctured base: the case of Weierstrass elliptic curves

Source: https://mathoverflow.net/questions/145458

The post is about purity for abelian schemes: for S regular and U a dense open subset with complement of codimension at
least two, does an abelian scheme over U extend to S, at least up to isogeny (a question of Grothendieck in positive and
mixed characteristic). It recalls that extension on the nose fails for abelian schemes of higher dimension.

This file treats relative dimension one, in the following setting. `A` is a unique factorization domain with fraction
field `K`, and `x`, `y` are elements of `A` without common prime factor (`IsRelPrime x y`), so that the closed set
x = y = 0 has codimension at least two in S = Spec A, and U is the union of the two open sets D(x), D(y).
`RegAway x f` says that `f` in `K` is a function on D(x). `EllAway x W` says that the Weierstrass equation `W` over `K` is an
elliptic curve over D(x): its coefficients are functions on D(x) and its discriminant is invertible on D(x).

`main` states:
1. a function on U is a function on S;
2. a Weierstrass elliptic curve over U is the restriction of exactly one Weierstrass elliptic curve over S
   (no isogeny is needed, in every characteristic);
3. an isomorphism over U (a change of variables with coefficients regular on U) between two Weierstrass curves over S
   is the restriction of exactly one isomorphism over S;
4. the linear algebra behind the failure in higher dimension: if x, y do not generate the unit ideal, the line spanned
   by (x, y) in the trivial bundle of rank two, a subbundle over U, is not the restriction of a direct summand
   spanned by a unimodular vector.
-/

namespace OMA.S_mo_145458

/-- `f` is a function on the open set D(x) of Spec `A`. -/
def RegAway {A K : Type} [CommRing A] [Field K] [Algebra A K] (x : A) (f : K) : Prop :=
  ∃ (a : A) (m : ℕ), f * algebraMap A K x ^ m = algebraMap A K a

/-- The Weierstrass equation `W` is an elliptic curve over D(x). -/
def EllAway {A K : Type} [CommRing A] [Field K] [Algebra A K] (x : A) (W : WeierstrassCurve K) : Prop :=
  RegAway x W.a₁ ∧ RegAway x W.a₂ ∧ RegAway x W.a₃ ∧ RegAway x W.a₄ ∧ RegAway x W.a₆ ∧
    W.Δ ≠ 0 ∧ RegAway x W.Δ⁻¹

/-- The change of variables `C` is defined over D(x). -/
def ChangeAway {A K : Type} [CommRing A] [Field K] [Algebra A K] (x : A)
    (C : WeierstrassCurve.VariableChange K) : Prop :=
  RegAway x (C.u : K) ∧ RegAway x ((C.u⁻¹ : Kˣ) : K) ∧ RegAway x C.r ∧ RegAway x C.s ∧ RegAway x C.t

theorem main :
    ∀ (A : Type) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
      (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (x y : A), IsRelPrime x y →
      -- 1. functions extend
      (∀ f : K, RegAway x f → RegAway y f → ∃ c : A, algebraMap A K c = f) ∧
      -- 2. Weierstrass elliptic curves extend, in a unique way
      (∀ W : WeierstrassCurve K, EllAway x W → EllAway y W →
        ∃! W₀ : WeierstrassCurve A, W₀.map (algebraMap A K) = W ∧ IsUnit W₀.Δ) ∧
      -- 3. isomorphisms extend, in a unique way
      (∀ (W₀ W₁ : WeierstrassCurve A) (C : WeierstrassCurve.VariableChange K),
        ChangeAway x C → ChangeAway y C →
        C • W₀.map (algebraMap A K) = W₁.map (algebraMap A K) →
        ∃! C₀ : WeierstrassCurve.VariableChange A, C₀.map (algebraMap A K) = C ∧ C₀ • W₀ = W₁) ∧
      -- 4. the line spanned by (x, y) does not extend to a direct summand
      ((¬ ∃ c d : A, c * x + d * y = 1) →
        ¬ ∃ a b : A, (∃ c d : A, c * a + d * b = 1) ∧ a * y = b * x) := by
  sorry

end OMA.S_mo_145458
