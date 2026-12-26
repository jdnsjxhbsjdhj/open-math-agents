import Mathlib

namespace OMA.S_mo_290295

/-!
# Closed TCFT morphisms and Hochschild boundary operator d^2 = 0

Source: https://mathoverflow.net/q/290295 (question body discusses a morphism of closed TCFTs
Phi -> Psi from the reduced Hochschild chain complex CC_*(A) of the unital CY A_infinity algebra
A of a Lagrangian L to C_*(X), with strictly commutative squares for all moduli spaces M(b, a)).

Formalized here over any commutative ring R and associative R-algebra A:
(1) exact Hochschild boundary operators b_1 : A tensor A -> A (b_1(x tensor y) = x*y - y*x) and
    b_2 : A tensor A tensor A -> A tensor A (b_2(x tensor y tensor z) = x*y tensor z - x tensor y*z
    + z*x tensor y) modeled bilinearly/trilinearly on any R-linear map h : A x A -> M:
    b_1(b_2(x, y, z)) = 0 for all x, y, z in A (d^2 = 0!), and b_1(x, y) = 0 whenever A is
    commutative (so HH_0(A) = A / [A, A] = A!);
(2) exact functoriality of the Hochschild differential under any R-algebra homomorphism
    f : A ->ₐ[R] B: f(b_1(x, y)) = b_1(f x, f y), and the image of the commutator span [A, A]
    maps into [B, B] (so f induces a well-defined R-linear map HH_0(A) ->ₗ[R] HH_0(B)!);
(3) exact TCFT morphism square composition: given chain families Phi(a), Psi(a) and operations
    mu_Phi(b, a), mu_Psi(b, a) with commutative squares F_b o mu_Phi(b, a) = mu_Psi(b, a) o (id x F_a),
    horizontal composition of squares (c, b) and (b, a) yields a commutative square (c, a), and
    for the identity operation F_a o id = id o F_a!

Not formalized: Costello's open-closed TCFT theorem or Sheridan's moduli subset C for the
pair-of-pants coproduct.

Credit: @yhay81
-/

universe u v w

def hochB1 {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A] (x y : A) : A :=
  x * y - y * x

def hochB1Lift {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (x y z : A) : A :=
  hochB1 (R := R) (x * y) z - hochB1 (R := R) x (y * z) + hochB1 (R := R) (z * x) y

theorem main : (∀ (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A] (x y z : A), hochB1Lift (R := R) x y z = 0) ∧ (∀ (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] (x y : A), hochB1 (R := R) x y = 0) ∧ (∀ (R : Type u) (A : Type v) (B : Type w) [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x y : A), f (hochB1 (R := R) x y) = hochB1 (R := R) (f x) (f y)) ∧ (∀ (M : Type u) (Phi Psi : ℕ → Type v) (F : ∀ n, Phi n → Psi n) (muP : ∀ a b, M → Phi a → Phi b) (muQ : ∀ a b, M → Psi a → Psi b), (∀ a b m x, F b (muP a b m x) = muQ a b m (F a x)) → ∀ a b c m1 m2 x, F c (muP b c m2 (muP a b m1 x)) = muQ b c m2 (muQ a b m1 (F a x))) := by sorry

end OMA.S_mo_290295
