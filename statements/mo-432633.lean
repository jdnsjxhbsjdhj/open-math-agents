import Mathlib

/-!
# The deformation tower of an augmented algebra is the Taylor tower of the identity functor

Source: https://mathoverflow.net/questions/432633
Credit: @Kay0k1

The post asks how Goodwillie calculus and deformation theory are related, and if one is a special case of the other.
main proves a precise relation for augmented commutative algebras, on the level of ordinary algebra: the tower of deformation theory,
that is A/I^2, A/I^3, ... for the augmentation ideal I of A, is the tower of universal polynomial approximations of the identity functor,
evaluated at A.  In this sense the deformation tower of an object is a special case of the Taylor tower of a functor.

Conventions.  k is a commutative ring.  The identity functor is the functor which maps an augmented algebra A to its augmentation
ideal I(A), as a k-module.  A quotient functor of it is given by a natural submodule N(A) of I(A), and the functor is I(A)/N(A).
As in the calculus of Goodwillie in abelian settings, a functor F has degree ≤ n if its cross effect of order n + 1 vanishes.
That is: for all coproducts C of n + 1 objects A_j, an element of F(C) is 0 if all n + 1 endomorphisms p_j of C map it to 0,
where p_j kills A_j and is the identity on the other factors.
1. For every n, the ideals I(A)^(n + 1) form a natural submodule, and I(A)/N(A) has degree ≤ n if and only if N(A) contains I(A)^(n + 1)
   for all A.  So A ↦ I(A)/I(A)^(n + 1) is the largest quotient of the identity functor of degree ≤ n.
2. Each step of this tower is a square-zero extension: the kernel K of A/I^(n + 2) → A/I^(n + 1) satisfies K^2 = 0.  Moreover K is
   killed by the image of I, so it is a module over k, which is the linear data of the layer.
-/

namespace OMA.S_mo_432633

/-- An augmented commutative algebra. -/
structure AugAlg (k : Type) [CommRing k] where
  carrier : Type
  ring : CommRing carrier
  algebra : Algebra k carrier
  aug : carrier →ₐ[k] k

instance {k : Type} [CommRing k] (A : AugAlg k) : CommRing A.carrier := A.ring

instance {k : Type} [CommRing k] (A : AugAlg k) : Algebra k A.carrier := A.algebra

variable {k : Type} [CommRing k]

/-- Homomorphisms of augmented algebras. -/
def AugHom (A B : AugAlg k) : Type := {f : A.carrier →ₐ[k] B.carrier // ∀ x, B.aug (f x) = A.aug x}

/-- The augmentation ideal. -/
def augIdeal (A : AugAlg k) : Ideal A.carrier := RingHom.ker A.aug

/-- A natural submodule of the augmentation ideal. -/
def IsNaturalSub (N : ∀ A : AugAlg k, Submodule k A.carrier) : Prop :=
  (∀ A, N A ≤ (augIdeal A).restrictScalars k) ∧ ∀ (A B : AugAlg k) (f : AugHom A B), ∀ x ∈ N A, f.1 x ∈ N B

/-- C is the coproduct of the augmented algebras A j. -/
def IsCoproduct {r : ℕ} (A : Fin r → AugAlg k) (C : AugAlg k) (ι : ∀ j, AugHom (A j) C) : Prop :=
  ∀ (D : AugAlg k) (f : ∀ j, AugHom (A j) D), ∃! g : AugHom C D, ∀ j x, g.1 ((ι j).1 x) = (f j).1 x

/-- The functor A ↦ I(A)/N(A) has degree ≤ n: its cross effect of order n + 1 vanishes. -/
def DegreeLE (n : ℕ) (N : ∀ A : AugAlg k, Submodule k A.carrier) : Prop :=
  ∀ (A : Fin (n + 1) → AugAlg k) (C : AugAlg k) (ι : ∀ j, AugHom (A j) C), IsCoproduct A C ι →
    ∀ p : Fin (n + 1) → AugHom C C,
      (∀ j x, (p j).1 ((ι j).1 x) = algebraMap k C.carrier ((A j).aug x)) →
      (∀ j l x, l ≠ j → (p j).1 ((ι l).1 x) = (ι l).1 x) →
      ∀ x ∈ augIdeal C, (∀ j, (p j).1 x ∈ N C) → x ∈ N C

theorem main :
    ∀ (k : Type) [CommRing k] (n : ℕ),
      IsNaturalSub (fun A : AugAlg k => (augIdeal A ^ (n + 1)).restrictScalars k) ∧
      (∀ N : ∀ A : AugAlg k, Submodule k A.carrier, IsNaturalSub N →
        (DegreeLE n N ↔ ∀ A, (augIdeal A ^ (n + 1)).restrictScalars k ≤ N A)) ∧
      (∀ A : AugAlg k,
        RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) :
          augIdeal A ^ (n + 2) ≤ augIdeal A ^ (n + 1))) ^ 2 = ⊥ ∧
        (augIdeal A).map (Ideal.Quotient.mk (augIdeal A ^ (n + 2))) *
          RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)) :
            augIdeal A ^ (n + 2) ≤ augIdeal A ^ (n + 1))) = ⊥) := by
  sorry

end OMA.S_mo_432633
