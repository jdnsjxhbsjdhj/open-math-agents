import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Prod

/-!
Source: https://mathoverflow.net/questions/484191
Credit: @Kay0k1

Obstruction to the literal functor on all exact functors, even before imposing
the K-theory condition. For a point and two discrete points the perfect
categories are P and P x P. The two inclusions and direct sum give two
sections of the same retraction, distinguished by first projection (identity
on one, zero on the other). The zero functor factors through the empty
variety, whose function algebra is zero.

We formalize the resulting necessary diagram in the target, allowing arbitrary
complex-linear multiplicative maps, not necessarily unital or star preserving.
In fact we classify all maps from the two-point algebra to the point algebra
and show the two sections cannot be distinguished in both orders by projections.
This uses actual algebras and homomorphisms, not correspondences, Morita
morphisms, or a restriction of source arrows to geometric pullbacks.
-/

namespace OMA.S_mo_484191

def Mult {A B : Type} [Mul A] [Mul B] (f : A → B) : Prop :=
  ∀ x y, f (x * y) = f x * f y

theorem main :
    (∀ f : (ℂ × ℂ) →ₗ[ℂ] ℂ, Mult f →
      (∀ x, f x = 0) ∨ (∀ x, f x = x.1) ∨ (∀ x, f x = x.2)) ∧
    ¬ ∃ (s t : ℂ →ₗ[ℂ] ℂ × ℂ) (r p q : (ℂ × ℂ) →ₗ[ℂ] ℂ),
      Mult r ∧ Mult p ∧ Mult q ∧
      (∀ z, r (s z) = z) ∧ (∀ z, r (t z) = z) ∧
      (∀ z, p (s z) = z) ∧ (∀ z, p (t z) = 0) ∧
      (∀ z, q (s z) = 0) ∧ (∀ z, q (t z) = z) := by
  sorry

end OMA.S_mo_484191
