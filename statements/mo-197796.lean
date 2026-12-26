import Mathlib

/-!
# Harish-Chandra (g, K)-modules and the algebraic smash product R(K) # U(g)

Source: https://mathoverflow.net/questions/197796
Credit: @Kay0k1

Algebraically, the Hecke algebra R(g, K) of a pair (g, K) is built from the smash product
R(K) # U(g) by enforcing compatibility between the K-action and the g-action.

We formalize the exact discrete/algebraic model of this Knapp-Vogan equivalence for any
commutative ring R, group K, and Lie algebra g over R equipped with a left action
sigma : K -> (g ≃ₗ⁅R⁆ g) by Lie algebra automorphisms:
Let A be the quotient of the free R-algebra on K ⊕ g by the group relations on K, the Lie
algebra relations on g, and the Harish-Chandra commutation relation k * X = (sigma k X) * k.
Then for every R-module M, R-algebra homomorphisms A ->ₐ[R] Module.End R M (i.e. left A-module
structures on M) are in exact bijection with compatible (g, K)-module structures on M: pairs
(rho_K, rho_g) where rho_K : K ->* Module.End R M is a group representation, rho_g : g ->ₗ[R]
Module.End R M satisfies rho_g [X, Y] = rho_g X * rho_g Y - rho_g Y * rho_g X, and
rho_K k * rho_g X = rho_g (sigma k X) * rho_K k for all k in K, X in g.

Scope: exact universal property and module bijection for the algebraic smash product of a group K
acting on a Lie algebra g. Does not formalize analytic K-finite distributions on a real semisimple
Lie group, approximate units, the quotient by U(k), or D-modules on the flag variety.
-/

namespace OMA.S_mo_197796

theorem main :
    ∀ (R K g : Type) [CommRing R] [Group K] [LieRing g] [LieAlgebra R g]
      (σ : K → (g ≃ₗ⁅R⁆ g))
      (M : Type) [AddCommGroup M] [Module R M],
      let Gen := Sum K g
      let Free := FreeAlgebra R Gen
      let iK : K → Free := fun k => FreeAlgebra.ι R (Sum.inl k)
      let iG : g → Free := fun X => FreeAlgebra.ι R (Sum.inr X)
      let rel : Free → Free → Prop := fun a b =>
        (a = iK 1 ∧ b = 1) ∨
        (∃ k₁ k₂ : K, a = iK (k₁ * k₂) ∧ b = iK k₁ * iK k₂) ∨
        (∃ X Y : g, a = iG (X + Y) ∧ b = iG X + iG Y) ∨
        (∃ (r : R) (X : g), a = iG (r • X) ∧ b = algebraMap R Free r * iG X) ∨
        (∃ X Y : g, a = iG ⁅X, Y⁆ ∧ b = iG X * iG Y - iG Y * iG X) ∨
        (∃ (k : K) (X : g), a = iK k * iG X ∧ b = iG (σ k X) * iK k)
      let A := RingQuot rel
      let GKMod := { p : (K →* Module.End R M) × (g →ₗ[R] Module.End R M) //
        (∀ X Y : g, p.2 ⁅X, Y⁆ = p.2 X * p.2 Y - p.2 Y * p.2 X) ∧
        (∀ (k : K) (X : g), p.1 k * p.2 X = p.2 (σ k X) * p.1 k) }
      ∃ (Φ : (A →ₐ[R] Module.End R M) ≃ GKMod),
        (∀ (φ : A →ₐ[R] Module.End R M) (k : K),
          (Φ φ).1.1 k = φ (RingQuot.mkAlgHom R rel (iK k))) ∧
        (∀ (φ : A →ₐ[R] Module.End R M) (X : g),
          (Φ φ).1.2 X = φ (RingQuot.mkAlgHom R rel (iG X))) := by
  sorry

end OMA.S_mo_197796
