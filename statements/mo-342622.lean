import Mathlib

/-!
# An endomorphism whose fixed functions are the first integrals of a foliation in characteristic p

Source: https://mathoverflow.net/questions/342622

The post takes a variety X over the integers with a foliation F, reduces modulo p, and wants a morphism
phi_p from X_p to X_p (built from Frobenius maps) such that a function x on an affine open set is a solution of
D x = 0 for all derivations D in F exactly when phi_p fixes x. The question is whether phi_p lifts to an
automorphism phi of X, so that the solutions become the fixed functions of phi.

`main` states the obstruction, on the coordinate ring of an affine open set. `IsDer D` says that D is additive and
satisfies the Leibniz rule (every derivation is of this kind).
1. In characteristic p every p-th power is a solution of D x = 0.
2. If the ring is reduced, a ring endomorphism that fixes every solution is the identity.
3. Hence, if the fixed functions of a ring endomorphism are exactly the solutions, then D = 0.
4. The same over a ring B with B / p B reduced, for an endomorphism phi of B and its reduction modulo p: if
   phi b = b modulo p exactly when D b = 0 modulo p, then D is zero modulo p.
5. For the affine line over the integers with D the derivative: for no prime p there is an endomorphism phi of the
   polynomial ring whose reduction modulo p fixes exactly the solutions modulo p.
-/

namespace OMA.S_mo_342622

open Polynomial

/-- `D` is additive and satisfies the Leibniz rule. -/
def IsDer {A : Type} [CommRing A] (D : A → A) : Prop :=
  (∀ a b, D (a + b) = D a + D b) ∧ ∀ a b, D (a * b) = a * D b + b * D a

theorem main :
    -- 1. p-th powers are solutions
    (∀ (p : ℕ) (A : Type) [CommRing A] [CharP A p], p.Prime → ∀ D : A → A, IsDer D → ∀ a, D (a ^ p) = 0) ∧
    -- 2. an endomorphism that fixes every solution is the identity
    (∀ (p : ℕ) (A : Type) [CommRing A] [CharP A p] [IsReduced A], p.Prime →
      ∀ (D : A → A) (φ : A →+* A), IsDer D → (∀ a, D a = 0 → φ a = a) → ∀ a, φ a = a) ∧
    -- 3. fixed functions = solutions forces D = 0
    (∀ (p : ℕ) (A : Type) [CommRing A] [CharP A p] [IsReduced A], p.Prime →
      ∀ (D : A → A) (φ : A →+* A), IsDer D → (∀ a, φ a = a ↔ D a = 0) → ∀ a, D a = 0) ∧
    -- 4. the same for an endomorphism of a lift
    (∀ (p : ℕ) (B : Type) [CommRing B], p.Prime → (∀ b : B, (p : B) ∣ b ^ p → (p : B) ∣ b) →
      ∀ (D : B → B) (φ : B →+* B), IsDer D → (∀ b, (p : B) ∣ φ b - b ↔ (p : B) ∣ D b) →
        ∀ b, (p : B) ∣ D b) ∧
    -- 5. the affine line over the integers
    (∀ p : ℕ, p.Prime → ¬ ∃ φ : ℤ[X] →+* ℤ[X],
      ∀ f : ℤ[X], (p : ℤ[X]) ∣ φ f - f ↔ (p : ℤ[X]) ∣ derivative f) := by
  sorry

end OMA.S_mo_342622
