import Mathlib

/-!
# Isogeny Equivalence Relation and Prime-to-Degree Torsion Injectivity

Source: https://mathoverflow.net/questions/284040 (question body on isogeny
factors of Jacobians in positive characteristic).

Define two additive abelian groups `A, B` to be **isogenous** if there exist
homomorphisms `f : A →+ B`, `g : B →+ A`, and an integer `n ≥ 1` such that
`g (f a) = n • a` for all `a : A` and `f (g b) = n • b` for all `b : B`
(mirroring the dual isogeny formula `φ̂ ∘ φ = [n]`). Then:
1. Isogeny is reflexive, symmetric, and transitive.
2. If `(f, g, n)` is an isogeny and `Nat.Coprime n m`, then `f` is injective
   on `m`-torsion: `∀ a : A, m • a = 0 → f a = 0 → a = 0`.

What is not formalized: showing that an isotrivial isogeny factor of a Jacobian
`J_C` forces a factor isogenous to an isotrivial Jacobian.

Credit: @yhay81
-/

namespace OMA.S_mo_284040

theorem main : let Isog : ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B], Prop := fun A B _ _ ↦ ∃ (f : A →+ B) (g : B →+ A) (n : ℕ), 1 ≤ n ∧ (∀ a : A, g (f a) = n • a) ∧ (∀ b : B, f (g b) = n • b); (∀ (A : Type) [AddCommGroup A], Isog A A) ∧ (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B], Isog A B → Isog B A) ∧ (∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C], Isog A B → Isog B C → Isog A C) ∧ (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (g : B →+ A) (n m : ℕ), (∀ a : A, g (f a) = n • a) → Nat.Coprime n m → ∀ a : A, m • a = 0 → f a = 0 → a = 0) := by sorry

end OMA.S_mo_284040
