import Mathlib

namespace OMA.S_mo_515604

/-!
Augmentations of coconnective E_infinity-algebras (MathOverflow 515604).

The post asks whether a coconnective E_infinity-algebra A over a commutative
ring k with pi_0(A) = k admits at most one augmentation A -> k up to homotopy,
contrasting with the connective case and noting a free-algebra counterexample.

We formalize three algebraic models of this phenomenon over a commutative ring k:
1. Connective truncation uniqueness: if pi : A ->ₐ[k] Q is a surjective
   k-algebra map (modeling A -> pi_0(A)), then precomposition with pi is
   injective on k-algebra homomorphisms Q ->ₐ[k] B. In particular, at most one
   augmentation A ->ₐ[k] k factors through pi.
2. Free commutative algebra counterexample: augmentations of the free
   commutative k-algebra MvPolynomial sigma k are in canonical bijection with
   functions sigma -> k (via AlgHom.equiv). Whenever sigma is nonempty and k is
   nontrivial, there exist at least two distinct augmentations (evaluating
   generators at 0 vs 1).
3. Square-zero extension (DualNumber k) dichotomy: over a reduced commutative
   ring k, DualNumber k admits a unique k-algebra augmentation (sending eps to
   0); if k has a nonzero nilpotent element t with t^2 = 0, then DualNumber k
   admits at least two distinct augmentations (sending eps to 0 vs t).

Scope caveat: this formalizes the classical commutative-algebraic core
(truncation uniqueness, free-algebra moduli, and square-zero extensions) rather
than derived E_infinity-algebras, CDGAs, or higher homotopy spaces of
augmentations.
-/

theorem main :
    (∀ (k A Q B : Type) [CommRing k] [CommRing A] [Algebra k A]
      [CommRing Q] [Algebra k Q] [CommRing B] [Algebra k B]
      (π : A →ₐ[k] Q), Function.Surjective π →
      ∀ (f g : Q →ₐ[k] B), f.comp π = g.comp π → f = g) ∧
    (∀ (k σ : Type) [CommRing k] [Nontrivial k] [Nonempty σ],
      Nonempty ((MvPolynomial σ k →ₐ[k] k) ≃ (σ → k)) ∧
      ∃ (ε₀ ε₁ : MvPolynomial σ k →ₐ[k] k), ε₀ ≠ ε₁) ∧
    (∀ (k : Type) [CommRing k] [IsReduced k],
      ∀ (ε : DualNumber k →ₐ[k] k), ε = TrivSqZeroExt.fstHom k k k) ∧
    (∀ (k : Type) [CommRing k] (t : k), t ≠ 0 → t * t = 0 →
      ∃ (ε₁ ε₂ : DualNumber k →ₐ[k] k), ε₁ ≠ ε₂) := by
  sorry

end OMA.S_mo_515604
