import Mathlib

/-!
# Strange modules over symmetric algebras

Source: https://mathoverflow.net/questions/279613

Let `A` be a finite-dimensional connected symmetric `k`-algebra, meaning (as clarified by the
author in the MathOverflow comments) a finite-dimensional Frobenius `k`-algebra equipped with a
symmetric associative non-degenerate `k`-bilinear form. For an indecomposable non-projective
finitely generated `A`-module `M`, let `ψ_M := sup {i ≥ 1 | Ext^i_A(M, M) ≠ 0}`.

Question 1 asks whether, in a local symmetric algebra, `ψ_M` can take an arbitrary finite value
`r ≥ 1` (and asks for examples with `ψ_M = r` for every `r ≥ 2`). Note that the separate
follow-up bullet concerning finite fields and algebras with `±1` relations is not part of `main`.

Conventions:
- `IsLocalRing A` captures local (and hence connected, having only trivial idempotents) rings.
- `IsSymmetricAlgebra k A` expresses the existence of a `k`-linear form `lam : A →ₗ[k] k` with
  `lam (a * b) = lam (b * a)` whose induced associative symmetric bilinear form
  `(a, b) ↦ lam (a * b)` is non-degenerate; for finite-dimensional `k`-algebras this is
  equivalent to `A` being a symmetric Frobenius algebra (`A ≃ Hom_k(A, k)` as `A`-bimodules).
- Modules are finitely generated left `A`-modules in `ModuleCat.{0} A`; indecomposability is
  Mathlib's `CategoryTheory.Indecomposable`; projectivity is `CategoryTheory.Projective`;
  `Ext^n_A(M, M)` is `CategoryTheory.Abelian.Ext M M n` with the standard `HasExt` instance,
  where nonvanishing is `Nontrivial` and vanishing is `Subsingleton`.
-/

namespace OMA.S_mo_279613

open CategoryTheory

/-- A finite-dimensional `k`-algebra `A` is symmetric if it carries a symmetric
associative non-degenerate `k`-bilinear form, equivalently a `k`-linear functional
`lam : A →ₗ[k] k` satisfying `lam (a * b) = lam (b * a)` whose induced pairing
`(a, b) ↦ lam (a * b)` is non-degenerate. -/
def IsSymmetricAlgebra (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ lam : A →ₗ[k] k,
    (∀ a b : A, lam (a * b) = lam (b * a)) ∧
    (∀ a : A, (∀ b : A, lam (a * b) = 0) → a = 0)

theorem main :
    ∀ r : ℕ, 1 ≤ r →
      ∃ (k : Type) (_ : Field k) (A : Type) (_ : Ring A) (_ : Algebra k A),
        FiniteDimensional k A ∧
        IsLocalRing A ∧
        IsSymmetricAlgebra k A ∧
        ∃ M : ModuleCat.{0} A,
          Module.Finite A M ∧
          Indecomposable M ∧
          ¬ Projective M ∧
          letI : HasExt.{1} (ModuleCat.{0} A) := HasExt.standard _
          Nontrivial (Abelian.Ext M M r) ∧
          ∀ n : ℕ, r < n → Subsingleton (Abelian.Ext M M n) := by
  sorry

end OMA.S_mo_279613
