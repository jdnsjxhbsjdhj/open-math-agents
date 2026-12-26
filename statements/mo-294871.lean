import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Representation dimension of Aus(K[x]/(x^n))

Source: https://mathoverflow.net/questions/294871

Let `K` be a field and `n` a positive integer. The truncated polynomial algebra `R_n = K[X]/(X^n)`
is representation-finite with a complete set of pairwise non-isomorphic indecomposable
finite-dimensional modules given by `K[X]/(X^i)` for `1 ≤ i ≤ n`, and its Auslander algebra is
`A_n = End_{R_n}(⨁_{i=1}^n K[X]/(X^i))^op`. For `n = 2, 3`, `A_n` is representation-finite and has
representation dimension `2`; for `n ≥ 4`, `A_n` is representation-infinite of global dimension
`2`, so Auslander's representation dimension `rep.dim(A_n)` is either `3` or `4`. This file states
that `rep.dim(A_n) = 3` for every field `K` and every `n ≥ 4`.
-/

namespace OMA.S_mo_294871

open CategoryTheory Polynomial

universe u

/-- The truncated polynomial algebra `R_n = K[X] / (X^n)`. -/
abbrev TruncPoly (K : Type u) [Field K] (n : ℕ) : Type u :=
  K[X] ⧸ Ideal.span ({X ^ n} : Set K[X])

/-- The indecomposable cyclic `R_n`-module `K[X] / (X^(i + 1))` (for `i < n`), viewed as a quotient
of `R_n` by `(X^(i + 1))`. -/
abbrev IndecTruncMod (K : Type u) [Field K] (n : ℕ) (i : Fin n) : Type u :=
  TruncPoly K n ⧸ (Ideal.span ({X ^ (i.1 + 1)} : Set K[X])).map
    (Ideal.Quotient.mk (Ideal.span ({X ^ n} : Set K[X])))

/-- The direct sum `⨁_{i=1}^n K[X] / (X^i)` of a complete set of pairwise non-isomorphic
indecomposable finite-dimensional `K[X] / (X^n)`-modules. -/
abbrev AuslanderGen (K : Type u) [Field K] (n : ℕ) : Type u :=
  ∀ i : Fin n, IndecTruncMod K n i

/-- The Auslander algebra `A_n = End_{K[X]/(X^n)}(⨁_{i=1}^n K[X]/(X^i))^op` of `K[X] / (X^n)`. -/
def AuslanderAlgebra (K : Type u) [Field K] (n : ℕ) : Type u :=
  (Module.End (TruncPoly K n) (AuslanderGen K n))ᵐᵒᵖ

noncomputable instance instRingAuslanderAlgebra (K : Type u) [Field K] (n : ℕ) :
    Ring (AuslanderAlgebra K n) :=
  inferInstanceAs (Ring (Module.End (TruncPoly K n) (AuslanderGen K n))ᵐᵒᵖ)

noncomputable instance instAlgebraAuslanderAlgebra (K : Type u) [Field K] (n : ℕ) :
    Algebra K (AuslanderAlgebra K n) :=
  inferInstanceAs (Algebra K (Module.End (TruncPoly K n) (AuslanderGen K n))ᵐᵒᵖ)

/-- A left `A`-module `M` over a finite-dimensional `K`-algebra `A` is a finite-dimensional
generator-cogenerator for `mod A` if `M` is finite-dimensional over `K` and every
finite-dimensional left `A`-module is both a quotient of and embeds into a finite direct sum of
copies of `M` (equivalently, both `A` and `D(A) = Hom_K(A, K)` belong to `add(M)`). -/
def IsGeneratorCogenerator (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A]
    (M : Type u) [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] : Prop :=
  Module.Finite K M ∧
    ∀ (X : Type u) [AddCommGroup X] [Module K X] [Module A X] [IsScalarTower K A X],
      Module.Finite K X →
        (∃ (k : ℕ) (π : (Fin k → M) →ₗ[A] X), Function.Surjective π) ∧
        (∃ (k : ℕ) (ι : X →ₗ[A] Fin k → M), Function.Injective ι)

/-- The left global dimension of a ring `Λ` (valued in `ℕ∞`): the infimum of all `m : ℕ` such that
every left `Λ`-module has projective dimension at most `m` (and `⊤` if no such `m` exists). -/
noncomputable def globalDim (Λ : Type u) [Ring Λ] : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ m : ℕ, d = m ∧
    ∀ X : ModuleCat.{u} Λ, HasProjectiveDimensionLE X m}

/-- Auslander's representation dimension of a non-semisimple finite-dimensional `K`-algebra `A`:
the infimum of `gl.dim(End_A(M)^op)` over all finite-dimensional generator-cogenerators `M` for
`mod A`. -/
noncomputable def repDim (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (_ : Module A M)
    (_ : IsScalarTower K A M),
    IsGeneratorCogenerator K A M ∧ d = globalDim (Module.End A M)ᵐᵒᵖ}

/-- For every field `K` and every `n ≥ 4`, the representation dimension of the Auslander algebra
`Aus(K[X] / (X^n))` is `3`. -/
theorem main :
    ∀ (K : Type u) [Field K] (n : ℕ), 4 ≤ n → repDim K (AuslanderAlgebra K n) = 3 := by
  sorry

end OMA.S_mo_294871
