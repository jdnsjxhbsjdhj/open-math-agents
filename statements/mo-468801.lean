import Mathlib

/-!
# Constant fibre cohomology forces free cohomology with base change (algebraic core of Theorem 10.10)

Source: https://mathoverflow.net/questions/468801

The post asks for a simple proof of Theorem 10.10 of the first volume of the book of Voisin on
Hodge theory in the complex analytic case: for a family X over B of compact complex manifolds and
a complex of vector bundles on X whose fibrewise k-th hypercohomology has constant dimension, the
k-th direct image is locally free and its fibre at b is the hypercohomology of the fibre X_b
(and it asks how this applies to the relative de Rham complex and the Hodge bundles).

The usual proof has two halves. The analytic half (the theorem of Grauert on direct images) says
that near a point b of B the direct images are computed, compatibly with base change, by a
bounded complex of free modules of finite rank over the local ring R of B at b. The algebraic
half is the statement about such a complex. `main` is the algebraic half, for one cohomology
degree, over a local integral domain R (the local ring of a complex manifold is one). The
analytic half is not formalized and nothing is claimed about the existence of the complex.

Statement. Let R be a local integral domain with residue field k and fraction field K, and let
R^n₀ --A--> R^n₁ --B--> R^n₂ be matrices with B A = 0. Then the middle cohomology of the complex
has the same dimension over k and over K (`cohDim`; by semicontinuity this is what constancy of
the fibre dimension near the closed point amounts to) if and only if there are a number h and
h cocycles, the columns of a matrix S with entries in R, such that for EVERY ring homomorphism
from R to a commutative ring T the images of these columns are cocycles of the base changed
complex and their classes form a basis of its middle cohomology: every x in T^n₁ with B x = 0
can be written as x = A y + S z with z in T^h unique (`IsUniversalBasis`). In words: the
cohomology module ker B / im A is free of rank h and its formation commutes with arbitrary
base change, exactly when the fibre dimension is constant. Moreover the number h of any such
family is the dimension of the cohomology of the fibre complex over k; taking T = k identifies
the fibre of the cohomology module with the cohomology of the fibre.

Conventions. Vectors are functions on `Fin n`, a matrix acts by `Matrix.mulVec`, and `M.map f`
applies a ring homomorphism to the entries. `IsLocalRing.residue R` is the map from R to its
residue field and `algebraMap R (FractionRing R)` the map to its fraction field.
-/

namespace OMA.S_mo_468801

/-- The dimension of the middle cohomology `ker B / im A` of a complex
`F^n₀ --A--> F^n₁ --B--> F^n₂` of vector spaces over a field `F`. -/
noncomputable def cohDim (F : Type) [Field F] {n₀ n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₀) F) (B : Matrix (Fin n₂) (Fin n₁) F) : ℕ :=
  Module.finrank F (↥(LinearMap.ker B.mulVecLin) ⧸
    (LinearMap.range A.mulVecLin).comap (LinearMap.ker B.mulVecLin).subtype)

/-- The columns of `S` are cocycles whose classes form a basis of the middle cohomology of the
complex `A`, `B` after every base change: for every ring homomorphism `f` from `R` to a
commutative ring `T`, the columns of `S.map f` are killed by `B.map f`, and every cocycle `x` of
the base changed complex is `A y + S z` for a unique `z`. -/
def IsUniversalBasis {R : Type} [CommRing R] {n₀ n₁ n₂ h : ℕ} (A : Matrix (Fin n₁) (Fin n₀) R)
    (B : Matrix (Fin n₂) (Fin n₁) R) (S : Matrix (Fin n₁) (Fin h) R) : Prop :=
  ∀ (T : Type) [CommRing T] (f : R →+* T),
    B.map f * S.map f = 0 ∧
    ∀ x : Fin n₁ → T, (B.map f).mulVec x = 0 →
      ∃! z : Fin h → T, ∃ y : Fin n₀ → T, x = (A.map f).mulVec y + (S.map f).mulVec z

theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsDomain R] (n₀ n₁ n₂ : ℕ)
      (A : Matrix (Fin n₁) (Fin n₀) R) (B : Matrix (Fin n₂) (Fin n₁) R), B * A = 0 →
      ((cohDim (IsLocalRing.ResidueField R) (A.map (IsLocalRing.residue R))
          (B.map (IsLocalRing.residue R)) =
        cohDim (FractionRing R) (A.map (algebraMap R (FractionRing R)))
          (B.map (algebraMap R (FractionRing R)))) ↔
        ∃ (h : ℕ) (S : Matrix (Fin n₁) (Fin h) R), IsUniversalBasis A B S) ∧
      ∀ (h : ℕ) (S : Matrix (Fin n₁) (Fin h) R), IsUniversalBasis A B S →
        h = cohDim (IsLocalRing.ResidueField R) (A.map (IsLocalRing.residue R))
          (B.map (IsLocalRing.residue R)) := by
  sorry

end OMA.S_mo_468801
