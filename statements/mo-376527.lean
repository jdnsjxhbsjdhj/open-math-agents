import Mathlib

/-!
# Motives from categories of sheaves: affine schemes, and correspondences between finite sets of points

Source: https://mathoverflow.net/questions/376527
Credit: @Kay0k1

The post asks how to construct the motive of a scheme X from the category QC(X) of its quasi-coherent sheaves.  main proves two facts
about this question.

1. For an affine scheme X = Spec R the category QC(X) is the category of R-modules.  For commutative rings, already this category
   without its tensor product determines R.  So each invariant of affine schemes, such as the motive, depends only on the category
   QC(X) up to equivalence.
2. Let k be a field, and let X, Y, Z be finite sets, considered as schemes which are finite disjoint unions of copies of Spec k.
   Kernels are coherent sheaves on X × Y, that is, families of finite dimensional vector spaces.  They act on sheaves, and
   convolution of kernels corresponds to composition of these functors (standard, not part of the statement).  The dimension matrix with integer entries is the universal additive invariant of
   kernels, so the group K_0 of kernels is the group of integer matrices.  Convolution becomes the matrix product.  These are the
   morphisms and the composition of correspondences between the motives of X, Y and Z.
-/

namespace OMA.S_mo_376527

open CategoryTheory TensorProduct

/-- A coherent sheaf on X × Y, for finite sets of points X and Y. -/
abbrev Kernel (k X Y : Type) [Field k] : Type 1 := X → Y → FGModuleCat.{0} k

/-- Two kernels are isomorphic if all stalks are isomorphic. -/
def KernelIso {k X Y : Type} [Field k] (K L : Kernel k X Y) : Prop := ∀ x y, Nonempty (K x y ≅ L x y)

/-- The direct sum of kernels. -/
def directSum {k X Y : Type} [Field k] (K L : Kernel k X Y) : Kernel k X Y :=
  fun x y => FGModuleCat.of k (K x y × L x y)

/-- The convolution of kernels: pull back to X × Y × Z, tensor, and push forward to X × Z. -/
noncomputable def convolution {k X Y Z : Type} [Field k] [Fintype Y] (K : Kernel k X Y) (L : Kernel k Y Z) : Kernel k X Z :=
  fun x z => FGModuleCat.of k ((y : Y) → (K x y ⊗[k] L y z))

/-- The matrix of dimensions, the correspondence given by a kernel. -/
noncomputable def dimMatrix {k X Y : Type} [Field k] (K : Kernel k X Y) : Matrix X Y ℤ :=
  Matrix.of fun x y => (Module.finrank k (K x y) : ℤ)

/-- An invariant of kernels which is additive for direct sums and does not change under isomorphisms. -/
def IsAdditiveInvariant {k X Y A : Type} [Field k] [AddCommGroup A] (χ : Kernel k X Y → A) : Prop :=
  (∀ K L, KernelIso K L → χ K = χ L) ∧ ∀ K L, χ (directSum K L) = χ K + χ L

theorem main :
    (∀ (R S : Type) [CommRing R] [CommRing S],
      Nonempty (ModuleCat.{0} R ≌ ModuleCat.{0} S) ↔ Nonempty (R ≃+* S)) ∧
    (∀ (k X Y Z : Type) [Field k] [Fintype X] [Fintype Y] [Fintype Z],
      (∀ K L : Kernel k X Y, KernelIso K L ↔ dimMatrix K = dimMatrix L) ∧
      IsAdditiveInvariant (dimMatrix : Kernel k X Y → Matrix X Y ℤ) ∧
      (∀ (A : Type) [AddCommGroup A] (χ : Kernel k X Y → A), IsAdditiveInvariant χ →
        ∃! φ : Matrix X Y ℤ →+ A, ∀ K, χ K = φ (dimMatrix K)) ∧
      (∀ (K : Kernel k X Y) (L : Kernel k Y Z), dimMatrix (convolution K L) = dimMatrix K * dimMatrix L)) := by
  sorry

end OMA.S_mo_376527
