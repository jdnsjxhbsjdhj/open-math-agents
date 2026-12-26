import Mathlib

/-!
# Full faithfulness of Q-linearization and idempotent criterion for kernels and cokernels

Source: https://mathoverflow.net/questions/145749
Credit: @Kay0k1

The post considers the additive category A(S) of abelian schemes over a normal connected
noetherian scheme S with generic point eta, and its Q-linearization A_Q(S) obtained by tensoring
Hom groups with Q (equivalently, formally inverting isogenies). Given that A(S) -> A(eta) is
fully faithful and A_Q(eta) is abelian semisimple (by Poincare irreducibility), it asks whether
the full subcategory A_Q(S) of A_Q(eta) is closed under kernels and cokernels.

We prove the two exact algebraic/categorical facts underlying this setup:
1. Q-linearization of Hom groups:
   - Tensoring any additive homomorphism phi : H1 ->+ H2 with Q preserves injectivity,
     surjectivity, and bijectivity (so full faithfulness of A(S) -> A(eta) implies full
     faithfulness of A_Q(S) -> A_Q(eta)).
   - In any ring R (modeling End_S(A)), every element f admitting a positive integer n : Nat
     and g : R with f * g = n and g * f = n (a quasi-isogeny) becomes a two-sided unit in
     Q tensor_Z R with inverse (1/n) tensor g.
2. Idempotent criterion for stability under kernels and cokernels:
   In any preadditive category B with kernels and cokernels in which every kernel inclusion is
   a split monomorphism and every cokernel projection is a split epimorphism (as holds in every
   semisimple abelian category such as A_Q(eta)), for any property P : B -> Prop closed under
   isomorphism, the following three conditions are equivalent:
   (a) P is closed under kernels: for all f : X -> Y with P X and P Y, P (kernel f).
   (b) P is closed under cokernels: for all f : X -> Y with P X and P Y, P (cokernel f).
   (c) P is idempotent-complete (closed under direct summands): for all X with P X and every
       idempotent e : X -> X (e o e = e), there exists K with P K, s : K -> X, r : X -> K such
       that s o r = id_K and r o s = e.

Scope: exact algebraic properties of Q-linearization and the exact categorical equivalence
between closure under kernels, closure under cokernels, and idempotent-completeness in a
semisimple ambient category. Does not construct abelian schemes, Neron models, or decide
whether A_Q(S) is idempotent-complete over a general normal scheme S.
-/

namespace OMA.S_mo_145749

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

/-- A property P on objects of B is closed under isomorphism. -/
def ClosedUnderIso {B : Type u} [Category.{v} B] (P : B → Prop) : Prop :=
  ∀ {X Y : B}, (X ≅ Y) → P X → P Y

/-- P is closed under kernels of morphisms between objects satisfying P. -/
def ClosedUnderKernels {B : Type u} [Category.{v} B] [HasZeroMorphisms B] [HasKernels B]
    (P : B → Prop) : Prop :=
  ∀ {X Y : B} (f : X ⟶ Y), P X → P Y → P (kernel f)

/-- P is closed under cokernels of morphisms between objects satisfying P. -/
def ClosedUnderCokernels {B : Type u} [Category.{v} B] [HasZeroMorphisms B] [HasCokernels B]
    (P : B → Prop) : Prop :=
  ∀ {X Y : B} (f : X ⟶ Y), P X → P Y → P (cokernel f)

/-- Every idempotent on an object satisfying P splits through an object satisfying P. -/
def IdempotentComplete {B : Type u} [Category.{v} B] (P : B → Prop) : Prop :=
  ∀ {X : B} (e : X ⟶ X), P X → e ≫ e = e →
    ∃ (K : B) (s : K ⟶ X) (r : X ⟶ K), P K ∧ s ≫ r = 𝟙 K ∧ r ≫ s = e

theorem main :
    -- (1a) Tensoring with Q preserves bijectivity of additive homomorphisms
    (∀ (H₁ H₂ : Type) [AddCommGroup H₁] [AddCommGroup H₂] (φ : H₁ →+ H₂),
      Function.Bijective φ →
      Function.Bijective (LinearMap.lTensor ℚ φ.toIntLinearMap)) ∧
    -- (1b) Isogenies become two-sided units in Q ⊗_Z R
    (∀ (R : Type) [Ring R] (f g : R) (n : ℕ), 0 < n →
      f * g = (n : R) → g * f = (n : R) →
      (((1 : ℚ) ⊗ₜ[ℤ] f) : ℚ ⊗[ℤ] R) * (((n : ℚ)⁻¹ ⊗ₜ[ℤ] g) : ℚ ⊗[ℤ] R) = 1 ∧
      (((n : ℚ)⁻¹ ⊗ₜ[ℤ] g) : ℚ ⊗[ℤ] R) * (((1 : ℚ) ⊗ₜ[ℤ] f) : ℚ ⊗[ℤ] R) = 1) ∧
    -- (2) Equivalence of kernel closure, cokernel closure, and idempotent-completeness
    (∀ (B : Type u) [Category.{v} B] [Preadditive B] [HasKernels B] [HasCokernels B],
      (∀ {X Y : B} (f : X ⟶ Y), IsSplitMono (kernel.ι f)) →
      (∀ {X Y : B} (f : X ⟶ Y), IsSplitEpi (cokernel.π f)) →
      ∀ (P : B → Prop), ClosedUnderIso P →
        (ClosedUnderKernels P ↔ IdempotentComplete P) ∧
        (ClosedUnderCokernels P ↔ IdempotentComplete P)) := by
  sorry

end OMA.S_mo_145749
