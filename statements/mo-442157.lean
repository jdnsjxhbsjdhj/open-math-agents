import Mathlib

/-!
# Representations of foliations: the Bott representation and rank-one representations

Source: https://mathoverflow.net/questions/442157

The question asks whether there is a representation theory of foliations, a foliation being an
involutive subbundle of the tangent bundle viewed as a Lie algebroid. We work with the algebra R
of functions: a foliation is an R-submodule of the vector fields (derivations of R) closed under
the Lie bracket. For a smooth manifold take R to be the smooth functions and the submodule of
sections of the subbundle. A representation is a flat partial connection along the leaves.

The theorem has two parts. First, every foliation has a canonical representation on its normal
module, given by the bracket (the Bott representation); it is the only one with that formula, and
its flat sections are the classes of the vector fields preserving the foliation. It is attached
to the foliation itself, with no auxiliary choice. Second, representations on the trivial line bundle correspond to closed leafwise one-forms, and two of them are isomorphic
exactly when the forms differ by the leafwise logarithmic derivative of an invertible function.
-/

namespace OMA.S_mo_442157

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

/-- A foliation: a submodule of vector fields closed under the Lie bracket. -/
structure Foliation (k R : Type) [CommRing k] [CommRing R] [Algebra k R] where
  dist : Submodule R (Derivation k R R)
  involutive : ∀ X ∈ dist, ∀ Y ∈ dist, ⁅X, Y⁆ ∈ dist

/-- The bracket of two leafwise vector fields. -/
def Foliation.br (F : Foliation k R) (X Y : F.dist) : F.dist :=
  ⟨⁅X.1, Y.1⁆, F.involutive X.1 X.2 Y.1 Y.2⟩

/-- A representation of a foliation on a module: a flat partial connection along the leaves. -/
structure Rep (F : Foliation k R) (M : Type) [AddCommGroup M] [Module R M] where
  nabla : F.dist → M → M
  add_left : ∀ X Y m, nabla (X + Y) m = nabla X m + nabla Y m
  smul_left : ∀ (f : R) X m, nabla (f • X) m = f • nabla X m
  add_right : ∀ X m n, nabla X (m + n) = nabla X m + nabla X n
  leibniz : ∀ X (f : R) m, nabla X (f • m) = f • nabla X m + (X.1 f) • m
  flat : ∀ X Y m, nabla (F.br X Y) m = nabla X (nabla Y m) - nabla Y (nabla X m)

/-- Isomorphism of representations. -/
def Rep.Isomorphic {F : Foliation k R} {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (ρ : Rep F M) (τ : Rep F N) : Prop :=
  ∃ φ : M ≃ₗ[R] N, ∀ X m, φ (ρ.nabla X m) = τ.nabla X (φ m)

/-- Leafwise one-forms with vanishing leafwise exterior derivative. -/
def IsClosedForm (F : Foliation k R) (ω : F.dist →ₗ[R] R) : Prop :=
  ∀ X Y : F.dist, X.1 (ω Y) - Y.1 (ω X) - ω (F.br X Y) = 0

theorem main :
    ∀ (k R : Type) [CommRing k] [CommRing R] [Algebra k R] (F : Foliation k R),
      (∃ β : Rep F (Derivation k R R ⧸ F.dist),
        (∀ X (Y : Derivation k R R),
          β.nabla X (Submodule.Quotient.mk Y) = Submodule.Quotient.mk ⁅X.1, Y⁆) ∧
        (∀ τ : Rep F (Derivation k R R ⧸ F.dist),
          (∀ X (Y : Derivation k R R),
            τ.nabla X (Submodule.Quotient.mk Y) = Submodule.Quotient.mk ⁅X.1, Y⁆) → τ = β) ∧
        (∀ Y : Derivation k R R,
          (∀ X, β.nabla X (Submodule.Quotient.mk Y) = 0) ↔ ∀ X ∈ F.dist, ⁅X, Y⁆ ∈ F.dist)) ∧
      (∃ Φ : Rep F R ≃ {ω : F.dist →ₗ[R] R // IsClosedForm F ω},
        (∀ ρ X f, ρ.nabla X f = X.1 f + (Φ ρ).1 X * f) ∧
        (∀ ρ τ : Rep F R, ρ.Isomorphic τ ↔
          ∃ u : Rˣ, ∀ X, (Φ ρ).1 X - (Φ τ).1 X = (↑u⁻¹ : R) * X.1 (u : R))) := by
  sorry

end OMA.S_mo_442157
