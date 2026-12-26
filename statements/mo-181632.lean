import Mathlib

/-!
# Invariant functionals on Hopf algebras: uniqueness, existence for group algebras, failure in general

Source: https://mathoverflow.net/questions/181632

The post asks whether the existence of the analogue of the Haar measure on a locally compact quantum
group has been derived from the other axioms, or is still an axiom. The theorem below treats the purely
algebraic version of the question: a Hopf algebra `H` over a field `k` plays the role of the algebra of
functions on the quantum group, and an invariant linear functional plays the role of the Haar measure.
-/

namespace OMA.S_mo_181632

open scoped TensorProduct

universe u

variable {k : Type u} [Field k] {H : Type u} [Ring H] [HopfAlgebra k H]

/-- Left invariance: `(id ⊗ φ)(Δ a) = φ(a) 1` for all `a`. -/
def LeftInvariant (φ : H →ₗ[k] k) : Prop :=
  ∀ a : H, TensorProduct.rid k H (φ.lTensor H (Coalgebra.comul (R := k) a)) = φ a • (1 : H)

/-- Right invariance: `(φ ⊗ id)(Δ a) = φ(a) 1` for all `a`. -/
def RightInvariant (φ : H →ₗ[k] k) : Prop :=
  ∀ a : H, TensorProduct.lid k H (φ.rTensor H (Coalgebra.comul (R := k) a)) = φ a • (1 : H)

/-- `x` is primitive: `Δ x = x ⊗ 1 + 1 ⊗ x`. -/
def Primitive (k : Type u) [Field k] {H : Type u} [Ring H] [HopfAlgebra k H] (x : H) : Prop :=
  Coalgebra.comul (R := k) x = x ⊗ₜ[k] (1 : H) + (1 : H) ⊗ₜ[k] x

theorem main :
    ∀ (k : Type u) [Field k],
      -- uniqueness: a normalized right (left) invariant functional determines all left (right)
      -- invariant functionals
      (∀ (H : Type u) [Ring H] [HopfAlgebra k H] (h φ : H →ₗ[k] k), h 1 = 1 →
        (RightInvariant h → LeftInvariant φ → φ = φ 1 • h) ∧
        (LeftInvariant h → RightInvariant φ → φ = φ 1 • h)) ∧
      -- existence for every group algebra, the functions on the dual of a discrete group
      (∀ (G : Type u) [Group G], ∃ h : MonoidAlgebra k G →ₗ[k] k,
        LeftInvariant h ∧ RightInvariant h ∧ h 1 = 1) ∧
      -- a nonzero primitive element excludes a normalized invariant functional
      (∀ (H : Type u) [Ring H] [HopfAlgebra k H] (x : H) (φ : H →ₗ[k] k), Primitive k x → x ≠ 0 →
        LeftInvariant φ ∨ RightInvariant φ → φ 1 = 0) ∧
      -- over every field there is a commutative and cocommutative Hopf algebra without a nonzero
      -- invariant functional
      (∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H), Coalgebra.IsCocomm k H ∧
        ∀ φ : H →ₗ[k] k, LeftInvariant φ ∨ RightInvariant φ → φ = 0) := by
  sorry

end OMA.S_mo_181632
