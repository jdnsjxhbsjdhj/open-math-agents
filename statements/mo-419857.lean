import Mathlib

/-!
# Commutative Frobenius, special commutative Frobenius, and symmetric self-dual objects

Source: https://mathoverflow.net/questions/419857
Credit: @Kay0k1

The post asks for the names of the algebraic data that classify topological field theories of various types.  Three of its questions are:
is an oriented theory in dimensions 2, 1 the same as a commutative Frobenius algebra or as a special one; do both have an
interpretation as field theories; and which kind of self-dual object is an unoriented theory in dimensions 1, 0.  The theorem treats the algebraic side
over an algebraically closed field `k` with vector spaces as target.

A commutative Frobenius algebra is a commutative algebra `A` with a form `ε` such that `(a, b) ↦ ε (a b)` is nondegenerate.  Let `e` be a basis and `e'` the
dual family, `ε (e_i e'_j) = δ_ij`.  The comultiplication is `a ↦ ∑ a e_i ⊗ e'_i`, the handle element is `∑ e_i e'_i`, and
`Z g = ε (handle ^ g)` is the value of the field theory on the closed oriented surface of genus `g`.  The algebra is special if multiplication
after comultiplication is the identity.

(1) Dual families exist exactly for nondegenerate `ε`.
(2) `ε (a * handle)` is the trace of multiplication by `a`, and `Z 1 = dim A`.
(3) `A` is special if and only if the handle element is `1`, and if and only if `A` is a finite power `k^n` with `ε` the sum of the coordinates.
    Then `Z g = n` for each genus: special algebras are the theories that do not see handles, and they are classified by `n`.
(4) If `A` is reduced, then `A` is `k^n` with `ε` a weighted sum with nonzero weights `θ_i`, and `Z g = ∑ θ_i (θ_i⁻¹)^g`.
(5) A special algebra is reduced, and the dual numbers are a commutative Frobenius algebra that is not reduced.  So not every
    commutative Frobenius algebra is special, and it is not special for any choice of `ε`.
(6) For the unoriented theory in dimension 1 the data are a space `V`, a symmetric pairing `β` and a copairing `c` with the zigzag identity.  Then `V` has finite
    dimension, `c` is symmetric and determined by `β`, and the circle `β (c)` has the value `dim V`.  So the name is
    symmetric self-dual object, that is a space with a nondegenerate symmetric bilinear form.
-/

namespace OMA.S_mo_419857

open TensorProduct Module

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

/-- The form `(a, b) ↦ ε (a b)` is nondegenerate. -/
def Nondeg (ε : A →ₗ[k] k) : Prop := ∀ a, (∀ b, ε (a * b) = 0) → a = 0

/-- `e'` is the dual family of the basis `e` for the form `ε (a b)`. -/
def IsDual (ε : A →ₗ[k] k) {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) : Prop :=
  ∀ i j, ε (e i * e' j) = if i = j then 1 else 0

/-- The handle element. -/
noncomputable def handle {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) : A := ∑ i, e i * e' i

/-- The comultiplication. -/
noncomputable def comul {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) (a : A) : A ⊗[k] A := ∑ i, (a * e i) ⊗ₜ[k] e' i

/-- Multiplication after comultiplication is the identity. -/
def Special {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) : Prop :=
  ∀ a, LinearMap.mul' k A (comul e e' a) = a

/-- The value on the closed oriented surface of genus `g`. -/
noncomputable def Z (ε : A →ₗ[k] k) {n : ℕ} (e : Basis (Fin n) k A) (e' : Fin n → A) (g : ℕ) : k := ε (handle e e' ^ g)

/-- One zigzag identity for a pairing `β` and a copairing `c`. -/
def Zigzag {V : Type} [AddCommGroup V] [Module k V] (β : V →ₗ[k] V →ₗ[k] k) (c : V ⊗[k] V) : Prop :=
  ∀ v, TensorProduct.lid k V ((β v).rTensor V c) = v

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k],
    (∀ (A : Type) [CommRing A] [Algebra k A] (ε : A →ₗ[k] k),
      -- (1)
      (FiniteDimensional k A → (Nondeg ε ↔ ∃ (n : ℕ) (e : Basis (Fin n) k A) (e' : Fin n → A), IsDual ε e e')) ∧
      (∀ (n : ℕ) (e : Basis (Fin n) k A) (e' : Fin n → A), IsDual ε e e' →
        -- (2)
        (∀ a, ε (a * handle e e') = Algebra.trace k A a) ∧ Z ε e e' 1 = n ∧
        -- (3)
        (Special e e' ↔ handle e e' = 1) ∧
        (Special e e' ↔ ∃ φ : A ≃ₐ[k] (Fin n → k), ∀ a, ε a = ∑ i, φ a i) ∧
        (Special e e' → ∀ g, Z ε e e' g = n) ∧
        -- (4)
        (IsReduced A → ∃ (φ : A ≃ₐ[k] (Fin n → k)) (θ : Fin n → k), (∀ i, θ i ≠ 0) ∧ (∀ a, ε a = ∑ i, θ i * φ a i) ∧
          ∀ g, Z ε e e' g = ∑ i, θ i * (θ i)⁻¹ ^ g) ∧
        -- (5)
        (Special e e' → IsReduced A))) ∧
    ((∃ ε : DualNumber k →ₗ[k] k, Nondeg ε) ∧ ¬ IsReduced (DualNumber k)) ∧
    -- (6)
    (∀ (V : Type) [AddCommGroup V] [Module k V] (β : V →ₗ[k] V →ₗ[k] k) (c : V ⊗[k] V),
      (∀ v w, β v w = β w v) → Zigzag β c →
        FiniteDimensional k V ∧ TensorProduct.comm k V V c = c ∧ TensorProduct.lift β c = (finrank k V : k) ∧
          ∀ c', Zigzag β c' → c' = c) := by
  sorry

end OMA.S_mo_419857
