import Mathlib

/-!
Source: https://mathoverflow.net/questions/30002
Credit: @Kay0k1

Algebraic H_0 core of Costello's open-closed TCFT theorem (recovering the
closed sector from the open Frobenius / Calabi-Yau algebra):
1. For any symmetric Frobenius algebra (A, tau) over a field k (so tau(ab) =
   tau(ba) and the pairing (a, b) |-> tau(ab) is nondegenerate), the pairing
   descends to a nondegenerate pairing between the center Z(A) and the
   cocenter HH_0(A) = A / [A, A], identifying Z(A) with the linear dual of
   HH_0(A).
2. Explicit open-to-closed recovery for M_n(k) (n >= 1): the center Z(M_n(k))
   consists exactly of scalar matrices k . I, and the matrix trace is a
   nonzero symmetric linear functional vanishing on all commutators [a, b],
   recovering the 1-dimensional closed sector independently of n (Morita
   invariance).
3. Obstruction to unique recovery of numerical invariants without the
   Calabi-Yau trace normalization: on k × k, two distinct nondegenerate
   symmetric traces tau_1(x, y) = x + y and tau_2(x, y) = x + 2y yield
   different closed-state pairing values on the identity element (2 != 3)
   while sharing the exact same underlying associative algebra and center.
-/

namespace OMA.S_mo_30002

def IsSymTrace {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (tau : A →ₗ[k] k) : Prop :=
  ∀ a b : A, tau (a * b) = tau (b * a)

def IsNondegenTrace {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (tau : A →ₗ[k] k) : Prop :=
  ∀ a : A, (∀ b : A, tau (a * b) = 0) → a = 0

def centerSub {k A : Type*} [Field k] [Ring A] [Algebra k A] : Submodule k A where
  carrier := {z : A | ∀ b : A, z * b = b * z}
  add_mem' hx hy b := by rw [add_mul, mul_add, hx b, hy b]
  zero_mem' b := by simp
  smul_mem' c x hx b := by rw [smul_mul_assoc, mul_smul_comm, hx b]

def commSpan {k A : Type*} [Field k] [Ring A] [Algebra k A] : Submodule k A :=
  Submodule.span k {x : A | ∃ a b : A, x = a * b - b * a}

theorem main :
  (∀ {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (tau : A →ₗ[k] k),
    IsSymTrace tau →
    IsNondegenTrace tau →
    ∀ z : A, (∀ c ∈ commSpan (k := k), tau (z * c) = 0) ↔ z ∈ centerSub (k := k)) ∧
  (∀ {k : Type*} [Field k] (n : ℕ) (hn : 0 < n),
    (∀ z : Matrix (Fin n) (Fin n) k,
      z ∈ centerSub (k := k) ↔ ∃ c : k, z = Matrix.scalar (Fin n) c) ∧
    IsSymTrace (Matrix.traceLinearMap (Fin n) k k) ∧
    (∀ c ∈ commSpan (k := k), Matrix.traceLinearMap (Fin n) k k c = 0)) ∧
  (let t₁ : (ℚ × ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun p => p.1 + p.2
        map_add' := fun p q => by simp; ring
        map_smul' := fun c p => by simp; ring };
   let t₂ : (ℚ × ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun p => p.1 + 2 * p.2
        map_add' := fun p q => by simp; ring
        map_smul' := fun c p => by simp; ring };
   IsSymTrace t₁ ∧ IsNondegenTrace t₁ ∧
   IsSymTrace t₂ ∧ IsNondegenTrace t₂ ∧
   t₁ (1, 1) ≠ t₂ (1, 1)) := by
  sorry

end OMA.S_mo_30002
