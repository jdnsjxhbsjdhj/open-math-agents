import Mathlib

/- Cartan decomposition of the Lie algebra so(p, q) for all p, q ∈ ℕ, modeling the tangent space of the symmetric space SO(p, q) / (SO(p) × SO(q)) whose rational cohomology equals H^*(SO(p, q; ℤ); ℚ) (in particular p = 3, q = 19 for the K3 Einstein orbifold moduli space, giving dimension 57). Defining J_{p,q} = diag(I_p, -I_q) and so(p, q) = {X ∈ M_{p+q}(ℝ) | Xᵀ J + J X = 0}, we prove the direct sum decomposition so(p, q) = k ⊕ p under the Cartan involution θ(X) = -Xᵀ, the symmetric-pair Lie bracket inclusions [k, k] ⊆ k, [k, p] ⊆ p, [p, p] ⊆ k, and dim_ℝ p = p * q. -/
namespace OMA.S_mo_332603

/-- The signature `(p, q)` diagonal matrix `diag(1, ..., 1, -1, ..., -1)`. -/
def J (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (-(1 : Matrix (Fin q) (Fin q) ℝ))

/-- The Lie algebra `so(p, q)` as a real submodule of square matrices. -/
def soPQ (p q : ℕ) : Submodule ℝ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) where
  carrier := {X | X.transpose * J p q + J p q * X = 0}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    change (X + Y).transpose * J p q + J p q * (X + Y) = 0
    rw [Matrix.transpose_add, add_mul, mul_add]
    calc
      X.transpose * J p q + Y.transpose * J p q + (J p q * X + J p q * Y)
          = (X.transpose * J p q + J p q * X) + (Y.transpose * J p q + J p q * Y) := by abel
      _ = 0 := by rw [hX, hY, add_zero]
  smul_mem' := by
    intro c X hX
    change (c • X).transpose * J p q + J p q * (c • X) = 0
    rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hX, smul_zero]

/-- Compact part `k = {X ∈ so(p, q) | Xᵀ = -X} ≅ so(p) ⊕ so(q)`. -/
def kSub (p q : ℕ) : Submodule ℝ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) where
  carrier := {X | X ∈ soPQ p q ∧ X.transpose = -X}
  zero_mem' := ⟨(soPQ p q).zero_mem, by simp⟩
  add_mem' := by
    intro X Y ⟨hX, hXt⟩ ⟨hY, hYt⟩
    exact ⟨(soPQ p q).add_mem hX hY, by rw [Matrix.transpose_add, hXt, hYt, neg_add]⟩
  smul_mem' := by
    intro c X ⟨hX, hXt⟩
    exact ⟨(soPQ p q).smul_mem c hX, by rw [Matrix.transpose_smul, hXt, smul_neg]⟩

/-- Noncompact tangent part `p = {X ∈ so(p, q) | Xᵀ = X} ≅ M_{p×q}(ℝ)`. -/
def pSub (p q : ℕ) : Submodule ℝ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) where
  carrier := {X | X ∈ soPQ p q ∧ X.transpose = X}
  zero_mem' := ⟨(soPQ p q).zero_mem, by simp⟩
  add_mem' := by
    intro X Y ⟨hX, hXt⟩ ⟨hY, hYt⟩
    exact ⟨(soPQ p q).add_mem hX hY, by rw [Matrix.transpose_add, hXt, hYt]⟩
  smul_mem' := by
    intro c X ⟨hX, hXt⟩
    exact ⟨(soPQ p q).smul_mem c hX, by rw [Matrix.transpose_smul, hXt]⟩

theorem main : ∀ (p q : ℕ),
    (∀ X ∈ soPQ p q, X.transpose ∈ soPQ p q) ∧
    (kSub p q ⊓ pSub p q = ⊥) ∧
    (kSub p q ⊔ pSub p q = soPQ p q) ∧
    (∀ X ∈ kSub p q, ∀ Y ∈ kSub p q, X * Y - Y * X ∈ kSub p q) ∧
    (∀ X ∈ kSub p q, ∀ Y ∈ pSub p q, X * Y - Y * X ∈ pSub p q) ∧
    (∀ X ∈ pSub p q, ∀ Y ∈ pSub p q, X * Y - Y * X ∈ kSub p q) ∧
    Module.finrank ℝ (pSub p q) = p * q := by
  sorry

end OMA.S_mo_332603
