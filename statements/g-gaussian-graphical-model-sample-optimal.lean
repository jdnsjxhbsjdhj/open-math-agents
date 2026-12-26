import Mathlib

namespace OMA.S_g_gaussian_graphical_model_sample_optimal

/-- Quadratic form `xᵀ A x` for a real `n × n` matrix `A`. -/
def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, x a * A a b * x b

/-- A real `n × n` matrix is symmetric positive definite. -/
def IsSPD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ a b : Fin n, A a b = A b a) ∧
  (∀ x : Fin n → ℝ, x ≠ 0 → 0 < quadForm A x)

/-- Population linear-regression squared error `E[(Xᵢ - ∑ⱼ βⱼ Xⱼ)²] = (eᵢ - β)ᵀ S (eᵢ - β)`
for a centered Gaussian graphical model with covariance `S`. -/
def regLoss {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (β : Fin n → ℝ) : ℝ :=
  quadForm S (fun a => (if a = i then (1 : ℝ) else 0) - β a)

/-- Partial correlation `ρᵢₖ = -Θᵢₖ / √(Θᵢᵢ Θₖₖ)` associated with a precision matrix `Θ`. -/
noncomputable def partialCorr {n : ℕ} (Θ : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) : ℝ :=
  -Θ i k / Real.sqrt (Θ i i * Θ k k)

/-- Exact Gaussian KL divergence `D_KL(N(0, I) ‖ N(0, Σₑ(κ))) = -½ log(1 - κ²)`. -/
noncomputable def singleEdgeKL (κ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (1 - κ ^ 2)

/--
Foundational theorems for condition-number-free learning of Gaussian graphical models:
1. Exact Misra–Vuffray–Lokhov neighborhood-regression theorem: for every SPD covariance `Σ` with
   precision `Θ = Σ⁻¹` and every node `i`,
   (a) `Θ i i > 0`, and the population regression loss decomposes orthogonally as
       `regLoss Σ i β = 1 / Θ i i + quadForm Σ (β - β*)` where `β* j = -Θ i j / Θ i i` (`j ≠ i`);
   (b) for every `k ≠ i`, `ρᵢₖ² < 1`, and any regression vector `β` with `β i = 0` and `β k = 0`
       incurs the sharp condition-number-free variance penalty
       `1 / (Θ i i * (1 - ρᵢₖ²)) ≤ regLoss Σ i β`;
   (c) this lower bound is tight: there exists `β♯` with `β♯ i = 0` and `β♯ k = 0` attaining
       `regLoss Σ i β♯ = 1 / (Θ i i * (1 - ρᵢₖ²))`.
2. Canonical single-edge GGM family and information-theoretic divergence identities: for any
   distinct `i ≠ j` and `|κ| < 1`, there exist explicit SPD `Σₑ, Θₑ` with `Σₑ * Θₑ = 1` having
   single off-diagonal precision entry `-κ` at `(i, j)` and `(j, i)`, exact Jeffreys divergence
   `((Θₑ + Σₑ - 2 • 1).trace) / 2 = κ² / (1 - κ²)`, and `0 ≤ singleEdgeKL κ ≤ κ² / (2 * (1 - κ²))`.
-/
theorem main :
    (∀ (n : ℕ) (S Θ : Matrix (Fin n) (Fin n) ℝ),
      IsSPD S → (∀ a b, Θ a b = Θ b a) → S * Θ = 1 →
      ∀ i : Fin n,
        0 < Θ i i ∧
        (let βStar : Fin n → ℝ := fun a => if a = i then 0 else -Θ i a / Θ i i
         ∀ β : Fin n → ℝ, β i = 0 →
           regLoss S i β = 1 / Θ i i + quadForm S (fun a => β a - βStar a)) ∧
        (∀ k : Fin n, k ≠ i →
          (partialCorr Θ i k) ^ 2 < 1 ∧
          (∀ β : Fin n → ℝ, β i = 0 → β k = 0 →
            1 / (Θ i i * (1 - (partialCorr Θ i k) ^ 2)) ≤ regLoss S i β) ∧
          (∃ βSharp : Fin n → ℝ, βSharp i = 0 ∧ βSharp k = 0 ∧
            regLoss S i βSharp = 1 / (Θ i i * (1 - (partialCorr Θ i k) ^ 2))))) ∧
    (∀ (n : ℕ) (i j : Fin n) (κ : ℝ),
      i ≠ j → |κ| < 1 →
      ∃ Se Θe : Matrix (Fin n) (Fin n) ℝ,
        IsSPD Se ∧ IsSPD Θe ∧ Se * Θe = 1 ∧
        (∀ a : Fin n, Θe a a = 1) ∧
        Θe i j = -κ ∧ Θe j i = -κ ∧
        (∀ a b : Fin n, a ≠ b → ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i)) → Θe a b = 0) ∧
        partialCorr Θe i j = κ ∧
        (Θe + Se - (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).trace / 2 = κ ^ 2 / (1 - κ ^ 2) ∧
        0 ≤ singleEdgeKL κ ∧ singleEdgeKL κ ≤ κ ^ 2 / (2 * (1 - κ ^ 2))) := by
  sorry

end OMA.S_g_gaussian_graphical_model_sample_optimal
