import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped BigOperators ComplexOrder

namespace OMA.S_sharp_quantum_bell_setting_bound

/-- The Zambrini Cruzeiro–Gisin setting bound `K(X, A) = A^X - X(A - 1)`. -/
def bellK (X A : ℕ) : ℕ :=
  A ^ X - X * (A - 1)

/-- A behavior `p(a, b | x, y)` is finite-dimensional quantum. -/
def IsQuantumBehavior (X A B : ℕ)
    (p : Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ) : Prop :=
  ∃ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
    (N : Fin (bellK X A) → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
    ρ.PosSemidef ∧
    Matrix.trace ρ = 1 ∧
    (∀ x a, (M x a).PosSemidef) ∧
    (∀ x, ∑ a : Fin A, M x a = 1) ∧
    (∀ y b, (N y b).PosSemidef) ∧
    (∀ y, ∑ b : Fin B, N y b = 1) ∧
    ∀ x y a b,
      (p x y a b : ℂ) = Matrix.trace (ρ * Matrix.kroneckerMap (· * ·) (M x a) (N y b))

/-- A behavior's restriction to Bob's settings in `S ⊆ [K]` admits a local hidden-variable model. -/
def IsLocalOn (X A B : ℕ) (S : Finset (Fin (bellK X A)))
    (p : Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ) : Prop :=
  ∃ w : (Fin X → Fin A) → (S → Fin B) → ℝ,
    (∀ f g, 0 ≤ w f g) ∧
    (∑ f : Fin X → Fin A, ∑ g : S → Fin B, w f g = 1) ∧
    ∀ x (y : S) a b,
      p x y.1 a b =
        ∑ f : Fin X → Fin A, ∑ g : S → Fin B,
          if f x = a ∧ g y = b then w f g else 0

/-- Open question (Zambrini Cruzeiro–Gisin 2026): for all `X, A, B ≥ 2`, does there exist a
finite-dimensional quantum behavior that is nonlocal on all `K` of Bob's settings yet becomes
local whenever any single Bob setting `y₀` is removed? -/
theorem main :
    ∀ X A B : ℕ, 2 ≤ X → 2 ≤ A → 2 ≤ B →
      ∃ p : Fin X → Fin (bellK X A) → Fin A → Fin B → ℝ,
        IsQuantumBehavior X A B p ∧
        ¬ IsLocalOn X A B Finset.univ p ∧
        ∀ y₀ : Fin (bellK X A), IsLocalOn X A B (Finset.univ.erase y₀) p := by
  sorry

end OMA.S_sharp_quantum_bell_setting_bound
