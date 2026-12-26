import Mathlib

/-!
# Locally conformally symplectic deformation of Gromov non-squeezing (Linear/Affine Conformal Symplectic Non-Squeezing)

Source: https://arxiv.org/abs/2208.09404

We formalize the exact linear and affine conformal symplectic non-squeezing theorem on `ℝ^{2n}`
(modeling locally conformally symplectic maps with conformal factor `c > 0`), together with the
conformal symplectic group/determinant laws and the sharp contrast with volume-preserving maps:
1. **Conformal symplectic duality, determinant, and group laws**: if `Mᵀ Jₙ M = c Jₙ` (`c > 0`),
   then `M Jₙ Mᵀ = c Jₙ`, `(det M)² = c^{2n}`, the product of conformal symplectic matrices with
   factors `c₁, c₂` is conformal symplectic with factor `c₁ c₂`, and there exists an inverse
   conformal symplectic matrix `N` with factor `c⁻¹` (`N * M = 1 ∧ M * N = 1`).
2. **Exact Affine Conformal Symplectic Non-Squeezing Theorem**: for all `n ≥ 1` and `c, r, R > 0`,
   an affine conformal symplectic map `x ↦ M x + b` with conformal factor `c` maps the Euclidean
   ball `B^{2n}(r)` into the symplectic cylinder `Z^{2n}(R)` if and only if `c * r² ≤ R²`.
3. **Volume-Preserving Squeezing Contrast (`n ≥ 2`)**: for all `n ≥ 2` and all `r, R > 0`, there
   exists a volume-preserving matrix `A` (`det A = 1`) mapping `B^{2n}(r)` into `Z^{2n}(R)`.
-/

namespace OMA.S_arxiv_2208_09404

/-- The standard `2n × 2n` symplectic matrix `Jₙ = [[0, Iₙ], [-Iₙ, 0]]` on `Fin n ⊕ Fin n`. -/
def stdJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | Sum.inl a, Sum.inr b => if a = b then 1 else 0
    | Sum.inr a, Sum.inl b => if a = b then -1 else 0
    | _, _ => 0

/-- A `2n × 2n` real matrix `M` is conformal symplectic with conformal factor `c` if
`Mᵀ Jₙ M = c • Jₙ`. -/
def IsConformalSymplectic {n : ℕ} (c : ℝ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  M.transpose * stdJ n * M = c • stdJ n

/-- Squared Euclidean norm on `ℝ^{2n}`. -/
def euclidNormSq {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) : ℝ :=
  ∑ i : Fin n ⊕ Fin n, (v i) ^ 2

/-- Membership in the closed Euclidean ball `B^{2n}(r)` of radius `r`. -/
def inBall {n : ℕ} (r : ℝ) (v : Fin n ⊕ Fin n → ℝ) : Prop :=
  euclidNormSq v ≤ r ^ 2

/-- Membership in the closed symplectic cylinder `Z^{2n}(R)` of radius `R` over the first
symplectic plane `(q₀, p₀)`. -/
def inCylinder {n : ℕ} (hn : 0 < n) (R : ℝ) (v : Fin n ⊕ Fin n → ℝ) : Prop :=
  (v (Sum.inl ⟨0, hn⟩)) ^ 2 + (v (Sum.inr ⟨0, hn⟩)) ^ 2 ≤ R ^ 2

theorem main :
    -- (1) Conformal symplectic duality, determinant law, and group closure
    (∀ (n : ℕ) (c : ℝ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
      0 < c → IsConformalSymplectic c M →
      M * stdJ n * M.transpose = c • stdJ n ∧
      M.det ^ 2 = c ^ (2 * n) ∧
      ∃ N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        IsConformalSymplectic c⁻¹ N ∧ N * M = 1 ∧ M * N = 1) ∧
    (∀ (n : ℕ) (c₁ c₂ : ℝ) (M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
      IsConformalSymplectic c₁ M₁ → IsConformalSymplectic c₂ M₂ →
      IsConformalSymplectic (c₁ * c₂) (M₁ * M₂)) ∧
    -- (2) Exact affine conformal symplectic non-squeezing criterion: c * r² ≤ R²
    (∀ (n : ℕ) (hn : 0 < n) (c r R : ℝ),
      0 < c → 0 < r → 0 < R →
      ((∃ (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (b : Fin n ⊕ Fin n → ℝ),
          IsConformalSymplectic c M ∧
          ∀ x, inBall r x → inCylinder hn R (M.mulVec x + b)) ↔
        c * r ^ 2 ≤ R ^ 2)) ∧
    -- (3) Volume-preserving linear squeezing is always possible for n ≥ 2
    (∀ (n : ℕ) (hn : 2 ≤ n) (r R : ℝ),
      0 < r → 0 < R →
      ∃ A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        A.det = 1 ∧ ∀ x, inBall r x → inCylinder (lt_of_lt_of_le (by decide) hn) R (A.mulVec x)) := by
  sorry

end OMA.S_arxiv_2208_09404
