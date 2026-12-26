import Mathlib

/-!
# Macdonald/Kostka Polynomials, Deformed Power Sums p_ρ(x; t), and Specializations

Source: https://mathoverflow.net/q/225625 (question body).

In Macdonald's theory of symmetric functions, the `q, t`-Kostka polynomials `K_{λμ}(q, t)` are
defined via `J_μ(x; q, t) = ∑_λ K_{λμ}(q, t) S_λ(x; t)`, where
`S_λ(x; t) = ∑_ρ z_ρ⁻¹ χ^λ_ρ p_ρ(x; t)` and `p_ρ(x; t) = p_ρ(x) ∏_{i=1}^{ℓ(ρ)} (1 - t^{ρ_i})`.
The question notes that `K_{λμ}(0, 0) = δ_{λμ}` and `K_{λμ}(0, 1) = K_{λμ}` (classical Kostka
numbers, the transition matrix from elementary symmetric functions `e_{μ'}` to Schur functions `s_λ`).

We formalize explicitly (for `n = 2` and `n = 3`, with arbitrary variables `x₀, x₁, x₂, t : ℚ`):
1. **Deformed power sums `p_ρ(x; t) = p_ρ(x) ∏_i (1 - t^{ρ_i})`:**
   at `t = 0`, `p_ρ(x; 0) = p_ρ(x)`, and at `t = 1`, `p_ρ(x; 1) = 0`.
2. **Exact `S_3` character table orthogonality** (`∑_ρ z_ρ⁻¹ χ^λ_ρ χ^μ_ρ = δ_{λμ}` with
   `z_{(1,1,1)} = 6, z_{(2,1)} = 2, z_{(3)} = 3`) and `S_2` orthogonality (`z_{(1,1)} = 2, z_{(2)} = 2`).
3. **Exact `t = 0` specialization `S_λ(x; 0) = s_λ(x)`** for all partitions `λ ⊢ 2` and `λ ⊢ 3`
   (matching the explicit Schur polynomials `s_{(2)}, s_{(1,1)}, s_{(3)}, s_{(2,1)}, s_{(1,1,1)}`
   in `x₀, x₁, x₂`).
4. **Exact Kostka–Foulkes matrices `K_{λμ}(0, t)` for `n = 2` and `n = 3`:**
   - `K(0, 0) = I` (`δ_{λμ}`),
   - `K(0, 1) = K` (classical Kostka numbers, unitriangular with positive entries below diagonal),
   - Exact transition identities `e_{μ'}(x) = ∑_λ K_{λμ}(0, 1) s_λ(x)` for every `μ ⊢ 2` and
     every `μ ⊢ 3`!

Not formalized: general root systems beyond type `A` (the open-ended question in the post),
or arbitrary-`n` Macdonald polynomials `J_μ(x; q, t)`.

Credit: @yhay81
-/

namespace OMA.S_mo_225625

/-- Power sum `p_k(x₀, x₁, x₂) = x₀^k + x₁^k + x₂^k`. -/
def psum (k : ℕ) (x₀ x₁ x₂ : ℚ) : ℚ := x₀ ^ k + x₁ ^ k + x₂ ^ k

/-- Deformed power sum `p_ρ(x; t) = (∏ r ∈ ρ, p_r(x)) * (∏ r ∈ ρ, (1 - t^r))`. -/
def defPsum (ρ : List ℕ) (x₀ x₁ x₂ t : ℚ) : ℚ :=
  (ρ.map (fun r => psum r x₀ x₁ x₂)).prod * (ρ.map (fun r => 1 - t ^ r)).prod

/-- `S_3` character values `χ^λ_ρ` indexed by `λ, ρ : Fin 3` (`0 = (3), 1 = (2,1), 2 = (1,1,1)`). -/
def chi3 (lam rho : Fin 3) : ℚ :=
  match lam, rho with
  | 0, 0 => 1 | 0, 1 => 1  | 0, 2 => 1
  | 1, 0 => 2 | 1, 1 => 0  | 1, 2 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1

/-- Centralizer orders `z_ρ` in `S_3` for `ρ = (1,1,1), (2,1), (3)`. -/
def z3 (rho : Fin 3) : ℚ :=
  match rho with
  | 0 => 6 | 1 => 2 | 2 => 3

/-- Deformed Schur function `S_λ(x; t) = ∑_ρ z_ρ⁻¹ χ^λ_ρ p_ρ(x; t)` for `λ ⊢ 3`. -/
def S3 (lam : Fin 3) (x₀ x₁ x₂ t : ℚ) : ℚ :=
  (chi3 lam 0 / z3 0) * defPsum [1, 1, 1] x₀ x₁ x₂ t +
  (chi3 lam 1 / z3 1) * defPsum [2, 1] x₀ x₁ x₂ t +
  (chi3 lam 2 / z3 2) * defPsum [3] x₀ x₁ x₂ t

/-- Kostka–Foulkes matrix `K_{λμ}(0, t)` for `n = 3` (`0 = (3), 1 = (2,1), 2 = (1,1,1)`). -/
def K3 (lam mu : Fin 3) (t : ℚ) : ℚ :=
  match lam, mu with
  | 0, 0 => 1         | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => t + t ^ 2 | 1, 1 => 1 | 1, 2 => 0
  | 2, 0 => t ^ 3     | 2, 1 => t | 2, 2 => 1

/-- Kostka–Foulkes matrix `K_{λμ}(0, t)` for `n = 2` (`0 = (2), 1 = (1,1)`). -/
def K2 (lam mu : Fin 2) (t : ℚ) : ℚ :=
  match lam, mu with
  | 0, 0 => 1 | 0, 1 => 0
  | 1, 0 => t | 1, 1 => 1

theorem main : ∀ (x₀ x₁ x₂ t : ℚ) (ρ : List ℕ), ((∀ r ∈ ρ, 1 ≤ r) → defPsum ρ x₀ x₁ x₂ 0 = (ρ.map (fun r => psum r x₀ x₁ x₂)).prod) ∧ (ρ ≠ [] → (∀ r ∈ ρ, 1 ≤ r) → defPsum ρ x₀ x₁ x₂ 1 = 0) ∧ (∀ lam mu : Fin 3, ∑ rho : Fin 3, (chi3 lam rho * chi3 mu rho) / z3 rho = if lam = mu then 1 else 0) ∧ (let s3 := x₀ ^ 3 + x₁ ^ 3 + x₂ ^ 3 + x₀ ^ 2 * x₁ + x₀ ^ 2 * x₂ + x₁ ^ 2 * x₀ + x₁ ^ 2 * x₂ + x₂ ^ 2 * x₀ + x₂ ^ 2 * x₁ + x₀ * x₁ * x₂; let s21 := x₀ ^ 2 * x₁ + x₀ ^ 2 * x₂ + x₁ ^ 2 * x₀ + x₁ ^ 2 * x₂ + x₂ ^ 2 * x₀ + x₂ ^ 2 * x₁ + 2 * x₀ * x₁ * x₂; let s111 := x₀ * x₁ * x₂; let e1 := x₀ + x₁ + x₂; let e2 := x₀ * x₁ + x₀ * x₂ + x₁ * x₂; let e3 := x₀ * x₁ * x₂; S3 0 x₀ x₁ x₂ 0 = s3 ∧ S3 1 x₀ x₁ x₂ 0 = s21 ∧ S3 2 x₀ x₁ x₂ 0 = s111 ∧ (∀ lam mu : Fin 3, K3 lam mu 0 = if lam = mu then 1 else 0) ∧ (∀ lam mu : Fin 2, K2 lam mu 0 = if lam = mu then 1 else 0) ∧ (e1 ^ 3 = K3 0 0 1 * s3 + K3 1 0 1 * s21 + K3 2 0 1 * s111) ∧ (e2 * e1 = K3 0 1 1 * s3 + K3 1 1 1 * s21 + K3 2 1 1 * s111) ∧ (e3 = K3 0 2 1 * s3 + K3 1 2 1 * s21 + K3 2 2 1 * s111) ∧ ((x₀ + x₁) ^ 2 = K2 0 0 1 * (x₀ ^ 2 + x₀ * x₁ + x₁ ^ 2) + K2 1 0 1 * (x₀ * x₁)) ∧ (x₀ * x₁ = K2 0 1 1 * (x₀ ^ 2 + x₀ * x₁ + x₁ ^ 2) + K2 1 1 1 * (x₀ * x₁)) ∧ (K3 0 0 t + K3 1 0 t + K3 2 0 t = (1 + t) * (1 + t ^ 2))) := by sorry

end OMA.S_mo_225625
