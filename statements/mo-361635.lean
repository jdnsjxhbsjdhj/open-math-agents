import Mathlib

/-!
# Chern–Simons Transgression d CS(A) = tr(F ∧ F), SU(2) WZW Form, and Level Quantization

Source: https://mathoverflow.net/q/361635 (question body and comments).

The question asks for rigorous derivations of level quantization for 3d abelian Chern–Simons
theory (`(k / 2π) ∫ A ∧ dA` non-spin, `(k / 4π) ∫ A ∧ dA` spin) and non-abelian Chern–Simons
theory (`(k / 4π) ∫ tr(A ∧ dA + (2/3) A ∧ A ∧ A)`), using extension to a 4-manifold `Y` with
`∂Y = X`, large gauge transformations, and Wess–Zumino–Witten terms.

We formalize:
1. **Exact transgression identity `d CS(A) = tr(F ∧ F)` for ALL `n : ℕ`** and any matrix-valued
   1-form `A : Fin 4 → Matrix (Fin n) (Fin n) ℂ` with first derivatives `DA` and
   Schwarz-symmetric second derivatives `DDA` (`DDA k i j = DDA i k j`), where
   `F_{ij} = DA_{ij} + A_i A_j` (antisymmetrizing to `dA + A ∧ A`):
   - `tr(A ∧ A ∧ A ∧ A) = 0` (by cyclicity of trace and oddness of the 4-cycle `(0 1 2 3)`),
   - `d(CS(A)) = tr(F ∧ F)` identically over `ℂ`!
2. **Exact pure-gauge / WZW reduction:** for any 1-form `θ : Fin 3 → Matrix (Fin n) (Fin n) ℂ`
   and derivative `Dθ` satisfying the Maurer–Cartan equation
   `Dθ i j - Dθ j i = -(θ i * θ j - θ j * θ i)`, the Chern–Simons 3-form evaluates to
   `CS(θ) = -(1 / 3) · tr(θ ∧ θ ∧ θ)` (the exact Wess–Zumino–Witten 3-form!).
3. **Gauge covariance of curvature:** for any `g : GL_n(ℂ)`, `F^g = g⁻¹ F g` implies
   `tr(F^g ∧ F^g) = tr(F ∧ F)` (strict gauge invariance of the 4-form integrand on `Y`!).
4. **Exact `SU(2)` Maurer–Cartan WZW density and level quantization:**
   - For the standard `su(2)` basis `θ_a = i σ_a` (`a = 0, 1, 2`),
     `θ_a` is skew-Hermitian and traceless, satisfies `θ_0 θ_1 = -θ_2`, and the antisymmetrized
     3-form trace equals `tr(θ ∧ θ ∧ θ) = 12`, so `-(1 / 3) tr(θ ∧ θ ∧ θ) = -4`, and
     multiplying by `Vol(S³) = 2 π²` gives magnitude `4 · 2 π² = 8 π²` (the exact Chern–Simons
     normalization: `1 / (8 π²) · 8 π² = 1`!).
   - Exact quantization equivalence: for every `α : ℝ`,
     `(∀ m : ℤ, Complex.exp (2 * Real.pi * Complex.I * α * m) = 1) ↔ ∃ k : ℤ, α = k`
     (hence `exp(i (k / 2π) · 2π m) = 1 ∀ m ∈ ℤ ↔ k ∈ ℤ`, and on spin 4-manifolds with even
     intersection form `∫_Y F ∧ F ∈ 2 ℤ`, `exp(i (k / 4π) · 4π m) = 1 ∀ m ∈ ℤ ↔ k ∈ ℤ`!).

Not formalized: the infinite-dimensional path integral `[DA]`, Stokes' theorem on arbitrary
smooth 4-manifolds `Y` with boundary `X`, or the proof that `π₃(SU(2)) ≅ ℤ`.

Credit: @yhay81
-/

namespace OMA.S_mo_361635

/-- Antisymmetrized 4-form trace of `F ∧ F` where `F_{ij} = DA_{ij} + A_i A_j`. -/
def trF2 {n : ℕ} (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (DA : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ((DA (σ 0) (σ 1) + A (σ 0) * A (σ 1)) * (DA (σ 2) (σ 3) + A (σ 2) * A (σ 3))).trace

/-- Exterior derivative `d CS(A)` of the Chern–Simons 3-form `tr(A ∧ dA + (2/3) A ∧ A ∧ A)`. -/
noncomputable def dCS {n : ℕ} (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (DA : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (DDA : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (DA (σ 0) (σ 1) * DA (σ 2) (σ 3) +
     A (σ 1) * DDA (σ 0) (σ 2) (σ 3) +
     (2 / 3 : ℂ) • (DA (σ 0) (σ 1) * A (σ 2) * A (σ 3) +
                    A (σ 1) * DA (σ 0) (σ 2) * A (σ 3) +
                    A (σ 1) * A (σ 2) * DA (σ 0) (σ 3))).trace

/-- Antisymmetrized 4-form trace `tr(A ∧ A ∧ A ∧ A)`. -/
def trA4 {n : ℕ} (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3)).trace

/-- Chern–Simons 3-form trace `tr(θ ∧ dθ + (2/3) θ ∧ θ ∧ θ)` on `ℝ³`. -/
noncomputable def cs3 {n : ℕ} (θ : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (Dθ : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
    (θ (τ 0) * Dθ (τ 1) (τ 2) + (2 / 3 : ℂ) • (θ (τ 0) * θ (τ 1) * θ (τ 2))).trace

/-- Cubic Wess–Zumino–Witten 3-form trace `tr(θ ∧ θ ∧ θ)` on `ℝ³`. -/
def wzw3 {n : ℕ} (θ : Fin 3 → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
    (θ (τ 0) * θ (τ 1) * θ (τ 2)).trace

/-- Standard `su(2)` basis `θ₀ = i σ₁`, `θ₁ = i σ₂`, `θ₂ = i σ₃`. -/
def su2Basis : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.of ![![0, Complex.I], ![Complex.I, 0]]
  | 1 => Matrix.of ![![0, 1], ![-1, 0]]
  | 2 => Matrix.of ![![Complex.I, 0], ![0, -Complex.I]]

theorem main : ∀ (n : ℕ) (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ) (DA : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ) (DDA : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ) (θ : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (Dθ : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (α : ℝ), (trA4 A = 0) ∧ ((∀ k i j, DDA k i j = DDA i k j) → dCS A DA DDA = trF2 A DA) ∧ ((∀ i j, Dθ i j - Dθ j i = -(θ i * θ j - θ j * θ i)) → cs3 θ Dθ = -(1 / 3 : ℂ) * wzw3 θ) ∧ (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((g⁻¹.1 * (DA (σ 0) (σ 1) + A (σ 0) * A (σ 1)) * g.1) * (g⁻¹.1 * (DA (σ 2) (σ 3) + A (σ 2) * A (σ 3)) * g.1)).trace = trF2 A DA) ∧ ((∀ a : Fin 3, (su2Basis a).conjTranspose = -su2Basis a ∧ (su2Basis a).trace = 0) ∧ su2Basis 0 * su2Basis 1 = -su2Basis 2 ∧ wzw3 su2Basis = 12 ∧ -(1 / 3 : ℂ) * wzw3 su2Basis * (2 * (Real.pi : ℂ) ^ 2) = -(8 * (Real.pi : ℂ) ^ 2)) ∧ ((∀ m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (m : ℂ)) = 1) ↔ ∃ k : ℤ, α = (k : ℝ)) := by sorry

end OMA.S_mo_361635
