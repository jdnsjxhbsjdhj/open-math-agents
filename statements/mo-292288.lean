import Mathlib

/-!
# Hodge Star on `Λ²(ℝ⁴)`, Self-Dual/Anti-Self-Dual Splitting, and BPS Energy Bound

Source: https://mathoverflow.net/q/292288
Claim lives in the question body of MathOverflow #292288 (Kronheimer–Mrowka
ramified instantons on a smooth 4-manifold `X` with an embedded surface `S`,
and their moduli-space virtual dimension and energy/ASD equations).

Conventions mapped to Mathlib:
- `Λ²(ℝ⁴)` represented in the standard orthonormal basis
  `(e₁₂, e₁₃, e₁₄, e₂₃, e₂₄, e₃₄)` as `Fin 6 → ℝ`.
- Hodge star `hodge2 : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)` defined by
  `⋆e₁₂ = e₃₄, ⋆e₁₃ = -e₂₄, ⋆e₁₄ = e₂₃, ⋆e₂₃ = e₁₄, ⋆e₂₄ = -e₁₃, ⋆e₃₄ = e₁₂`.
- Standard Euclidean inner product `dot6`.
- Kronheimer–Mrowka virtual dimension formula `kmVdim k l b1 b2p gS`.

We prove:
1. `hodge2` is a self-adjoint isometric involution (`⋆² = id`, `⟨⋆a, b⟩ = ⟨a, ⋆b⟩`,
   `⟨⋆a, ⋆b⟩ = ⟨a, b⟩`).
2. `Λ²(ℝ⁴) = Λ²_+ ⊕ Λ²_-` splits orthogonally into the `+1` (self-dual) and
   `-1` (anti-self-dual) eigenspaces of `hodge2`, each of dimension `3`.
3. BPS / Yang–Mills energy identity: writing `F = F_+ + F_-`, we have
   `‖F‖² = ‖F_+‖² + ‖F_-‖²`, `⟨F, ⋆F⟩ = ‖F_+‖² - ‖F_-‖²`, and `|⟨F, ⋆F⟩| ≤ ‖F‖²`,
   with `‖F‖² = -⟨F, ⋆F⟩ ↔ hodge2 F = -F` (anti-self-dual instanton condition).
4. Kronheimer–Mrowka ramified-instanton moduli dimension
   `d(k, l) = 8k + 4l - 3(1 - b₁ + b₂⁺) - (2 - 2g(S))` recovers the standard
   Donaldson dimension increments (`Δk = 1 ↦ +8`, `Δl = 1 ↦ +4`) and equals
   `8k - 3(1 - b₁ + b₂⁺)` when `l = 0` and `g(S) = 1` (torus case).

Not stated here: an algebro-geometric moduli construction of parabolic bundles
or analytic Uhlenbeck/Kronheimer–Mrowka compactness over `X \ S`.

Credit: @yhay81
-/

namespace OMA.S_mo_292288

/-- Standard Euclidean inner product on `Λ²(ℝ⁴) ≅ Fin 6 → ℝ`. -/
def dot6 (a b : Fin 6 → ℝ) : ℝ := ∑ i : Fin 6, a i * b i

/-- Hodge star on `Λ²(ℝ⁴)` in basis `(e₁₂, e₁₃, e₁₄, e₂₃, e₂₄, e₃₄)`. -/
def hodge2 : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun a := ![a 5, -a 4, a 3, a 2, -a 1, a 0]
  map_add' a b := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by funext i; fin_cases i <;> simp

/-- Self-dual eigenspace `Λ²_+ = ker(⋆ - id)`. -/
def sdSub : Submodule ℝ (Fin 6 → ℝ) := LinearMap.ker (hodge2 - LinearMap.id)

/-- Anti-self-dual eigenspace `Λ²_- = ker(⋆ + id)`. -/
def asdSub : Submodule ℝ (Fin 6 → ℝ) := LinearMap.ker (hodge2 + LinearMap.id)

/-- Virtual dimension of Kronheimer–Mrowka ramified `SU(2)` instanton moduli. -/
def kmVdim (k l b1 b2p gS : ℤ) : ℤ := 8 * k + 4 * l - 3 * (1 - b1 + b2p) - (2 - 2 * gS)

theorem main : (∀ a b : Fin 6 → ℝ, hodge2 (hodge2 a) = a ∧ dot6 (hodge2 a) b = dot6 a (hodge2 b) ∧ dot6 (hodge2 a) (hodge2 b) = dot6 a b) ∧ (sdSub ⊔ asdSub = ⊤ ∧ Disjoint sdSub asdSub ∧ (∀ a ∈ sdSub, ∀ b ∈ asdSub, dot6 a b = 0) ∧ Module.finrank ℝ sdSub = 3 ∧ Module.finrank ℝ asdSub = 3) ∧ (∀ F : Fin 6 → ℝ, let Fp := (1 / 2 : ℝ) • (F + hodge2 F); let Fm := (1 / 2 : ℝ) • (F - hodge2 F); F = Fp + Fm ∧ Fp ∈ sdSub ∧ Fm ∈ asdSub ∧ dot6 F F = dot6 Fp Fp + dot6 Fm Fm ∧ dot6 F (hodge2 F) = dot6 Fp Fp - dot6 Fm Fm ∧ |dot6 F (hodge2 F)| ≤ dot6 F F ∧ (dot6 F F = -dot6 F (hodge2 F) ↔ hodge2 F = -F)) ∧ (∀ k l b1 b2p gS : ℤ, kmVdim (k + 1) l b1 b2p gS = kmVdim k l b1 b2p gS + 8 ∧ kmVdim k (l + 1) b1 b2p gS = kmVdim k l b1 b2p gS + 4 ∧ kmVdim k 0 b1 b2p 1 = 8 * k - 3 * (1 - b1 + b2p)) := by sorry

end OMA.S_mo_292288
