import Mathlib

/-!
# Left `N_n`-Invariance and Central Scaling of the Rankin–Selberg Integrand

Source: https://mathoverflow.net/questions/474086 (question body on the
holomorphy of the Rankin–Selberg integral
`I(s, W, W', Φ) = ∫_{N_n \ GL_n} W(g) W'(g) Φ(e_n g) |det g|^s dg`).

This statement formalizes two exact algebraic/analytic invariances of the
Rankin–Selberg integrand for every `n : ℕ` with `1 ≤ n`:
1. **Unipotent `N_n` properties and left-invariance:** for any unit upper-triangular
   matrix `u : Matrix (Fin n) (Fin n) ℝ` (`∀ i j, j < i → u i j = 0` and
   `∀ i, u i i = 1`), we have `u.det = 1` and `e_n ᵥ* u = e_n` where
   `e_n = Pi.single (⟨n - 1, _⟩ : Fin n) 1`; consequently, for any
   `W W' : Matrix (Fin n) (Fin n) ℝ → ℂ`, `Φ : (Fin n → ℝ) → ℂ`, `ψ : ℂ` with
   `ψ ≠ 0`, `g : Matrix (Fin n) (Fin n) ℝ`, and `s : ℝ`, if
   `W (u * g) = ψ * W g` and `W' (u * g) = ψ⁻¹ * W' g`, then
   `W (u * g) * W' (u * g) * Φ (e_n ᵥ* (u * g)) * ((|((u * g).det)| ^ s : ℝ) : ℂ) = W g * W' g * Φ (e_n ᵥ* g) * ((|g.det| ^ s : ℝ) : ℂ)`.
2. **Central scalar scaling:** for any `n : ℕ`, `a s : ℝ` with `a ≠ 0`, and
   `g : Matrix (Fin n) (Fin n) ℝ`,
   `|(a • g).det| ^ s = (|a| ^ n) ^ s * |g.det| ^ s`.

What is not formalized: Casselman–Wallach Whittaker models, convergence/holomorphy
of the Archimedean integral, or `L`-factors of `GL_n(ℝ) × GL_n(ℝ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_474086

theorem main : (∀ (n : ℕ) (hn : 1 ≤ n) (u g : Matrix (Fin n) (Fin n) ℝ) (W W' : Matrix (Fin n) (Fin n) ℝ → ℂ) (Φ : (Fin n → ℝ) → ℂ) (ψ : ℂ) (s : ℝ), u.IsUpperTriangular → (∀ i : Fin n, u i i = 1) → ψ ≠ 0 → W (u * g) = ψ * W g → W' (u * g) = ψ⁻¹ * W' g → let en : Fin n → ℝ := Pi.single ⟨n - 1, by omega⟩ 1; u.det = 1 ∧ Matrix.vecMul en u = en ∧ W (u * g) * W' (u * g) * Φ (Matrix.vecMul en (u * g)) * ((|(u * g).det| ^ s : ℝ) : ℂ) = W g * W' g * Φ (Matrix.vecMul en g) * ((|g.det| ^ s : ℝ) : ℂ)) ∧ (∀ (n : ℕ) (a s : ℝ) (g : Matrix (Fin n) (Fin n) ℝ), |(a • g).det| ^ s = (|a| ^ n) ^ s * |g.det| ^ s) := by sorry

end OMA.S_mo_474086
