import Mathlib

/-!
# Theta Characteristics as a `Pic⁰[2]`-Torsor and Clifford-Bound Arithmetic

Source: https://mathoverflow.net/questions/492551 (question body on square
roots `L₁, L₂` of the canonical bundle `ω_C` on a curve of genus `g ≥ 3` with
`h⁰(L₁) = g/3 + 1`).

1. For any abelian group `Pic` (modeling `Pic(C)`) and canonical class
   `K : Pic`, if `L₀ : Pic` satisfies `2 • L₀ = K`, then translation
   `L ↦ L - L₀` is a bijection from the set of theta characteristics
   `{L : Pic | 2 • L = K}` onto the `2`-torsion subgroup `{T : Pic | 2 • T = 0}`.
2. For any `L₁, L₂` with `2 • L₁ = K` and `2 • L₂ = K`, `2 • (L₁ - L₂) = 0`.
3. Degree, Riemann–Roch, and Clifford arithmetic: for `g ≥ 3` with `3 ∣ g` and
   `d := g - 1`, `2 * d = 2 * g - 2`, `d + 1 - g = 0` (so `h⁰(L) = h¹(L)`), and
   for `h0 := g / 3 + 1`, we have `2 * (h0 - 1) ≤ d` (Clifford's inequality)
   with strict inequality whenever `g ≥ 6`.

What is not formalized: Castelnuovo extremal curves, very ampleness of theta
characteristics, or moduli spaces of spin curves.

Credit: @yhay81
-/

namespace OMA.S_mo_492551

theorem main : (∀ (Pic : Type) [AddCommGroup Pic] (K L₀ : Pic), 2 • L₀ = K → Nonempty ({L : Pic // 2 • L = K} ≃ {T : Pic // 2 • T = 0}) ∧ ∀ L₁ L₂ : Pic, 2 • L₁ = K → 2 • L₂ = K → 2 • (L₁ - L₂) = 0) ∧ (∀ g : ℕ, 3 ≤ g → 3 ∣ g → let d := g - 1; let h0 := g / 3 + 1; 2 * d = 2 * g - 2 ∧ (d : ℤ) + 1 - g = 0 ∧ 2 * (h0 - 1) ≤ d ∧ (6 ≤ g → 2 * (h0 - 1) < d)) := by sorry

end OMA.S_mo_492551
