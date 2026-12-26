import Mathlib

/-!
# `GL(4)` Twisted Euler Factors and Non-Vanishing Character Averages

Source: https://mathoverflow.net/questions/61466 (question body on existence of
finite-order Dirichlet characters `χ` with `L(1/2, π ⊗ χ) ≠ 0` for cuspidal `π`
on `GL(4)`).

1. Twisted `GL(4)` local Euler factor: for any Satake matrix
   `M : Matrix (Fin 4) (Fin 4) ℂ`, scalar `c : ℂ` (modeling `χ(p)`), and
   `t : ℂ`, `det(1 - (c • M) * t) = det(1 - M * (c * t))`, and when `c` is a
   root of unity (`c ^ m = 1`, `1 ≤ m`), `‖c‖ = 1` (unitary twist!).
2. Non-vanishing average principle: for any finite family `f : ι → ℂ`,
   if `∑ i, f i ≠ 0` then `∃ i, f i ≠ 0`; and if `∑ i, ‖f i‖ ^ 2 > 0` then
   `∃ i, f i ≠ 0` (second-moment method!).
3. Character-twist multiplication law: for any two multiplicative homomorphisms
   `χ₁, χ₂ : G →* ℂˣ`, `(χ₁ * χ₂)` sends `g` to `χ₁ g * χ₂ g` and preserves
   finite order (`χ₁^m₁ = 1 ∧ χ₂^m₂ = 1 → (χ₁ * χ₂)^(m₁ * m₂) = 1`).

What is not formalized: non-vanishing of central `L`-values `L(1/2, π ⊗ χ)`
for irreducible unitary cuspidal representations `π` of `GL(4)`.

Credit: @yhay81
-/

namespace OMA.S_mo_61466

theorem main : (∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (c t : ℂ), (1 - t • (c • M)).det = (1 - (t * c) • M).det) ∧ (∀ (c : ℂ) (m : ℕ), 1 ≤ m → c ^ m = 1 → ‖c‖ = 1) ∧ (∀ (ι : Type) [Fintype ι] (f : ι → ℂ), (∑ i, f i ≠ 0 → ∃ i, f i ≠ 0) ∧ (0 < ∑ i, ‖f i‖ ^ 2 → ∃ i, f i ≠ 0)) ∧ (∀ (G : Type) [CommGroup G] (χ₁ χ₂ : G →* ℂˣ) (m₁ m₂ : ℕ), χ₁ ^ m₁ = 1 → χ₂ ^ m₂ = 1 → (χ₁ * χ₂) ^ (m₁ * m₂) = 1) := by sorry

end OMA.S_mo_61466
