import Mathlib

/-!
# Normal-Crossings Surface Degenerations, `d`-Semistability, and `ℙ² ∪_L 𝔽₃`

Source: https://mathoverflow.net/questions/373252 (question body asking when
a reducible surface `S₁ ∪_D S₂` glued along a smooth divisor `D`, such as
`ℙ² ∪_L 𝔽₃`, can be smoothed into a smooth projective surface).

Numerical and intersection-theoretic invariants of `S₁ ∪_D S₂` and Hirzebruch
surfaces `𝔽_e` (`C₀² = -e`, `F² = 0`, `C₀ · F = 1`, `K_{𝔽_e} = -2 C₀ - (e + 2) F`):
1. Mayer–Vietoris Euler characteristics: for `S₁, S₂` glued along a smooth curve
   `D` of genus `g`, `e(S₁ ∪_D S₂) = e(S₁) + e(S₂) - (2 - 2g)` and
   `χ(O_{S₁ ∪_D S₂}) = χ(O_{S₁}) + χ(O_{S₂}) - (1 - g)`. In particular,
   `ℙ² ∪_L ℙ²` matches the smooth quadric `ℙ¹ × ℙ¹` (`e = 4, χ = 1`), and
   `ℙ² ∪_L 𝔽₃` has `e = 5, χ = 1`.
2. Friedman's `d`-semistability numerical obstruction: `deg(N_{D/S₁} ⊗ N_{D/S₂}) =
   (D²)₁ + (D²)₂ = 0`. For `ℙ² ∪_L 𝔽₃` (`L² = 1, C₀² = -3`), the sum is
   `-2 ≠ 0` (so it is not `d`-semistable), whereas `ℙ² ∪_L 𝔽₁` gives
   `1 + (-1) = 0`.
3. Hirzebruch surface `𝔽_e` intersection ring: for every `e : ℤ`, `K_{𝔽_e}² = 8`
   and the adjunction formula gives `K_{𝔽_e} · C₀ + C₀² = -2 = 2·0 - 2` and
   `K_{𝔽_e} · F + F² = -2`.

What is not formalized: constructing smoothing deformations of normal-crossings
surfaces or proving Friedman's smoothing theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_373252

theorem main : (∀ e₁ e₂ χ₁ χ₂ g : ℤ, (e₁ + e₂ - (2 - 2 * g) = e₁ + e₂ + 2 * g - 2) ∧ (χ₁ + χ₂ - (1 - g) = χ₁ + χ₂ + g - 1)) ∧ ((3 : ℤ) + 3 - (2 - 2 * 0) = 4 ∧ (1 : ℤ) + 1 - (1 - 0) = 1 ∧ (3 : ℤ) + 4 - (2 - 2 * 0) = 5 ∧ (1 : ℤ) + 1 - (1 - 0) = 1) ∧ ((1 : ℤ) + (-3) ≠ 0 ∧ (1 : ℤ) + (-1) = 0 ∧ (1 : ℤ) + 1 = 2) ∧ (∀ e : ℤ, let dot : (ℤ × ℤ) → (ℤ × ℤ) → ℤ := fun u v ↦ (-e) * u.1 * v.1 + u.1 * v.2 + u.2 * v.1; let K : ℤ × ℤ := (-2, -(e + 2)); let C0 : ℤ × ℤ := (1, 0); let F : ℤ × ℤ := (0, 1); dot C0 C0 = -e ∧ dot F F = 0 ∧ dot C0 F = 1 ∧ dot K K = 8 ∧ dot K C0 + dot C0 C0 = -2 ∧ dot K F + dot F F = -2) := by sorry

end OMA.S_mo_373252
