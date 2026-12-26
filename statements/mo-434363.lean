import Mathlib

/-!
# Period-Lattice `SL_2(ℤ)` Invariance and Weight-`2` Differential Pullback

Source: https://mathoverflow.net/questions/434363 (question body on recovering
an elliptic curve from a weight-`2` eigenform via its period lattice, and
comments citing Cremona's algorithm).

This statement formalizes two exact analytic/arithmetic pillars:
1. **Basis change of a period lattice under `SL_2(ℤ)`:** for any `ω₁ ω₂ : ℂ`
   with `ω₁ ≠ 0` and `0 < (ω₂ / ω₁).im`, the pair `(ω₁, ω₂)` is `ℝ`-linearly
   independent; and for any `γ = [[a, b], [c, d]] : Matrix.SpecialLinearGroup (Fin 2) ℤ`,
   the transformed pair `ω₁' = c * ω₂ + d * ω₁`, `ω₂' = a * ω₂ + b * ω₁`
   generates the exact same `ℤ`-span in `ℂ`, satisfies `ω₁' ≠ 0`, and preserves
   positive orientation `0 < (ω₂' / ω₁').im`.
2. **Weight-`2` differential transformation:** for any `a b c d : ℝ` with
   `a * d - b * c = 1` and `z w : ℂ` with `c * z + d ≠ 0` and `c * w + d ≠ 0`,
   `(a * z + b) / (c * z + d) - (a * w + b) / (c * w + d) = (z - w) / ((c * z + d) * (c * w + d))`,
   and the complex derivative of `z ↦ (a * z + b) / (c * z + d)` at `z` is
   `(c * z + d)⁻¹ ^ 2`.

What is not formalized: Eichler–Shimura period integrals of weight-`2` newforms
or Weierstrass reconstruction of `g_2, g_3` from a lattice `Λ`.

Credit: @yhay81
-/

namespace OMA.S_mo_434363

theorem main : (∀ (ω₁ ω₂ : ℂ), ω₁ ≠ 0 → 0 < (ω₂ / ω₁).im → (∀ x y : ℝ, (x : ℂ) * ω₁ + (y : ℂ) * ω₂ = 0 → x = 0 ∧ y = 0) ∧ ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, let ω₁' : ℂ := (γ.1 1 0 : ℂ) * ω₂ + (γ.1 1 1 : ℂ) * ω₁; let ω₂' : ℂ := (γ.1 0 0 : ℂ) * ω₂ + (γ.1 0 1 : ℂ) * ω₁; ω₁' ≠ 0 ∧ 0 < (ω₂' / ω₁').im ∧ (∀ m n : ℤ, ∃ m' n' : ℤ, (m : ℂ) * ω₁ + (n : ℂ) * ω₂ = (m' : ℂ) * ω₁' + (n' : ℂ) * ω₂')) ∧ (∀ (a b c d : ℝ) (z w : ℂ), a * d - b * c = 1 → (c : ℂ) * z + (d : ℂ) ≠ 0 → (c : ℂ) * w + (d : ℂ) ≠ 0 → ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ)) - ((a : ℂ) * w + (b : ℂ)) / ((c : ℂ) * w + (d : ℂ)) = (z - w) / (((c : ℂ) * z + (d : ℂ)) * ((c : ℂ) * w + (d : ℂ))) ∧ HasDerivAt (fun u : ℂ ↦ ((a : ℂ) * u + (b : ℂ)) / ((c : ℂ) * u + (d : ℂ))) (((c : ℂ) * z + (d : ℂ)) ^ 2)⁻¹ z) := by sorry

end OMA.S_mo_434363
