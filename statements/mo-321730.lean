import Mathlib

/-!
# Low-Degree and Low-Height Thresholds on Curves of Genus `g ≥ 2`

Source: https://mathoverflow.net/questions/321730 (question body defining the
minimal degree `d_C` via Faltings' theorem and the Bogomolov height threshold
`ε_C` via Zhang–Ullmo's theorem).

1. Minimal degree `d_C`: for any type `X` (modeling `C(ℚ̄)`) and degree function
   `deg : X → ℕ`, if `{x | deg x ≤ d₀}` is finite for some `d₀` and
   `{x | deg x ≤ d₁}` is infinite for some `d₁`, then there exists a **unique**
   `d_C : ℕ` such that `{x | deg x ≤ d_C}` is finite and for every `d > d_C`,
   `{x | deg x ≤ d}` is infinite.
2. Bogomolov height threshold `ε_C`: for any height function `h : X → ℝ`, if
   `{x | h x < ε₀}` is finite for some `ε₀ > 0` and `{x | h x < δ₀}` is infinite
   for some `δ₀`, then `ε_C := sSup {ε : ℝ | {x | h x < ε}.Finite}` satisfies
   `ε₀ ≤ ε_C`, `{x | h x < ε}.Finite` for all `ε < ε_C`, and
   `{x | h x < δ}.Infinite` for all `δ > ε_C`.

What is not formalized: Faltings' theorem, the Zhang–Ullmo theorem, or the
comparison between low-degree points `S_C` and low-height points `T_C`.

Credit: @yhay81
-/

namespace OMA.S_mo_321730

theorem main : ∀ (X : Type), (∀ (deg : X → ℕ) (d₀ d₁ : ℕ), {x : X | deg x ≤ d₀}.Finite → {x : X | deg x ≤ d₁}.Infinite → ∃! dC : ℕ, {x : X | deg x ≤ dC}.Finite ∧ ∀ d : ℕ, dC < d → {x : X | deg x ≤ d}.Infinite) ∧ (∀ (h : X → ℝ) (ε₀ δ₀ : ℝ), 0 < ε₀ → {x : X | h x < ε₀}.Finite → {x : X | h x < δ₀}.Infinite → let εC : ℝ := sSup {ε : ℝ | {x : X | h x < ε}.Finite}; ε₀ ≤ εC ∧ (∀ ε : ℝ, ε < εC → {x : X | h x < ε}.Finite) ∧ (∀ δ : ℝ, εC < δ → {x : X | h x < δ}.Infinite)) := by sorry

end OMA.S_mo_321730
