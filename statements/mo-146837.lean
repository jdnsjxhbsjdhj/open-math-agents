import Mathlib

/-!
# Renormalization group flow of a turbulent subrange with broad band forcing

Source: https://mathoverflow.net/questions/146837

Scale invariant turbulent subranges correspond to fixed points of the renormalization group. The question is what the flow looks
like if the forcing is not localized in wavenumber space but acts on a broad band.

The model used here is the stationary spectral energy balance. `F k` is the energy input by the forcing at wavenumber `k`.
In the subrange viscosity is negligible, so the transfer spectrum is `-F` and the energy flux through `k` is
`Π k = ∫ F` over `[0, k]`. The energy spectrum is given by the Kolmogorov-Obukhov relation with the local flux,
`E k = C * Π k ^ (2/3) * k ^ (-5/3)`. The renormalization group acts on spectra by rescaling, `(R b E) k = b ^ h * E (b * k)`
with `b → ∞` going to small scales; `h = 5/3` is the Kolmogorov scaling.

`main` states: the fixed points are the power laws; the running exponent of `E` differs from `-5/3` by two thirds of
the logarithmic derivative of the flux; if the forcing acts on a band only, the flow reaches the Kolmogorov fixed point
after a finite time; in general it converges to a Kolmogorov fixed point if the total input is finite, and leaves every bounded
set otherwise. For a tail `a * k ^ (-y)` of the forcing spectrum there are three regimes: `1 < y`, Kolmogorov fixed point;
`y < 1`, a different fixed point with a forcing dependent exponent; `y = 1`, a logarithmic drift along the line of
Kolmogorov fixed points and no fixed point for any `h`.
-/

namespace OMA.S_mo_146837

open Filter Topology MeasureTheory

/-- The energy flux through the wavenumber `k` in the stationary state. -/
noncomputable def flux (F : ℝ → ℝ) (k : ℝ) : ℝ := ∫ q in (0 : ℝ)..k, F q

/-- The energy spectrum in the subrange. -/
noncomputable def enSpec (C : ℝ) (F : ℝ → ℝ) (k : ℝ) : ℝ := C * flux F k ^ (2 / 3 : ℝ) * k ^ (-(5 / 3) : ℝ)

/-- The renormalization group transformation with scaling exponent `h`. -/
noncomputable def rg (h b : ℝ) (E : ℝ → ℝ) (k : ℝ) : ℝ := b ^ h * E (b * k)

/-- Admissible forcing spectra: nonnegative, with finite nonzero input below `k₀` and finite input in each bounded band. -/
def Forcing (F : ℝ → ℝ) (k₀ : ℝ) : Prop :=
  0 < k₀ ∧ (∀ q, 0 ≤ F q) ∧ (∀ k, IntervalIntegrable F volume 0 k) ∧ 0 < flux F k₀

theorem main :
    -- one-parameter group, and its fixed points
    (∀ (h b c k : ℝ) (E : ℝ → ℝ), 0 < b → 0 < c → rg h b (rg h c E) k = rg h (b * c) E k) ∧
    (∀ (h : ℝ) (E : ℝ → ℝ), (∀ b k, 0 < b → 0 < k → rg h b E k = E k) ↔ ∀ k, 0 < k → E k = E 1 * k ^ (-h)) ∧
    ∀ (C : ℝ) (F : ℝ → ℝ) (k₀ : ℝ), 0 < C → Forcing F k₀ →
      -- the running exponent
      (∀ k, k₀ ≤ k → ContinuousAt F k → HasDerivAt (fun s => Real.log (enSpec C F (Real.exp s)))
        (-(5 / 3) + 2 / 3 * (k * F k / flux F k)) (Real.log k)) ∧
      -- forcing on a band
      (∀ k₁, (∀ q, k₁ ≤ q → F q = 0) → ∀ b k, 0 < b → 0 < k → 0 ≤ k₁ → k₁ ≤ b * k →
        rg (5 / 3) b (enSpec C F) k = C * flux F k₁ ^ (2 / 3 : ℝ) * k ^ (-(5 / 3) : ℝ)) ∧
      -- finite total input
      (IntegrableOn F (Set.Ioi 0) → 0 < ∫ q in Set.Ioi 0, F q) ∧
      (IntegrableOn F (Set.Ioi 0) → ∀ k, 0 < k → Tendsto (fun b => rg (5 / 3) b (enSpec C F) k) atTop
        (𝓝 (C * (∫ q in Set.Ioi 0, F q) ^ (2 / 3 : ℝ) * k ^ (-(5 / 3) : ℝ)))) ∧
      -- infinite total input
      (¬ IntegrableOn F (Set.Ioi 0) → ∀ k, 0 < k → Tendsto (fun b => rg (5 / 3) b (enSpec C F) k) atTop atTop) ∧
      -- power law tails
      ∀ a y : ℝ, 0 < a → (∀ q, k₀ ≤ q → F q = a * q ^ (-y)) →
        (1 < y → IntegrableOn F (Set.Ioi 0)) ∧
        (y < 1 → ∀ k, 0 < k → Tendsto (fun b => rg (5 / 3 - 2 / 3 * (1 - y)) b (enSpec C F) k) atTop
          (𝓝 (C * (a / (1 - y)) ^ (2 / 3 : ℝ) * k ^ (-(5 / 3 - 2 / 3 * (1 - y)))))) ∧
        (y = 1 → (∀ k, 0 < k → Tendsto (fun b => rg (5 / 3) b (enSpec C F) k / Real.log b ^ (2 / 3 : ℝ)) atTop
            (𝓝 (C * a ^ (2 / 3 : ℝ) * k ^ (-(5 / 3) : ℝ)))) ∧
          ∀ h k L : ℝ, 0 < k → L ≠ 0 → ¬ Tendsto (fun b => rg h b (enSpec C F) k) atTop (𝓝 L)) := by
  sorry

end OMA.S_mo_146837
