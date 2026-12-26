import Mathlib

/-!
# Second-Moment Subadditivity Bound and Selberg Main-Term Positivity

Source: https://mathoverflow.net/questions/436351 (question body recalling
Selberg's asymptotic `∫₀ᵀ |S(t)|² dt ~ (T / (2π²)) log log T` and asking about
the corresponding second moment of `S_χ(T)` for Dirichlet `L`-functions).

1. `L²` second-moment subadditivity: for any `T ≥ 0` and real functions
   `f, g : ℝ → ℝ` continuous on `[0, T]`,
   `∫ t in 0..T, (f t + g t) ^ 2 ≤ 2 * (∫ t in 0..T, (f t) ^ 2) + 2 * (∫ t in 0..T, (g t) ^ 2)`.
2. Selberg main-term positivity: for every `T > e`,
   `0 < (T / (2 * π²)) * log (log T)`.

What is not formalized: Selberg's asymptotic formula for `∫₀ᵀ |S(t)|² dt` or
for Dirichlet `L`-functions `∫₀ᵀ |S_χ(t)|² dt`.

Credit: @yhay81
-/

namespace OMA.S_mo_436351

theorem main : (∀ (T : ℝ) (f g : ℝ → ℝ), 0 ≤ T → ContinuousOn f (Set.Icc 0 T) → ContinuousOn g (Set.Icc 0 T) → (∫ t in (0 : ℝ)..T, (f t + g t) ^ 2) ≤ 2 * (∫ t in (0 : ℝ)..T, (f t) ^ 2) + 2 * (∫ t in (0 : ℝ)..T, (g t) ^ 2)) ∧ (∀ T : ℝ, Real.exp 1 < T → 0 < (T / (2 * Real.pi ^ 2)) * Real.log (Real.log T)) := by sorry

end OMA.S_mo_436351
