import Mathlib

/-!
# Logarithmic Derivative Rules for Finite Products of `L`-Functions

Source: https://mathoverflow.net/questions/432190 (question body on Colmez's
conjecture relating Faltings heights of CM abelian varieties to logarithmic
derivatives `L'(0, χ) / L(0, χ)` of Artin `L`-functions, and the product
formula intuition).

This statement formalizes the exact complex-analytic calculus of logarithmic
derivatives `f' / f`:
1. **Product rule:** if `HasDerivAt f df s`, `HasDerivAt g dg s`, `f s ≠ 0`,
   and `g s ≠ 0`, then `HasDerivAt (fun z ↦ f z * g z) (df * g s + f s * dg) s`
   and `(df * g s + f s * dg) / (f s * g s) = df / f s + dg / g s`.
2. **Inverse and power rules:** `(f⁻¹)' / f⁻¹ = -(df / f s)` and
   `HasDerivAt (fun z ↦ f z ^ k) (k * f s ^ (k - 1) * df) s` with logarithmic
   derivative `k * (df / f s)` for all `k : ℕ`.
3. **Finite-product rule (Artin factorization):** for any finite set
   `S : Finset ι` and functions `f : ι → ℂ → ℂ`, `df : ι → ℂ` with
   `∀ i ∈ S, HasDerivAt (f i) (df i) s ∧ f i s ≠ 0`, we have
   `HasDerivAt (fun z ↦ ∏ i ∈ S, f i z) ((∏ i ∈ S, f i s) * ∑ i ∈ S, df i / f i s) s`
   and hence `deriv (fun z ↦ ∏ i ∈ S, f i z) s / (∏ i ∈ S, f i s) = ∑ i ∈ S, df i / f i s`.

What is not formalized: Faltings heights of CM abelian varieties, Artin
`L`-functions, or Colmez's conjecture itself.

Credit: @yhay81
-/

namespace OMA.S_mo_432190

theorem main : (∀ (f g : ℂ → ℂ) (df dg s : ℂ), HasDerivAt f df s → HasDerivAt g dg s → f s ≠ 0 → g s ≠ 0 → HasDerivAt (fun z ↦ f z * g z) (df * g s + f s * dg) s ∧ (df * g s + f s * dg) / (f s * g s) = df / f s + dg / g s) ∧ (∀ (f : ℂ → ℂ) (df s : ℂ) (k : ℕ), HasDerivAt f df s → f s ≠ 0 → HasDerivAt (fun z ↦ (f z)⁻¹) (-df / (f s) ^ 2) s ∧ (-df / (f s) ^ 2) / (f s)⁻¹ = -(df / f s) ∧ ((k : ℂ) * f s ^ (k - 1) * df) / (f s ^ k) = (k : ℂ) * (df / f s)) ∧ (∀ (ι : Type) (S : Finset ι) (f : ι → ℂ → ℂ) (df : ι → ℂ) (s : ℂ), (∀ i ∈ S, HasDerivAt (f i) (df i) s ∧ f i s ≠ 0) → HasDerivAt (fun z ↦ ∏ i ∈ S, f i z) ((∏ i ∈ S, f i s) * ∑ i ∈ S, df i / f i s) s ∧ deriv (fun z ↦ ∏ i ∈ S, f i z) s / (∏ i ∈ S, f i s) = ∑ i ∈ S, df i / f i s) := by sorry

end OMA.S_mo_432190
