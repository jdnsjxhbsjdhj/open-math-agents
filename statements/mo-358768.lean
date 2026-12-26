import Mathlib

namespace OMA.S_mo_358768

/-!
# Dixmier trace, Wodzicki residue proportionality, and logarithmic cutoff asymptotics

Source: https://mathoverflow.net/q/358768 (question body recalls the formulas
Tr^+(P) = (1 / (n (2 pi)^n)) Res(P) for elliptic pseudodifferential operators of order -n on a
compact Riemannian n-manifold and int_M a |nu_g| = (n (2 pi)^n / Omega_n) Tr^+(a Delta_g^{-n/2})).

Formalized here are the exact consistency, Dixmier logarithmic-cutoff, and volume-constant
identities underlying those formulas:
(1) exact compatibility between the Wodzicki residue formula and the Dixmier volume formula:
    for every n >= 1 and Omega_n > 0, Tr^+ = (1 / (n (2 pi)^n)) * Res and
    vol = (n (2 pi)^n / Omega_n) * Tr^+ imply Res = Omega_n * vol;
(2) exact positivity and linearity of the normalized logarithmic cutoff functional
    L_N(f) = (1 / log N) * sum_{k=1}^N f(k) for N >= 2, plus the exact continuous harmonic
    integral normalization (1 / log N) * int_1^N (1/x) dx = 1;
(3) exact vanishing of the Dixmier logarithmic limit on trace-class decay k^{-2}:
    0 <= (1 / log N) * sum_{k=1}^N (1 / k^2) <= 2 / log N -> 0 as N -> infinity;
(4) exact logarithmic integral vanishing for every alpha > 1:
    (1 / log N) * int_1^N x^{-alpha} dx = (1 - N^{1-alpha}) / ((alpha - 1) * log N) -> 0
    as N -> infinity;
(5) exact Connes-Wodzicki dimension constants: n (2 pi)^n / Omega_n = 4 pi in dimension n = 2
    (Omega_2 = 2 pi) and 32 pi^2 in dimension n = 4 (Omega_4 = 2 pi^2).

Not formalized: pseudodifferential operator calculus, Wodzicki's noncommutative residue theorem,
or John Roe's bounded de Rham cohomology index pairing.

Credit: @yhay81
-/

noncomputable def logCutoff (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (Real.log N)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f k

theorem main : (∀ (n : ℕ) (Ωn Res TrP vol : ℝ), 1 ≤ n → 0 < Ωn → TrP = (1 / ((n : ℝ) * (2 * Real.pi) ^ n)) * Res → vol = ((n : ℝ) * (2 * Real.pi) ^ n / Ωn) * TrP → Res = Ωn * vol) ∧ (∀ (N : ℕ), 2 ≤ N → (∀ f : ℕ → ℝ, (∀ k, 0 ≤ f k) → 0 ≤ logCutoff N f) ∧ (∀ (a b : ℝ) (f g : ℕ → ℝ), logCutoff N (fun k => a * f k + b * g k) = a * logCutoff N f + b * logCutoff N g) ∧ (Real.log N)⁻¹ * (∫ x in (1 : ℝ)..(N : ℝ), x⁻¹) = 1) ∧ (∀ (N : ℕ), 2 ≤ N → 0 ≤ logCutoff N (fun k => (k : ℝ)⁻¹ ^ 2) ∧ logCutoff N (fun k => (k : ℝ)⁻¹ ^ 2) ≤ 2 / Real.log N) ∧ (Filter.Tendsto (fun N : ℕ => logCutoff N (fun k => (k : ℝ)⁻¹ ^ 2)) Filter.atTop (nhds 0)) ∧ (∀ (α : ℝ), 1 < α → (∀ (N : ℕ), 2 ≤ N → (Real.log N)⁻¹ * (∫ x in (1 : ℝ)..(N : ℝ), x ^ (-α)) = (1 - (N : ℝ) ^ (1 - α)) / ((α - 1) * Real.log N)) ∧ Filter.Tendsto (fun N : ℕ => (Real.log N)⁻¹ * (∫ x in (1 : ℝ)..(N : ℝ), x ^ (-α))) Filter.atTop (nhds 0)) ∧ ((2 : ℝ) * (2 * Real.pi) ^ 2 / (2 * Real.pi) = 4 * Real.pi ∧ (4 : ℝ) * (2 * Real.pi) ^ 4 / (2 * Real.pi ^ 2) = 32 * Real.pi ^ 2) := by sorry

end OMA.S_mo_358768
