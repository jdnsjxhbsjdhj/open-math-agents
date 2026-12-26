import Mathlib

namespace OMA.S_mo_249950

/-!
# Picard-Lefschetz logarithmic monodromy, IR cutoff integrals, and KLN cancellation model

Source: https://mathoverflow.net/q/249950 (question body compares Picard-Lefschetz period
expansions sum a_k t^alpha (log t)^k under t |-> t e^{2 pi i} with QED infrared log terms
log(q^2 / m^2) and KLN cancellation; comment [C0] points out that QFT logs come from
integrals of 1/t between cutoffs).

Formalized here are the exact algebraic and analytic mechanisms behind both paragraphs:
(1) exact logarithmic cutoff integral (confirming comment [C0]): for 0 < mu < Lam,
    int_mu^Lam t^{-1} dt = log(Lam / mu) = log Lam - log mu, which diverges to +infty both
    as mu -> 0+ (IR divergence) and as Lam -> +infty (UV divergence);
(2) exact Picard-Lefschetz shift operator T(P)(L) = P(L + 2 pi i) on logarithmic polynomials:
    for every k in N, (L + 2 pi i)^k = sum_{j=0}^k C(k, j) (2 pi i)^{k - j} L^j, and the
    variation operator (T - I) is strictly nilpotent on the degree-k basis (e.g. exact 2x2
    Jordan block M = [[1, 2 pi i], [0, 1]] satisfies (M - I)^2 = 0 and M != I);
(3) exact KLN-type IR divergence cancellation model: subtracting the singular counterterm
    t^{-1} - (1 + t)^{-1} from t^{-1} yields int_mu^Lam (1 + t)^{-1} dt = log((1 + Lam) / (1 + mu)),
    which converges to the finite limit log(1 + Lam) as mu -> 0+.

Not formalized: Feynman diagram amplitude evaluation in QED or the full Picard-Lefschetz
monodromy theorem for isolated hypersurface singularities.

Credit: @yhay81
-/

theorem main : (∀ (μ Lam : ℝ), 0 < μ → μ < Lam → (∫ t in μ..Lam, t⁻¹) = Real.log (Lam / μ)) ∧ (∀ (Lam : ℝ), 0 < Lam → Filter.Tendsto (fun μ : ℝ => ∫ t in μ..Lam, t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧ (∀ (μ : ℝ), 0 < μ → Filter.Tendsto (fun Lam : ℝ => ∫ t in μ..Lam, t⁻¹) Filter.atTop Filter.atTop) ∧ (∀ (k : ℕ) (L : ℂ), (L + 2 * (Real.pi : ℂ) * Complex.I) ^ k = ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * L ^ j * (2 * (Real.pi : ℂ) * Complex.I) ^ (k - j)) ∧ (let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 2 * (Real.pi : ℂ) * Complex.I], ![0, 1]]; M ≠ 1 ∧ (M - 1) * (M - 1) = 0) ∧ (∀ (Lam : ℝ), 0 < Lam → Filter.Tendsto (fun μ : ℝ => (∫ t in μ..Lam, t⁻¹) - ∫ t in μ..Lam, (t⁻¹ - (1 + t)⁻¹)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (1 + Lam)))) := by sorry

end OMA.S_mo_249950
