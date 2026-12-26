import Mathlib

/-!
# On Short Sums Involving Fourier Coefficients of Maass Forms

Source: https://arxiv.org/abs/1804.09702

Following Jääsaari (arXiv:1804.09702, Theorem 2 and Section 6), we formalize the truncated
`GL(n)` Voronoi oscillatory sum `P(x; M)` and the asymptotic mean-square constant `B_f`.
Under the Rankin–Selberg partial-sum bound `∑_{m=1}^M ‖a(m)‖^2 ≤ C * M`, we state that
the series defining `B_f` converges and that for every rank `n ≥ 3`, `0 < θ < ε < 1/(2n)`,
and short-interval length `Δ(X)` with `X^(1 - 1/n + ε) ≤ Δ(X) ≤ X^(1 - ε)` for large `X`,
the dyadic mean square of the short-interval Voronoi difference satisfies
`(1/X) ∫_X^{2X} ‖P(x + Δ(X); ⌊X^θ⌋) - P(x; ⌊X^θ⌋)‖^2 dx ~ B_f * X^(1 - 1/n)` as `X → ∞`.
-/

namespace OMA.S_arxiv_1804_09702

open scoped Topology
open Filter

/-- The truncated `GL(n)` Voronoi oscillatory sum `P(x; M)` from arXiv:1804.09702 (Section 6). -/
noncomputable def voronoiMain (n : ℕ) (a : ℕ → ℂ) (M : ℕ) (x : ℝ) : ℂ :=
  ((x ^ ((1 : ℝ) / 2 - 1 / (2 * (n : ℝ))) / (Real.pi * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
    ∑ m ∈ Finset.Icc 1 M,
      (a m / (((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (n : ℝ))) : ℝ) : ℂ)) *
        ((Real.cos (2 * Real.pi * (n : ℝ) * (((m : ℝ) * x) ^ ((1 : ℝ) / (n : ℝ))) +
          ((n : ℝ) - 3) / 4 * Real.pi) : ℝ) : ℂ)

/-- The asymptotic mean-square constant `B_f` from Theorem 2 of arXiv:1804.09702. -/
noncomputable def meanSquareConst (n : ℕ) (a : ℕ → ℂ) : ℝ :=
  (1 / Real.pi ^ 2) * (((2 : ℝ) ^ ((2 : ℝ) - 1 / (n : ℝ)) - 1) / (2 * (n : ℝ) - 1)) *
    ∑' m : ℕ, ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))

theorem main :
    ∀ (n : ℕ), 3 ≤ n →
    ∀ (a : ℕ → ℂ),
    (∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 ≤ C * (M : ℝ)) →
    Summable (fun m : ℕ => ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) ∧
    ∀ (ε θ : ℝ), 0 < θ → θ < ε → ε < 1 / (2 * (n : ℝ)) →
    ∀ (Δ : ℝ → ℝ),
    (∀ᶠ X : ℝ in atTop,
      X ^ ((1 : ℝ) - 1 / (n : ℝ) + ε) ≤ Δ X ∧ Δ X ≤ X ^ ((1 : ℝ) - ε)) →
    Tendsto
      (fun X : ℝ =>
        ((1 / X) * ∫ x in X..(2 * X),
          ‖voronoiMain n a (Nat.floor (X ^ θ)) (x + Δ X) -
            voronoiMain n a (Nat.floor (X ^ θ)) x‖ ^ 2) /
        X ^ ((1 : ℝ) - 1 / (n : ℝ)))
      atTop (𝓝 (meanSquareConst n a)) := by
  sorry

end OMA.S_arxiv_1804_09702
