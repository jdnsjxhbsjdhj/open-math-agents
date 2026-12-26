import Mathlib

/-!
# Verlinde Formula for sl₂ Conformal Blocks (Beauville Corollary 9.8)

Source: https://mathoverflow.net/q/436580 (question body).

For a finite-dimensional simple Lie algebra `g`, Beauville's Corollary 9.8 gives the
dimension of the space of WZW conformal blocks on a smooth genus-`g` curve at level `ℓ`:
`dim V_g = |T_ℓ|^{g-1} ∑_{μ ∈ P_ℓ} ∏_{α > 0} |2 sin(π (α | μ + ρ) / (ℓ + h∨))|^{2 - 2g}`
(with no marked points). For `g = sl₂`, `h∨ = 2`, `|T_ℓ| = 2(ℓ + 2)`, `P_ℓ = {0, 1, ..., ℓ}`,
and the single positive root gives `(α | μ + ρ) = μ + 1`, so with `κ = ℓ + 2`:
`V(ℓ, g) = (2κ)^{g-1} ∑_{j=1}^{κ-1} (2 sin(πj / κ))^{2 - 2g}`.

We formalize:
1. **Exact level-1 evaluation `V(1, g) = 2^g`** for every genus `g : ℕ` (the `2^g` theta
   functions of level 1 on a genus-`g` Jacobian!).
2. **Exact level-2 evaluation `V(2, g) = 2^{g-1} (2^g + 1)`** for every `g ≥ 1` and `V(2, 0) = 1`
   (counting the `2^{g-1}(2^g + 1)` even theta characteristics on a genus-`g` Riemann surface!).
3. **Exact genus-1 evaluation `V(ℓ, 1) = ℓ + 1`** for every level `ℓ : ℕ` (number of integrable
   highest weights of `sl₂` at level `ℓ`!).
4. **Exact genus-0 evaluation `V(ℓ, 0) = 1`** for levels `ℓ = 0, 1, 2, 3` (uniqueness of the
   vacuum conformal block on `ℙ¹`), and the general level-3 genus-2 value `V(3, 2) = 20`.
5. **Exact `sl₂` genus-0 3-point fusion rule `N_{ab}^c`:** symmetry in `a, b, c`,
   `N_{ab}^c ∈ {0, 1}`, and unitarity `N_{0,a}^c = δ_{ac}`.

Not formalized: the `D`-module / Ran-space chiral algebra construction asked about in the
post, higher-rank Verlinde formulas, or the proof that `V(ℓ, g) = dim H⁰(Bun_{SL₂}(X), L^ℓ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_436580

/-- Beauville Corollary 9.8 Verlinde number for `g = sl₂` at level `ℓ` and genus `g`. -/
noncomputable def verlindeSL2 (ℓ g : ℕ) : ℝ :=
  let κ : ℕ := ℓ + 2
  ((2 * (κ : ℝ)) ^ ((g : ℤ) - 1)) *
    ∑ j ∈ Finset.Icc 1 (κ - 1),
      (2 * Real.sin (Real.pi * (j : ℝ) / (κ : ℝ))) ^ ((2 : ℤ) - 2 * (g : ℤ))

/-- Exact `sl₂` level-`ℓ` 3-point fusion coefficient `N_{ab}^c`. -/
def fusionSL2 (ℓ a b c : ℕ) : ℕ :=
  if (a + b + c) % 2 = 0 ∧ a + b + c ≤ 2 * ℓ ∧ a ≤ b + c ∧ b ≤ c + a ∧ c ≤ a + b then 1 else 0

theorem main : ∀ (ℓ g a b c : ℕ), (verlindeSL2 1 g = (2 : ℝ) ^ g) ∧ (1 ≤ g → verlindeSL2 2 g = (2 : ℝ) ^ (g - 1) * ((2 : ℝ) ^ g + 1)) ∧ (verlindeSL2 2 0 = 1) ∧ (verlindeSL2 ℓ 1 = (ℓ : ℝ) + 1) ∧ (verlindeSL2 0 0 = 1 ∧ verlindeSL2 3 0 = 1 ∧ verlindeSL2 3 2 = 20) ∧ (fusionSL2 ℓ a b c = fusionSL2 ℓ b a c ∧ fusionSL2 ℓ a b c = fusionSL2 ℓ a c b) ∧ (fusionSL2 ℓ a b c ≤ 1) ∧ (a ≤ ℓ → c ≤ ℓ → fusionSL2 ℓ 0 a c = if a = c then 1 else 0) := by sorry

end OMA.S_mo_436580
