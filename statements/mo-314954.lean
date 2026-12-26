import Mathlib

/-!
# Analytic Rank Parity, the Gross–Zagier Rank-3 Mechanism, and Unbounded Analytic Rank over Multiquadratic Extensions

Source: https://mathoverflow.net/questions/314954
- Question & discussion: Asks for the highest proven analytic rank of an elliptic curve over `ℚ`,
  noting why the proven record over `ℚ` stops at analytic rank `3` (combining parity from the
  functional equation with Gross–Zagier vanishing of `L'(E, 1)`), whereas over number fields
  unbounded analytic rank is achieved via Artin factorization of the base-changed `L`-function
  over multiquadratic extensions into quadratic twists with odd parity (`w = -1`).

Conventions & Scope:
- A real-analytic/smooth `L`-function near the central point `s = 1` is modeled as a function
  `f : ℝ → ℝ` satisfying `Smooth f` (`∀ n : ℕ, Differentiable ℝ (iteratedDeriv n f)`).
- `HasVanishingOrderAtOne f r` means `∀ j < r, iteratedDeriv j f 1 = 0` (analytic rank `≥ r`),
  and `HasExactAnalyticRank f r` means `HasVanishingOrderAtOne f r ∧ iteratedDeriv r f 1 ≠ 0`.
- Part 1 (Functional Equation Parity & Gross–Zagier Rank-3 Upgrade):
  For any smooth completed `L`-function `Λ` satisfying `∀ s, Λ (2 - s) = w * Λ s` with `w = ±1`:
  1. Exact central derivative symmetry: `(-1)^k * iteratedDeriv k Λ 1 = w * iteratedDeriv k Λ 1`.
  2. Even parity (`w = 1`): all odd derivatives vanish at `1`, any exact analytic rank is even,
     and `Λ 1 = 0` automatically forces `HasVanishingOrderAtOne Λ 2`.
  3. Odd parity (`w = -1`): all even derivatives vanish at `1`, any exact analytic rank is odd,
     `HasVanishingOrderAtOne Λ 1` holds unconditionally, and the Gross–Zagier condition
     `deriv Λ 1 = 0` automatically forces `HasVanishingOrderAtOne Λ 3` (analytic rank `≥ 3`).
- Part 2 (Gamma-Factor Invariance of Analytic Rank):
  For smooth `γ, L : ℝ → ℝ` with `γ 1 ≠ 0` and `Λ s = γ s * L s`:
  1. `HasVanishingOrderAtOne Λ r ↔ HasVanishingOrderAtOne L r`.
  2. When `HasVanishingOrderAtOne L r`, `iteratedDeriv r Λ 1 = γ 1 * iteratedDeriv r L 1`,
     hence `HasExactAnalyticRank Λ r ↔ HasExactAnalyticRank L r`.
  3. Combining with Part 1, `L` itself inherits parity, automatic rank `≥ 1` (`w = -1`),
     automatic rank `≥ 2` (`w = 1 ∧ L 1 = 0`), and Gross–Zagier rank `≥ 3` (`w = -1 ∧ deriv L 1 = 0`).
- Part 3 (Artin / Product Factorization Additivity of Analytic Rank):
  For any finite family of smooth functions `L : ι → ℝ → ℝ` and `S : Finset ι`:
  1. If `∀ i ∈ S, HasVanishingOrderAtOne (L i) (r i)`, then `P s = ∏ i ∈ S, L i s` satisfies
     `HasVanishingOrderAtOne P (∑ i ∈ S, r i)` and the exact multinomial leading-derivative law
     `iteratedDeriv (∑ i ∈ S, r i) P 1 = ((∑ i ∈ S, r i).factorial : ℝ) / (∏ i ∈ S, ((r i).factorial : ℝ)) * ∏ i ∈ S, iteratedDeriv (r i) (L i) 1`.
  2. In particular, if `∀ i ∈ S, HasExactAnalyticRank (L i) (r i)`, then
     `HasExactAnalyticRank P (∑ i ∈ S, r i)`.
- Part 4 (Multiquadratic Root-Number Parity Count & Unbounded Analytic Rank over Number Fields):
  For `n : ℕ`, base root number `w0 ∈ {-1, 1}`, and generator twist signs `ε : Fin n → {-1, 1}`,
  defining `twistRootNumber w0 ε v = w0 * ∏ i, if v i then ε i else 1` over `v : Fin n → Bool`:
  1. If `∃ i, ε i = -1`, then exactly `2^(n - 1)` of the `2^n` quadratic twists have root number `-1`.
  2. If `(∀ i, ε i = 1) ∧ w0 = -1`, then all `2^n` twists have root number `-1`.
  3. Consequently, for any Artin-factored multiquadratic base-change `L`-function
     `L_K s = ∏ v, L v s` whose completed twists `γ v * L v` (`γ v 1 ≠ 0`) satisfy the functional
     equation with sign `twistRootNumber w0 ε v`, `L_K` has analytic rank `≥ 2^(n - 1)` whenever
     some generator flips the root number (and `≥ 2^n` when all twists have sign `-1`).
- Not formalized: Modularity of elliptic curves over `ℚ`, the Gross–Zagier height formula itself,
  and Elkies' explicit rank-28 elliptic curve over `ℚ`.
-/

namespace OMA.S_mo_314954

/-- A function `f : ℝ → ℝ` all of whose iterated derivatives are everywhere differentiable. -/
def Smooth (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n f)

/-- `f` vanishes to order at least `r` at the central point `s = 1`. -/
def HasVanishingOrderAtOne (f : ℝ → ℝ) (r : ℕ) : Prop :=
  ∀ j < r, iteratedDeriv j f 1 = 0

/-- `f` has exact analytic rank (order of vanishing) `r` at `s = 1`. -/
def HasExactAnalyticRank (f : ℝ → ℝ) (r : ℕ) : Prop :=
  HasVanishingOrderAtOne f r ∧ iteratedDeriv r f 1 ≠ 0

/-- Root number of the quadratic twist indexed by `v : Fin n → Bool` in a multiquadratic extension
with base root number `w0` and generator twist signs `ε : Fin n → ℝ`. -/
def twistRootNumber {n : ℕ} (w0 : ℝ) (ε : Fin n → ℝ) (v : Fin n → Bool) : ℝ :=
  w0 * ∏ i : Fin n, if v i then ε i else 1

theorem main :
    -- Part 1: Functional equation parity and Gross–Zagier rank-3 mechanism for completed L-functions
    (∀ (Λ : ℝ → ℝ) (w : ℝ), Smooth Λ → (w = 1 ∨ w = -1) → (∀ s : ℝ, Λ (2 - s) = w * Λ s) →
      (∀ k : ℕ, (-1 : ℝ) ^ k * iteratedDeriv k Λ 1 = w * iteratedDeriv k Λ 1) ∧
      (w = 1 →
        (∀ m : ℕ, iteratedDeriv (2 * m + 1) Λ 1 = 0) ∧
        (∀ r : ℕ, HasExactAnalyticRank Λ r → Even r) ∧
        (Λ 1 = 0 → HasVanishingOrderAtOne Λ 2)) ∧
      (w = -1 →
        (∀ m : ℕ, iteratedDeriv (2 * m) Λ 1 = 0) ∧
        (∀ r : ℕ, HasExactAnalyticRank Λ r → Odd r) ∧
        HasVanishingOrderAtOne Λ 1 ∧
        (deriv Λ 1 = 0 → HasVanishingOrderAtOne Λ 3))) ∧
    -- Part 2: Gamma-factor invariance and transfer of parity / Gross–Zagier rank-3 to L(s)
    (∀ (γ L : ℝ → ℝ), Smooth γ → Smooth L → γ 1 ≠ 0 →
      (∀ r : ℕ, HasVanishingOrderAtOne (fun s => γ s * L s) r ↔ HasVanishingOrderAtOne L r) ∧
      (∀ r : ℕ, HasVanishingOrderAtOne L r →
        iteratedDeriv r (fun s => γ s * L s) 1 = γ 1 * iteratedDeriv r L 1) ∧
      (∀ r : ℕ, HasExactAnalyticRank (fun s => γ s * L s) r ↔ HasExactAnalyticRank L r) ∧
      (∀ w : ℝ, (w = 1 ∨ w = -1) → (∀ s : ℝ, γ (2 - s) * L (2 - s) = w * (γ s * L s)) →
        (w = 1 → (∀ r : ℕ, HasExactAnalyticRank L r → Even r) ∧
          (L 1 = 0 → HasVanishingOrderAtOne L 2)) ∧
        (w = -1 → (∀ r : ℕ, HasExactAnalyticRank L r → Odd r) ∧
          HasVanishingOrderAtOne L 1 ∧
          (deriv L 1 = 0 → HasVanishingOrderAtOne L 3)))) ∧
    -- Part 3: Artin / product factorization additivity and multinomial leading derivative
    (∀ (ι : Type) (S : Finset ι) (L : ι → ℝ → ℝ) (r : ι → ℕ),
      (∀ i ∈ S, Smooth (L i)) →
      (∀ i ∈ S, HasVanishingOrderAtOne (L i) (r i)) →
      HasVanishingOrderAtOne (fun s => ∏ i ∈ S, L i s) (∑ i ∈ S, r i) ∧
      iteratedDeriv (∑ i ∈ S, r i) (fun s => ∏ i ∈ S, L i s) 1 =
        (((∑ i ∈ S, r i).factorial : ℝ) / (∏ i ∈ S, ((r i).factorial : ℝ))) *
          ∏ i ∈ S, iteratedDeriv (r i) (L i) 1 ∧
      ((∀ i ∈ S, HasExactAnalyticRank (L i) (r i)) →
        HasExactAnalyticRank (fun s => ∏ i ∈ S, L i s) (∑ i ∈ S, r i))) ∧
    -- Part 4: Multiquadratic twist root-number parity count and unbounded analytic rank
    (∀ (n : ℕ) (w0 : ℝ) (ε : Fin n → ℝ),
      (w0 = 1 ∨ w0 = -1) → (∀ i : Fin n, ε i = 1 ∨ ε i = -1) →
      ((∃ i : Fin n, ε i = -1) →
        (Finset.univ.filter (fun v : Fin n → Bool => twistRootNumber w0 ε v = -1)).card =
          2 ^ (n - 1)) ∧
      ((∀ i : Fin n, ε i = 1) → w0 = -1 →
        (Finset.univ.filter (fun v : Fin n → Bool => twistRootNumber w0 ε v = -1)).card =
          2 ^ n) ∧
      (∀ (γ L : (Fin n → Bool) → ℝ → ℝ),
        (∀ v, Smooth (γ v)) → (∀ v, Smooth (L v)) → (∀ v, γ v 1 ≠ 0) →
        (∀ v s, γ v (2 - s) * L v (2 - s) = twistRootNumber w0 ε v * (γ v s * L v s)) →
        ((∃ i : Fin n, ε i = -1) →
          HasVanishingOrderAtOne (fun s => ∏ v : Fin n → Bool, L v s) (2 ^ (n - 1))) ∧
        ((∀ i : Fin n, ε i = 1) → w0 = -1 →
          HasVanishingOrderAtOne (fun s => ∏ v : Fin n → Bool, L v s) (2 ^ n)))) := by
  sorry

end OMA.S_mo_314954
