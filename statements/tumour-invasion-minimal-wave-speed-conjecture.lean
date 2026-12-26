import Mathlib

/-!
# Minimal travelling-wave speed in a tumour invasion model with degenerate cross-dependent diffusion

Source: https://arxiv.org/abs/2107.11106
(Chloé Colson, Faustino Sánchez-Garduño, Helen M. Byrne, Philip K. Maini, and Tommaso Lorenzi,
Travelling-wave analysis of a model of tumour invasion with degenerate, cross-dependent diffusion,
2021, Lemma 3.1 and Conjecture 1 / Conjecture 3.17)
Credit: @TurtlesMaster1

For parameters `κ > 0` and wave speed `c > 0`, consider the desingularised travelling-wave ODE
system (2.11a)-(2.11c) for `(n, p, m) : ℝ → ℝ³`:
- `n' = p`,
- `p' = -c p - (1 - n) n (1 - m)`,
- `m' = (κ / c) m (1 - m) n`.

Set `λ₂ = (-c + √(c² + 4)) / 2 > 0`, `λ₃ = κ / c > 0`, and `μ = min(λ₂, λ₃) > 0`. By Lemma 3.1,
for each shooting parameter `α ≥ 0` there is a unique solution `(n_{α,c}, p_{α,c}, m_{α,c})`
satisfying as `y → -∞`:
- `n(y) = 1 - e^{λ₂ y} + O(e^{(λ₂ + μ) y})`,
- `p(y) = -λ₂ e^{λ₂ y} + O(e^{(λ₂ + μ) y})`,
- `m(y) = α e^{λ₃ y} + O(e^{(λ₃ + μ) y})`.

Define `T(α, c) = sup {y₀ ∈ ℝ : n_{α,c}(y) > 0 for all y < y₀}`. Since `n > 0` on `ℝ` forces
`0 < n < 1`, `0 ≤ m ≤ 1`, and bounded `p < 0` on all of `ℝ`, `T(α, c) = +∞` holds if and only if
the Lemma 3.1 solution extends globally to `ℝ` with `n(y) > 0` everywhere (`HasGlobalPosSol`).
Set `α₀(c) = inf {α > 0 : T(α, c) = +∞}` and
`α₁(c) = inf {α > α₀(c) : T(α, c) = +∞ ∧ lim_{y → +∞} m_{α,c}(y) = 1}`.

Conjecture 1 asserts that for every `κ > 0`, `m̄ ∈ (0, 1 / (κ + 1)]`, and `c ≥ 2 √(1 - m̄)`, there
exists a unique `α' ∈ [α₀(c), α₁(c))` such that `(n_{α',c}, p_{α',c}, m_{α',c})(y) → (0, 0, m̄)`
as `y → +∞`, and moreover if `c = 2 √(1 - m̄)` then `α' = α₀(c)`.
-/

namespace OMA.S_tumour_invasion_minimal_wave_speed_conjecture

open Filter Topology

/-- State space `ℝ³` for `(n, p, m)`. -/
abbrev State := ℝ × ℝ × ℝ

/-- Right-hand side of the desingularised travelling-wave ODE system (2.11a)-(2.11c). -/
noncomputable def odeRHS (κ c : ℝ) (u : State) : State :=
  let n := u.1
  let p := u.2.1
  let m := u.2.2
  (p, -c * p - (1 - n) * n * (1 - m), (κ / c) * m * (1 - m) * n)

/-- Positive unstable eigenvalue `λ₂ = (-c + √(c² + 4)) / 2` at `(1, 0, 0)`. -/
noncomputable def lam2 (c : ℝ) : ℝ :=
  (-c + Real.sqrt (c ^ 2 + 4)) / 2

/-- Positive eigenvalue `λ₃ = κ / c` at `(1, 0, 0)`. -/
noncomputable def lam3 (κ c : ℝ) : ℝ :=
  κ / c

/-- `u : ℝ → ℝ³` is a global solution of (2.11a)-(2.11c) satisfying the Lemma 3.1 asymptotics for
shooting parameter `α` as `y → -∞` and maintaining `n(y) > 0` for all `y ∈ ℝ`
(equivalently `T(α, c) = +∞`). -/
def HasGlobalPosSol (κ c α : ℝ) (u : ℝ → State) : Prop :=
  (∀ y : ℝ, HasDerivAt u (odeRHS κ c (u y)) y) ∧
  (∀ y : ℝ, 0 < (u y).1) ∧
  let l2 := lam2 c
  let l3 := lam3 κ c
  let mu := min l2 l3
  ∃ C M : ℝ, ∀ y : ℝ, y ≤ M →
    |(u y).1 - (1 - Real.exp (l2 * y))| ≤ C * Real.exp ((l2 + mu) * y) ∧
    |(u y).2.1 - (-l2 * Real.exp (l2 * y))| ≤ C * Real.exp ((l2 + mu) * y) ∧
    |(u y).2.2 - α * Real.exp (l3 * y)| ≤ C * Real.exp ((l3 + mu) * y)

/-- Threshold `α₀(c) = inf {α > 0 : T(α, c) = +∞}`. -/
noncomputable def alpha0 (κ c : ℝ) : ℝ :=
  sInf {α : ℝ | 0 < α ∧ ∃ u : ℝ → State, HasGlobalPosSol κ c α u}

/-- Upper threshold `α₁(c) = inf {α > α₀(c) : T(α, c) = +∞ ∧ m_∞(α, c) = 1}`. -/
noncomputable def alpha1 (κ c : ℝ) : ℝ :=
  sInf {α : ℝ | alpha0 κ c < α ∧
    ∃ u : ℝ → State,
      HasGlobalPosSol κ c α u ∧
      Tendsto (fun y : ℝ => (u y).2.2) atTop (𝓝 (1 : ℝ))}

/-- Conjecture 1 of Colson, Sánchez-Garduño, Byrne, Maini, and Lorenzi (arXiv:2107.11106): for
every `κ > 0`, `m̄ ∈ (0, 1 / (κ + 1)]`, and `c ≥ 2 √(1 - m̄)`, there is a unique
`α' ∈ [α₀(c), α₁(c))` whose Lemma 3.1 solution converges to `(0, 0, m̄)` as `y → +∞`, and
when `c = 2 √(1 - m̄)` this unique shooting parameter is `α' = α₀(c)`. -/
theorem main :
    ∀ (κ mBar : ℝ), 0 < κ → 0 < mBar → mBar ≤ 1 / (κ + 1) →
      ∀ (c : ℝ), 2 * Real.sqrt (1 - mBar) ≤ c →
        (∃! α' : ℝ,
          alpha0 κ c ≤ α' ∧ α' < alpha1 κ c ∧
          ∃ u : ℝ → State,
            HasGlobalPosSol κ c α' u ∧
            Tendsto u atTop (𝓝 ((0 : ℝ), (0 : ℝ), mBar))) ∧
        (c = 2 * Real.sqrt (1 - mBar) →
          ∃ u : ℝ → State,
            HasGlobalPosSol κ c (alpha0 κ c) u ∧
            Tendsto u atTop (𝓝 ((0 : ℝ), (0 : ℝ), mBar))) := by
  sorry

end OMA.S_tumour_invasion_minimal_wave_speed_conjecture
