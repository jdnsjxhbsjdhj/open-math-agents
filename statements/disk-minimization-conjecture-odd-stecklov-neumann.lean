import Mathlib

/-!
# Disk minimization conjecture for odd Steklov-Neumann eigenvalues

Source: https://arxiv.org/abs/2509.15975
(Chiu-Yen Kao, Braxton Osting, Chee Han Tan, and Robert Viator, Extremal Steklov-Neumann
eigenvalues, SIAM J. Control Optim. 64 (2026), 2139-2162, Conjecture 1.6(1), odd-index case
`k ≥ 3`; see also Jihua Sun, https://arxiv.org/abs/2612.11040, 2026)
Credit: @TurtlesMaster1

Let `D ⊂ ℝ²` be the open unit disk with boundary `∂D` parametrized by angle `θ ∈ [0, 2π)`. For
`0 < α < 1` and a measurable subset `Γ ⊆ [0, 2π)` of arc length `|Γ| = 2π α`, the weak
Steklov-Neumann eigenproblem seeks `u ∈ H¹(D) \ {0}` satisfying
`∫_D ∇u · ∇v dx = σ ∫_Γ u v dθ` for all `v ∈ H¹(D)`, with eigenvalues
`0 = σ₀(Γ) < σ₁(Γ) ≤ σ₂(Γ) ≤ ...` repeated according to multiplicity.

Since the harmonic extension minimizes Dirichlet energy for prescribed boundary trace on `∂D`,
the Rayleigh quotient on `H¹(D)` reduces to harmonic functions on `D`, whose boundary traces
`u(θ) = a₀ + ∑_{n ≥ 1} (a_n cos(n θ) + b_n sin(n θ))` have Dirichlet energy
`∫_D |∇u|² dx = π ∑_{n ≥ 1} n (a_n² + b_n²)`. Because finite trigonometric polynomials are dense
in `H^{1/2}(∂D)` (which continuously embeds into `L²(Γ)`), the Courant-Fischer min-max formula
over `(k + 1)`-dimensional subspaces of finite trigonometric polynomials injecting into `L²(Γ)`
equals `σ_k(Γ)` exactly.

For `m ≥ 1`, `symArcs α m` represents `ℐ_α^m ⊂ ∂D`, the union of `m` equal arcs of length
`2π α / m` centered at `e^{2πi j / m}` (`j = 0, ..., m - 1`). The conjecture asserts that for
every odd integer `k ≥ 3`, every `0 < α < 1`, and every measurable `Γ ⊆ [0, 2π)` of measure
`2π α`, `σ_k(Γ) ≥ σ_k(ℐ_α^{k+1})`, with equality only if `Γ` agrees with a rotation of
`ℐ_α^{k+1}` up to a set of measure zero.
-/

namespace OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

open BigOperators MeasureTheory

/-- Finite real trigonometric polynomials `a₀ + ∑_{n ≥ 1} a_n cos(n θ) + ∑_{n ≥ 0} b_n sin((n+1) θ)`,
represented uniquely by `(a, b) : (ℕ →₀ ℝ) × (ℕ →₀ ℝ)`. -/
abbrev TrigPoly := (ℕ →₀ ℝ) × (ℕ →₀ ℝ)

/-- Evaluation of a trigonometric polynomial at angle `θ ∈ ℝ`. -/
noncomputable def trigEval (p : TrigPoly) (θ : ℝ) : ℝ :=
  p.1.sum (fun n a => a * Real.cos ((n : ℝ) * θ)) +
    p.2.sum (fun n b => b * Real.sin (((n + 1 : ℕ) : ℝ) * θ))

/-- Dirichlet energy `∫_D |∇u|² dx = π ∑_{n ≥ 1} n (a_n² + b_n²)` of the harmonic extension of
`p` to the open unit disk `D`. -/
noncomputable def dirichletEnergy (p : TrigPoly) : ℝ :=
  Real.pi *
    (p.1.sum (fun n a => (n : ℝ) * a ^ 2) +
      p.2.sum (fun n b => ((n + 1 : ℕ) : ℝ) * b ^ 2))

/-- Boundary `L²(Γ)` squared norm `∫_Γ u(θ)² dθ`. -/
noncomputable def bdryL2 (Γ : Set ℝ) (p : TrigPoly) : ℝ :=
  ∫ θ in Γ, (trigEval p θ) ^ 2

/-- Maximum Rayleigh quotient on the span of a `(k + 1)`-tuple `u` of trigonometric polynomials. -/
noncomputable def rayleighMax (k : ℕ) (Γ : Set ℝ) (u : Fin (k + 1) → TrigPoly) : ℝ :=
  sSup {r : ℝ | ∃ c : Fin (k + 1) → ℝ, c ≠ 0 ∧
    r = dirichletEnergy (∑ j : Fin (k + 1), c j • u j) /
      bdryL2 Γ (∑ j : Fin (k + 1), c j • u j)}

/-- The `k`-th nontrivial Steklov-Neumann eigenvalue `σ_k(Γ)` on the unit disk via the
Courant-Fischer min-max principle over `(k + 1)`-dimensional subspaces of trigonometric
polynomials injecting into `L²(Γ)`. -/
noncomputable def steklovEig (k : ℕ) (Γ : Set ℝ) : ℝ :=
  sInf {m : ℝ | ∃ u : Fin (k + 1) → TrigPoly,
    (∀ c : Fin (k + 1) → ℝ, c ≠ 0 → 0 < bdryL2 Γ (∑ j : Fin (k + 1), c j • u j)) ∧
    m = rayleighMax k Γ u}

/-- The symmetric union `ℐ_α^m ⊂ [0, 2π)` of `m` equal arcs of length `2π α / m` centered at
`2π j / m` (`j = 0, ..., m - 1`, wrapping modulo `2π`). -/
def symArcs (α : ℝ) (m : ℕ) : Set ℝ :=
  {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
    ∃ j : ℤ, |θ - 2 * Real.pi * (j : ℝ) / (m : ℝ)| ≤ Real.pi * α / (m : ℝ)}

/-- Rotation of a subset `S ⊆ [0, 2π)` by angle `ϕ` modulo `2π`. -/
def rotSet (ϕ : ℝ) (S : Set ℝ) : Set ℝ :=
  {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
    ∃ n : ℤ, θ - ϕ + 2 * Real.pi * (n : ℝ) ∈ S}

/-- Disk minimization conjecture for odd Steklov-Neumann eigenvalues: for every odd `k ≥ 3`,
every `0 < α < 1`, and every measurable `Γ ⊆ [0, 2π)` with `|Γ| = 2π α`,
`σ_k(Γ) ≥ σ_k(ℐ_α^{k+1})`, with equality only if `Γ` is a rotation of `ℐ_α^{k+1}` up to a set
of measure zero. -/
theorem main :
    ∀ (k : ℕ), 3 ≤ k → Odd k →
      ∀ (α : ℝ), 0 < α → α < 1 →
        ∀ (Γ : Set ℝ),
          Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) →
          MeasurableSet Γ →
          volume Γ = ENNReal.ofReal (2 * Real.pi * α) →
          steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
          (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
            ∃ ϕ : ℝ,
              volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
              volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) := by
  sorry

end OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
