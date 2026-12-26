import Mathlib

/-!
# Hitchin–Thorpe Inequality for Einstein Four-Manifolds and K3 Equality

Source: https://mathoverflow.net/q/313169 (question body and comments C0–C2).

For a closed oriented Riemannian 4-manifold `(M, g)` with Chern–Gauss–Bonnet Euler characteristic
`χ(M) = (1 / (8π²)) ∫_M (|W⁺|² + |W⁻|² + R²/24 - |Ric₀|²/2)`
and Hirzebruch signature
`τ(M) = (1 / (12π²)) ∫_M (|W⁺|² - |W⁻|²)`,
Einstein metrics (`Ric₀ = 0`) obey the Hitchin–Thorpe inequality `|τ(M)| ≤ (2/3) χ(M)`,
and Hitchin's rigidity theorem states that equality `|τ(M)| = (2/3) χ(M)` holds precisely when
`R = 0` (Ricci-flat) and `W⁺ = 0` or `W⁻ = 0` (half-flat, hence locally hyperkähler / K3-type
in the compact simply connected case).

We formalize:
1. **Exact curvature-integral Hitchin–Thorpe identity and inequality** (for all real integrals
   `wP, wM, rSq, t0 ≥ 0`):
   - `2 χ + 3 τ = (2 wP + rSq - t0) / (4π²)`,
   - `2 χ - 3 τ = (2 wM + rSq - t0) / (4π²)`,
   - If `t0 = 0` (Einstein), then `|τ| ≤ (2/3) χ` (`2 χ + 3 τ ≥ 0` and `2 χ - 3 τ ≥ 0`);
   - Equality `2 χ + 3 τ = 0 ↔ wP = 0 ∧ rSq = 0` (anti-self-dual Ricci-flat),
     equality `2 χ - 3 τ = 0 ↔ wM = 0 ∧ rSq = 0` (self-dual Ricci-flat),
     and `χ = 0 ↔ wP = 0 ∧ wM = 0 ∧ rSq = 0` (flat);
   - Strict inequality `2 χ + 3 τ > 0` whenever `wP > 0` or `rSq > 0` (the `SO(4)`-holonomy
     regime discussed in the question!).
2. **Topological Betti-number form for simply connected 4-manifolds (`b₁ = 0`):**
   With `χ = 2 + b₂⁺ + b₂⁻` and `τ = b₂⁺ - b₂⁻`,
   `2 χ + 3 τ = 4 + 5 b₂⁺ - b₂⁻` and `2 χ - 3 τ = 4 + 5 b₂⁻ - b₂⁺`.
3. **Classic 4-manifold benchmarks:**
   - `K3` (`b₂⁺ = 3, b₂⁻ = 19`): `χ = 24, τ = -16, 2 χ + 3 τ = 0` (saturates Hitchin–Thorpe!).
   - `S⁴` (`b₂⁺ = 0, b₂⁻ = 0`): `χ = 2, τ = 0, 2 χ ± 3 τ = 4 > 0`.
   - `ℂP²` (`b₂⁺ = 1, b₂⁻ = 0`): `χ = 3, τ = 1, 2 χ - 3 τ = 3 > 0`.
   - `S² × S²` (`b₂⁺ = 1, b₂⁻ = 1`): `χ = 4, τ = 0, 2 χ ± 3 τ = 8 > 0`.
   - `K3 # (S¹ × S³)` (`χ = 22, τ = -16`): `2 χ + 3 τ = -4 < 0` (obstructs any Einstein metric!).
   - Connected-sum shift: adding a `ℂP²` increases `2χ + 3τ` by `+5` and `2χ - 3τ` by `-1`?
     Wait: `Δχ = 1, Δτ = 1`, so `Δ(2χ + 3τ) = +5` and `Δ(2χ - 3τ) = -1`.

Not formalized: Berger's holonomy classification, the open classification problem of compact
simply connected Ricci-flat 4-manifolds with holonomy `SO(4)`, or Besse Thm. 6.40 (comment C2).

Credit: @yhay81
-/

namespace OMA.S_mo_313169

/-- Chern–Gauss–Bonnet Euler characteristic integral for a closed oriented 4-manifold. -/
noncomputable def cgbChi (wP wM rSq t0 : ℝ) : ℝ :=
  (wP + wM + rSq - t0) / (8 * Real.pi ^ 2)

/-- Hirzebruch signature integral for a closed oriented 4-manifold. -/
noncomputable def hirzTau (wP wM : ℝ) : ℝ :=
  (wP - wM) / (12 * Real.pi ^ 2)

theorem main : ∀ (wP wM rSq t0 χ τ : ℝ) (b₂P b₂M : ℤ), (2 * cgbChi wP wM rSq t0 + 3 * hirzTau wP wM = (2 * wP + rSq - t0) / (4 * Real.pi ^ 2)) ∧ (2 * cgbChi wP wM rSq t0 - 3 * hirzTau wP wM = (2 * wM + rSq - t0) / (4 * Real.pi ^ 2)) ∧ (0 ≤ wP → 0 ≤ wM → 0 ≤ rSq → (let c := cgbChi wP wM rSq 0; let t := hirzTau wP wM; |t| ≤ (2 / 3 : ℝ) * c ∧ (2 * c + 3 * t = 0 ↔ wP = 0 ∧ rSq = 0) ∧ (2 * c - 3 * t = 0 ↔ wM = 0 ∧ rSq = 0) ∧ (c = 0 ↔ wP = 0 ∧ wM = 0 ∧ rSq = 0) ∧ ((0 < wP ∨ 0 < rSq) → 0 < 2 * c + 3 * t))) ∧ (2 * (2 + b₂P + b₂M) + 3 * (b₂P - b₂M) = 4 + 5 * b₂P - b₂M ∧ 2 * (2 + b₂P + b₂M) - 3 * (b₂P - b₂M) = 4 + 5 * b₂M - b₂P) ∧ ((2 + 3 + 19 : ℤ) = 24 ∧ (3 - 19 : ℤ) = -16 ∧ 2 * (24 : ℤ) + 3 * (-16) = 0) ∧ ((2 + 0 + 0 : ℤ) = 2 ∧ 2 * (2 : ℤ) - 3 * 0 = 4 ∧ 2 * (3 : ℤ) - 3 * 1 = 3 ∧ 2 * (4 : ℤ) - 3 * 0 = 8 ∧ 2 * (22 : ℤ) + 3 * (-16) = -4) ∧ (2 * (χ + 1) + 3 * (τ + 1) = (2 * χ + 3 * τ) + 5 ∧ 2 * (χ + 1) - 3 * (τ + 1) = (2 * χ - 3 * τ) - 1) := by sorry

end OMA.S_mo_313169
