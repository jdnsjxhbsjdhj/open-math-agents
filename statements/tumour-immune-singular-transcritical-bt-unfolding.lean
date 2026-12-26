import Mathlib

/-!
# Unfolding of the singular transcritical Bogdanov-Takens organising centre in a tumour-immune model

Source: https://arxiv.org/abs/2609.26327
(Timothy Earl Figueroa Lapuz and Martin Wechselberger, Escape, Oscillatory Relapse or Elimination:
A Geometric Blow-up Analysis of a Tumour Model with Singular Bifurcations, September 2026,
Equation (3), Sections 6.2.1 and 7)
Credit: @TurtlesMaster1

Consider the three-dimensional dimensionless tumour-immune system of Kuznetsov et al. and
Osojnik et al. in the non-standard singular perturbation form (Equation (3) of arXiv:2609.26327):
- `E' = -(M + δ)(E M - ε C) - ε² β₁ E (M + δ) + ε³ (α₂ C + α₁ (M + δ) - γ₁ (M + δ) C)`
- `M' = -(M + δ)(E M - ε C) + ε² (M + δ)(β₂ M (1 - M) - γ₂ C)`
- `C' = (M + δ)(E M - ε C)`
for `(E, M, C) ∈ [0, ∞)³`, with fixed positive parameters `β₂, γ₂, δ, α₂, γ₁ > 0` satisfying
`K := α₂ / δ - γ₁ > 0` and `β₂ ≠ γ₂`, and small positive unfolding parameters
`(α₁, β₁, ε) ∈ (0, ∞)³` tending to `(0, 0, 0)`.

The uniqueness part of the conjectured singular transcritical Bogdanov-Takens (stBT) unfolding
problem asks whether, for every such fixed `(β₂, γ₂, δ, α₂, γ₁)`, there exist a neighborhood
`U ⊂ [0, ∞)³` of `(0, 0, 0)` in state space and a neighborhood `V ⊂ (0, ∞)³` of `(0, 0, 0)` in
parameter space (equivalently, radii `rU > 0` and `rV > 0` defining `[0, rU)³` and `(0, rV)³`,
which form neighborhood bases at `(0, 0, 0)`) such that for every `(α₁, β₁, ε) ∈ (0, rV)³`,
system (3) has at most one non-constant periodic orbit contained in `(0, rU)³` (i.e., any two
non-constant periodic solutions contained in `(0, rU)³` trace the same orbit `Set.range`).
-/

namespace OMA.S_tumour_immune_singular_transcritical_bt_unfolding

/-- State space `ℝ³` for `(E, M, C)`. -/
abbrev State := ℝ × ℝ × ℝ

/-- Right-hand side of Equation (3) of Lapuz and Wechselberger (arXiv:2609.26327). -/
def vectorField (β2 γ2 δ α2 γ1 α1 β1 ε : ℝ) (x : State) : State :=
  let E := x.1
  let M := x.2.1
  let C := x.2.2
  let r := (M + δ) * (E * M - ε * C)
  ( -r - ε ^ 2 * β1 * E * (M + δ) + ε ^ 3 * (α2 * C + α1 * (M + δ) - γ1 * (M + δ) * C),
    -r + ε ^ 2 * (M + δ) * (β2 * M * (1 - M) - γ2 * C),
    r )

/-- `γ : ℝ → ℝ³` is a non-constant periodic solution of Equation (3). -/
def IsNonConstPeriodicOrbit (β2 γ2 δ α2 γ1 α1 β1 ε : ℝ) (γ : ℝ → State) : Prop :=
  (∀ t : ℝ, HasDerivAt γ (vectorField β2 γ2 δ α2 γ1 α1 β1 ε (γ t)) t) ∧
  (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, γ (t + T) = γ t) ∧
  (∃ t1 t2 : ℝ, γ t1 ≠ γ t2)

/-- `x = (E, M, C)` lies in the positive open cube `(0, r)³`. -/
def InPosCube (r : ℝ) (x : State) : Prop :=
  0 < x.1 ∧ x.1 < r ∧ 0 < x.2.1 ∧ x.2.1 < r ∧ 0 < x.2.2 ∧ x.2.2 < r

/-- Uniqueness of non-constant periodic orbits near the conjectured singular transcritical
Bogdanov-Takens organising centre `(E, M, C) = (0, 0, 0)` as `(α₁, β₁, ε) → (0, 0, 0)`. -/
theorem main :
    ∀ (β2 γ2 δ α2 γ1 : ℝ),
      0 < β2 → 0 < γ2 → 0 < δ → 0 < α2 → 0 < γ1 →
      0 < α2 / δ - γ1 →
      β2 ≠ γ2 →
      ∃ rU rV : ℝ,
        0 < rU ∧ 0 < rV ∧
        ∀ (α1 β1 ε : ℝ),
          0 < α1 → α1 < rV →
          0 < β1 → β1 < rV →
          0 < ε → ε < rV →
          ∀ (γa γb : ℝ → State),
            IsNonConstPeriodicOrbit β2 γ2 δ α2 γ1 α1 β1 ε γa →
            IsNonConstPeriodicOrbit β2 γ2 δ α2 γ1 α1 β1 ε γb →
            (∀ t : ℝ, InPosCube rU (γa t)) →
            (∀ t : ℝ, InPosCube rU (γb t)) →
            Set.range γa = Set.range γb := by
  sorry

end OMA.S_tumour_immune_singular_transcritical_bt_unfolding
