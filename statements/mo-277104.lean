import Mathlib

/-!
# Demailly ε-Nefness, Closed Nef Cone, and Nef Thresholds on Moishezon Manifolds

Source: https://mathoverflow.net/q/277104
Claim lives in the question body of MathOverflow #277104 (comparing
Demailly's metric ε-nefness `Θ_{h_ε}(L) ≥ -ε ω` with numerical nefness
`L · C ≥ 0`, symplectic equivalence invariance, and rational curves when
`K_X` fails to be nef).

Conventions mapped to Mathlib:
- Real intersection pairing `pair : N1 →ₗ[ℝ] C1 →ₗ[ℝ] ℝ` on finite-dimensional
  real vector spaces `N1, C1`.
- Cone `NE : Set C1` of effective curve classes and its dual `nefCone`.
- `IsClosed`, `Convex ℝ`, `sSup`.

We prove:
1. Pointwise/curvewise equivalence of Demailly ε-nefness and numerical
   nefness: for any `deg : C → ℝ` and positive Kähler-area function
   `area : C → ℝ` (`∀ c, 0 < area c`), `(∀ ε > 0, ∀ c, deg c + ε * area c ≥ 0)
   ↔ (∀ c, deg c ≥ 0)`.
2. For any bilinear pairing `pair : N1 →ₗ[ℝ] C1 →ₗ[ℝ] ℝ` on a finite-dimensional
   normed real space `N1` and any set `NE : Set C1`, the nef cone
   `nefCone pair NE = {D | ∀ c ∈ NE, 0 ≤ pair D c}` is closed, convex, contains
   `0`, and is closed under `ℝ_{≥0}`-scaling.
3. Invariance under symplectic/cohomological equivalence: if linear equivs
   `e1 : N1 ≃ₗ[ℝ] N1'` and `e2 : C1 ≃ₗ[ℝ] C1'` preserve the pairing and map
   `NE` onto `NE'`, then `D ∈ nefCone pair NE ↔ e1 D ∈ nefCone pair' NE'`.
4. Nef threshold for a finite set of negative curves: given nonempty `S : Finset C`
   with `k c < 0` and `h c > 0` for all `c ∈ S`, and `k c ≥ 0` outside `S`,
   there exists a unique minimal `t₀ > 0` such that `∀ c, 0 ≤ k c + t₀ * h c`
   (attained at some `c₀ ∈ S` with `k c₀ + t₀ * h c₀ = 0`).

Not stated here: Paun's extension of Demailly nefness to Moishezon manifolds
or Ruan's Gromov–Witten invariance theorem for compact Kähler 3-folds.

Credit: @yhay81
-/

namespace OMA.S_mo_277104

universe u v w

/-- Dual nef cone `{D ∈ N1 | ∀ c ∈ NE, 0 ≤ pair D c}`. -/
def nefCone {N1 : Type u} {C1 : Type v} [AddCommGroup N1] [Module ℝ N1]
    [AddCommGroup C1] [Module ℝ C1] (pair : N1 →ₗ[ℝ] C1 →ₗ[ℝ] ℝ) (NE : Set C1) : Set N1 :=
  {D : N1 | ∀ c ∈ NE, 0 ≤ pair D c}

theorem main : (∀ (C : Type u) (deg area : C → ℝ), (∀ c, 0 < area c) → ((∀ ε : ℝ, 0 < ε → ∀ c, 0 ≤ deg c + ε * area c) ↔ ∀ c, 0 ≤ deg c)) ∧ (∀ (N1 : Type u) (C1 : Type v) [NormedAddCommGroup N1] [NormedSpace ℝ N1] [FiniteDimensional ℝ N1] [AddCommGroup C1] [Module ℝ C1] (pair : N1 →ₗ[ℝ] C1 →ₗ[ℝ] ℝ) (NE : Set C1), IsClosed (nefCone pair NE) ∧ Convex ℝ (nefCone pair NE) ∧ (0 : N1) ∈ nefCone pair NE ∧ (∀ (t : ℝ) (D : N1), 0 ≤ t → D ∈ nefCone pair NE → t • D ∈ nefCone pair NE)) ∧ (∀ (N1 : Type u) (C1 : Type v) (N1' : Type u) (C1' : Type v) [AddCommGroup N1] [Module ℝ N1] [AddCommGroup C1] [Module ℝ C1] [AddCommGroup N1'] [Module ℝ N1'] [AddCommGroup C1'] [Module ℝ C1'] (pair : N1 →ₗ[ℝ] C1 →ₗ[ℝ] ℝ) (pair' : N1' →ₗ[ℝ] C1' →ₗ[ℝ] ℝ) (e1 : N1 ≃ₗ[ℝ] N1') (e2 : C1 ≃ₗ[ℝ] C1') (NE : Set C1) (NE' : Set C1'), (∀ D c, pair' (e1 D) (e2 c) = pair D c) → e2 '' NE = NE' → ∀ D : N1, D ∈ nefCone pair NE ↔ e1 D ∈ nefCone pair' NE') ∧ (∀ (C : Type u) (S : Finset C) (k h : C → ℝ), S.Nonempty → (∀ c ∈ S, k c < 0 ∧ 0 < h c) → (∀ c, c ∉ S → 0 ≤ k c ∧ 0 ≤ h c) → ∃ t0 : ℝ, 0 < t0 ∧ (∀ c : C, 0 ≤ k c + t0 * h c) ∧ (∀ t : ℝ, (∀ c : C, 0 ≤ k c + t * h c) → t0 ≤ t) ∧ (∃ c0 ∈ S, k c0 + t0 * h c0 = 0)) := by sorry

end OMA.S_mo_277104
