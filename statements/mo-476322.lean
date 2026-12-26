import Mathlib

/-!
# Characterisation of Bessel process

Source: https://mathoverflow.net/questions/476322

Let `delta in (0, 2)` and `(X_t)_{t >= 0}` be a nonnegative continuous Markov process such that:
1. For each `T >= 0`, writing `tau = inf {t >= T : X_t = 0}`, the shifted process
   `(X_{T + t})_{t in [0, tau - T]}` has the law of a Bessel process of dimension `delta`,
   starting from `X_T`, and stopped upon hitting `0`.
2. Almost surely, the set `{t >= 0 : X_t = 0}` has Lebesgue measure `0`.

Does it follow that `X` is a Bessel process of dimension `delta`?
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace OMA.S_mo_476322

universe u

/-- A sample-continuous nonnegative measurable stochastic process indexed by `[0, infinity)`. -/
def IsContinuousNonnegProcess {Ω : Type u} [MeasurableSpace Ω] (X : Ω → ℝ≥0 → ℝ) : Prop :=
  (∀ ω, Continuous (X ω)) ∧ (∀ ω t, 0 ≤ X ω t) ∧ (∀ t, Measurable (fun ω => X ω t))

/-- The natural filtration `F_t^X = sigma(X_s : 0 <= s <= t)` of `X`. -/
abbrev pastSigma {Ω : Type u} (X : Ω → ℝ≥0 → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ s ≤ t, MeasurableSpace.comap (fun ω => X ω s) inferInstance

/-- A nonnegative continuous Markov process `(X_t)_{t >= 0}`: for all `0 <= s <= t` and every
Borel set `A`, `P(X_t in A | F_s^X) = P(X_t in A | X_s)` almost surely. -/
def IsMarkovProcess {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ≥0 → ℝ) : Prop :=
  IsContinuousNonnegProcess X ∧
    ∀ (s t : ℝ≥0), s ≤ t → ∀ (A : Set ℝ), MeasurableSet A →
      P[fun ω => A.indicator (fun _ : ℝ => (1 : ℝ)) (X ω t) | pastSigma X s] =ᵐ[P]
        P[fun ω => A.indicator (fun _ : ℝ => (1 : ℝ)) (X ω t) |
          MeasurableSpace.comap (fun ω => X ω s) inferInstance]

/-- The squared-Bessel transition Laplace transform
`E_x[exp(-lam * R_t^2)] = (1 + 2 * lam * t)^(-delta / 2) * exp(-lam * x^2 / (1 + 2 * lam * t))`
uniquely characterizing the Bessel semigroup of dimension `delta >= 0`. -/
noncomputable def besselSqLaplace (δ t x lam : ℝ) : ℝ :=
  (1 + 2 * lam * t) ^ (-δ / 2) * Real.exp (-lam * x ^ 2 / (1 + 2 * lam * t))

/-- A Bessel process of dimension `delta` on `(Omega, P)`: a nonnegative continuous Markov process
whose transition laws are given by the `delta`-dimensional Bessel semigroup. -/
def IsBesselProcess {Ω : Type u} [MeasurableSpace Ω] (δ : ℝ) (P : Measure Ω)
    (X : Ω → ℝ≥0 → ℝ) : Prop :=
  IsMarkovProcess P X ∧
    ∀ (s t : ℝ≥0), s ≤ t → ∀ (lam : ℝ), 0 < lam →
      P[fun ω => Real.exp (-lam * (X ω t) ^ 2) | pastSigma X s] =ᵐ[P]
        fun ω => besselSqLaplace δ ((t : ℝ) - (s : ℝ)) (X ω s) lam

/-- First hitting time `tau = inf {t >= T : X_t = 0}` valued in `[0, infinity]`. -/
noncomputable def hitZeroTime {Ω : Type u} (X : Ω → ℝ≥0 → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ u : ℝ≥0, T ≤ u ∧ X ω u = 0 ∧ (u : ℝ≥0∞) = t}

open scoped Classical in
/-- The shifted process `t |-> X_{T + t}` stopped upon hitting `0` at `tau = hitZeroTime X T omega`
(equal to `X_{T + t}` on `[0, tau - T)` and `0` from `tau - T` onward). -/
noncomputable def stoppedFrom {Ω : Type u} (X : Ω → ℝ≥0 → ℝ) (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) : ℝ :=
  if ((T + t : ℝ≥0) : ℝ≥0∞) < hitZeroTime X T ω then X ω (T + t) else 0

/-- For fixed `T >= 0`, `(X_{T + t})_{t in [0, tau - T]}` has the law of a Bessel process of
dimension `delta` starting from `X_T` and stopped upon hitting `0`. -/
def HasStoppedBesselLaw {Ω : Type u} [MeasurableSpace Ω] (δ : ℝ) (P : Measure Ω)
    (X : Ω → ℝ≥0 → ℝ) (T : ℝ≥0) : Prop :=
  ∃ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (P' : @Measure Ω' mΩ') (R : Ω' → ℝ≥0 → ℝ),
    @IsProbabilityMeasure Ω' mΩ' P' ∧
    @IsBesselProcess Ω' mΩ' δ P' R ∧
    @Measure.map Ω' ℝ mΩ' inferInstance (fun ω' => R ω' 0) P' =
      Measure.map (fun ω => X ω T) P ∧
    @Measure.map Ω' (ℝ≥0 → ℝ) mΩ' inferInstance (stoppedFrom R 0) P' =
      Measure.map (stoppedFrom X T) P

/-- Almost surely, the zero set `{t >= 0 : X_t = 0}` has Lebesgue measure `0`. -/
def HasNullZeroSet {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ≥0 → ℝ) : Prop :=
  ∀ᵐ ω ∂P, volume {t : ℝ | ∃ ht : 0 ≤ t, X ω ⟨t, ht⟩ = 0} = 0

/-- Every nonnegative continuous Markov process satisfying the stopped-Bessel condition for each
`T >= 0` and having almost surely Lebesgue-null zero set is a Bessel process of dimension `delta`
for `delta in (0, 2)`. -/
theorem main :
    ∀ (δ : ℝ), 0 < δ → δ < 2 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → ℝ≥0 → ℝ),
        IsMarkovProcess P X →
        (∀ T : ℝ≥0, HasStoppedBesselLaw δ P X T) →
        HasNullZeroSet P X →
        IsBesselProcess δ P X := by
  sorry

end OMA.S_mo_476322
