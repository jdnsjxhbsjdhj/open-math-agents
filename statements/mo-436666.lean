import Mathlib

/-!
# On local-to-global theorem of CD*(K,N) spaces

Source: https://mathoverflow.net/questions/436666

In Bacher and Sturm, "Localization and tensorization properties of the curvature-dimension
condition for metric measure spaces" (J. Funct. Anal. 259 (2010), 28-56), Theorem 5.1 proves that
for a non-branching metric measure space `(M, d, m)` with `N ≥ 1`, under the additional assumption
that the `L₂`-Wasserstein subspace `P_∞(M, d, m)` of `m`-absolutely continuous Borel probability
measures with bounded support is a geodesic space, the local reduced curvature-dimension condition
`CD*_loc(K, N)` implies the global condition `CD*(K, N)`. In proving Theorem 7.10 for a
non-branching metric measure space `(M, d, m)` satisfying `CD*_loc(K, N)` (`K > 0`, `N ≥ 1`) such
that `(M, d)` is a semi-locally simply connected length space, Theorem 5.1 is applied to the lift
`(M̂, d̂, m̂)` of `(M, d, m)` to a universal covering space `p : M̂ → M` without verifying that
`P_∞(M̂, d̂, m̂)` is a geodesic space. The question asks whether `P_∞(M̂, d̂, m̂)` is
automatically a
geodesic space under these hypotheses.
-/

open MeasureTheory
open scoped ENNReal Topology unitInterval

namespace OMA.S_mo_436666

/-- A metric space `(M, d)` is a length space if the distance between any two points is the
infimum of the lengths of continuous curves `γ : [0, 1] → M` joining them. -/
def IsLengthSpace (M : Type*) [MetricSpace M] : Prop :=
  ∀ x y : M,
    edist x y =
      ⨅ γ : {c : ℝ → M // ContinuousOn c (Set.Icc 0 1) ∧ c 0 = x ∧ c 1 = y},
        eVariationOn γ.1 (Set.Icc 0 1)

/-- A metric space `(M, d)` is a geodesic space if any two points are joined by a constant-speed
geodesic `γ : [0, 1] → M` (equivalently, a continuous curve of length `d(x, y)`). -/
def IsGeodesicSpace (M : Type*) [MetricSpace M] : Prop :=
  ∀ x y : M, ∃ γ : ℝ → M,
    γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |t - s| * dist x y

/-- A point `z` is a metric midpoint of `x` and `y` if `d(x, z) = d(z, y) = (1 / 2) d(x, y)`. -/
def IsMetricMidpoint {M : Type*} [MetricSpace M] (z x y : M) : Prop :=
  dist x z = (1 / 2 : ℝ) * dist x y ∧ dist z y = (1 / 2 : ℝ) * dist x y

/-- A geodesic metric space `(M, d)` is non-branching if whenever `z` is a midpoint of `x₀` and
`x₁` as well as of `x₀` and `x₂`, one has `x₁ = x₂`. -/
def IsNonBranching (M : Type*) [MetricSpace M] : Prop :=
  IsGeodesicSpace M ∧
    ∀ z x₀ x₁ x₂ : M, IsMetricMidpoint z x₀ x₁ → IsMetricMidpoint z x₀ x₂ → x₁ = x₂

/-- A topological space `M` is semi-locally simply connected if every point `x : M` has a
neighborhood `U` such that every loop at `x` contained in `U` is null-homotopic in `M` relative
to its endpoints. -/
def IsSemiLocallySimplyConnected (M : Type*) [TopologicalSpace M] : Prop :=
  ∀ x : M, ∃ U ∈ 𝓝 x, ∀ γ : Path x x,
    (∀ t : I, γ t ∈ U) → Path.Homotopic γ (Path.refl x)

/-- The topological support `{x ∈ M | ∀ U ∈ 𝓝 x, ν U ≠ 0}` of a measure `ν`. -/
def measureSupport {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (ν : Measure M) : Set M :=
  {x : M | ∀ U ∈ 𝓝 x, ν U ≠ 0}

/-- Membership in `P_∞(M, d, m)`: Borel probability measures on `M` that are absolutely continuous
with respect to `m` and have bounded support. -/
def InPInfty {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (m ν : Measure M) : Prop :=
  IsProbabilityMeasure ν ∧ ν.AbsolutelyContinuous m ∧
    Bornology.IsBounded (measureSupport ν)

/-- A coupling of probability measures `μ` and `ν` on `M`: a Borel probability measure `q` on
`M × M` with first marginal `μ` and second marginal `ν`. -/
def IsCoupling {M : Type*} [MeasurableSpace M]
    (μ ν : Measure M) (q : Measure (M × M)) : Prop :=
  IsProbabilityMeasure q ∧ Measure.map Prod.fst q = μ ∧ Measure.map Prod.snd q = ν

/-- The `L₂`-Wasserstein distance `d_W(μ, ν) = inf_q (∫ d(x, y)² dq(x, y))^{1/2}` over all
couplings `q` of `μ` and `ν`. -/
noncomputable def wassersteinDist {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ ν : Measure M) : ℝ :=
  ⨅ q : {q : Measure (M × M) // IsCoupling μ ν q},
    Real.sqrt (∫⁻ p : M × M, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂q.1).toReal

/-- An optimal `L₂`-Wasserstein coupling of `μ` and `ν`. -/
def IsOptimalCoupling {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ ν : Measure M) (q : Measure (M × M)) : Prop :=
  IsCoupling μ ν q ∧
    (∫⁻ p : M × M, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂q) < ⊤ ∧
    Real.sqrt (∫⁻ p : M × M, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂q).toReal =
      wassersteinDist μ ν

/-- A constant-speed `L₂`-Wasserstein geodesic `Γ : [0, 1] → P_∞(M, d, m)`. -/
def IsW2Geodesic {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (Γ : ℝ → Measure M) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    wassersteinDist (Γ s) (Γ t) = |t - s| * wassersteinDist (Γ 0) (Γ 1)

/-- The space `(P_∞(M, d, m), d_W)` is a geodesic space if every pair `ν₀, ν₁ ∈ P_∞(M, d, m)` is
joined by a constant-speed `d_W`-geodesic lying in `P_∞(M, d, m)` (equivalently, a continuous
curve in `P_∞(M, d, m)` of `d_W`-length `d_W(ν₀, ν₁)`). -/
def IsPInftyGeodesicSpace {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (m : Measure M) : Prop :=
  ∀ ν₀ ν₁ : Measure M, InPInfty m ν₀ → InPInfty m ν₁ →
    ∃ Γ : ℝ → Measure M,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, InPInfty m (Γ t)) ∧
      Γ 0 = ν₀ ∧ Γ 1 = ν₁ ∧ IsW2Geodesic Γ

/-- Auxiliary function `𝔖_k(θ)` (`θ ≥ 0`) used to define the volume distortion coefficients
`σ^{(t)}_{K, N}(θ)`, with continuous value `1` at `θ = 0`. -/
noncomputable def frakS (k θ : ℝ) : ℝ :=
  if θ = 0 then 1
  else if 0 < k then Real.sin (Real.sqrt k * θ) / (Real.sqrt k * θ)
  else if k = 0 then 1
  else Real.sinh (Real.sqrt (-k) * θ) / (Real.sqrt (-k) * θ)

/-- Bacher-Sturm's volume distortion coefficient `σ^{(t)}_{K, N}(θ) ∈ [0, ∞]` for `t ∈ [0, 1]`
and `θ ≥ 0`. -/
noncomputable def sigmaCoeff (K N t θ : ℝ) : ℝ≥0∞ :=
  if N * Real.pi ^ 2 ≤ K * θ ^ 2 then ⊤
  else ENNReal.ofReal (t * (frakS (K / N) (t * θ) / frakS (K / N) θ))

/-- The `CD*(K, N')` Rényi entropy inequality
`S_{N'}(ν_t | m) ≤ -∫ [σ^{(1-t)}_{K, N'}(d(x₀, x₁)) ρ₀(x₀)^{-1/N'} +
  σ^{(t)}_{K, N'}(d(x₀, x₁)) ρ₁(x₁)^{-1/N'}] dq(x₀, x₁)`,
written in `[0, ∞]` after negating both sides, with `S_{N'}(ν_t | m) = -∫_{ρ_t > 0} ρ_t^{1-1/N'}
dm`
when `ν_t = ρ_t m`. -/
def CDStarEntropyIneq {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (m : Measure M) (K N' : ℝ) (ν₀ ν₁ : Measure M)
    (q : Measure (M × M)) (νt : Measure M) (t : ℝ) : Prop :=
  (∫⁻ p : M × M,
      (sigmaCoeff K N' (1 - t) (dist p.1 p.2) * (ν₀.rnDeriv m p.1) ^ (-1 / N') +
        sigmaCoeff K N' t (dist p.1 p.2) * (ν₁.rnDeriv m p.2) ^ (-1 / N')) ∂q) ≤
    ∫⁻ x in {x : M | νt.rnDeriv m x ≠ 0}, (νt.rnDeriv m x) ^ (1 - 1 / N') ∂m

/-- The local reduced curvature-dimension condition `CD*_loc(K, N)` (Bacher-Sturm,
Definition 2.5(ii)): every `x ∈ M` admits a neighborhood `U` such that any two measures
`ν₀, ν₁ ∈ P_∞(M, d, m)` supported in `U` admit an optimal coupling `q` and a `d_W`-geodesic `Γ` in
`P_∞(M, d, m)` joining them and satisfying the `CD*(K, N')` Rényi entropy inequality for all
`t ∈ [0, 1]` and all `N' ≥ N`. -/
def SatisfiesCDStarLoc {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (m : Measure M) (K N : ℝ) : Prop :=
  ∀ x : M, ∃ U ∈ 𝓝 x, ∀ ν₀ ν₁ : Measure M,
    InPInfty m ν₀ → InPInfty m ν₁ →
    measureSupport ν₀ ⊆ U → measureSupport ν₁ ⊆ U →
      ∃ (q : Measure (M × M)) (Γ : ℝ → Measure M),
        IsOptimalCoupling ν₀ ν₁ q ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, InPInfty m (Γ t)) ∧
        Γ 0 = ν₀ ∧ Γ 1 = ν₁ ∧ IsW2Geodesic Γ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ N' : ℝ, N ≤ N' →
          CDStarEntropyIneq m K N' ν₀ ν₁ q (Γ t) t

/-- A map `p : MHat → M` is a universal covering map if `MHat` is path-connected, locally
path-connected, and simply connected, and `p` is a covering map. -/
def IsUniversalCovering {MHat M : Type*} [TopologicalSpace MHat] [TopologicalSpace M]
    (p : MHat → M) : Prop :=
  PathConnectedSpace MHat ∧ LocallyPathConnectedSpace MHat ∧
    SimplyConnectedSpace MHat ∧ IsCoveringMap p

/-- The metric on `MHat` is the lift of the length metric on `M` along `p : MHat → M`
(Bacher-Sturm, Section 7.2, eq. (7.1)). -/
def IsLiftedMetric {MHat M : Type*} [MetricSpace MHat] [MetricSpace M] (p : MHat → M) : Prop :=
  ∀ x y : MHat,
    edist x y =
      ⨅ γ : {c : ℝ → MHat // ContinuousOn c (Set.Icc 0 1) ∧ c 0 = x ∧ c 1 = y},
        eVariationOn (p ∘ γ.1) (Set.Icc 0 1)

/-- The Borel measure `mHat` on `MHat` is the lift of `m` along `p : MHat → M` (Bacher-Sturm,
Section 7.2): on every Borel set `E ⊆ MHat` mapped isometrically by `p` onto a Borel set
`p(E) ⊆ M`, one has `mHat(E) = m(p(E))`. -/
def IsLiftedMeasure {MHat M : Type*} [MetricSpace MHat] [MetricSpace M]
    [MeasurableSpace MHat] [MeasurableSpace M]
    (p : MHat → M) (m : Measure M) (mHat : Measure MHat) : Prop :=
  ∀ E : Set MHat, MeasurableSet E → MeasurableSet (p '' E) →
    (∀ x ∈ E, ∀ y ∈ E, dist (p x) (p y) = dist x y) →
    mHat E = m (p '' E)

theorem main :
    ∀ (M : Type) [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
      [MeasurableSpace M] [BorelSpace M]
      (m : Measure M) [IsLocallyFiniteMeasure m]
      (K N : ℝ), 0 < K → 1 ≤ N →
      IsNonBranching M → IsLengthSpace M → IsSemiLocallySimplyConnected M →
      SatisfiesCDStarLoc m K N →
      ∀ (MHat : Type) [MetricSpace MHat] [CompleteSpace MHat]
        [TopologicalSpace.SeparableSpace MHat] [MeasurableSpace MHat] [BorelSpace MHat]
        (p : MHat → M) (mHat : Measure MHat) [IsLocallyFiniteMeasure mHat],
        IsUniversalCovering p → IsLiftedMetric p → IsLiftedMeasure p m mHat →
        IsPInftyGeodesicSpace mHat := by
  sorry

end OMA.S_mo_436666
