import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Continuity of translation operator in fractional white noise analysis

Source: https://mathoverflow.net/questions/405499

Fix a Hurst parameter `H ∈ (1/2, 1)`, a horizon `T > 0`, and a dimension `d ≥ 1`. Let `Ω` be
the space of `ℝ^d`-valued continuous paths on `[0, T]` equipped with its Borel σ-algebra `ℬ(Ω)`
and a probability measure `P^H` under which the coordinate process `B(t, ω) = ω(t)` is a
`d`-dimensional fractional Brownian motion with Hurst index `H` (centered Gaussian with
`ω(0) = 0` a.s. and covariance `Cov(B_i(s), B_j(t)) = δ_{ij} (s^{2H} + t^{2H} - |s - t|^{2H})/2`).

Define `φ(s, t) := H (2H - 1) |s - t|^{2H - 2}` for `s, t ∈ [0, T]`, the space `ℋ_φ` of
measurable functions `f : [0, T] → ℝ` with `∫_0^T ∫_0^T |f(s) f(t) φ(s, t)| ds dt < ∞` and
inner product `⟨f, g⟩_φ = ∫_0^T ∫_0^T f(s) g(t) φ(s, t) ds dt`, and for `f ∈ ℋ_φ ∩ C([0, T])`
the continuous map `(Φ f)(t) = ∫_0^T f(s) φ(t, s) ds` and translation operator
`(T_f X)(ω) = X(ω + Φ f(·))`.

For an orthonormal basis `{e_k}` of `ℋ_φ` (with `e_k ∈ ℋ_φ ∩ C([0, T])` so each partial sum
`f^K = ∑_{k < K} ⟨f, e_k⟩_φ e_k` lies in `ℋ_φ ∩ C([0, T])` and admits a continuous shift
`Φ(f^K)`), the question asks whether `T_{f^K} X` converges to `T_f X` in `L^p(Ω, P^H)` as
`K → ∞` for some `p` (formalized across all `p ∈ (0, ∞]`, including every `1 ≤ p < ∞` and
`p = ∞`, for bounded continuous observables `X : Ω → ℝ`).
-/

namespace OMA.S_mo_405499

/-- The path space `Ω = C([0, T], ℝ^d)` of continuous `ℝ^d`-valued paths on `[0, T]`. -/
abbrev PathSpace (T : ℝ) (d : ℕ) : Type :=
  C(Set.Icc (0 : ℝ) T, Fin d → ℝ)

/-- `P` is a fractional Brownian motion law of Hurst index `H` on `(Ω, ℬ(Ω))`: a Borel
probability measure with `ω(0) = 0` a.s. under which the coordinate process `B(t, ω) = ω(t)` is
a centered `d`-dimensional Gaussian process with covariance
`δ_{ij} (s^{2H} + t^{2H} - |s - t|^{2H}) / 2`. -/
def IsFractionalBrownianMotionLaw (H T : ℝ) (hT : 0 < T) (d : ℕ)
    [MeasurableSpace (PathSpace T d)] [BorelSpace (PathSpace T d)]
    (P : MeasureTheory.Measure (PathSpace T d)) : Prop :=
  MeasureTheory.IsProbabilityMeasure P ∧
    (∀ᵐ ω ∂P, ω ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = 0) ∧
    ProbabilityTheory.IsGaussianProcess
      (fun (q : Set.Icc (0 : ℝ) T × Fin d) (ω : PathSpace T d) => ω q.1 q.2) P ∧
    (∀ (t : Set.Icc (0 : ℝ) T) (i : Fin d), ∫ ω, ω t i ∂P = 0) ∧
    (∀ (s t : Set.Icc (0 : ℝ) T) (i j : Fin d),
      ProbabilityTheory.covariance (fun ω => ω s i) (fun ω => ω t j) P =
        if i = j then
          ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H) - |(s : ℝ) - (t : ℝ)| ^ (2 * H)) / 2
        else 0)

/-- The fractional kernel `φ(s, t) = H (2H - 1) |s - t|^{2H - 2}`. -/
noncomputable def phiKernel (H s t : ℝ) : ℝ :=
  H * (2 * H - 1) * |s - t| ^ (2 * H - 2)

/-- Membership in `ℋ_φ` on `[0, T]`: measurable on `[0, T]` with
`(s, t) ↦ f(s) f(t) φ(s, t)` Lebesgue integrable on `[0, T]²`. -/
def InHPhi (H T : ℝ) (f : ℝ → ℝ) : Prop :=
  MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Icc 0 T)) ∧
    MeasureTheory.IntegrableOn
      (fun q : ℝ × ℝ => f q.1 * f q.2 * phiKernel H q.1 q.2)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) MeasureTheory.volume

/-- The inner product `⟨f, g⟩_φ = ∫_0^T ∫_0^T f(s) g(t) φ(s, t) ds dt`. -/
noncomputable def phiInner (H T : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ q in Set.Icc 0 T ×ˢ Set.Icc 0 T, f q.1 * g q.2 * phiKernel H q.1 q.2

/-- The integral operator `(Φ f)(t) = ∫_0^T f(s) φ(t, s) ds`. -/
noncomputable def phiOp (H T : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Set.Icc 0 T, f s * phiKernel H t s

/-- The `K`-th partial sum `f^K = ∑_{k < K} ⟨f, e_k⟩_φ e_k` along `{e_k}`. -/
noncomputable def phiPartialSum (H T : ℝ) (e : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (K : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, phiInner H T f (e k) * e k s

/-- `{e_k}` is an orthonormal basis of the separable Hilbert space `ℋ_φ` consisting of elements
of `ℋ_φ ∩ C([0, T])`: pairwise `⟨·, ·⟩_φ`-orthonormal and complete (`|g - g^K|_φ² → 0` as
`K → ∞` for every `g ∈ ℋ_φ`, hence across the Hilbert completion of `L^2([0, T])`). -/
def IsContinuousPhiONB (H T : ℝ) (e : ℕ → ℝ → ℝ) : Prop :=
  (∀ k : ℕ, InHPhi H T (e k) ∧ ContinuousOn (e k) (Set.Icc 0 T)) ∧
    (∀ j k : ℕ, phiInner H T (e j) (e k) = if j = k then 1 else 0) ∧
    (∀ g : ℝ → ℝ, InHPhi H T g →
      Filter.Tendsto
        (fun K : ℕ =>
          phiInner H T (g - phiPartialSum H T e g K) (g - phiPartialSum H T e g K))
        Filter.atTop (nhds 0))

/-- The translation operator `(T_f X)(ω) = X(ω + Φ f(·))` on `Ω`. -/
noncomputable def translateOp (H T : ℝ) (d : ℕ) (f : ℝ → ℝ)
    (hΦ : ContinuousOn (phiOp H T f) (Set.Icc 0 T))
    (X : PathSpace T d → ℝ) (ω : PathSpace T d) : ℝ :=
  X ⟨fun t i => ω t i + phiOp H T f t,
    continuous_pi fun i =>
      ((continuous_apply i).comp ω.continuous).add
        (continuousOn_iff_continuous_domRestrict.mp hΦ)⟩

theorem main :
    ∀ (H T : ℝ) (hT : 0 < T) (d : ℕ),
      (1 : ℝ) / 2 < H → H < 1 → 1 ≤ d →
      ∀ [MeasurableSpace (PathSpace T d)] [BorelSpace (PathSpace T d)]
        (P : MeasureTheory.Measure (PathSpace T d)),
        IsFractionalBrownianMotionLaw H T hT d P →
      ∀ (e : ℕ → ℝ → ℝ), IsContinuousPhiONB H T e →
      ∀ (f : ℝ → ℝ), InHPhi H T f → ContinuousOn f (Set.Icc 0 T) →
      ∀ (hΦf : ContinuousOn (phiOp H T f) (Set.Icc 0 T))
        (hΦK : ∀ K : ℕ, ContinuousOn (phiOp H T (phiPartialSum H T e f K)) (Set.Icc 0 T)),
      ∀ (X : PathSpace T d → ℝ),
        Continuous X → (∃ M : ℝ, ∀ ω : PathSpace T d, |X ω| ≤ M) →
      ∃ p : ENNReal, 0 < p ∧
        Filter.Tendsto
          (fun K : ℕ =>
            MeasureTheory.eLpNorm
              (fun ω =>
                translateOp H T d (phiPartialSum H T e f K) (hΦK K) X ω -
                  translateOp H T d f hΦf X ω)
              p P)
          Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_405499
