import Mathlib

/-!
# The Singer conjecture on L²-harmonic forms

Source: https://lefttosolve.com/p/singer-conjecture-l2-cohomology and https://arxiv.org/abs/math/0102104 (M. W. Davis and
B. Okun, Vanishing theorems and conjectures for the ℓ²-homology of right-angled Coxeter groups), Singer's
Conjecture 0.3.
Credit: @Pampasgras

The conjecture. Let M be a closed connected smooth n-manifold with contractible universal cover. Give M any Riemannian
metric and the universal cover the lifted metric. Then each smooth k-form ω on the universal cover with Δω = 0 and
∫ |ω|² dvol < ∞ is zero, whenever 0 ≤ k ≤ n and 2k ≠ n. (Davis and Okun state the vanishing of the reduced ℓ²-homology
in these degrees. The two forms agree by the L² Hodge theorem of Dodziuk, as they recall. We use the analytic form
of the site.)

Conventions.
* Closed means compact, Hausdorff and without boundary (charts in all of ℝⁿ). Orientability is not assumed.
* The universal cover is given as a contractible smooth manifold N with a covering map π : N → M that is a local
  diffeomorphism, and with the metric h = π^* g. The universal cover of M with its lifted structure is such an N, and
  all such N are isometric over M. So the claim for all N is the claim for the universal cover.
* A k-form is a family of alternating k-linear maps on the tangent spaces. In a chart it has the coefficients
  ω_I = ω(∂_{I 1}, ..., ∂_{I k}) for all maps I from Fin k to Fin n. Smoothness and Δω = 0 are stated for the
  coefficients in the charts, at each point of the domain of the chart.
* Δ = dδ + δd is the Hodge Laplacian (nonnegative sign). In coordinates (dω)_I = ∑_j (-1)^j ∂_{I j} ω_{I without I j}. The
  codifferential, the formal adjoint of d, is (δω)^A = -(1 / √det G) ∑_i ∂_i (√det G ω^{i A}) with indices raised by the
  inverse of the metric matrix G, and then lowered again. This needs no orientation. In degree one this is the formula of the merged
  statement mo-497582 on this site.
* |ω|² = (1 / k!) ∑_{I, J} G^{I 1, J 1} ⋯ G^{I k, J k} ω_I ω_J. The factor 1 / k! is the usual one and does not matter here.
* The Riemannian volume is the Borel measure μ on N that has the density √det G with respect to the Lebesgue measure in each
  chart. Such a μ exists and is unique, as N is second countable.
-/

open scoped Manifold ContDiff

namespace OMA.S_singer_conjecture_l2_cohomology

noncomputable section

/-- The model space ℝⁿ. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Coordinates

variable {n : ℕ}

/-- The partial derivative ∂ᵢ f (x). -/
def partialDeriv (i : Fin n) (f : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The coefficients ω_I of a k-form on an open part of ℝⁿ. -/
abbrev LocalForm (n k : ℕ) := (Fin k → Fin n) → E n → ℝ

/-- The product of A (I a) (J a) over a, used to raise and lower k indices at once. -/
def tensorPower {k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (I J : Fin k → Fin n) : ℝ :=
  ∏ a, A (I a) (J a)

/-- The exterior derivative in coordinates. -/
def extDeriv {k : ℕ} (w : LocalForm n k) : LocalForm n (k + 1) := fun I x =>
  ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) * partialDeriv (I j) (w fun a => I (j.succAbove a)) x

/-- The volume density √det G. -/
def volDensity (G : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) : ℝ := Real.sqrt (G x).det

/-- The codifferential in coordinates, for the metric with matrix G. -/
def codiff {k : ℕ} (G : E n → Matrix (Fin n) (Fin n) ℝ) (w : LocalForm n (k + 1)) :
    LocalForm n k := fun I x =>
  -(∑ A : Fin k → Fin n, tensorPower (G x) I A * ∑ i, partialDeriv i (fun y =>
    volDensity G y * ∑ r, ∑ S : Fin k → Fin n,
      (G y)⁻¹ i r * tensorPower (G y)⁻¹ A S * w (Fin.cons r S) y) x) / volDensity G x

/-- The Hodge Laplacian dδ + δd in coordinates (δd on functions). -/
def laplacian (G : E n → Matrix (Fin n) (Fin n) ℝ) : (k : ℕ) → LocalForm n k → LocalForm n k
  | 0, w => codiff G (extDeriv w)
  | _ + 1, w => extDeriv (codiff G w) + codiff G (extDeriv w)

/-- The squared norm of a k-form with coefficients w for the metric matrix G. -/
def normSq {k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (w : (Fin k → Fin n) → ℝ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∑ I, ∑ J, tensorPower G⁻¹ I J * w I * w J

end Coordinates

section Manifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (E n) N] [IsManifold (𝓡 n) ∞ N]

/-- Smooth Riemannian metrics on N. -/
abbrev Metric (n : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (E n) N]
    [IsManifold (𝓡 n) ∞ N] : Type :=
  Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (E n) (TangentSpace (𝓡 n) (M := N))

/-- Differential k-forms on N, without a smoothness condition. -/
abbrev Form (n k : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (E n) N] : Type :=
  (p : N) → (TangentSpace (𝓡 n) p) [⋀^Fin k]→L[ℝ] ℝ

/-- The coordinate vector ∂ᵢ of the chart at p, at the point with coordinates x. -/
def coordVector (p : N) (x : E n) (i : Fin n) : TangentSpace (𝓡 n) ((chartAt (E n) p).symm x) :=
  mfderiv (𝓡 n) (𝓡 n) (chartAt (E n) p).symm x (EuclideanSpace.single i 1)

/-- The coefficients of the form w in the chart at p. -/
def localForm {k : ℕ} (w : Form n k N) (p : N) : LocalForm n k := fun I x =>
  w ((chartAt (E n) p).symm x) fun a => coordVector p x (I a)

/-- The matrix of the metric g in the chart at p. -/
def chartMetric (g : Metric n N) (p : N) (x : E n) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  g.inner ((chartAt (E n) p).symm x) (coordVector p x i) (coordVector p x j)

/-- The form w is smooth: its coefficients are smooth in all charts. -/
def IsSmooth {k : ℕ} (w : Form n k N) : Prop :=
  ∀ (p : N) (I : Fin k → Fin n), ContDiffOn ℝ ∞ (localForm w p I) (chartAt (E n) p).target

/-- Δw = 0 on N. -/
def IsHarmonic {k : ℕ} (g : Metric n N) (w : Form n k N) : Prop :=
  ∀ (p : N), ∀ x ∈ (chartAt (E n) p).target, ∀ I : Fin k → Fin n,
    laplacian (chartMetric g p) k (localForm w p) I x = 0

/-- The function |w|² on N. -/
def pointwiseNormSq {k : ℕ} (g : Metric n N) (w : Form n k N) (p : N) : ℝ :=
  normSq (chartMetric g p (chartAt (E n) p p)) fun I => localForm w p I (chartAt (E n) p p)

/-- μ is the Riemannian volume measure of g. -/
def IsVolumeMeasure [MeasurableSpace N] (g : Metric n N) (μ : MeasureTheory.Measure N) : Prop :=
  ∀ (p : N) (s : Set N), MeasurableSet s → s ⊆ (chartAt (E n) p).source →
    μ s = ∫⁻ x in (chartAt (E n) p).target ∩ (chartAt (E n) p).symm ⁻¹' s,
      ENNReal.ofReal (volDensity (chartMetric g p) x)

end Manifold

/-- The Singer conjecture: on the universal cover N of a closed aspherical n-manifold M, with the lifted metric h, there is
no nonzero square integrable harmonic k-form for 0 ≤ k ≤ n with 2k ≠ n. -/
theorem main : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M] (g : Metric n M)
    (N : Type) [TopologicalSpace N] [T2Space N] [ContractibleSpace N] [ChartedSpace (E n) N]
    [IsManifold (𝓡 n) ∞ N] [MeasurableSpace N] [BorelSpace N]
    (π : N → M) (h : Metric n N) (μ : MeasureTheory.Measure N) (k : ℕ) (w : Form n k N),
    IsCoveringMap π → IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ π →
    (∀ (y : N) (u v : TangentSpace (𝓡 n) y), h.inner y u v =
      g.inner (π y) (mfderiv (𝓡 n) (𝓡 n) π y u) (mfderiv (𝓡 n) (𝓡 n) π y v)) →
    IsVolumeMeasure h μ →
    k ≤ n → 2 * k ≠ n →
    IsSmooth w → IsHarmonic h w → ∫⁻ y, ENNReal.ofReal (pointwiseNormSq h w y) ∂μ < ⊤ →
    w = 0 := by
  sorry

end

end OMA.S_singer_conjecture_l2_cohomology
