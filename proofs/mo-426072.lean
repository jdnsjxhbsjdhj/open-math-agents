import OMAStatements.S_mo_426072
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open OMA.S_mo_426072
open Set Manifold ContDiff

noncomputable section
namespace Sol

/-- initial profile -/
def F0 (d z : ℝ) : ℝ :=
  (1 - 2*d + d^2/4) + (3*d - d^2/2) * (d/(1+d-z)) - (d - d^2/4) * (d/(1+d-z))^2

/-- right side of the profile equation -/
def rhs (r : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  2 * f z ^ 2 + f z * ((1 - z^2) * deriv (deriv f) z - 2 * z * deriv f z)
    - (1 - z^2) * (deriv f z)^2 - 2 * r * f z

/-- the flow profile -/
structure Flow (d r T b : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  hT : 0 < T
  hb : 1 < b
  smooth : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => F q.1 q.2) (Ico 0 T ×ˢ Ioo (-b) b)
  init : ∀ z ∈ Ioo (-b) b, F 0 z = F0 d z
  pos : ∀ t ∈ Ico 0 T, ∀ z ∈ Icc (-1:ℝ) 1, 0 < F t z
  pde : ∀ t ∈ Ioo 0 T, ∀ z ∈ Ioo (-b) b, HasDerivAt (fun s => F s z) (rhs r (F t) z) t

/-- round metric on the sphere, as pulled back from the ambient space -/
def rnd (p : Sphere) (v w : TangentSpace (𝓡 2) p) : ℝ :=
  @inner ℝ Ambient inferInstance (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient) p v)
    (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient) p w)


/-! ### interface of piece E -/
def E_ip (a b : Ambient) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
def E_cr (a b : Ambient) : Ambient :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
def E_dx {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ × ℝ → V) (q : ℝ × ℝ) : V :=
  fderiv ℝ f q (1, 0)
def E_dy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ × ℝ → V) (q : ℝ × ℝ) : V :=
  fderiv ℝ f q (0, 1)

/-- isothermal surface patch over the cylinder, conformal factor depending on `x` only -/
structure E_Surf (lam : ℝ → ℝ) (X : ℝ × ℝ → Ambient) : Prop where
  lam_smooth : ContDiff ℝ ∞ lam
  lam_pos : ∀ x, 0 < lam x
  smooth : ContDiff ℝ ∞ X
  per : ∀ x y, X (x, y + 2 * Real.pi) = X (x, y)
  g11 : ∀ q, E_ip (E_dx X q) (E_dx X q) = lam q.1
  g12 : ∀ q, E_ip (E_dx X q) (E_dy X q) = 0
  g22 : ∀ q, E_ip (E_dy X q) (E_dy X q) = lam q.1

def E_n (lam : ℝ → ℝ) (X : ℝ × ℝ → Ambient) (q : ℝ × ℝ) : Ambient :=
  (lam q.1)⁻¹ • E_cr (E_dx X q) (E_dy X q)
def E_L (lam : ℝ → ℝ) (X : ℝ × ℝ → Ambient) (q : ℝ × ℝ) : ℝ := E_ip (E_dx (E_dx X) q) (E_n lam X q)
def E_M (lam : ℝ → ℝ) (X : ℝ × ℝ → Ambient) (q : ℝ × ℝ) : ℝ := E_ip (E_dx (E_dy X) q) (E_n lam X q)
def E_N (lam : ℝ → ℝ) (X : ℝ × ℝ → Ambient) (q : ℝ × ℝ) : ℝ := E_ip (E_dy (E_dy X) q) (E_n lam X q)
def E_c (lam : ℝ → ℝ) (x : ℝ) : ℝ := deriv lam x / (2 * lam x)
def E_G (lam : ℝ → ℝ) (x : ℝ) : ℝ := (deriv lam x)^2 / (2 * lam x) - deriv (deriv lam) x / 2

/-- a radial profile of positive curvature off the poles -/
structure E_Prof (b : ℝ) (f : ℝ → ℝ) : Prop where
  hb : 1 < b
  smooth : ContDiffOn ℝ ∞ f (Ioo (-b) b)
  pos : ∀ z ∈ Icc (-1:ℝ) 1, 0 < f z
  kpos : ∀ z ∈ Ioo (-1:ℝ) 1, 0 < rhs 0 f z

/-- a degree 0 homogeneous map which embeds the metric `f⁻¹ * round` -/
structure E_Iso (f : ℝ → ℝ) (Y : Ambient → Ambient) : Prop where
  smooth : ContDiffOn ℝ ∞ Y {0}ᶜ
  hom : ∀ v, v ≠ 0 → ∀ c : ℝ, 0 < c → Y (c • v) = Y v
  metric : ∀ p : Ambient, ‖p‖ = 1 → ∀ v w, E_ip p v = 0 → E_ip p w = 0 →
    E_ip (fderiv ℝ Y p v) (fderiv ℝ Y p w) = (f (p 2))⁻¹ * E_ip v w

def E_X (Y : Ambient → Ambient) (q : ℝ × ℝ) : Ambient := Y !₂[Real.cos q.2, Real.sin q.2, Real.sinh q.1]
def E_lam (f : ℝ → ℝ) (x : ℝ) : ℝ := ((Real.cosh x)^2 * f (Real.tanh x))⁻¹

def E_S (s y : ℝ) : Ambient := !₂[Real.sin s * Real.cos y, Real.sin s * Real.sin y, Real.cos s]
def E_E (y : ℝ) : Ambient := !₂[-Real.sin y, Real.cos y, 0]
/-- `det(w_θ, y_s, w)` on the meridian `θ = 0` -/
def E_D (Y : Ambient → Ambient) (s : ℝ) : ℝ :=
  E_ip (deriv (fun y => fderiv ℝ Y (E_S s y) (E_E y)) 0)
    (E_cr (fderiv ℝ Y (E_S s 0) !₂[Real.cos s, 0, -Real.sin s]) (fderiv ℝ Y (E_S s 0) (E_E 0)))
def E_P (f : ℝ → ℝ) (z : ℝ) : ℝ := f z ^ 2 - z * f z * deriv f z - (1 - z^2) * (deriv f z)^2 / 4
def E_Q (F : ℝ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ := E_P (F q.1) (Real.cos q.2) / (F q.1 (Real.cos q.2))^5




lemma A_fix {V : Type*} [NormedAddCommGroup V] [CompleteSpace V] (Φ : V → V) (R : ℝ)
    (hR : 0 ≤ R) (h0 : ‖Φ 0‖ ≤ R/4)
    (hL : ∀ b b', ‖b‖ ≤ R → ‖b'‖ ≤ R → ‖Φ b - Φ b'‖ ≤ 3/4*‖b-b'‖) :
    ∃ b, ‖b‖ ≤ R ∧ Φ b = b := by
  have hmem : ∀ b : V, b ∈ Metric.closedBall (0:V) R ↔ ‖b‖ ≤ R := fun b => by simp
  have hm : MapsTo Φ (Metric.closedBall (0:V) R) (Metric.closedBall (0:V) R) := by
    intro b hb
    rw [hmem] at hb ⊢
    have h1 := hL b 0 hb (by simpa using hR)
    rw [sub_zero] at h1
    have h2 : ‖Φ b‖ ≤ ‖Φ b - Φ 0‖ + ‖Φ 0‖ := by
      have := norm_add_le (Φ b - Φ 0) (Φ 0)
      rwa [sub_add_cancel] at this
    linarith
  have hc : ContractingWith (3/4 : NNReal) (hm.restrict Φ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have := hL x.1 y.1 ((hmem _).1 x.2) ((hmem _).1 y.2)
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨y, hy, hfy, -⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hm hc (x := 0) (by simpa using hR) (edist_ne_top _ _)
  exact ⟨y, (hmem y).1 hy, hfy⟩

set_option maxHeartbeats 1600000 in
lemma A_G {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (w : ℕ → ℝ) (hw : ∀ m, 0 < w m) (A : ι → ℕ → ℝ) (K : ι → ℝ)
    (hA : ∀ i, Summable (fun m => w m * |A i m|) ∧ ∑' m, w m * |A i m| ≤ K i)
    (x : ι → E) (hx : Summable fun i => K i * ‖x i‖) :
    (∀ m, Summable fun i => A i m • x i) ∧ Summable (fun m => w m * ‖∑' i, A i m • x i‖) ∧
    ∑' m, w m * ‖∑' i, A i m • x i‖ ≤ ∑' i, K i * ‖x i‖ ∧
    Summable (fun p : ι × ℕ => (w p.2 * |A p.1 p.2|) * ‖x p.1‖) := by
  have hF0 : ∀ p : ι × ℕ, 0 ≤ (w p.2 * |A p.1 p.2|) * ‖x p.1‖ := fun p =>
    mul_nonneg (mul_nonneg (hw _).le (abs_nonneg _)) (norm_nonneg _)
  have hrow : ∀ i, ∑' m, (w m * |A i m|) * ‖x i‖ ≤ K i * ‖x i‖ := fun i => by
    rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hA i).2 (norm_nonneg _)
  have hF : Summable (fun p : ι × ℕ => (w p.2 * |A p.1 p.2|) * ‖x p.1‖) :=
    (summable_prod_of_nonneg hF0).2 ⟨fun i => (hA i).1.mul_right ‖x i‖,
      Summable.of_nonneg_of_le (fun i => tsum_nonneg fun m => hF0 (i, m)) hrow hx⟩
  have hF' : Summable (fun p : ℕ × ι => (w p.1 * |A p.2 p.1|) * ‖x p.2‖) := hF.prod_symm
  have h0 : ∀ m, Summable fun i => ‖A i m • x i‖ := fun m => by
    have h := (hF'.prod_factor m).mul_left (w m)⁻¹
    refine h.congr fun i => ?_
    have := (hw m).ne'
    simp only [norm_smul, Real.norm_eq_abs]
    field_simp
  have h1 : ∀ m, Summable fun i => A i m • x i := fun m => (h0 m).of_norm
  have h2 : ∀ m, w m * ‖∑' i, A i m • x i‖ ≤ ∑' i, (w m * |A i m|) * ‖x i‖ := fun m => by
    calc _ ≤ w m * ∑' i, ‖A i m • x i‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (h0 m)) (hw m).le
      _ = _ := by
        rw [← tsum_mul_left]
        refine tsum_congr fun i => ?_
        rw [norm_smul, Real.norm_eq_abs]; ring
  have h3 : Summable (fun m => ∑' i, (w m * |A i m|) * ‖x i‖) := hF'.prod
  have h4 : Summable (fun m => w m * ‖∑' i, A i m • x i‖) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (hw m).le (norm_nonneg _)) h2 h3
  refine ⟨h1, h4, ?_, hF⟩
  calc _ ≤ ∑' m, ∑' i, (w m * |A i m|) * ‖x i‖ := h4.tsum_le_tsum h2 h3
    _ = ∑' i, ∑' m, (w m * |A i m|) * ‖x i‖ :=
        Summable.tsum_comm (f := fun i m => (w m * |A i m|) * ‖x i‖) hF
    _ ≤ ∑' i, K i * ‖x i‖ := hF.prod.tsum_le_tsum hrow hx

set_option maxHeartbeats 1600000 in
lemma A_Gev {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (w : ℕ → ℝ) (hw : ∀ m, 0 < w m) (A : ι → ℕ → ℝ) (K : ι → ℝ)
    (hA : ∀ i, Summable (fun m => w m * |A i m|) ∧ ∑' m, w m * |A i m| ≤ K i)
    (x : ι → E) (hx : Summable fun i => K i * ‖x i‖) (L : E →L[ℝ] ℝ) (φ : ℕ → ℝ)
    (hφ : ∀ m, |φ m| ≤ w m) (v : ι → ℝ) (hv : ∀ i, HasSum (fun m => A i m * φ m) (v i)) :
    Summable (fun m => L (∑' i, A i m • x i) * φ m) ∧
    ∑' m, L (∑' i, A i m • x i) * φ m = ∑' i, v i * L (x i) := by
  obtain ⟨h1, h2, -, h4⟩ := A_G w hw A K hA x hx
  have hb : ∀ e, |L e| ≤ ‖L‖ * ‖e‖ := fun e => L.le_opNorm e
  constructor
  · refine Summable.of_norm_bounded (h2.mul_left ‖L‖) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ (‖L‖ * ‖∑' i, A i m • x i‖) * w m :=
          mul_le_mul (hb _) (hφ m) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · have hH : Summable (fun p : ι × ℕ => A p.1 p.2 * L (x p.1) * φ p.2) := by
      refine Summable.of_norm_bounded (h4.mul_left ‖L‖) fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc _ ≤ (|A p.1 p.2| * (‖L‖ * ‖x p.1‖)) * w p.2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)) (hφ _) (abs_nonneg _)
              (by positivity)
        _ = _ := by ring
    calc _ = ∑' m, ∑' i, A i m * L (x i) * φ m := by
          refine tsum_congr fun m => ?_
          rw [L.map_tsum (h1 m), ← tsum_mul_right]
          refine tsum_congr fun i => ?_
          simp
      _ = ∑' i, ∑' m, A i m * L (x i) * φ m :=
          Summable.tsum_comm (f := fun i m => A i m * L (x i) * φ m) hH
      _ = _ := by
          refine tsum_congr fun i => ?_
          rw [← (hv i).tsum_eq, ← tsum_mul_right]
          exact tsum_congr fun m => by ring


def A_duh (μ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-μ*t) * ∫ s in (0:ℝ)..t, Real.exp (μ*s) * g s

lemma A_duh_deriv (μ : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    HasDerivAt (A_duh μ g) (-μ * A_duh μ g t + g t) t := by
  have hc : Continuous fun s => Real.exp (μ*s) * g s := by fun_prop
  have h1 : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, Real.exp (μ*s) * g s)
      (Real.exp (μ*t) * g t) t := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 : HasDerivAt (fun t => Real.exp (-μ*t)) (Real.exp (-μ*t) * (-μ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-μ)).exp
  have h3 : HasDerivAt (A_duh μ g) _ t := h2.mul h1
  refine h3.congr_deriv ?_
  have h4 : Real.exp (-μ*t) * Real.exp (μ*t) = 1 := by
    rw [← Real.exp_add]; simp
  unfold A_duh
  linear_combination (g t) * h4

lemma A_duh_sub (μ : ℝ) (g h : ℝ → ℝ) (hg : Continuous g) (hh : Continuous h) (t : ℝ) :
    A_duh μ g t - A_duh μ h t = A_duh μ (fun s => g s - h s) t := by
  have hc : Continuous fun s => Real.exp (μ*s) * g s := by fun_prop
  have hc' : Continuous fun s => Real.exp (μ*s) * h s := by fun_prop
  unfold A_duh
  rw [← mul_sub, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (hc'.intervalIntegrable _ _)]
  simp only [mul_sub]

lemma A_duh_bound (μ Λ T G : ℝ) (hμ : 0 ≤ μ) (hΛ : 0 ≤ Λ) (g : ℝ → ℝ) (hg : Continuous g)
    (hG : ∀ s, |g s| ≤ G) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (μ+Λ) * |A_duh μ g t| ≤ (1+Λ*T)*G := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  have hc : Continuous fun s => Real.exp (μ*s) * g s := by fun_prop
  have hc1 : Continuous fun s => Real.exp (μ*s) := by fun_prop
  have hc2 : Continuous fun s => Real.exp (μ*s) * G := by fun_prop
  have hI1 : |∫ s in (0:ℝ)..t, Real.exp (μ*s) * g s| ≤ (∫ s in (0:ℝ)..t, Real.exp (μ*s)) * G := by
    rw [← intervalIntegral.integral_mul_const]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
    refine intervalIntegral.integral_mono_on ht.1 (hc.abs.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _) fun x _ => ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hG x) (Real.exp_pos _).le
  have hI2 : μ * (∫ s in (0:ℝ)..t, Real.exp (μ*s)) = Real.exp (μ*t) - 1 := by
    rw [← intervalIntegral.integral_const_mul]
    have hd : ∀ x ∈ uIcc 0 t, HasDerivAt (fun s => Real.exp (μ*s)) (μ * Real.exp (μ*x)) x := by
      intro x _
      have := ((hasDerivAt_id x).const_mul μ).exp
      simpa [mul_comm] using this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul hc1).intervalIntegrable _ _)]
    simp
  have hI3 : (∫ s in (0:ℝ)..t, Real.exp (μ*s)) ≤ t * Real.exp (μ*t) := by
    have : (∫ s in (0:ℝ)..t, Real.exp (μ*s)) ≤ ∫ s in (0:ℝ)..t, Real.exp (μ*t) := by
      refine intervalIntegral.integral_mono_on ht.1 (hc1.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun x hx => ?_
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx.2 hμ)
    simpa using this
  have h4 : Real.exp (-μ*t) * Real.exp (μ*t) = 1 := by
    rw [← Real.exp_add]; simp
  have ha : 0 < Real.exp (-μ*t) := Real.exp_pos _
  unfold A_duh
  rw [abs_mul, abs_of_pos ha]
  generalize (∫ s in (0:ℝ)..t, Real.exp (μ*s)) = I at *
  generalize |∫ s in (0:ℝ)..t, Real.exp (μ*s) * g s| = J at *
  generalize Real.exp (-μ*t) = a at *
  generalize Real.exp (μ*t) = b at *
  calc (μ+Λ) * (a * J) ≤ (μ+Λ) * (a * (I * G)) := by gcongr
    _ = (a * (μ * I) + Λ * (a * I)) * G := by ring
    _ ≤ (a * (μ * I) + Λ * (a * (t * b))) * G := by gcongr
    _ = (a*b - a + Λ * t * (a*b)) * G := by rw [hI2]; ring
    _ = (1 - a + Λ * t) * G := by rw [h4]; ring
    _ ≤ (1 + Λ*T) * G := by
      refine mul_le_mul_of_nonneg_right ?_ hG0
      have := mul_le_mul_of_nonneg_left ht.2 hΛ
      linarith

lemma A_duh_cont (μ : ℝ) (g : ℝ → ℝ) (hg : Continuous g) : Continuous (A_duh μ g) :=
  continuous_iff_continuousAt.2 fun t => (A_duh_deriv μ g hg t).continuousAt

def A_ext {T : ℝ} (hT : 0 ≤ T) (g : C(Icc (0:ℝ) T, ℝ)) : ℝ → ℝ := IccExtend hT g

lemma A_ext_cont {T : ℝ} (hT : 0 ≤ T) (g : C(Icc (0:ℝ) T, ℝ)) : Continuous (A_ext hT g) :=
  g.continuous.Icc_extend'

lemma A_ext_of {T : ℝ} (hT : 0 ≤ T) (g : C(Icc (0:ℝ) T, ℝ)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    A_ext hT g t = g ⟨t, ht⟩ := IccExtend_of_mem _ _ ht

lemma A_ext_le {T : ℝ} (hT : 0 ≤ T) (g : C(Icc (0:ℝ) T, ℝ)) (t : ℝ) :
    |A_ext hT g t| ≤ ‖g‖ := g.norm_coe_le_norm _

def A_S {T : ℝ} (hT : 0 ≤ T) (μ : ℝ) (g : C(Icc (0:ℝ) T, ℝ)) : C(Icc (0:ℝ) T, ℝ) :=
  ⟨fun t => A_duh μ (A_ext hT g) t,
    (A_duh_cont μ _ (A_ext_cont hT g)).comp continuous_subtype_val⟩

lemma A_S_sub {T : ℝ} (hT : 0 ≤ T) (μ : ℝ) (g h : C(Icc (0:ℝ) T, ℝ)) :
    A_S hT μ g - A_S hT μ h = A_S hT μ (g - h) := by
  ext t
  exact A_duh_sub μ _ _ (A_ext_cont hT g) (A_ext_cont hT h) t

lemma A_S_bound {T : ℝ} (hT : 0 ≤ T) (μ Λ : ℝ) (hμ : 0 ≤ μ) (hΛ : 0 < Λ)
    (g : C(Icc (0:ℝ) T, ℝ)) : (μ+Λ) * ‖A_S hT μ g‖ ≤ (1+Λ*T)*‖g‖ := by
  have hp : 0 < μ + Λ := by linarith
  have h : ‖A_S hT μ g‖ ≤ (1+Λ*T)*‖g‖/(μ+Λ) := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    rw [le_div_iff₀ hp, mul_comm]
    exact A_duh_bound μ Λ T ‖g‖ hμ hΛ.le _ (A_ext_cont hT g) (A_ext_le hT g) t t.2
  rw [le_div_iff₀ hp] at h
  linarith


def A_t (z : ℝ) (n : ℕ) : ℝ := (Polynomial.Chebyshev.T ℝ n).eval z
def A_t1 (z : ℝ) (n : ℕ) : ℝ := (Polynomial.Chebyshev.T ℝ n).derivative.eval z
def A_t2 (z : ℝ) (n : ℕ) : ℝ := (Polynomial.Chebyshev.T ℝ n).derivative.derivative.eval z
def A_ab (n i : ℕ) : ℕ := ((n:ℤ) - 2*i - 2).natAbs

lemma A_t_natAbs (z : ℝ) (m : ℤ) : A_t z m.natAbs = (Polynomial.Chebyshev.T ℝ m).eval z := by
  unfold A_t; rw [Polynomial.Chebyshev.T_natAbs]

lemma A_xU (z : ℝ) (n : ℕ) : z * (Polynomial.Chebyshev.U ℝ ((n:ℤ)-1)).eval z
    = ∑ i ∈ Finset.range n, A_t z (A_ab n i) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h : A_ab 1 0 = 1 := by unfold A_ab; norm_num
    simp [h, A_t]
  | more n ih _ =>
    have h1 : ∀ i, A_ab (n+2) (i+1) = A_ab n i := by
      intro i; unfold A_ab; congr 1; push_cast; ring
    have h2 : A_ab (n+2) 0 = n := by unfold A_ab; push_cast; omega
    have h3 : A_ab n n = n+2 := by unfold A_ab; omega
    have e := congrArg (Polynomial.eval z) (Polynomial.Chebyshev.T_eq_X_mul_U_sub_U (R := ℝ) (n:ℤ))
    have e2 := congrArg (Polynomial.eval z)
      (Polynomial.Chebyshev.U_eq_X_mul_U_add_T (R := ℝ) ((n:ℤ)-1))
    simp only [sub_add_cancel, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_sub] at e e2
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    rw [show (((n+2:ℕ):ℤ)) - 1 = (n:ℤ)+1 by push_cast; ring]
    simp only [h1, h2, h3, ← ih]
    have h4 : A_t z (n+2) = (Polynomial.Chebyshev.T ℝ ((n:ℤ)+2)).eval z := by
      unfold A_t; push_cast; rfl
    rw [h4]; unfold A_t; linarith

lemma A_t1_U (z : ℝ) (n : ℕ) :
    A_t1 z n = n * (Polynomial.Chebyshev.U ℝ ((n:ℤ)-1)).eval z := by
  have e1 := congrArg (Polynomial.eval z)
    (Polynomial.Chebyshev.T_derivative_eq_U (R := ℝ) (n:ℤ))
  rw [Polynomial.eval_mul] at e1
  unfold A_t1
  rw [e1]; simp

lemma A_L (z : ℝ) (n : ℕ) : (1 - z^2) * A_t2 z n - 2*z*A_t1 z n
    = -(n:ℝ)^2 * A_t z n - n * ∑ i ∈ Finset.range n, A_t z (A_ab n i) := by
  have e := Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T
    (R := ℝ) (n:ℤ)
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply] at e
  have e := congrArg (Polynomial.eval z) e
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Int.cast_natCast, Polynomial.eval_natCast] at e
  have e1 := A_t1_U z n
  have e2 := A_xU z n
  have e3 : (1 - z^2) * A_t2 z n = z * A_t1 z n - (n:ℝ)^2 * A_t z n := e
  rw [← e2, e3, e1]; ring

lemma A_dd (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) (j k : ℕ) :
    (1 - z^2) * (A_t1 z j * A_t1 z k)
      = (j*k/2 : ℝ) * (A_t z ((j:ℤ)-k).natAbs - A_t z (j+k)) := by
  obtain ⟨θ, rfl⟩ : ∃ θ, z = Real.cos θ :=
    ⟨Real.arccos z, (Real.cos_arccos hz.1 hz.2).symm⟩
  have h : ∀ n : ℕ, A_t1 (Real.cos θ) n * Real.sin θ = n * Real.sin (n*θ) := by
    intro n
    have e2 := Polynomial.Chebyshev.U_real_cos θ ((n:ℤ)-1)
    rw [A_t1_U, mul_assoc, e2]
    congr 2; push_cast; ring
  have h1 : A_t (Real.cos θ) (j+k) = Real.cos (j*θ + k*θ) := by
    unfold A_t; rw [Polynomial.Chebyshev.T_real_cos]; congr 1; push_cast; ring
  have h2 : A_t (Real.cos θ) ((j:ℤ)-k).natAbs = Real.cos (j*θ - k*θ) := by
    rw [A_t_natAbs, Polynomial.Chebyshev.T_real_cos]; congr 1; push_cast; ring
  have h3 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ; linarith
  rw [h1, h2, h3, Real.cos_add, Real.cos_sub]
  linear_combination (A_t1 (Real.cos θ) k * Real.sin θ) * h j + (j * Real.sin (j*θ)) * h k

lemma A_tt (z : ℝ) (j k : ℕ) :
    A_t z j * A_t z k = 1/2 * (A_t z (j+k) + A_t z ((j:ℤ)-k).natAbs) := by
  have e := congrArg (Polynomial.eval z) (Polynomial.Chebyshev.T_mul_T (R := ℝ) (j:ℤ) (k:ℤ))
  have h4 : A_t z (j+k) = (Polynomial.Chebyshev.T ℝ ((j:ℤ)+k)).eval z := by
    unfold A_t; push_cast; rfl
  rw [A_t_natAbs, h4]
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_add] at e
  have h2 : Polynomial.eval z (2 : Polynomial ℝ) = 2 := by simp
  rw [h2] at e
  unfold A_t; linarith

lemma A_t_le (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) (n : ℕ) : |A_t z n| ≤ 1 :=
  Polynomial.Chebyshev.abs_eval_T_real_le_one n (abs_le.2 hz)

lemma A_t1_le (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) (n : ℕ) : |A_t1 z n| ≤ (n:ℝ)^2 := by
  have h := Polynomial.Chebyshev.abs_iterate_derivative_T_real_le n 1 (abs_le.2 hz)
  rw [Function.iterate_one, Polynomial.Chebyshev.derivative_T_eval_one] at h
  simpa [A_t1] using h

lemma A_t2_le (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) (n : ℕ) :
    |(1 - z^2) * A_t2 z n| ≤ 4 * (n:ℝ)^2 := by
  have e := A_L z n
  have h1 := A_t1_le z hz n
  have h0 := A_t_le z hz n
  have h2 : |∑ i ∈ Finset.range n, A_t z (A_ab n i)| ≤ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => A_t_le z hz _).trans ?_
    simp
  have hz' : |z| ≤ 1 := abs_le.2 hz
  have e' : (1 - z^2) * A_t2 z n = 2*(z*A_t1 z n) - (n:ℝ)^2 * A_t z n
      - n * ∑ i ∈ Finset.range n, A_t z (A_ab n i) := by linarith
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have b1 : |z*A_t1 z n| ≤ (n:ℝ)^2 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hz').trans h1
  have b2 : |(n:ℝ)^2 * A_t z n| ≤ (n:ℝ)^2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^2)]
    exact mul_le_of_le_one_right (by positivity) h0
  have b3 : |n * ∑ i ∈ Finset.range n, A_t z (A_ab n i)| ≤ (n:ℝ)^2 := by
    rw [abs_mul, abs_of_nonneg hn, sq]
    exact mul_le_mul_of_nonneg_left h2 hn
  rw [e', abs_le]
  rw [abs_le] at b1 b2 b3
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

lemma A_hc {ι : Type*} {f g : ι → ℝ} {a : ℝ} (h : HasSum f a) (e : ∀ i, g i = f i) : HasSum g a := by
  rw [show g = f from funext e]; exact h



def A_w (ρ : ℝ) (n : ℕ) : ℝ := (1+n) * ρ^n
def A_W (ρ Λ : ℝ) (n : ℕ) : ℝ := A_w ρ n * ((n:ℝ)^2 + Λ)
def A_δ (k m : ℕ) : ℝ := if m = k then 1 else 0

lemma A_w_pos {ρ : ℝ} (hρ : 1 < ρ) (n : ℕ) : 0 < A_w ρ n := by
  have : 0 < ρ := by linarith
  unfold A_w; positivity

lemma A_w_ge {ρ : ℝ} (hρ : 1 < ρ) (n : ℕ) : ρ^n ≤ A_w ρ n := by
  have h1 : 0 < ρ := by linarith
  have h2 : 0 < ρ^n := by positivity
  have h3 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  unfold A_w; nlinarith

lemma A_w_one {ρ : ℝ} (hρ : 1 < ρ) (n : ℕ) : 1 ≤ A_w ρ n :=
  (one_le_pow₀ hρ.le).trans (A_w_ge hρ n)

lemma A_w_mono {ρ : ℝ} (hρ : 1 < ρ) {m n : ℕ} (h : m ≤ n) : A_w ρ m ≤ A_w ρ n := by
  have h1 : 0 < ρ := by linarith
  have h2 : ρ^m ≤ ρ^n := pow_le_pow_right₀ hρ.le h
  have h3 : (m:ℝ) ≤ n := by exact_mod_cast h
  unfold A_w; gcongr

lemma A_w_add {ρ : ℝ} (hρ : 1 < ρ) (j k : ℕ) : A_w ρ (j+k) ≤ A_w ρ j * A_w ρ k := by
  have h1 : 0 < ρ := by linarith
  have h0 : (0:ℝ) ≤ (j:ℝ) * k := by positivity
  have h2 : (1 + ((j:ℝ)+k)) ≤ (1+j)*(1+k) := by nlinarith
  unfold A_w; rw [pow_add]; push_cast
  calc _ ≤ ((1+j)*(1+k) : ℝ) * (ρ^j*ρ^k) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

lemma A_w_sub {ρ : ℝ} (hρ : 1 < ρ) (j k : ℕ) :
    A_w ρ ((j:ℤ)-k).natAbs ≤ A_w ρ j * A_w ρ k :=
  (A_w_mono hρ (by omega)).trans (A_w_add hρ j k)

lemma A_ab_sum (n : ℕ) : ∑ i ∈ Finset.range n, (1 + (A_ab n i : ℝ)) ≤ ((n:ℝ)+1)^2/2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h : A_ab 1 0 = 1 := by unfold A_ab; norm_num
    simp [h]; norm_num
  | more n ih _ =>
    have h1 : ∀ i, A_ab (n+2) (i+1) = A_ab n i := by
      intro i; unfold A_ab; congr 1; push_cast; ring
    have h2 : A_ab (n+2) 0 = n := by unfold A_ab; push_cast; omega
    have h3 : A_ab n n = n+2 := by unfold A_ab; omega
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [h1, h2, h3]
    push_cast
    nlinarith

lemma A_w_sum {ρ : ℝ} (hρ : 1 < ρ) (k : ℕ) :
    k * ∑ i ∈ Finset.range k, A_w ρ (A_ab k i) ≤ ((k:ℝ)*(k+1)/2) * A_w ρ k := by
  have h1 : 0 < ρ := by linarith
  have h : ∀ i ∈ Finset.range k, A_w ρ (A_ab k i) ≤ (1 + (A_ab k i:ℝ)) * ρ^k := by
    intro i hi
    have h2 : A_ab k i ≤ k := by
      have := Finset.mem_range.1 hi
      unfold A_ab; omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ.le h2) (by positivity)
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  calc _ ≤ k * ∑ i ∈ Finset.range k, (1 + (A_ab k i:ℝ)) * ρ^k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) hk
    _ = k * (∑ i ∈ Finset.range k, (1 + (A_ab k i:ℝ))) * ρ^k := by
        rw [← Finset.sum_mul]; ring
    _ ≤ k * (((k:ℝ)+1)^2/2) * ρ^k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (A_ab_sum k) hk) (by positivity)
    _ = _ := by unfold A_w; ring

def A_At (w : ℕ → ℝ) (p : ℕ → ℝ) (K : ℝ) (v : ℝ → ℝ) : Prop :=
  (Summable (fun m => w m * |p m|) ∧ ∑' m, w m * |p m| ≤ K) ∧
    ∀ z, HasSum (fun m => p m * A_t z m) (v z)

lemma A_At_add {w p q : ℕ → ℝ} {K L : ℝ} {v u : ℝ → ℝ} (hw : ∀ m, 0 < w m)
    (hp : A_At w p K v) (hq : A_At w q L u) :
    A_At w (fun m => p m + q m) (K+L) (fun z => v z + u z) := by
  have hs := hp.1.1.add hq.1.1
  have hle : ∀ m, w m * |p m + q m| ≤ w m * |p m| + w m * |q m| := fun m => by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw m).le
  have h := Summable.of_nonneg_of_le (fun m => mul_nonneg (hw m).le (abs_nonneg _)) hle hs
  refine ⟨⟨h, (h.tsum_le_tsum hle hs).trans ?_⟩, fun z => ?_⟩
  · rw [hp.1.1.tsum_add hq.1.1]; linarith [hp.1.2, hq.1.2]
  · exact A_hc ((hp.2 z).add (hq.2 z)) fun m => by ring

lemma A_At_smul {w p : ℕ → ℝ} {K : ℝ} {v : ℝ → ℝ} (c : ℝ) (hp : A_At w p K v) :
    A_At w (fun m => c * p m) (|c| * K) (fun z => c * v z) := by
  have he : (fun m => w m * |c * p m|) = fun m => |c| * (w m * |p m|) := by
    funext m; rw [abs_mul]; ring
  refine ⟨⟨by rw [he]; exact hp.1.1.mul_left _, ?_⟩, fun z => ?_⟩
  · rw [he, tsum_mul_left]; exact mul_le_mul_of_nonneg_left hp.1.2 (abs_nonneg _)
  · exact A_hc ((hp.2 z).mul_left c) fun m => by ring

lemma A_At_mono {w p : ℕ → ℝ} {K L : ℝ} {v : ℝ → ℝ} (hp : A_At w p K v) (h : K ≤ L) :
    A_At w p L v := ⟨⟨hp.1.1, hp.1.2.trans h⟩, hp.2⟩

lemma A_At_d (w : ℕ → ℝ) (k : ℕ) : A_At w (A_δ k) (w k) (fun z => A_t z k) := by
  have he : (fun m => w m * |A_δ k m|) = fun m => if m = k then w k else 0 := by
    funext m; unfold A_δ; split_ifs with h
    · subst h; simp
    · simp
  have hs : HasSum (fun m => w m * |A_δ k m|) (w k) := by rw [he]; exact hasSum_ite_eq k (w k)
  refine ⟨⟨hs.summable, hs.tsum_eq.le⟩, fun z => ?_⟩
  have he : (fun m => A_δ k m * A_t z m) = fun m => if m = k then A_t z k else 0 := by
    funext m; unfold A_δ; split_ifs with h
    · subst h; simp
    · simp
  rw [he]; exact hasSum_ite_eq k _

lemma A_At_sum {w : ℕ → ℝ} (hw : ∀ m, 0 < w m) (s : Finset ℕ) (p : ℕ → ℕ → ℝ) (K : ℕ → ℝ)
    (v : ℕ → ℝ → ℝ) (h : ∀ i, A_At w (p i) (K i) (v i)) :
    A_At w (fun m => ∑ i ∈ s, p i m) (∑ i ∈ s, K i) (fun z => ∑ i ∈ s, v i z) := by
  induction s using Finset.induction_on with
  | empty => refine ⟨⟨?_, ?_⟩, fun z => ?_⟩ <;> simp [summable_zero, hasSum_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact A_At_add hw (h a) ih

lemma A_At_D {ρ : ℝ} (hρ : 1 < ρ) (j k : ℕ) :
    A_At (A_w ρ) (fun m => 1/2 * (A_δ (j+k) m + A_δ ((j:ℤ)-k).natAbs m)) (A_w ρ j * A_w ρ k)
      (fun z => 1/2 * (A_t z (j+k) + A_t z ((j:ℤ)-k).natAbs)) := by
  refine A_At_mono (A_At_smul (1/2) (A_At_add (A_w_pos hρ) (A_At_d _ _) (A_At_d _ _))) ?_
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith [A_w_add hρ j k, A_w_sub hρ j k]

lemma A_At_Dm {ρ : ℝ} (hρ : 1 < ρ) (j k : ℕ) :
    A_At (A_w ρ) (fun m => (j*k/2 : ℝ) * (A_δ ((j:ℤ)-k).natAbs m + (-1) * A_δ (j+k) m))
      ((j*k : ℝ) * (A_w ρ j * A_w ρ k))
      (fun z => (j*k/2 : ℝ) * (A_t z ((j:ℤ)-k).natAbs + (-1) * A_t z (j+k))) := by
  refine A_At_mono (A_At_smul (j*k/2 : ℝ)
    (A_At_add (A_w_pos hρ) (A_At_d _ _) (A_At_smul (-1) (A_At_d _ _)))) ?_
  have h0 : (0:ℝ) ≤ j*k/2 := by positivity
  rw [abs_of_nonneg h0, abs_neg, abs_one, one_mul]
  have := mul_le_mul_of_nonneg_left (add_le_add (A_w_sub hρ j k) (A_w_add hρ j k)) h0
  linarith

lemma A_lin {ρ : ℝ} (hρ : 1 < ρ) (s Λ : ℝ) (hΛ : 1 ≤ Λ) : ∃ l : ℕ → ℕ → ℝ,
    (∀ k, Summable (fun m => A_w ρ m * |l k m|) ∧
      ∑' m, A_w ρ m * |l k m| ≤ (9/16 + (1+|s|)/Λ) * A_W ρ Λ k) ∧
    ∀ k z, HasSum (fun m => l k m * A_t z m)
      ((1-z^2)*A_t2 z k - 2*z*A_t1 z k + (k:ℝ)^2 * A_t z k + s * A_t z k) := by
  have H : ∀ k : ℕ, A_At (A_w ρ)
      (fun m => s * A_δ k m + (-(k:ℝ)) * ∑ i ∈ Finset.range k, A_δ (A_ab k i) m)
      (|s| * A_w ρ k + |-(k:ℝ)| * ∑ i ∈ Finset.range k, A_w ρ (A_ab k i))
      (fun z => s * A_t z k + (-(k:ℝ)) * ∑ i ∈ Finset.range k, A_t z (A_ab k i)) := fun k =>
    A_At_add (A_w_pos hρ) (A_At_smul _ (A_At_d _ _)) (A_At_smul _
      (A_At_sum (A_w_pos hρ) _ (fun i => A_δ (A_ab k i)) (fun i => A_w ρ (A_ab k i))
        (fun i z => A_t z (A_ab k i)) fun i => A_At_d _ _))
  refine ⟨_, fun k => ⟨(H k).1.1, (H k).1.2.trans ?_⟩, fun k z => ?_⟩
  · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have h1 := A_w_sum hρ k
    have h2 := A_w_pos hρ k
    have hΛ0 : 0 < Λ := by linarith
    have key : |s| + (k:ℝ)*(k+1)/2 ≤ (9/16 + (1+|s|)/Λ)*((k:ℝ)^2+Λ) := by
      have e : (9/16 + (1+|s|)/Λ)*((k:ℝ)^2+Λ)
          = 9/16*(k:ℝ)^2 + 9/16*Λ + (1+|s|)/Λ*(k:ℝ)^2 + (1+|s|) := by
        field_simp
        ring
      have h3 : 0 ≤ (1+|s|)/Λ*(k:ℝ)^2 := by positivity
      rw [e]; nlinarith [sq_nonneg ((k:ℝ)/4-1)]
    calc _ ≤ (|s| + (k:ℝ)*(k+1)/2) * A_w ρ k := by linarith
      _ ≤ ((9/16 + (1+|s|)/Λ)*((k:ℝ)^2+Λ)) * A_w ρ k := mul_le_mul_of_nonneg_right key h2.le
      _ = _ := by unfold A_W; ring
  · have h := (H k).2 z
    have e := A_L z k
    have e' : (1-z^2)*A_t2 z k - 2*z*A_t1 z k + (k:ℝ)^2 * A_t z k + s * A_t z k
      = s * A_t z k + (-(k:ℝ)) * ∑ i ∈ Finset.range k, A_t z (A_ab k i) := by
      linear_combination e
    rw [e']; exact h

lemma A_quad {ρ : ℝ} (hρ : 1 < ρ) (Λ : ℝ) (hΛ : 1 ≤ Λ) : ∃ q : ℕ × ℕ → ℕ → ℝ,
    (∀ p, Summable (fun m => A_w ρ m * |q p m|) ∧
      ∑' m, A_w ρ m * |q p m| ≤ 4/Λ * (A_W ρ Λ p.1 * A_W ρ Λ p.2)) ∧
    ∀ p : ℕ × ℕ, ∀ z ∈ Icc (-1:ℝ) 1, HasSum (fun m => q p m * A_t z m)
      (A_t z p.1 * ((1-z^2)*A_t2 z p.2 - 2*z*A_t1 z p.2) - (1-z^2)*(A_t1 z p.1 * A_t1 z p.2)
        + 2*(A_t z p.1 * A_t z p.2)) := by
  have H := fun p : ℕ × ℕ =>
    A_At_add (A_w_pos hρ) (A_At_smul (2-(p.2:ℝ)^2) (A_At_D hρ p.1 p.2))
      (A_At_add (A_w_pos hρ) (A_At_smul (-(p.2:ℝ)) (A_At_sum (A_w_pos hρ) (Finset.range p.2) _ _ _
        fun i => A_At_D hρ p.1 (A_ab p.2 i))) (A_At_smul (-1) (A_At_Dm hρ p.1 p.2)))
  refine ⟨_, fun p => ⟨(H p).1.1, (H p).1.2.trans ?_⟩, fun p z hz => ?_⟩
  · obtain ⟨j, k⟩ := p
    dsimp only
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    rw [abs_neg, abs_of_nonneg hk, abs_neg, abs_one, one_mul, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (A_w_sum hρ k) (A_w_pos hρ j).le
    have h2 := mul_pos (A_w_pos hρ j) (A_w_pos hρ k)
    have hΛ0 : 0 < Λ := by linarith
    have h3 : |2-(k:ℝ)^2| ≤ 2 + (k:ℝ)^2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (k:ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 h2.le
    have key : 2 + (k:ℝ)^2 + (k:ℝ)*(k+1)/2 + j*k ≤ 4/Λ*(((j:ℝ)^2+Λ)*((k:ℝ)^2+Λ)) := by
      have e : 4/Λ*(((j:ℝ)^2+Λ)*((k:ℝ)^2+Λ))
          = 4*((j:ℝ)^2*(k:ℝ)^2)/Λ + 4*(j:ℝ)^2 + 4*(k:ℝ)^2 + 4*Λ := by
        field_simp; ring
      have h5 : 0 ≤ 4*((j:ℝ)^2*(k:ℝ)^2)/Λ := by positivity
      rw [e]; nlinarith [sq_nonneg ((j:ℝ)-k), sq_nonneg ((k:ℝ)-1), sq_nonneg (j:ℝ), sq_nonneg (k:ℝ)]
    calc _ ≤ (2 + (k:ℝ)^2 + (k:ℝ)*(k+1)/2 + j*k) * (A_w ρ j * A_w ρ k) := by linarith
      _ ≤ (4/Λ*(((j:ℝ)^2+Λ)*((k:ℝ)^2+Λ))) * (A_w ρ j * A_w ρ k) :=
          mul_le_mul_of_nonneg_right key h2.le
      _ = _ := by unfold A_W; ring
  · obtain ⟨j, k⟩ := p
    have h := (H (j, k)).2 z
    dsimp only at h ⊢
    have e := A_L z k
    have h1 := A_tt z j k
    have h2 : A_t z j * ∑ i ∈ Finset.range k, A_t z (A_ab k i) = ∑ i ∈ Finset.range k,
        1/2 * (A_t z (j + A_ab k i) + A_t z ((j:ℤ) - (A_ab k i : ℕ)).natAbs) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => A_tt z j _
    have h3 := A_dd z hz j k
    refine (congrArg (HasSum _) ?_).mpr h
    linear_combination A_t z j * e + (2-(k:ℝ)^2) * h1 - k * h2 - h3

lemma A_hprod {a b : ℕ → ℝ} {A B : ℝ} (ha : HasSum a A) (hb : HasSum b B) :
    HasSum (fun p : ℕ × ℕ => a p.1 * b p.2) (A*B) := by
  have h1 : Summable fun n => ‖a n‖ := summable_norm_iff.2 ha.summable
  have h2 : Summable fun n => ‖b n‖ := summable_norm_iff.2 hb.summable
  rw [← ha.tsum_eq, ← hb.tsum_eq, tsum_mul_tsum_of_summable_norm h1 h2]
  exact (summable_mul_of_summable_norm h1 h2).hasSum

lemma A_ident (z r : ℝ) (x t t1 t2 : ℕ → ℝ) (hx : Summable fun j : ℕ => |x j| * (1+(j:ℝ)^2))
    (h0 : ∀ j, |t j| ≤ 1) (h1 : ∀ j : ℕ, |t1 j| ≤ (j:ℝ)^2)
    (h2 : ∀ j : ℕ, |(1-z^2)*t2 j| ≤ 4*(j:ℝ)^2) :
    ∑' j : ℕ, -(j:ℝ)^2 * x j * t j + ((2-2*r)
      + ∑' j : ℕ, ((1-z^2)*t2 j - 2*z*t1 j + (j:ℝ)^2*t j + (4-2*r)*t j) * x j
      + ∑' p : ℕ × ℕ, (t p.1 * ((1-z^2)*t2 p.2 - 2*z*t1 p.2) - (1-z^2)*(t1 p.1*t1 p.2)
          + 2*(t p.1*t p.2)) * (x p.1 * x p.2))
    = 2*(1+∑' n, x n * t n)^2
      + (1+∑' n, x n * t n)*((1-z^2)*(∑' n, x n * t2 n) - 2*z*(∑' n, x n * t1 n))
      - (1-z^2)*(∑' n, x n * t1 n)^2 - 2*r*(1+∑' n, x n * t n) := by
  have key : ∀ y : ℕ → ℝ, (∀ j : ℕ, |y j| ≤ 4*(1+(j:ℝ)^2)) → Summable fun j => x j * y j := by
    intro y hy
    refine Summable.of_norm_bounded (hx.mul_left 4) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |x j| * |y j| ≤ |x j| * (4*(1+(j:ℝ)^2)) :=
          mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
      _ = _ := by ring
  have H0 := (key t fun j => by nlinarith [h0 j, sq_nonneg (j:ℝ)]).hasSum
  have H1 := (key t1 fun j => by nlinarith [h1 j, sq_nonneg (j:ℝ)]).hasSum
  have H2 := (key (fun j => (1-z^2)*t2 j) fun j => by nlinarith [h2 j, sq_nonneg (j:ℝ)]).hasSum
  have H3 := (key (fun j : ℕ => (j:ℝ)^2 * t j) fun j => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (j:ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left (h0 j) (sq_nonneg (j:ℝ)), sq_nonneg (j:ℝ)]).hasSum
  have e2 : ∑' j, x j * ((1-z^2)*t2 j) = (1-z^2) * ∑' j, x j * t2 j := by
    rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
  rw [e2] at H2
  generalize (∑' j, x j * t j) = f at *
  generalize (∑' j, x j * t1 j) = f1 at *
  generalize (∑' j, x j * t2 j) = f2 at *
  generalize (∑' j : ℕ, x j * ((j:ℝ)^2 * t j)) = P at *
  have HL := H2.sub (H1.mul_left (2*z))
  have Q := ((A_hprod H0 HL).sub ((A_hprod H1 H1).mul_left (1-z^2))).add
    ((A_hprod H0 H0).mul_left 2)
  have L := (HL.add H3).add (H0.mul_left (4-2*r))
  have Q' : HasSum (fun p : ℕ × ℕ => (t p.1 * ((1-z^2)*t2 p.2 - 2*z*t1 p.2)
      - (1-z^2)*(t1 p.1*t1 p.2) + 2*(t p.1*t p.2)) * (x p.1 * x p.2)) _ :=
    A_hc Q fun p => by ring
  have L' : HasSum (fun j : ℕ => ((1-z^2)*t2 j - 2*z*t1 j + (j:ℝ)^2*t j + (4-2*r)*t j) * x j) _ :=
    A_hc L fun p => by ring
  have P' : HasSum (fun j : ℕ => -(j:ℝ)^2 * x j * t j) _ :=
    A_hc H3.neg fun p => by ring
  rw [Q'.tsum_eq, L'.tsum_eq, P'.tsum_eq]
  ring

section
variable {E : Type*} [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

def A_N (l : ℕ → ℕ → ℝ) (q : ℕ × ℕ → ℕ → ℝ) (c : ℕ → E) (n : ℕ) : E :=
  ∑' j, l j n • c j + ∑' p : ℕ × ℕ, q p n • (c p.1 * c p.2)

lemma A_hx1 (W : ℕ → ℝ) (θ : ℝ) (a : ℕ → E) (ha : Summable fun n => W n * ‖a n‖) :
    Summable fun j => (θ * W j) * ‖a j‖ := (ha.mul_left θ).congr fun j => by ring

lemma A_pr (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (a b : ℕ → E)
    (ha : Summable fun n => W n * ‖a n‖) (hb : Summable fun n => W n * ‖b n‖) :
    Summable (fun p : ℕ × ℕ => (W p.1*‖a p.1‖)*(W p.2*‖b p.2‖)) :=
  ha.mul_of_nonneg hb (fun n => mul_nonneg (hW n).le (norm_nonneg _))
    (fun n => mul_nonneg (hW n).le (norm_nonneg _))

lemma A_hx2 (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (β : ℝ) (hβ : 0 ≤ β) (a b : ℕ → E)
    (ha : Summable fun n => W n * ‖a n‖) (hb : Summable fun n => W n * ‖b n‖) :
    Summable (fun p : ℕ × ℕ => (β * (W p.1 * W p.2)) * ‖a p.1 * b p.2‖) := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) ((A_pr W hW a b ha hb).mul_left β)
  · have h1 := (hW p.1).le
    have h2 := (hW p.2).le
    positivity
  · have h1 := (hW p.1).le
    have h2 := (hW p.2).le
    calc _ ≤ (β * (W p.1 * W p.2)) * (‖a p.1‖ * ‖b p.2‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 1600000 in
lemma A_N_lip (w W : ℕ → ℝ) (hw : ∀ n, 0 < w n) (hW : ∀ n, 0 < W n)
    (l : ℕ → ℕ → ℝ) (q : ℕ × ℕ → ℕ → ℝ) (θ β : ℝ) (hβ : 0 ≤ β)
    (hl : ∀ j, Summable (fun m => w m * |l j m|) ∧ ∑' m, w m * |l j m| ≤ θ * W j)
    (hq : ∀ p, Summable (fun m => w m * |q p m|) ∧
      ∑' m, w m * |q p m| ≤ β * (W p.1 * W p.2))
    (c c' : ℕ → E) (hc : Summable fun n => W n * ‖c n‖) (hc' : Summable fun n => W n * ‖c' n‖) :
    Summable (fun n => w n * ‖A_N l q c n - A_N l q c' n‖) ∧
    ∑' n, w n * ‖A_N l q c n - A_N l q c' n‖ ≤
      (θ + β * ((∑' n, W n * ‖c n‖) + ∑' n, W n * ‖c' n‖)) * ∑' n, W n * ‖c n - c' n‖ := by
  have hd : Summable (fun n => W n * ‖c n - c' n‖) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hW n).le (norm_nonneg _)) (fun n => ?_)
      (hc.add hc')
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hW n).le
  have G1 := fun (a : ℕ → E) (ha : Summable fun n => W n * ‖a n‖) =>
    A_G w hw l (fun j => θ * W j) hl a (A_hx1 W θ a ha)
  have G2 := fun (x : ℕ × ℕ → E) (hx : Summable fun p : ℕ × ℕ => (β * (W p.1 * W p.2)) * ‖x p‖) =>
    A_G w hw q (fun p => β * (W p.1 * W p.2)) hq x hx
  have hP1 : Summable (fun p : ℕ × ℕ => (W p.1*‖c p.1 - c' p.1‖)*(W p.2*‖c p.2‖)) :=
    A_pr W hW (fun n => c n - c' n) c hd hc
  have hP2 : Summable (fun p : ℕ × ℕ => (W p.1*‖c' p.1‖)*(W p.2*‖c p.2 - c' p.2‖)) :=
    A_pr W hW c' (fun n => c n - c' n) hc' hd
  have hS : Summable (fun p : ℕ × ℕ => β * ((W p.1*‖c p.1 - c' p.1‖)*(W p.2*‖c p.2‖)
      + (W p.1*‖c' p.1‖)*(W p.2*‖c p.2 - c' p.2‖))) := (hP1.add hP2).mul_left β
  have he : ∀ p : ℕ × ℕ, (β * (W p.1 * W p.2)) * ‖c p.1 * c p.2 - c' p.1 * c' p.2‖ ≤
      β * ((W p.1*‖c p.1 - c' p.1‖)*(W p.2*‖c p.2‖) + (W p.1*‖c' p.1‖)*(W p.2*‖c p.2 - c' p.2‖)) := by
    intro p
    have h1 := (hW p.1).le
    have h2 := (hW p.2).le
    have h3 : c p.1 * c p.2 - c' p.1 * c' p.2
        = (c p.1 - c' p.1) * c p.2 + c' p.1 * (c p.2 - c' p.2) := by ring
    have h4 : ‖c p.1 * c p.2 - c' p.1 * c' p.2‖ ≤
        ‖c p.1 - c' p.1‖ * ‖c p.2‖ + ‖c' p.1‖ * ‖c p.2 - c' p.2‖ := by
      rw [h3]
      exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    calc _ ≤ (β * (W p.1 * W p.2)) *
          (‖c p.1 - c' p.1‖ * ‖c p.2‖ + ‖c' p.1‖ * ‖c p.2 - c' p.2‖) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  have hes : Summable (fun p : ℕ × ℕ =>
      (β * (W p.1 * W p.2)) * ‖c p.1 * c p.2 - c' p.1 * c' p.2‖) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) he hS
    have h1 := (hW p.1).le
    have h2 := (hW p.2).le
    positivity
  have heq : ∀ n, A_N l q c n - A_N l q c' n = ∑' j, l j n • (c j - c' j)
      + ∑' p : ℕ × ℕ, q p n • (c p.1 * c p.2 - c' p.1 * c' p.2) := by
    intro n
    have h1 := ((G1 c hc).1 n).tsum_sub ((G1 c' hc').1 n)
    have h2 := ((G2 (fun p => c p.1 * c p.2) (A_hx2 W hW β hβ c c hc hc)).1 n).tsum_sub
      ((G2 (fun p => c' p.1 * c' p.2) (A_hx2 W hW β hβ c' c' hc' hc')).1 n)
    unfold A_N
    simp only [smul_sub]
    rw [h1, h2]; abel
  obtain ⟨-, a2, a3, -⟩ := G1 (fun n => c n - c' n) hd
  obtain ⟨-, b2, b3, -⟩ := G2 (fun p => c p.1 * c p.2 - c' p.1 * c' p.2) hes
  have hle : ∀ n, w n * ‖A_N l q c n - A_N l q c' n‖ ≤ w n * ‖∑' j, l j n • (c j - c' j)‖
      + w n * ‖∑' p : ℕ × ℕ, q p n • (c p.1 * c p.2 - c' p.1 * c' p.2)‖ := by
    intro n
    rw [heq, ← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw n).le
  have hs := Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n).le (norm_nonneg _)) hle
    (a2.add b2)
  refine ⟨hs, (hs.tsum_le_tsum hle (a2.add b2)).trans ?_⟩
  rw [a2.tsum_add b2]
  have a4 : ∑' j, (θ * W j) * ‖c j - c' j‖ = θ * ∑' n, W n * ‖c n - c' n‖ := by
    rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
  have b5 : ∑' p : ℕ × ℕ, β * ((W p.1*‖c p.1 - c' p.1‖)*(W p.2*‖c p.2‖)
      + (W p.1*‖c' p.1‖)*(W p.2*‖c p.2 - c' p.2‖)) = β * ((∑' n, W n * ‖c n - c' n‖) * (∑' n, W n * ‖c n‖)
        + (∑' n, W n * ‖c' n‖) * ∑' n, W n * ‖c n - c' n‖) := by
    rw [tsum_mul_left]
    congr 1
    rw [hd.tsum_mul_tsum hc hP1, hc'.tsum_mul_tsum hd hP2]
    exact hP1.tsum_add hP2
  have b4 := (hes.tsum_le_tsum he hS).trans b5.le
  calc _ ≤ θ * (∑' n, W n * ‖c n - c' n‖) + β * ((∑' n, W n * ‖c n - c' n‖) * (∑' n, W n * ‖c n‖)
        + (∑' n, W n * ‖c' n‖) * ∑' n, W n * ‖c n - c' n‖) :=
        add_le_add (a3.trans a4.le) (b3.trans b4)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem A_abs (w W : ℕ → ℝ) (hw : ∀ n, 0 < w n) (hW : ∀ n, 0 < W n)
    (l : ℕ → ℕ → ℝ) (q : ℕ × ℕ → ℕ → ℝ) (θ β σ R : ℝ) (hβ : 0 ≤ β) (hσ : 0 ≤ σ)
    (hR : 0 ≤ R)
    (hl : ∀ j, Summable (fun m => w m * |l j m|) ∧ ∑' m, w m * |l j m| ≤ θ * W j)
    (hq : ∀ p, Summable (fun m => w m * |q p m|) ∧
      ∑' m, w m * |q p m| ≤ β * (W p.1 * W p.2))
    (S : ℕ → E → E) (hSs : ∀ n x y, S n x - S n y = S n (x - y))
    (hS : ∀ n g, W n * ‖S n g‖ ≤ σ * (w n * ‖g‖))
    (u0 : ℕ → E) (hu : Summable fun n => W n * ‖u0 n‖) (hu' : ∑' n, W n * ‖u0 n‖ ≤ R/4)
    (hc : σ * (θ + β * (R + R)) ≤ 3/4) :
    ∃ c : ℕ → E, Summable (fun n => W n * ‖c n‖) ∧ Summable (fun n => w n * ‖A_N l q c n‖) ∧
      ∀ n, c n = u0 n + S n (A_N l q c n) := by
  have n1 : ∀ b : lp (fun _ : ℕ => E) 1, Summable fun n => ‖b n‖ := fun b => by
    have := (lp.memℓp b).summable (by simp)
    simpa using this
  have n2 : ∀ b : lp (fun _ : ℕ => E) 1, ‖b‖ = ∑' n, ‖b n‖ := fun b => by
    rw [lp.norm_eq_tsum_rpow (by simp) b]; simp
  have mk : ∀ a : ℕ → E, Summable (fun n => ‖a n‖) → Memℓp a 1 := fun a ha =>
    memℓp_gen (by simpa using ha)
  have nW : ∀ n (x : E), ‖W n • x‖ = W n * ‖x‖ := fun n x => by
    rw [norm_smul, Real.norm_of_nonneg (hW n).le]
  have nW' : ∀ n (x : E), W n * ‖(W n)⁻¹ • x‖ = ‖x‖ := fun n x => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hW n).le, mul_inv_cancel_left₀ (hW n).ne']
  have N0 : ∀ n, A_N l q (fun _ => (0:E)) n = 0 := fun n => by simp [A_N]
  have hNs : ∀ c : ℕ → E, Summable (fun n => W n * ‖c n‖) →
      Summable (fun n => w n * ‖A_N l q c n‖) := fun c h => by
    have := (A_N_lip w W hw hW l q θ β hβ hl hq c (fun _ => 0) h (by simp [summable_zero])).1
    simpa [N0] using this
  have S0 : ∀ n, S n 0 = 0 := fun n => by
    have := hSs n 0 0
    rw [sub_self, sub_self] at this; exact this.symm
  have hGs : ∀ c : ℕ → E, Summable (fun n => W n * ‖c n‖) →
      Summable (fun n => ‖W n • (u0 n + S n (A_N l q c n))‖) := fun c h => by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (hu.add ((hNs c h).mul_left σ))
    rw [nW]
    calc _ ≤ W n * (‖u0 n‖ + ‖S n (A_N l q c n)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (hW n).le
      _ ≤ _ := by rw [mul_add]; linarith [hS n (A_N l q c n)]
  have cs : ∀ b : lp (fun _ : ℕ => E) 1, Summable fun n => W n * ‖(W n)⁻¹ • b n‖ := fun b => by
    simpa only [nW'] using n1 b
  let Φ : lp (fun _ : ℕ => E) 1 → lp (fun _ : ℕ => E) 1 := fun b =>
    ⟨fun n => W n • (u0 n + S n (A_N l q (fun j => (W j)⁻¹ • b j) n)), mk _ (hGs _ (cs b))⟩
  have hΦ : ∀ b n, Φ b n = W n • (u0 n + S n (A_N l q (fun j => (W j)⁻¹ • b j) n)) :=
    fun b n => rfl
  obtain ⟨b, -, hb⟩ := A_fix Φ R hR (by
    rw [n2]
    refine le_trans (le_of_eq (tsum_congr fun n => ?_)) hu'
    rw [hΦ]
    have : (fun j => (W j)⁻¹ • (0 : lp (fun _ : ℕ => E) 1) j) = fun _ => (0:E) := by
      funext j; simp
    rw [this, N0, S0, add_zero, nW]) (by
    intro b b' h h'
    obtain ⟨h1, h2⟩ := A_N_lip w W hw hW l q θ β hβ hl hq (fun j => (W j)⁻¹ • b j)
      (fun j => (W j)⁻¹ • b' j) (cs b) (cs b')
    have e1 : ∀ n, W n * ‖(W n)⁻¹ • b n - (W n)⁻¹ • b' n‖ = ‖(b - b') n‖ := fun n => by
      rw [← smul_sub, nW']; rfl
    simp only [nW', e1, ← n2] at h2
    have h3 : ∀ n, ‖(Φ b - Φ b') n‖ ≤ σ * (w n * ‖A_N l q (fun j => (W j)⁻¹ • b j) n
        - A_N l q (fun j => (W j)⁻¹ • b' j) n‖) := fun n => by
      have : (Φ b - Φ b') n = W n • (S n (A_N l q (fun j => (W j)⁻¹ • b j) n
        - A_N l q (fun j => (W j)⁻¹ • b' j) n)) := by
        rw [← hSs]
        change Φ b n - Φ b' n = _
        rw [hΦ, hΦ, ← smul_sub]; congr 1; abel
      rw [this, nW]; exact hS n _
    rw [n2 (Φ b - Φ b')]
    refine ((n1 _).tsum_le_tsum h3 (h1.mul_left σ)).trans ?_
    rw [tsum_mul_left]
    have h4 : 0 ≤ ‖b - b'‖ := norm_nonneg _
    calc _ ≤ σ * ((θ + β * (‖b‖ + ‖b'‖)) * ‖b - b'‖) := mul_le_mul_of_nonneg_left h2 hσ
      _ ≤ σ * ((θ + β * (R + R)) * ‖b - b'‖) := by gcongr
      _ = (σ * (θ + β * (R + R))) * ‖b - b'‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc h4)
  refine ⟨fun j => (W j)⁻¹ • b j, cs b, hNs _ (cs b), fun n => ?_⟩
  have h := hΦ b n
  rw [hb] at h
  change (W n)⁻¹ • b n = _
  rw [h, inv_smul_smul₀ (hW n).ne']

end

lemma A_const (s κ A : ℝ) (hA : 0 ≤ A) : ∃ Λ T R : ℝ, 1 ≤ Λ ∧ 0 < T ∧ 0 ≤ R ∧
    (1+Λ*T) * ((9/16 + (1+|s|)/Λ) + 4/Λ * (R+R)) ≤ 3/4 ∧
    A + Λ*(1/1000) + Λ*(|κ| * T) ≤ R/4 := by
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + |s| + 32*(A+1) := ⟨_, rfl⟩
  have hs := abs_nonneg s
  have hk := abs_nonneg κ
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hk1 : 0 < 1 + |κ| := by linarith
  have hsB : 1 + |s| = B - 32*(A+1) := by linarith
  refine ⟨100*B, 1/(1000*B*(1+|κ|)), 4*(A + 100*B*(1/1000) + 1), by linarith, by positivity,
    by positivity, ?_, ?_⟩
  · have e1 : 1 + 100*B*(1/(1000*B*(1+|κ|))) ≤ 11/10 := by
      have h1 : 100*B*(1/(1000*B*(1+|κ|))) = (1/10) * (1/(1+|κ|)) := by
        field_simp <;> ring
      have h2 : 1/(1+|κ|) ≤ 1 := by rw [div_le_one hk1]; linarith
      rw [h1]; linarith
    have e2 : 9/16 + (1+|s|)/(100*B) + 4/(100*B) * (4*(A+100*B*(1/1000)+1)
        + 4*(A + 100*B*(1/1000)+1)) = 9/16 + 32/1000 + 1/100 := by
      rw [hsB]; field_simp; ring
    rw [e2]
    calc _ ≤ 11/10 * (9/16 + 32/1000 + 1/100 : ℝ) := mul_le_mul_of_nonneg_right e1 (by norm_num)
      _ ≤ _ := by norm_num
  · have h1 : 100*B*(|κ| * (1/(1000*B*(1+|κ|)))) = (1/10) * (|κ| / (1+|κ|)) := by
      field_simp <;> ring
    have h2 : |κ| / (1+|κ|) ≤ 1 := by rw [div_le_one hk1]; linarith
    rw [h1]; linarith

lemma A_W_pos {ρ Λ : ℝ} (hρ : 1 < ρ) (hΛ : 1 ≤ Λ) (n : ℕ) : 0 < A_W ρ Λ n :=
  mul_pos (A_w_pos hρ n) (by positivity)

set_option maxHeartbeats 1600000 in
lemma A_solve (ρ r : ℝ) (a : ℕ → ℝ) (hρ : 1 < ρ)
    (h3 : Summable (fun n : ℕ => (1+n:ℝ)^3 * ρ^n * |a n|))
    (h1 : (∑' n : ℕ, (1+n:ℝ) * ρ^n * |a n|) ≤ 1/1000) :
    ∃ (Λ T : ℝ) (hT : 0 < T) (l : ℕ → ℕ → ℝ) (q : ℕ × ℕ → ℕ → ℝ) (θ β : ℝ)
      (c : ℕ → C(Icc (0:ℝ) T, ℝ)), 1 ≤ Λ ∧ 0 ≤ β ∧
      (∀ j, Summable (fun m => A_w ρ m * |l j m|) ∧ ∑' m, A_w ρ m * |l j m| ≤ θ * A_W ρ Λ j) ∧
      (∀ p, Summable (fun m => A_w ρ m * |q p m|) ∧
        ∑' m, A_w ρ m * |q p m| ≤ β * (A_W ρ Λ p.1 * A_W ρ Λ p.2)) ∧
      (∀ k z, HasSum (fun m => l k m * A_t z m)
        ((1-z^2)*A_t2 z k - 2*z*A_t1 z k + (k:ℝ)^2 * A_t z k + (4-2*r) * A_t z k)) ∧
      (∀ p : ℕ × ℕ, ∀ z ∈ Icc (-1:ℝ) 1, HasSum (fun m => q p m * A_t z m)
        (A_t z p.1 * ((1-z^2)*A_t2 z p.2 - 2*z*A_t1 z p.2) - (1-z^2)*(A_t1 z p.1 * A_t1 z p.2)
        + 2*(A_t z p.1 * A_t z p.2))) ∧
      Summable (fun n => A_W ρ Λ n * ‖c n‖) ∧ Summable (fun n => A_w ρ n * ‖A_N l q c n‖) ∧
      ∀ n (t : Icc (0:ℝ) T), c n t = Real.exp (-(n:ℝ)^2 * t) * a n
        + (if n = 0 then 2-2*r else 0) * t
        + A_duh ((n:ℝ)^2) (A_ext hT.le (A_N l q c n)) t := by
  have hρ0 : 0 < ρ := by linarith
  have hsa : Summable (fun n : ℕ => (1+n:ℝ) * ρ^n * |a n|) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h3
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have : (1+n:ℝ) ≤ (1+n:ℝ)^3 := le_self_pow₀ (by linarith) (by norm_num)
    gcongr
  obtain ⟨Λ, T, R, hΛ, hT, hR, hc1, hc2⟩ := A_const (4-2*r) (2-2*r)
    (∑' n : ℕ, (1+n:ℝ)^3 * ρ^n * |a n|) (tsum_nonneg fun n => by positivity)
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨l, hl, hl'⟩ := A_lin hρ (4-2*r) Λ hΛ
  obtain ⟨q, hq, hq'⟩ := A_quad hρ Λ hΛ
  let u0 : ℕ → C(Icc (0:ℝ) T, ℝ) := fun n =>
    ⟨fun t => Real.exp (-(n:ℝ)^2 * t) * a n + (if n = 0 then 2-2*r else 0) * t, by fun_prop⟩
  have hu0 : ∀ n, ‖u0 n‖ ≤ |a n| + (if n = 0 then |2-2*r| * T else 0) := fun n => by
    refine (ContinuousMap.norm_le _ (add_nonneg (abs_nonneg _)
      (by split_ifs <;> positivity))).2 fun t => ?_
    have ht0 := t.2.1
    have htT := t.2.2
    change |Real.exp (-(n:ℝ)^2 * t) * a n + (if n = 0 then 2-2*r else 0) * t| ≤ _
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have : 0 ≤ (n:ℝ)^2 * t := by positivity
      linarith
    · split_ifs
      · rw [abs_mul, abs_of_nonneg ht0]; gcongr
      · simp
  have hW : ∀ n, A_W ρ Λ n * ‖u0 n‖ ≤ ((1+n:ℝ)^3 * ρ^n * |a n| + Λ * ((1+n:ℝ) * ρ^n * |a n|))
      + (if n = 0 then Λ*(|2-2*r| * T) else 0) := fun n => by
    refine (mul_le_mul_of_nonneg_left (hu0 n) (A_W_pos hρ hΛ n).le).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have e : (1+n:ℝ) * (n:ℝ)^2 ≤ (1+n:ℝ)^3 := by nlinarith [mul_nonneg hn hn]
      have e2 : 0 ≤ ρ^n * |a n| := by positivity
      have := mul_le_mul_of_nonneg_right e e2
      unfold A_W A_w
      linarith
    · split_ifs with h
      · subst h; simp [A_W, A_w]
      · simp
  have hsum := (h3.hasSum.add (hsa.hasSum.mul_left Λ)).add (hasSum_ite_eq 0 (Λ*(|2-2*r| * T)))
  have hus : Summable fun n => A_W ρ Λ n * ‖u0 n‖ :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (A_W_pos hρ hΛ n).le (norm_nonneg _)) hW
      hsum.summable
  have hus' : ∑' n, A_W ρ Λ n * ‖u0 n‖ ≤ R/4 := by
    refine (hus.tsum_le_tsum hW hsum.summable).trans ?_
    rw [hsum.tsum_eq]
    have := mul_le_mul_of_nonneg_left h1 hΛ0.le
    linarith
  obtain ⟨c, k1, k2, k3⟩ := A_abs (A_w ρ) (A_W ρ Λ) (A_w_pos hρ) (A_W_pos hρ hΛ) l q
    (9/16 + (1+|4-2*r|)/Λ) (4/Λ) (1+Λ*T) R (by positivity) (by positivity) hR hl hq
    (fun n => A_S hT.le ((n:ℝ)^2)) (fun n x y => A_S_sub hT.le _ x y) (fun n g => by
      have := mul_le_mul_of_nonneg_left
        (A_S_bound hT.le ((n:ℝ)^2) Λ (by positivity) hΛ0 g) (A_w_pos hρ n).le
      unfold A_W
      linarith) u0 hus hus' hc1
  refine ⟨Λ, T, hT, l, q, _, _, c, hΛ, by positivity, hl, hq, hl', hq', k1, k2, fun n t => ?_⟩
  have := congrArg (fun f : C(Icc (0:ℝ) T, ℝ) => f t) (k3 n)
  exact this

set_option maxHeartbeats 1600000 in
theorem A_main : ∃ η > 0, ∀ (ρ r : ℝ) (a : ℕ → ℝ), 1 < ρ → Summable (fun n : ℕ => (1+n:ℝ)^3 * ρ^n * |a n|) → (∑' n : ℕ, (1+n:ℝ) * ρ^n * |a n|) ≤ η →
  ∃ (T : ℝ) (c c' : ℕ → ℝ → ℝ) (M : ℕ → ℝ), 0 < T ∧ Summable (fun n => ρ^n * M n) ∧ (∀ n, c n 0 = a n) ∧
    (∀ n, ∀ t ∈ Icc 0 T, |c n t| ≤ M n ∧ |c' n t| ≤ M n) ∧ (∀ n, ContinuousOn (c' n) (Icc 0 T)) ∧
    (∀ n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (c n) (c' n t) (Icc 0 T) t) ∧
    ∀ t ∈ Icc 0 T, ∀ z ∈ Icc (-1:ℝ) 1,
      let f  := ∑' n, c n t * ((Polynomial.Chebyshev.T ℝ n).eval z)
      let f1 := ∑' n, c n t * ((Polynomial.Chebyshev.T ℝ n).derivative.eval z)
      let f2 := ∑' n, c n t * ((Polynomial.Chebyshev.T ℝ n).derivative.derivative.eval z)
      ∑' n, c' n t * ((Polynomial.Chebyshev.T ℝ n).eval z) =
        2*(1+f)^2 + (1+f)*((1-z^2)*f2 - 2*z*f1) - (1-z^2)*f1^2 - 2*r*(1+f) := by
  refine ⟨1/1000, by norm_num, fun ρ r a hρ h3 h1 => ?_⟩
  obtain ⟨Λ, T, hT, l, q, θ, β, c, hΛ, hβ, hl, hq, hl', hq', k1, k2, k3⟩ := A_solve ρ r a hρ h3 h1
  have hρ0 : 0 < ρ := by linarith
  have hW := A_W_pos (Λ := Λ) hρ hΛ
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℝ, κ = fun n => if n = 0 then 2-2*r else 0 := ⟨_, rfl⟩
  have hκn : ∀ n : ℕ, (n:ℝ)^2 * κ n = 0 := fun n => by
    rw [hκ]; dsimp only; split_ifs with h
    · simp [h]
    · simp
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ → ℝ, g = fun n => A_ext hT.le (A_N l q c n) := ⟨_, rfl⟩
  have hgc : ∀ n, Continuous (g n) := fun n => by rw [hg]; exact A_ext_cont _ _
  have hgb : ∀ n t, |g n t| ≤ ‖A_N l q c n‖ := fun n t => by rw [hg]; exact A_ext_le _ _ _
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℝ → ℝ, C = fun (n:ℕ) (t:ℝ) =>
      Real.exp (-(n:ℝ)^2 * t) * a n + κ n * t + A_duh ((n:ℝ)^2) (g n) t := ⟨_, rfl⟩
  have hCc : ∀ n t (ht : t ∈ Icc 0 T), C n t = c n ⟨t, ht⟩ := fun n t ht => by
    rw [k3 n ⟨t, ht⟩, hC, hκ, hg]
  have hCb : ∀ n, ∀ t ∈ Icc 0 T, |C n t| ≤ ‖c n‖ := fun n t ht => by
    rw [hCc n t ht]; exact (c n).norm_coe_le_norm _
  have hder : ∀ n t, HasDerivAt (C n) (-(n:ℝ)^2 * C n t + κ n + g n t) t := fun n t => by
    have d1 : HasDerivAt (fun t => Real.exp (-(n:ℝ)^2 * t)) (Real.exp (-(n:ℝ)^2 * t) * (-(n:ℝ)^2)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(n:ℝ)^2)).exp
    have d2 : HasDerivAt (fun t => κ n * t) (κ n) t := by
      simpa using (hasDerivAt_id t).const_mul (κ n)
    have d3 := ((d1.mul_const (a n)).add d2).add (A_duh_deriv ((n:ℝ)^2) (g n) (hgc n) t)
    rw [hC]
    refine HasDerivAt.congr_deriv d3 ?_
    dsimp only
    linear_combination t * hκn n
  have hW1 : ∀ n : ℕ, ρ^n * ((n:ℝ)^2 + 1) ≤ A_W ρ Λ n := fun n => by
    unfold A_W
    exact mul_le_mul (A_w_ge hρ n) (by linarith) (by positivity) (A_w_pos hρ n).le
  have hW2 : ∀ n : ℕ, (1 + (n:ℝ)^2) ≤ A_W ρ Λ n := fun n => by
    have h := hW1 n
    have h2 : 1 ≤ ρ^n := one_le_pow₀ hρ.le
    nlinarith [sq_nonneg (n:ℝ)]
  refine ⟨T, C, fun (n:ℕ) t => -(n:ℝ)^2 * C n t + κ n + g n t,
    fun n => ((n:ℝ)^2+1) * ‖c n‖ + |κ n| + ‖A_N l q c n‖, hT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have s1 : Summable fun n => ρ^n * |κ n| := by
      refine (hasSum_ite_eq 0 |2-2*r|).summable.congr fun n => ?_
      rw [hκ]; dsimp only; split_ifs with h
      · simp [h]
      · simp
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ((k1.add s1).add k2)
    have e1 := mul_le_mul_of_nonneg_right (hW1 n) (norm_nonneg (c n))
    have e2 := mul_le_mul_of_nonneg_right (A_w_ge hρ n) (norm_nonneg (A_N l q c n))
    linarith
  · intro n; rw [hC]; simp [A_duh]
  · intro n t ht
    have b1 := hCb n t ht
    have b2 := hgb n t
    have b3 := abs_nonneg (κ n)
    have b4 : 0 ≤ (n:ℝ)^2 * ‖c n‖ := by positivity
    have b5 := norm_nonneg (A_N l q c n)
    have b6 := norm_nonneg (c n)
    refine ⟨by linarith, ?_⟩
    have b7 : |-(n:ℝ)^2 * C n t| ≤ (n:ℝ)^2 * ‖c n‖ := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^2)]
      gcongr
    have b8 := abs_add_le (-(n:ℝ)^2 * C n t + κ n) (g n t)
    have b9 := abs_add_le (-(n:ℝ)^2 * C n t) (κ n)
    dsimp only
    linarith
  · intro n
    have : Continuous (C n) := continuous_iff_continuousAt.2 fun t => (hder n t).continuousAt
    exact (((continuous_const.mul this).add continuous_const).add (hgc n)).continuousOn
  · intro n t ht
    exact (hder n t).hasDerivWithinAt
  · intro t ht z hz
    change ∑' n : ℕ, (-(n:ℝ)^2 * C n t + κ n + g n t) * A_t z n
      = 2*(1+∑' n, C n t * A_t z n)^2
        + (1+∑' n, C n t * A_t z n)*((1-z^2)*(∑' n, C n t * A_t2 z n) - 2*z*(∑' n, C n t * A_t1 z n))
        - (1-z^2)*(∑' n, C n t * A_t1 z n)^2 - 2*r*(1+∑' n, C n t * A_t z n)
    have hxs : Summable fun j : ℕ => |C j t| * (1+(j:ℝ)^2) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) k1
      rw [mul_comm]
      exact mul_le_mul (hW2 n) (hCb n t ht) (abs_nonneg _) (hW n).le
    rw [← A_ident z r (fun n => C n t) (A_t z) (A_t1 z) (A_t2 z) hxs (A_t_le z hz) (A_t1_le z hz)
      (A_t2_le z hz)]
    let L : C(Icc (0:ℝ) T, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (⟨t, ht⟩ : Icc (0:ℝ) T)
    have hL : ∀ f, L f = f ⟨t, ht⟩ := fun f => rfl
    have hφ : ∀ m, |A_t z m| ≤ A_w ρ m := fun m => (A_t_le z hz m).trans (A_w_one hρ m)
    obtain ⟨G1, G1'⟩ := A_Gev (A_w ρ) (A_w_pos hρ) l (fun j => θ * A_W ρ Λ j) hl c
      (A_hx1 _ θ c k1) L (A_t z) hφ _ (fun k => hl' k z)
    obtain ⟨G2, G2'⟩ := A_Gev (A_w ρ) (A_w_pos hρ) q (fun p => β * (A_W ρ Λ p.1 * A_W ρ Λ p.2)) hq
      (fun p : ℕ × ℕ => c p.1 * c p.2)
      (A_hx2 _ hW β hβ c c k1 k1) L (A_t z) hφ _ (fun p => hq' p z hz)
    have hP : Summable (fun j : ℕ => -(j:ℝ)^2 * C j t * A_t z j) := by
      refine Summable.of_norm_bounded hxs fun j => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ (j:ℝ)^2)]
      have e1 := A_t_le z hz j
      have e2 : 0 ≤ (j:ℝ)^2 * |C j t| := by positivity
      have e3 := mul_le_of_le_one_right e2 e1
      have e4 := abs_nonneg (C j t)
      linarith
    have hκs : HasSum (fun n => κ n * A_t z n) (2-2*r) := by
      refine A_hc (hasSum_ite_eq 0 (2-2*r)) fun n => ?_
      rw [hκ]; dsimp only; split_ifs with h
      · simp [h, A_t]
      · simp
    have hall := hP.hasSum.add ((hκs.add G1.hasSum).add G2.hasSum)
    have hfin := A_hc (g := fun n : ℕ => (-(n:ℝ)^2 * C n t + κ n + g n t) * A_t z n) hall fun n => by
      have e : g n t = L (∑' i, l i n • c i) + L (∑' p : ℕ × ℕ, q p n • (c p.1 * c p.2)) := by
        rw [← map_add, hg, hL]
        exact A_ext_of hT.le _ t ht
      rw [e]; ring
    rw [hfin.tsum_eq, G1', G2']
    simp only [hL, hCc _ t ht, ContinuousMap.mul_apply]

section
open Filter Topology

lemma B_S0 {q z : ℝ} {x : ℕ → ℝ} (h0 : x 0 = 1) (h1 : x 1 = z)
    (h2 : ∀ n, x (n+2) = 2*z*x (n+1) - x n) (hs : Summable fun n => q^n * x n) :
    (∑' n, q^n * x n) * (1 - 2*q*z + q^2) = 1 - q*z ∧
    (∑' n, q^(n+1) * x (n+1)) = (∑' n, q^n * x n) - 1 := by
  have hs1 : Summable fun n => q^(n+1) * x (n+1) := (summable_nat_add_iff 1).2 hs
  have e1 : ∑' n, q^n * x n = q^0 * x 0 + ∑' n, q^(n+1) * x (n+1) := hs.tsum_eq_zero_add
  have e2 : ∑' n, q^(n+1) * x (n+1) = q^(0+1) * x (0+1) + ∑' n, q^(n+1+1) * x (n+1+1) :=
    hs1.tsum_eq_zero_add
  have e3 : ∑' n, q^(n+1+1) * x (n+1+1)
      = 2*q*z*(∑' n, q^(n+1) * x (n+1)) - q^2 * ∑' n, q^n * x n := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left _).tsum_sub (hs.mul_left _)]
    refine tsum_congr fun n => ?_
    rw [show n+1+1 = n+2 from rfl, h2]; ring
  rw [zero_add, h1, pow_one] at e2
  rw [h0, pow_zero] at e1
  constructor
  · linear_combination e1 + e2 + e3 - 2*q*z*e1
  · linear_combination -e1

lemma B_S1 {q z : ℝ} {x : ℕ → ℝ} (h0 : x 0 = 1) (h1 : x 1 = z)
    (h2 : ∀ n, x (n+2) = 2*z*x (n+1) - x n) (hs : Summable fun n => q^n * x n)
    (ht : Summable fun n : ℕ => (n:ℝ) * (q^n * x n)) :
    (∑' n : ℕ, (n:ℝ) * (q^n * x n)) * (1 - 2*q*z + q^2)
      = - q*z + 2*q*(z-q) * (∑' n, q^n * x n) := by
  have hs1 : Summable fun n => q^(n+1) * x (n+1) := (summable_nat_add_iff 1).2 hs
  have ht1 : Summable fun n : ℕ => ((n+1:ℕ):ℝ) * (q^(n+1) * x (n+1)) := (summable_nat_add_iff 1).2 ht
  have e0 := (B_S0 h0 h1 h2 hs).2
  have e1 : ∑' n : ℕ, (n:ℝ) * (q^n * x n)
      = ((0:ℕ):ℝ) * (q^0 * x 0) + ∑' n : ℕ, ((n+1:ℕ):ℝ) * (q^(n+1) * x (n+1)) := ht.tsum_eq_zero_add
  have e2 : ∑' n : ℕ, ((n+1:ℕ):ℝ) * (q^(n+1) * x (n+1)) = ((0+1:ℕ):ℝ) * (q^(0+1) * x (0+1))
      + ∑' n : ℕ, ((n+1+1:ℕ):ℝ) * (q^(n+1+1) * x (n+1+1)) := ht1.tsum_eq_zero_add
  have e3 : ∑' n : ℕ, ((n+1+1:ℕ):ℝ) * (q^(n+1+1) * x (n+1+1))
      = (2*q*z*(∑' n : ℕ, ((n+1:ℕ):ℝ) * (q^(n+1) * x (n+1))) + 2*q*z*(∑' n, q^(n+1) * x (n+1)))
        - (q^2 * (∑' n : ℕ, (n:ℝ) * (q^n * x n)) + 2*q^2 * ∑' n, q^n * x n) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (ht1.mul_left _).tsum_add (hs1.mul_left _), ← (ht.mul_left _).tsum_add (hs.mul_left _),
      ← ((ht1.mul_left _).add (hs1.mul_left _)).tsum_sub ((ht.mul_left _).add (hs.mul_left _))]
    refine tsum_congr fun n => ?_
    rw [show n+1+1 = n+2 from rfl, h2]; push_cast; ring
  rw [zero_add, h1, pow_one, Nat.cast_one, one_mul] at e2
  rw [Nat.cast_zero, zero_mul, zero_add] at e1
  linear_combination e1 + e2 + e3 - 2*q*z*e1 + 2*q*z*e0

lemma B_alg {d q z S0 S1 : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd : 2*q*d = (1-q)^2)
    (hD : 0 < 1 - 2*q*z + q^2) (h0 : S0 * (1 - 2*q*z + q^2) = 1 - q*z)
    (h1 : S1 * (1 - 2*q*z + q^2) = - q*z + 2*q*(z-q) * S0) :
    F0 d z = 1 + ((1 - 2*d + d^2/4) - 1 - (3*d-d^2/2)*((1-q)/(1+q))
        + (d-d^2/4)*((1-q)/(1+q))*((1+q^2)/(1+q)^2))
      + (2*(3*d-d^2/2)*((1-q)/(1+q)) - 2*(d-d^2/4)*((1-q)/(1+q))*((1+q^2)/(1+q)^2)) * S0
      + (-2*(d-d^2/4)*((1-q)/(1+q))^2) * S1 := by
  have hp : 0 < 1 + q := by linarith
  have h3 : (2*S0-1)*(1-2*q*z+q^2) = (1-q)*(1+q) := by linear_combination 2*h0
  have hcl : (1-q)*(1+q)*(2*S0-1)^2 = (1-q)*(1+q)*2*S1 + (1+q^2)*(2*S0-1) := by
    refine mul_right_cancel₀ hD.ne' ?_
    linear_combination ((1-q)*(1+q)*(2*S0-1) - (1+q^2))*h3 - 2*((1-q)*(1+q))*h1 + 2*((1-q)*(1+q))*h0
  have hi : (1+q)*(1+q)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hu : d/(1+d-z) = ((1-q)/(1+q)) * (2*S0 - 1) := by
    have e : 2*q*(1+d-z) = 1 - 2*q*z + q^2 := by linear_combination hd
    have hne : 1+d-z ≠ 0 := by
      intro h; rw [h, mul_zero] at e; linarith
    have hd' : d/(1+d-z) = (1-q)^2/(1 - 2*q*z + q^2) := by
      rw [div_eq_div_iff hne hD.ne', ← e, ← hd]; ring
    rw [hd', div_eq_iff hD.ne', mul_assoc, h3, div_mul_eq_mul_div, eq_div_iff hp.ne']; ring
  have hu2 : (d/(1+d-z))^2 = ((1-q)/(1+q))^2 * (2*S1)
      + ((1-q)/(1+q))*((1+q^2)/(1+q)^2) * (2*S0-1) := by
    rw [hu]
    simp only [div_eq_mul_inv, ← inv_pow]
    linear_combination (1-q)*(1+q)⁻¹^3*hcl - (1-q)^2*(1+q)⁻¹^2*((2*S0-1)^2 - 2*S1)*hi
  unfold F0
  rw [hu2, hu]
  ring

lemma B_sg' {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (k : ℕ) :
    Summable fun n : ℕ => ((n:ℝ)+1)^k * r^n := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k
    (r := r) (by rw [Real.norm_of_nonneg h0.le]; exact h1)
  have h2 := ((summable_nat_add_iff 1).2 h).mul_right r⁻¹
  refine h2.congr fun n => ?_
  push_cast
  rw [pow_succ r n]
  field_simp

set_option maxHeartbeats 1600000 in
lemma B_weights {q ρ r α β γ : ℝ} (hq0 : 0 < q) (hρ : 1 < ρ) (hr : ρ * q = r) (hr1 : r < 1) :
    let a : ℕ → ℝ := fun n => (if n = 0 then α else 0) + (β + γ * n) * q^n
    Summable (fun n : ℕ => (1+n:ℝ)^3 * ρ^n * |a n|) ∧
    (∑' n : ℕ, (1+n:ℝ) * ρ^n * |a n|) ≤ |α| + |β| / (1-r)^2 + 2*|γ| / (1-r)^3 := by
  intro a
  have hr0 : 0 < r := by rw [← hr]; positivity
  have hrn : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0.le]; exact hr1
  have hρq : ∀ n : ℕ, ρ^n * q^n = r^n := fun n => by rw [← mul_pow, hr]
  have ha : ∀ n : ℕ, ρ^n * |a n| ≤ (if n = 0 then |α| else 0) + (|β| + |γ| * n) * r^n := by
    intro n
    have h1 : |a n| ≤ (if n = 0 then |α| else 0) + (|β| + |γ| * n) * q^n := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · split_ifs <;> simp
      · rw [abs_mul, abs_of_pos (pow_pos hq0 n)]
        have : |β + γ * n| ≤ |β| + |γ| * n := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, Nat.abs_cast]
        gcongr
    calc _ ≤ ρ^n * ((if n = 0 then |α| else 0) + (|β| + |γ| * n) * q^n) := by gcongr
      _ = ρ^n * (if n = 0 then |α| else 0) + (|β| + |γ| * n) * (ρ^n * q^n) := by ring
      _ = _ := by
        rw [hρq]
        congr 1
        split_ifs with h
        · rw [h]; simp
        · simp
  have hδ : HasSum (fun n : ℕ => if n = 0 then |α| else 0) |α| := hasSum_ite_eq 0 |α|
  constructor
  · have hs := (hδ.summable).add ((B_sg' hr0 hr1 4).mul_left (|β| + |γ|))
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    calc (1+n:ℝ)^3 * ρ^n * |a n| = (1+n:ℝ)^3 * (ρ^n * |a n|) := by ring
      _ ≤ (1+n:ℝ)^3 * ((if n = 0 then |α| else 0) + (|β| + |γ| * n) * r^n) := by
          gcongr; exact ha n
      _ = (1+n:ℝ)^3 * (if n = 0 then |α| else 0) + (1+n:ℝ)^3 * ((|β| + |γ| * n) * r^n) := by ring
      _ ≤ (if n = 0 then |α| else 0) + (|β| + |γ|) * (((n:ℝ)+1)^4 * r^n) := by
          refine add_le_add ?_ ?_
          · split_ifs with h
            · rw [h]; simp
            · simp
          · have : |β| + |γ| * n ≤ (|β| + |γ|) * (n+1) := by
              nlinarith [abs_nonneg β, abs_nonneg γ, mul_nonneg (abs_nonneg β) hn]
            calc _ ≤ (1+n:ℝ)^3 * (((|β| + |γ|) * (n+1)) * r^n) := by gcongr
              _ = _ := by ring
  · have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hrn).mul_left |β|
    have h2 := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hrn).mul_left (2*|γ|)
    have hs := (hδ.add h1).add h2
    have hle : ∀ n : ℕ, (1+n:ℝ) * ρ^n * |a n| ≤ (if n = 0 then |α| else 0)
        + |β| * (((n+1).choose 1 : ℕ) * r^n) + 2*|γ| * (((n+2).choose 2 : ℕ) * r^n) := by
      intro n
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have c1 : (((n+1).choose 1 : ℕ):ℝ) = n + 1 := by rw [Nat.choose_one_right]; push_cast; ring
      have c2 : 2 * (((n+2).choose 2 : ℕ):ℝ) = (n+2) * (n+1) := by
        have := Nat.add_one_mul_choose_eq (n+1) 1
        rw [Nat.choose_one_right] at this
        have h : (((n+1+1) * (n+1) : ℕ):ℝ) = (((n+1+1).choose (1+1) * (1+1) : ℕ):ℝ) := by
          exact_mod_cast this
        push_cast at h
        have e : (((n+2).choose 2 : ℕ):ℝ) = (((n+1+1).choose (1+1) : ℕ):ℝ) := rfl
        rw [e]; linarith
      calc (1+n:ℝ) * ρ^n * |a n| = (1+n:ℝ) * (ρ^n * |a n|) := by ring
        _ ≤ (1+n:ℝ) * ((if n = 0 then |α| else 0) + (|β| + |γ| * n) * r^n) := by
            gcongr; exact ha n
        _ = (1+n:ℝ) * (if n = 0 then |α| else 0) + |β| * ((n+1) * r^n)
            + |γ| * ((n * (n+1)) * r^n) := by ring
        _ ≤ (if n = 0 then |α| else 0) + |β| * ((n+1) * r^n)
            + |γ| * (((n+2) * (n+1)) * r^n) := by
            have : (1+n:ℝ) * (if n = 0 then |α| else 0) ≤ (if n = 0 then |α| else 0) := by
              split_ifs with h
              · rw [h]; simp
              · simp
            gcongr
            linarith
        _ = _ := by rw [c1, ← c2]; ring
    have hf : Summable (fun n : ℕ => (1+n:ℝ) * ρ^n * |a n|) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hle hs.summable
    have := hf.tsum_le_tsum hle hs.summable
    rw [hs.tsum_eq] at this
    refine this.trans (le_of_eq ?_)
    norm_num
    ring

set_option maxHeartbeats 4000000 in
lemma B_expand {η : ℝ} (hη : 0 < η) : ∃ d₀ > 0, ∀ d, 0 < d → d < d₀ → ∃ (ρ : ℝ) (a : ℕ → ℝ),
    1 < ρ ∧ Summable (fun n : ℕ => (1+n:ℝ)^3 * ρ^n * |a n|) ∧
    (∑' n : ℕ, (1+n:ℝ) * ρ^n * |a n|) ≤ η ∧
    ∀ w z : ℝ, 1 < w → w < ρ → |z| < (w + w⁻¹)/2 →
      (∀ n : ℕ, |(Polynomial.Chebyshev.T ℝ n).eval z| ≤ w^n) →
      F0 d z = 1 + ∑' n : ℕ, a n * (Polynomial.Chebyshev.T ℝ n).eval z := by
  set σ : ℝ := min (1/2) (η/71) with hσ
  have hσ0 : 0 < σ := lt_min (by norm_num) (by positivity)
  refine ⟨σ^2/2, by positivity, fun d hd0 hd => ?_⟩
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ 2*q*d = (1-q)^2 := by
    have hs := Real.sq_sqrt (show 0 ≤ 2*d + d^2 by positivity)
    have hs0 := Real.sqrt_nonneg (2*d + d^2)
    refine ⟨1 + d - Real.sqrt (2*d + d^2), ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
  have hε : 1 - q < σ := by
    have h1 : (1-q)^2 < σ^2 := by rw [← hq]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hσ0.le h1
  have hσ1 : σ ≤ 1/2 := min_le_left _ _
  have hσ2 : σ ≤ η/71 := min_le_right _ _
  have hq2 : 1/2 < q := by linarith
  set ε : ℝ := 1 - q with hεd
  have hε0 : 0 < ε := by linarith
  have hdε : d ≤ ε^2 := by nlinarith
  have hd1 : d ≤ 1 := by nlinarith
  set κ : ℝ := (1-q)/(1+q) with hκ
  set μ : ℝ := (1+q^2)/(1+q)^2 with hμ
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg (by linarith) (by linarith)
  have hκ1 : κ ≤ ε := by rw [hκ, div_le_iff₀ (by linarith)]; nlinarith
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one (by positivity)]; nlinarith
  set α : ℝ := (1 - 2*d + d^2/4) - 1 - (3*d-d^2/2)*κ + (d-d^2/4)*κ*μ with hα
  set β : ℝ := 2*(3*d-d^2/2)*κ - 2*(d-d^2/4)*κ*μ with hβ
  set γ : ℝ := -2*(d-d^2/4)*κ^2 with hγ
  have hB0 : 0 ≤ 3*d-d^2/2 := by nlinarith
  have hB1 : 3*d-d^2/2 ≤ 3*d := by nlinarith
  have hC0 : 0 ≤ d-d^2/4 := by nlinarith
  have hC1 : d-d^2/4 ≤ d := by nlinarith
  have t1 : (3*d-d^2/2)*κ ≤ 3*d*ε := by gcongr
  have t1' : 0 ≤ (3*d-d^2/2)*κ := by positivity
  have t2 : (d-d^2/4)*κ*μ ≤ d*ε*1 := by gcongr
  have t2' : 0 ≤ (d-d^2/4)*κ*μ := by positivity
  have t3 : (d-d^2/4)*κ^2 ≤ d*ε^2 := by gcongr
  have t3' : 0 ≤ (d-d^2/4)*κ^2 := by positivity
  have t4 : d*ε ≤ d := by nlinarith
  have hα1 : |α| ≤ 7*d := by
    rw [abs_le]; constructor <;> rw [hα] <;> nlinarith
  have hβ1 : |β| ≤ 8*d*ε := by
    rw [abs_le]; constructor <;> rw [hβ] <;> nlinarith
  have hγ1 : |γ| ≤ 2*d*ε^2 := by
    rw [abs_le]; constructor <;> rw [hγ] <;> nlinarith
  have hρ : 1 < (1+q)/(2*q) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hr : (1+q)/(2*q) * q = (1+q)/2 := by field_simp
  obtain ⟨w1, w2⟩ := B_weights (α := α) (β := β) (γ := γ) hq0 hρ hr (by linarith)
  refine ⟨(1+q)/(2*q), fun n => (if n = 0 then α else 0) + (β + γ * n) * q^n, hρ, w1, w2.trans ?_, ?_⟩
  · have e : 1 - (1+q)/2 = ε/2 := by rw [hεd]; ring
    rw [e]
    have k1 : |β| / (ε/2)^2 ≤ 32*ε := by
      rw [div_le_iff₀ (by positivity)]
      calc |β| ≤ 8*d*ε := hβ1
        _ ≤ 8*ε^2*ε := by gcongr
        _ = _ := by ring
    have k2 : 2*|γ| / (ε/2)^3 ≤ 32*ε := by
      rw [div_le_iff₀ (by positivity)]
      calc 2*|γ| ≤ 2*(2*d*ε^2) := by linarith
        _ ≤ 2*(2*ε^2*ε^2) := by gcongr
        _ = _ := by ring
    have k3 : |α| ≤ 7*ε := by nlinarith
    linarith
  · intro w z hw hwρ hz hT
    have hw0 : 0 < w := by linarith
    have hwq : w * q < 1 := by
      have : w * q < (1+q)/(2*q) * q := by gcongr
      rw [hr] at this; linarith
    set x : ℕ → ℝ := fun n => (Polynomial.Chebyshev.T ℝ n).eval z with hx
    have x0 : x 0 = 1 := by simp [hx]
    have x1 : x 1 = z := by simp [hx]
    have x2 : ∀ n, x (n+2) = 2*z*x (n+1) - x n := by
      intro n
      have := congrArg (Polynomial.eval z) (Polynomial.Chebyshev.T_add_two ℝ (n:ℤ))
      simp only [hx]
      push_cast
      simpa using this
    have hs : Summable fun n => q^n * x n := by
      refine Summable.of_norm_bounded (B_sg' (r := w*q) (by positivity) hwq 0) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hq0 n), pow_zero, one_mul, mul_pow, mul_comm]
      gcongr
      exact hT n
    have ht : Summable fun n : ℕ => (n:ℝ) * (q^n * x n) := by
      refine Summable.of_norm_bounded (B_sg' (r := w*q) (by positivity) hwq 1) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hq0 n), Nat.abs_cast, pow_one,
        mul_pow, mul_comm (q^n)]
      gcongr
      · linarith
      · exact hT n
    have hD : 0 < 1 - 2*q*z + q^2 := by
      have h1 : z < (w + w⁻¹)/2 := (le_abs_self z).trans_lt hz
      have h2 : 0 < (1 - q*w) * (1 - q*w⁻¹) := by
        have : w⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw
        have h3 : 0 < w⁻¹ := by positivity
        exact mul_pos (by linarith) (by nlinarith)
      have h3 : (1 - q*w) * (1 - q*w⁻¹) = 1 - q*(w + w⁻¹) + q^2 := by
        field_simp; ring
      have h4 : 2*q*z < q*(w + w⁻¹) := by nlinarith
      linarith
    have key := B_alg hq0 hq1 hq hD (B_S0 x0 x1 x2 hs).1 (B_S1 x0 x1 x2 hs ht)
    rw [key]
    have hδ : HasSum (fun n : ℕ => if n = 0 then α else 0) α := hasSum_ite_eq 0 α
    have hsum := (hδ.add (hs.hasSum.mul_left β)).add (ht.hasSum.mul_left γ)
    have e : (∑' n : ℕ, ((if n = 0 then α else 0) + (β + γ * n) * q^n) * x n)
        = α + β * (∑' n, q^n * x n) + γ * ∑' n : ℕ, (n:ℝ) * (q^n * x n) := by
      rw [← hsum.tsum_eq]
      refine tsum_congr fun n => ?_
      by_cases h : n = 0
      · subst h; simp [x0]
      · simp only [h, if_false]; ring
    rw [e]
    ring


def B_T (j n : ℕ) (z : ℝ) : ℝ := ((Polynomial.derivative^[j]) (Polynomial.Chebyshev.T ℝ n)).eval z
def B_C (j n : ℕ) (z : ℂ) : ℂ := ((Polynomial.derivative^[j]) (Polynomial.Chebyshev.T ℂ n)).eval z
def B_UC (j n : ℕ) (z : ℂ) : ℂ := ((Polynomial.derivative^[j]) (Polynomial.Chebyshev.U ℂ n)).eval z
def B_U (w : ℝ) : Set ℂ := {ζ | ‖ζ - 1‖ + ‖ζ + 1‖ < w + w⁻¹}

lemma B_ofReal (j n : ℕ) (z : ℝ) : ((B_T j n z : ℝ) : ℂ) = B_C j n z := by
  unfold B_T B_C
  rw [← Polynomial.Chebyshev.map_T Complex.ofRealHom, Polynomial.iterate_derivative_map,
    Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply Complex.ofRealHom z).symm

lemma B_open (w : ℝ) : IsOpen (B_U w) := by
  unfold B_U
  exact isOpen_lt (by fun_prop) (by fun_prop)

lemma B_conv (w : ℝ) : Convex ℝ (B_U w) := by
  intro x hx y hy a b ha hb hab
  simp only [B_U, mem_setOf_eq] at hx hy ⊢
  have habC : (a:ℂ) + b = 1 := by exact_mod_cast hab
  have e1 : a • x + b • y - 1 = a • (x - 1) + b • (y - 1) := by
    simp only [Complex.real_smul]; linear_combination habC
  have e2 : a • x + b • y + 1 = a • (x + 1) + b • (y + 1) := by
    simp only [Complex.real_smul]; linear_combination -habC
  have n1 : ‖a • x + b • y - 1‖ ≤ a * ‖x - 1‖ + b * ‖y - 1‖ := by
    rw [e1]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have n2 : ‖a • x + b • y + 1‖ ≤ a * ‖x + 1‖ + b * ‖y + 1‖ := by
    rw [e2]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have := convex_Iio (w + w⁻¹) (mem_Iio.2 hx) (mem_Iio.2 hy) ha hb hab
  simp only [mem_Iio, smul_eq_mul] at this
  nlinarith [n1, n2, this]

lemma B_real_mem {w z : ℝ} (hw : 1 < w) (hz : |z| < (w + w⁻¹) / 2) : (z:ℂ) ∈ B_U w := by
  simp only [B_U, mem_setOf_eq]
  have h2 : 2 < w + w⁻¹ := by
    have h0 : 0 < w := by linarith
    have : w + w⁻¹ - 2 = (w - 1)^2 / w := by field_simp; ring
    have h3 : 0 < (w - 1)^2 / w := div_pos (pow_pos (by linarith) 2) h0
    linarith
  rw [show (z:ℂ) - 1 = ((z - 1 : ℝ) : ℂ) by push_cast; ring,
    show (z:ℂ) + 1 = ((z + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have h4 := abs_lt.1 hz
  rcases abs_cases (z - 1) with h | h <;> rcases abs_cases (z + 1) with h' | h' <;> linarith

lemma B_v (ζ : ℂ) : ∃ v i : ℂ, v * i = 1 ∧ 1 ≤ ‖v‖ ∧ 2 * ζ = v + i := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (ζ^2 - 1) (n := 2) (by norm_num)
  have h : (ζ + s) * (ζ - s) = 1 := by linear_combination -hs
  have hn : ‖ζ + s‖ * ‖ζ - s‖ = 1 := by rw [← norm_mul, h, norm_one]
  rcases le_or_gt 1 ‖ζ + s‖ with h2 | h2
  · exact ⟨ζ + s, ζ - s, h, h2, by ring⟩
  · refine ⟨ζ - s, ζ + s, by rw [mul_comm]; exact h, ?_, by ring⟩
    by_contra h3
    push_neg at h3
    nlinarith [norm_nonneg (ζ + s), norm_nonneg (ζ - s)]

lemma B_Tv {ζ v i : ℂ} (hi : v * i = 1) (h : 2 * ζ = v + i) (n : ℕ) :
    2 * B_C 0 n ζ = v^n + i^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [B_C]
  | one => simp [B_C, h]
  | more n h1 h2 =>
    have e : B_C 0 (n+2) ζ = 2 * ζ * B_C 0 (n+1) ζ - B_C 0 n ζ := by
      have := congrArg (Polynomial.eval ζ) (Polynomial.Chebyshev.T_add_two ℂ (n:ℤ))
      simp only [B_C, Function.iterate_zero, id_eq]
      push_cast
      simpa using this
    rw [e]
    linear_combination (2 * ζ) * h2 + (v^(n+1) + i^(n+1)) * h - h1 + (v^n + i^n) * hi

lemma B_base {w : ℝ} (hw : 1 < w) {ζ : ℂ} (hζ : ζ ∈ B_U w) (n : ℕ) : ‖B_C 0 n ζ‖ ≤ w^n := by
  obtain ⟨v, i, hi, h1, h⟩ := B_v ζ
  simp only [B_U, mem_setOf_eq] at hζ
  have hvi : ‖v‖ * ‖i‖ = 1 := by rw [← norm_mul, hi, norm_one]
  have hin : ‖i‖ ≤ 1 := by
    by_contra h3
    push_neg at h3
    nlinarith
  have a1 : ‖v‖ * (2 * ‖ζ - 1‖) = ‖v - 1‖ * ‖v - 1‖ := by
    have : ‖v * (2 * (ζ - 1))‖ = ‖(v - 1) * (v - 1)‖ := by
      congr 1; linear_combination v * h + hi
    rw [norm_mul, norm_mul, norm_mul, show ‖(2:ℂ)‖ = 2 by simp] at this
    exact this
  have a2 : ‖v‖ * (2 * ‖ζ + 1‖) = ‖v + 1‖ * ‖v + 1‖ := by
    have : ‖v * (2 * (ζ + 1))‖ = ‖(v + 1) * (v + 1)‖ := by
      congr 1; linear_combination v * h + hi
    rw [norm_mul, norm_mul, norm_mul, show ‖(2:ℂ)‖ = 2 by simp] at this
    exact this
  have a3 := parallelogram_law_with_norm ℝ v 1
  rw [norm_one] at a3
  have hw0 : 0 < w := by linarith
  have hvw : ‖v‖ ≤ w := by
    by_contra h3
    push_neg at h3
    have b1 : ‖v‖ * (‖ζ - 1‖ + ‖ζ + 1‖) = ‖v‖^2 + 1 := by nlinarith
    have b2 : ‖v‖ * (‖ζ - 1‖ + ‖ζ + 1‖) < ‖v‖ * (w + w⁻¹) :=
      mul_lt_mul_of_pos_left hζ (by linarith)
    have b3 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0.ne'
    have b4 : w * (‖v‖^2 + 1) < ‖v‖ * (w^2 + 1) := by
      have := mul_lt_mul_of_pos_left b2 hw0
      rw [b1] at this
      calc _ < _ := this
        _ = ‖v‖ * (w^2 + w * w⁻¹) := by ring
        _ = _ := by rw [b3]
    have b5 : 0 < (‖v‖ - w) * (w * ‖v‖ - 1) := mul_pos (by linarith) (by nlinarith)
    nlinarith
  have h5 := congrArg norm (B_Tv hi h n)
  rw [norm_mul, show ‖(2:ℂ)‖ = 2 by simp] at h5
  have h6 : ‖v^n + i^n‖ ≤ w^n + w^n := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hvw n)
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) n)
  linarith

lemma B_recU (j n : ℕ) (ζ : ℂ) : B_UC j (n+2) ζ = 2 * B_C j (n+2) ζ + B_UC j n ζ := by
  have := Polynomial.Chebyshev.U_eq_two_mul_T_add_U ℂ (n:ℤ)
  unfold B_UC B_C
  rw [show ((n+2:ℕ):ℤ) = (n:ℤ) + 2 by push_cast; ring, this, two_mul,
    iterate_map_add Polynomial.derivative, iterate_map_add Polynomial.derivative,
    Polynomial.eval_add, Polynomial.eval_add]
  ring

lemma B_recT (j n : ℕ) (ζ : ℂ) : B_C (j+1) (n+1) ζ = ((n:ℂ)+1) * B_UC j n ζ := by
  have e : ((n+1:ℕ):ℤ) - 1 = n := by push_cast; ring
  have := Polynomial.Chebyshev.T_derivative_eq_U (R := ℂ) ((n+1:ℕ):ℤ)
  unfold B_UC B_C
  rw [Function.iterate_succ_apply, this, e, Int.cast_natCast,
    Polynomial.iterate_derivative_natCast_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
  push_cast
  ring

lemma B_Ubound {w : ℝ} (hw : 1 < w) {ζ : ℂ} (j : ℕ)
    (hT : ∀ n : ℕ, ‖B_C j n ζ‖ ≤ ((n:ℝ)+1)^(2*j) * w^n) (n : ℕ) :
    ‖B_UC j n ζ‖ ≤ ((n:ℝ)+1)^(2*j+1) * w^n := by
  have hw0 : 0 < w := by linarith
  induction n using Nat.twoStepInduction with
  | zero =>
    have e : B_UC j 0 ζ = B_C j 0 ζ := by
      unfold B_UC B_C
      rw [Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.T_zero]
    have := hT 0
    rw [e]
    simpa using this
  | one =>
    have e : B_UC j 1 ζ = 2 * B_C j 1 ζ := by
      unfold B_UC B_C
      rw [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.T_one, two_mul,
        iterate_map_add Polynomial.derivative, Polynomial.eval_add, two_mul]
    have := hT 1
    rw [e, norm_mul, show ‖(2:ℂ)‖ = 2 by simp, pow_succ]
    calc _ ≤ 2 * ((((1:ℕ):ℝ)+1)^(2*j) * w^1) := by linarith
      _ = _ := by push_cast; ring
  | more n h1 h2 =>
    have h3 := hT (n+2)
    rw [B_recU]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, show ‖(2:ℂ)‖ = 2 by simp]
    have hx : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have k1 : ((n:ℝ)+1)^(2*j) ≤ (((n+2:ℕ):ℝ)+1)^(2*j) :=
      pow_le_pow_left₀ (by linarith) (by push_cast; linarith) _
    have k2 : w^n ≤ w^(n+2) := pow_le_pow_right₀ hw.le (by omega)
    have k3 : ((n:ℝ)+1)^(2*j+1) * w^n ≤ (((n+2:ℕ):ℝ)+1)^(2*j) * w^(n+2) * ((n:ℝ)+1) := by
      calc _ = (((n:ℝ)+1)^(2*j) * w^n) * ((n:ℝ)+1) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ 2 * ((((n+2:ℕ):ℝ)+1)^(2*j) * w^(n+2))
          + (((n+2:ℕ):ℝ)+1)^(2*j) * w^(n+2) * ((n:ℝ)+1) := by linarith
      _ = _ := by rw [pow_succ (((n+2:ℕ):ℝ)+1)]; push_cast; ring

lemma B_Tbound {w : ℝ} (hw : 1 < w) {ζ : ℂ} (hζ : ζ ∈ B_U w) (j : ℕ) :
    ∀ n : ℕ, ‖B_C j n ζ‖ ≤ ((n:ℝ)+1)^(2*j) * w^n := by
  have hw0 : 0 < w := by linarith
  induction j with
  | zero => intro n; simpa using B_base hw hζ n
  | succ j ih =>
    intro n
    cases n with
    | zero =>
      have : B_C (j+1) 0 ζ = 0 := by
        unfold B_C
        rw [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Function.iterate_succ_apply,
          Polynomial.derivative_one, iterate_map_zero, Polynomial.eval_zero]
      rw [this, norm_zero]; positivity
    | succ n =>
      have h := B_Ubound hw j ih n
      have hx : (0:ℝ) ≤ n := Nat.cast_nonneg n
      rw [B_recT, norm_mul, show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by
        rw [show (n:ℂ)+1 = (((n:ℝ)+1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]]
      have k1 : ((n:ℝ)+1)^(2*(j+1)) ≤ (((n+1:ℕ):ℝ)+1)^(2*(j+1)) :=
        pow_le_pow_left₀ (by linarith) (by push_cast; linarith) _
      have k2 : w^n ≤ w^(n+1) := pow_le_pow_right₀ hw.le (by omega)
      calc _ ≤ ((n:ℝ)+1) * (((n:ℝ)+1)^(2*j+1) * w^n) := by gcongr
        _ = ((n:ℝ)+1)^(2*(j+1)) * w^n := by ring
        _ ≤ _ := by gcongr

lemma B_sg {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (k : ℕ) :
    Summable fun n : ℕ => ((n:ℝ)+1)^k * r^n := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k
    (r := r) (by rw [Real.norm_of_nonneg h0.le]; exact h1)
  have h2 := ((summable_nat_add_iff 1).2 h).mul_right r⁻¹
  refine h2.congr fun n => ?_
  push_cast
  rw [pow_succ r n]
  field_simp

lemma B_bound {w ρ : ℝ} (hw : 1 < w) (hρ : w < ρ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ ζ ∈ B_U w, ‖B_C j n ζ‖ ≤ C * ρ^n := by
  have hw0 : 0 < w := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hs := B_sg (r := w / ρ) (by positivity) ((div_lt_one hρ0).2 hρ) (2*j)
  refine ⟨∑' n : ℕ, ((n:ℝ)+1)^(2*j) * (w/ρ)^n, tsum_nonneg fun n => by positivity,
    fun n ζ hζ => (B_Tbound hw hζ j n).trans ?_⟩
  have h := hs.le_tsum n (fun m _ => by positivity)
  calc ((n:ℝ)+1)^(2*j) * w^n = (((n:ℝ)+1)^(2*j) * (w/ρ)^n) * ρ^n := by
        rw [div_pow]; field_simp
    _ ≤ _ := by gcongr


inductive B_Cls (F : ℕ → ℝ × ℝ → ℝ) : (ℝ × ℝ → ℝ) → Prop
  | base (j : ℕ) : B_Cls F (F j)
  | snd : B_Cls F (fun x => x.2)
  | const (c : ℝ) : B_Cls F (fun _ => c)
  | add {f g : ℝ × ℝ → ℝ} : B_Cls F f → B_Cls F g → B_Cls F (fun x => f x + g x)
  | mul {f g : ℝ × ℝ → ℝ} : B_Cls F f → B_Cls F g → B_Cls F (fun x => f x * g x)

lemma B_cls_deriv {F : ℕ → ℝ × ℝ → ℝ} {I J : Set ℝ}
    (hF : ∀ j, ∀ t ∈ I, ∀ z ∈ J, HasDerivAt (fun y => F j (t,y)) (F (j+1) (t,z)) z)
    {H : ℝ × ℝ → ℝ} (hH : B_Cls F H) :
    ∃ H', B_Cls F H' ∧ ∀ t ∈ I, ∀ z ∈ J, HasDerivAt (fun y => H (t,y)) (H' (t,z)) z := by
  induction hH with
  | base j => exact ⟨_, .base (j+1), hF j⟩
  | snd => exact ⟨_, .const 1, fun t _ z _ => hasDerivAt_id z⟩
  | const c => exact ⟨_, .const 0, fun t _ z _ => hasDerivAt_const z c⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨f', hf, h1⟩ := ih1
    obtain ⟨g', hg, h2⟩ := ih2
    exact ⟨_, .add hf hg, fun t ht z hz => (h1 t ht z hz).add (h2 t ht z hz)⟩
  | mul hf0 hg0 ih1 ih2 =>
    obtain ⟨f', hf, h1⟩ := ih1
    obtain ⟨g', hg, h2⟩ := ih2
    exact ⟨_, .add (.mul hf hg0) (.mul hf0 hg), fun t ht z hz => (h1 t ht z hz).mul (h2 t ht z hz)⟩

lemma B_cls_smooth {F : ℕ → ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (k : ℕ)
    (hF : ∀ j, ContDiffOn ℝ k (F j) S) {H : ℝ × ℝ → ℝ} (hH : B_Cls F H) :
    ContDiffOn ℝ k H S := by
  induction hH with
  | base j => exact hF j
  | snd => exact contDiff_snd.contDiffOn
  | const c => exact contDiffOn_const
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2

lemma B_regular {F G : ℕ → ℝ × ℝ → ℝ} {I J : Set ℝ} (hI : UniqueDiffOn ℝ I) (hJo : IsOpen J)
    (hF : ∀ j, ∀ t ∈ I, ∀ z ∈ J, HasFDerivAt (F j)
      (G j (t,z) • ContinuousLinearMap.fst ℝ ℝ ℝ + F (j+1) (t,z) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t,z))
    (hFz : ∀ j, ∀ t ∈ I, ∀ z ∈ J, HasDerivAt (fun y => F j (t,y)) (F (j+1) (t,z)) z)
    (hG : ∀ j, ∀ t ∈ I, ∀ z ∈ J, HasDerivAt (fun y => G j (t,y)) (G (j+1) (t,z)) z)
    (hG0 : ∃ H, B_Cls F H ∧ ∀ t ∈ I, ∀ z ∈ J, G 0 (t,z) = H (t,z)) (j : ℕ) :
    ContDiffOn ℝ ∞ (F j) (I ×ˢ J) := by
  have hS : UniqueDiffOn ℝ (I ×ˢ J) := hI.prod hJo.uniqueDiffOn
  have hGc : ∀ j, ∃ H, B_Cls F H ∧ ∀ t ∈ I, ∀ z ∈ J, G j (t,z) = H (t,z) := by
    intro j
    induction j with
    | zero => exact hG0
    | succ j ih =>
      obtain ⟨H, hH, hE⟩ := ih
      obtain ⟨H', hH', hD⟩ := B_cls_deriv hFz hH
      refine ⟨H', hH', fun t ht z hz => (hG j t ht z hz).unique ?_⟩
      refine (hD t ht z hz).congr_of_eventuallyEq ?_
      filter_upwards [hJo.mem_nhds hz] with y hy using hE t ht y hy
  rw [contDiffOn_infty]
  intro k
  induction k generalizing j with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hF j x.1 hx.1 x.2 hx.2).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS]
    refine ⟨fun h => absurd h (by simp), fun x => G j x • ContinuousLinearMap.fst ℝ ℝ ℝ
      + F (j+1) x • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_,
      fun x hx => (hF j x.1 hx.1 x.2 hx.2).hasFDerivWithinAt⟩
    obtain ⟨H, hH, hE⟩ := hGc j
    have h1 : ContDiffOn ℝ k (G j) (I ×ˢ J) :=
      (B_cls_smooth k ih hH).congr fun x hx => hE x.1 hx.1 x.2 hx.2
    exact (h1.smul contDiffOn_const).add ((ih (j+1)).smul contDiffOn_const)

lemma B_extend {T : ℝ} (hT : 0 < T) {c c' : ℝ → ℝ} {M : ℝ} (hc' : ContinuousOn c' (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, |c' t| ≤ M) (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt c (c' t) (Icc 0 T) t) :
    ∃ C C' : ℝ → ℝ, (∀ t ∈ Icc 0 T, C t = c t ∧ C' t = c' t) ∧ (∀ t, HasDerivAt C (C' t) t) ∧
      (∀ t, |C' t| ≤ M) ∧ ∀ t, |C t - c 0| ≤ M * |t| := by
  have hmem : ∀ t : ℝ, max 0 (min t T) ∈ Icc 0 T := fun t =>
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hcont : Continuous (fun t : ℝ => c' (max 0 (min t T))) :=
    hc'.comp_continuous (by fun_prop) hmem
  have hval : ∀ t ∈ Icc 0 T, c' (max 0 (min t T)) = c' t := fun t ht => by
    rw [min_eq_left ht.2, max_eq_right ht.1]
  refine ⟨fun t => c 0 + ∫ s in (0:ℝ)..t, c' (max 0 (min s T)), fun t => c' (max 0 (min t T)),
    fun t ht => ⟨?_, hval t ht⟩, fun t => ?_, fun t => hb _ (hmem t), fun t => ?_⟩
  · have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := c)
      (f' := fun s => c' (max 0 (min s T))) ht.1
      (fun s hs => ((hd s (hsub hs)).continuousWithinAt).mono hsub)
      (fun s hs => by
        have hs' : s ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hs)
        have h := (hd s hs').hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
        simp only [hval s hs']
        exact h)
      (hcont.intervalIntegrable _ _)
    simp only [this]
    ring
  · exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add (c 0)
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := t) (C := M)
      (f := fun s => c' (max 0 (min s T))) (fun s _ => hb _ (hmem s))
    simpa using h

lemma B_hasDeriv (j n : ℕ) (z : ℝ) : HasDerivAt (B_T j n) (B_T (j+1) n z) z := by
  have h := ((Polynomial.derivative^[j]) (Polynomial.Chebyshev.T ℝ n)).hasDerivAt z
  unfold B_T
  rw [Function.iterate_succ_apply']
  exact h

lemma B_hasDerivC (j n : ℕ) (z : ℂ) : HasDerivAt (B_C j n) (B_C (j+1) n z) z := by
  have h := ((Polynomial.derivative^[j]) (Polynomial.Chebyshev.T ℂ n)).hasDerivAt z
  unfold B_C
  rw [Function.iterate_succ_apply']
  exact h

/-- the strip -/
def B_J (w : ℝ) : Set ℝ := Ioo (-((w + w⁻¹)/2)) ((w + w⁻¹)/2)

lemma B_J_mem {w z : ℝ} (hw : 1 < w) (hz : z ∈ B_J w) : (z:ℂ) ∈ B_U w :=
  B_real_mem hw (abs_lt.2 hz)

lemma B_boundR {w ρ : ℝ} (hw : 1 < w) (hρ : w < ρ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ z ∈ B_J w, |B_T j n z| ≤ C * ρ^n := by
  obtain ⟨C, h0, h⟩ := B_bound hw hρ j
  refine ⟨C, h0, fun n z hz => ?_⟩
  have := h n z (B_J_mem hw hz)
  rwa [← B_ofReal, Complex.norm_real, Real.norm_eq_abs] at this

lemma B_term {ρ e M K C x : ℝ} {n : ℕ} (hC : 0 ≤ C) (he : |e| ≤ K * M)
    (hx : |x| ≤ C * ρ^n) : |e * x| ≤ K * C * (ρ^n * M) := by
  rw [abs_mul]
  calc |e| * |x| ≤ (K * M) * (C * ρ^n) :=
        mul_le_mul he hx (abs_nonneg _) ((abs_nonneg _).trans he)
    _ = _ := by ring

lemma B_summ {w ρ : ℝ} (hw : 1 < w) (hρ : w < ρ) {M : ℕ → ℝ} (hM : Summable fun n => ρ^n * M n)
    {e : ℕ → ℝ} {K : ℝ} (he : ∀ n, |e n| ≤ K * M n) (j : ℕ) {z : ℝ} (hz : z ∈ B_J w) :
    Summable fun n => e n * B_T j n z := by
  obtain ⟨C, h0, h⟩ := B_boundR hw hρ j
  exact Summable.of_norm_bounded (hM.mul_left (K*C)) fun n => B_term h0 (he n) (h n z hz)

lemma B_ser_z {w ρ : ℝ} (hw : 1 < w) (hρ : w < ρ) {M : ℕ → ℝ} (hM : Summable fun n => ρ^n * M n)
    {e : ℕ → ℝ} {K : ℝ} (he : ∀ n, |e n| ≤ K * M n) (j : ℕ) {z : ℝ} (hz : z ∈ B_J w) :
    HasDerivAt (fun y => ∑' n, e n * B_T j n y) (∑' n, e n * B_T (j+1) n z) z := by
  obtain ⟨C, h0, h⟩ := B_boundR hw hρ (j+1)
  exact hasDerivAt_tsum_of_isPreconnected (t := B_J w) (hM.mul_left (K*C)) isOpen_Ioo
    isPreconnected_Ioo (fun n y _ => (B_hasDeriv j n y).const_mul (e n))
    (fun n y hy => B_term h0 (he n) (h n y hy)) hz (B_summ hw hρ hM he j hz) hz

lemma B_ser_tz {w ρ : ℝ} (hw : 1 < w) (hρ : w < ρ) {M : ℕ → ℝ} (hM : Summable fun n => ρ^n * M n)
    {c c' : ℕ → ℝ → ℝ} {K p q : ℝ} (hc : ∀ n t, HasDerivAt (c n) (c' n t) t)
    (hb : ∀ n, ∀ t ∈ Ioo p q, |c n t| ≤ K * M n) (hb' : ∀ n, ∀ t ∈ Ioo p q, |c' n t| ≤ K * M n)
    (j : ℕ) {t z : ℝ} (ht : t ∈ Ioo p q) (hz : z ∈ B_J w) :
    HasFDerivAt (fun x : ℝ × ℝ => ∑' n, c n x.1 * B_T j n x.2)
      ((∑' n, c' n t * B_T j n z) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (∑' n, c n t * B_T (j+1) n z) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t,z) := by
  obtain ⟨C, h0, h⟩ := B_boundR hw hρ j
  obtain ⟨C1, h01, h1⟩ := B_boundR hw hρ (j+1)
  have hs1 := B_summ hw hρ hM (e := fun n => c' n t) (fun n => hb' n t ht) j hz
  have hs2 := B_summ hw hρ hM (e := fun n => c n t) (fun n => hb n t ht) (j+1) hz
  have hs := (hs1.hasSum.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (hs2.hasSum.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  rw [← hs.tsum_eq]
  refine hasFDerivAt_tsum_of_isPreconnected (s := Ioo p q ×ˢ B_J w)
    (f := fun n (x : ℝ × ℝ) => c n x.1 * B_T j n x.2)
    (f' := fun n (x : ℝ × ℝ) => (c' n x.1 * B_T j n x.2) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (c n x.1 * B_T (j+1) n x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    ((hM.mul_left (K*C)).add (hM.mul_left (K*C1)))
    (isOpen_Ioo.prod isOpen_Ioo) (isPreconnected_Ioo.prod isPreconnected_Ioo)
    (fun n x _ => ?_) (fun n x hx => ?_) (x₀ := (t,z)) (x := (t,z)) (show ((t,z):ℝ×ℝ) ∈ Ioo p q ×ˢ B_J w from ⟨ht, hz⟩)
    (B_summ hw hρ hM (e := fun n => c n t) (fun n => hb n t ht) j hz) (show ((t,z):ℝ×ℝ) ∈ Ioo p q ×ˢ B_J w from ⟨ht, hz⟩)
  · have k1 := (hc n x.1).comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
    have k2 := (B_hasDeriv j n x.2).comp_hasFDerivAt x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
    have k3 := k1.mul k2
    refine k3.congr_fderiv ?_
    ext <;> simp <;> ring
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      calc _ ≤ ‖c' n x.1 * B_T j n x.2‖ * 1 := by
            gcongr; exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
        _ ≤ _ := by rw [mul_one]; exact B_term h0 (hb' n _ hx.1) (h n _ hx.2)
    · rw [norm_smul]
      calc _ ≤ ‖c n x.1 * B_T (j+1) n x.2‖ * 1 := by
            gcongr; exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
        _ ≤ _ := by rw [mul_one]; exact B_term h01 (hb n _ hx.1) (h1 n _ hx.2)

lemma B_holo {w ρ : ℝ} (hw : 1 < w) (hρ : w < ρ) {M : ℕ → ℝ} (hM : Summable fun n => ρ^n * M n)
    {e : ℕ → ℝ} {K : ℝ} (he : ∀ n, |e n| ≤ K * M n) (j : ℕ) :
    DifferentiableOn ℂ (fun ζ : ℂ => ∑' n, (e n : ℂ) * B_C j n ζ) (B_U w) := by
  obtain ⟨C, h0, h⟩ := B_bound hw hρ j
  refine Complex.differentiableOn_tsum_of_summable_norm (hM.mul_left (K*C))
    (fun n ζ _ => ((B_hasDerivC j n ζ).const_mul (e n : ℂ)).differentiableAt.differentiableWithinAt)
    (B_open w) (fun n ζ hζ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |e n| * ‖B_C j n ζ‖ ≤ (K * M n) * (C * ρ^n) :=
        mul_le_mul (he n) (h n ζ hζ) (norm_nonneg _) ((abs_nonneg _).trans (he n))
    _ = _ := by ring

lemma B_ext {w ρ : ℝ} (hw : 1 < w) (hρ : w < ρ) {M : ℕ → ℝ} (hM : Summable fun n => ρ^n * M n)
    {e e' : ℕ → ℝ} {K : ℝ} (r : ℝ) (he : ∀ n, |e n| ≤ K * M n) (he' : ∀ n, |e' n| ≤ K * M n)
    (hE : ∀ z ∈ Icc (-1:ℝ) 1, ∑' n, e' n * B_T 0 n z =
      2*(1+∑' n, e n * B_T 0 n z)^2 + (1+∑' n, e n * B_T 0 n z)*((1-z^2)*(∑' n, e n * B_T 2 n z)
        - 2*z*(∑' n, e n * B_T 1 n z)) - (1-z^2)*(∑' n, e n * B_T 1 n z)^2
        - 2*r*(1+∑' n, e n * B_T 0 n z)) {z : ℝ} (hz : z ∈ B_J w) :
    ∑' n, e' n * B_T 0 n z =
      2*(1+∑' n, e n * B_T 0 n z)^2 + (1+∑' n, e n * B_T 0 n z)*((1-z^2)*(∑' n, e n * B_T 2 n z)
        - 2*z*(∑' n, e n * B_T 1 n z)) - (1-z^2)*(∑' n, e n * B_T 1 n z)^2
        - 2*r*(1+∑' n, e n * B_T 0 n z) := by
  have cast : ∀ (a : ℕ → ℝ) (j : ℕ) (x : ℝ),
      (∑' n, (a n : ℂ) * B_C j n (x:ℂ)) = ((∑' n, a n * B_T j n x : ℝ) : ℂ) := by
    intro a j x
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_mul, B_ofReal]
  set E : ℂ → ℂ := fun ζ => (∑' n, (e' n : ℂ) * B_C 0 n ζ) -
      (2*(1+∑' n, (e n : ℂ) * B_C 0 n ζ)^2 + (1+∑' n, (e n : ℂ) * B_C 0 n ζ)
        *((1-ζ^2)*(∑' n, (e n : ℂ) * B_C 2 n ζ) - 2*ζ*(∑' n, (e n : ℂ) * B_C 1 n ζ))
        - (1-ζ^2)*(∑' n, (e n : ℂ) * B_C 1 n ζ)^2
        - 2*(r:ℂ)*(1+∑' n, (e n : ℂ) * B_C 0 n ζ)) with hEdef
  have hdiff : DifferentiableOn ℂ E (B_U w) := by
    have d' := B_holo hw hρ hM he' 0
    have d0 := (B_holo hw hρ hM he 0).const_add 1
    have d1 := B_holo hw hρ hM he 1
    have d2 := B_holo hw hρ hM he 2
    have i1 : DifferentiableOn ℂ (fun ζ : ℂ => 1 - ζ^2) (B_U w) := by fun_prop
    have i2 : DifferentiableOn ℂ (fun ζ : ℂ => 2 * ζ) (B_U w) := by fun_prop
    exact d'.sub (((((d0.pow 2).const_mul 2).add (d0.mul ((i1.mul d2).sub (i2.mul d1)))).sub
      (i1.mul (d1.pow 2))).sub (d0.const_mul (2*(r:ℂ))))
  have hreal : ∀ x : ℝ, E x = 0 ↔ ∑' n, e' n * B_T 0 n x =
      2*(1+∑' n, e n * B_T 0 n x)^2 + (1+∑' n, e n * B_T 0 n x)*((1-x^2)*(∑' n, e n * B_T 2 n x)
        - 2*x*(∑' n, e n * B_T 1 n x)) - (1-x^2)*(∑' n, e n * B_T 1 n x)^2
        - 2*r*(1+∑' n, e n * B_T 0 n x) := by
    intro x
    simp only [hEdef, cast]
    rw [sub_eq_zero]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  have h0U : (0:ℂ) ∈ B_U w := by
    have : (0:ℝ) ∈ B_J w := by
      have : 0 < w := by linarith
      constructor
      · have : 0 < (w + w⁻¹)/2 := by positivity
        linarith
      · positivity
    simpa using B_J_mem hw this
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (0:ℂ), E ζ = 0 := by
    have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
    refine ht.frequently (p := fun ζ => E ζ = 0) (Eventually.frequently ?_)
    have : Icc (-1:ℝ) 1 ∈ 𝓝[≠] (0:ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [this] with x hx using (hreal x).2 (hE x hx)
  have := (hdiff.analyticOnNhd (B_open w)).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (B_conv w).isPreconnected h0U hfreq (B_J_mem hw hz)
  exact (hreal z).1 this

theorem flow_exists : ∃ d₀ > 0, ∀ d, 0 < d → d < d₀ → ∀ r : ℝ, ∃ T b F, Flow d r T b F := by
  obtain ⟨η, hη, HA⟩ := A_main
  obtain ⟨d₀, hd₀, HE⟩ := B_expand (η := min η (1/4)) (lt_min hη (by norm_num))
  refine ⟨d₀, hd₀, fun d h0 h1 r => ?_⟩
  obtain ⟨ρ, a, hρ, hs3, hs1, hF0⟩ := HE d h0 h1
  obtain ⟨T, c, c', M, hT, hM, hc0, hcb, hc'c, hcd, hpde⟩ :=
    HA ρ r a hρ hs3 (hs1.trans (min_le_left _ _))
  have h00 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hM0 : ∀ n, 0 ≤ M n := fun n => (abs_nonneg _).trans (hcb n 0 h00).1
  choose C C' hCe hCd hCb hCl using
    fun n => B_extend hT (hc'c n) (fun t ht => (hcb n t ht).2) (hcd n)
  obtain ⟨w, hw, hwρ⟩ := exists_between hρ
  have hw0 : 0 < w := by linarith
  have hb : 1 < (w + w⁻¹)/2 := by
    have : w + w⁻¹ - 2 = (w - 1)^2 / w := by field_simp; ring
    have h3 : 0 < (w - 1)^2 / w := div_pos (pow_pos (by linarith) 2) hw0
    linarith
  have hK : ∀ n, ∀ t ∈ Ioo (-1) (T+1), |C n t| ≤ (T+2) * M n := by
    intro n t ht
    have h2 := hCl n t
    have h3 := (hcb n 0 h00).1
    have h4 : |t| ≤ T + 1 := abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩
    have h5 : |C n t| ≤ |C n t - c n 0| + |c n 0| := by
      simpa using abs_add_le (C n t - c n 0) (c n 0)
    nlinarith [mul_le_mul_of_nonneg_left h4 (hM0 n)]
  have hK' : ∀ n, ∀ t ∈ Ioo (-1) (T+1), |C' n t| ≤ (T+2) * M n := by
    intro n t _
    nlinarith [hCb n t, hM0 n, mul_nonneg hT.le (hM0 n)]
  set F : ℕ → ℝ × ℝ → ℝ := fun j x => ∑' n, C n x.1 * B_T j n x.2 with hFdef
  set G : ℕ → ℝ × ℝ → ℝ := fun j x => ∑' n, C' n x.1 * B_T j n x.2 with hGdef
  set KK : ℝ := ∑' n, ρ^n * M n with hKK
  have hρ0 : 0 < ρ := by linarith
  have hKK0 : 0 ≤ KK := tsum_nonneg fun n => mul_nonneg (pow_nonneg hρ0.le n) (hM0 n)
  set T' : ℝ := min T (1/(4*(KK+1))) with hT'
  have hT'0 : 0 < T' := lt_min hT (by positivity)
  have hI1 : ∀ t ∈ Ico 0 T', t ∈ Ioo (-1) (T+1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2.trans_le (min_le_left T (1/(4*(KK+1))))]⟩
  have hI2 : ∀ t ∈ Ico 0 T', t ∈ Icc 0 T := fun t ht =>
    ⟨ht.1, (ht.2.trans_le (min_le_left _ _)).le⟩
  have hFd : ∀ j, ∀ t ∈ Ico 0 T', ∀ z ∈ B_J w, HasFDerivAt (F j)
      (G j (t,z) • ContinuousLinearMap.fst ℝ ℝ ℝ + F (j+1) (t,z) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t,z) := fun j t ht z hz => B_ser_tz hw hwρ hM hCd hK hK' j (hI1 t ht) hz
  have hFz : ∀ j, ∀ t ∈ Ico 0 T', ∀ z ∈ B_J w,
      HasDerivAt (fun y => F j (t,y)) (F (j+1) (t,z)) z := fun j t ht z hz =>
    B_ser_z hw hwρ hM (e := fun n => C n t) (fun n => hK n t (hI1 t ht)) j hz
  have hGz : ∀ j, ∀ t ∈ Ico 0 T', ∀ z ∈ B_J w,
      HasDerivAt (fun y => G j (t,y)) (G (j+1) (t,z)) z := fun j t ht z hz =>
    B_ser_z hw hwρ hM (e := fun n => C' n t) (fun n => hK' n t (hI1 t ht)) j hz
  have hPDE : ∀ t ∈ Ico 0 T', ∀ z ∈ B_J w, G 0 (t,z) =
      2*(1+F 0 (t,z))^2 + (1+F 0 (t,z))*((1-z^2)*F 2 (t,z) - 2*z*F 1 (t,z))
        - (1-z^2)*(F 1 (t,z))^2 - 2*r*(1+F 0 (t,z)) := by
    intro t ht z hz
    refine B_ext hw hwρ hM (e := fun n => C n t) (e' := fun n => C' n t) r
      (fun n => hK n t (hI1 t ht)) (fun n => hK' n t (hI1 t ht)) (fun x hx => ?_) hz
    simp only [fun n => (hCe n t (hI2 t ht)).1, fun n => (hCe n t (hI2 t ht)).2]
    exact hpde t (hI2 t ht) x hx
  have hsm : ContDiffOn ℝ ∞ (F 0) (Ico 0 T' ×ˢ B_J w) := by
    refine B_regular (uniqueDiffOn_Ico 0 T') isOpen_Ioo hFd hFz hGz ?_ 0
    have f0 : B_Cls F (fun x => 1 + F 0 x) := .add (.const 1) (.base 0)
    have s0 : B_Cls F (fun x => 1 + (-1) * (x.2 * x.2)) :=
      .add (.const 1) (.mul (.const (-1)) (.mul .snd .snd))
    have g1 : B_Cls F (fun x => 2 * ((1 + F 0 x) * (1 + F 0 x))) := .mul (.const 2) (.mul f0 f0)
    have g2 : B_Cls F (fun x => (1 + F 0 x) * ((1 + (-1) * (x.2 * x.2)) * F 2 x
        + ((-2) * x.2) * F 1 x)) :=
      .mul f0 (.add (.mul s0 (.base 2)) (.mul (.mul (.const (-2)) .snd) (.base 1)))
    have g3 : B_Cls F (fun x => ((-1) * (1 + (-1) * (x.2 * x.2))) * (F 1 x * F 1 x)) :=
      .mul (.mul (.const (-1)) s0) (.mul (.base 1) (.base 1))
    have g4 : B_Cls F (fun x => (-2*r) * (1 + F 0 x)) := .mul (.const (-2*r)) f0
    refine ⟨_, .add (.add (.add g1 g2) g3) g4, fun t ht z hz => ?_⟩
    rw [hPDE t ht z hz]
    dsimp only
    ring
  have hTw : ∀ n : ℕ, ∀ z ∈ B_J w, |B_T 0 n z| ≤ w^n := by
    intro n z hz
    have := B_base hw (B_real_mem hw (abs_lt.2 hz)) n
    rwa [← B_ofReal, Complex.norm_real, Real.norm_eq_abs] at this
  have hC0 : ∀ n, C n 0 = a n := fun n => by rw [(hCe n 0 h00).1, hc0]
  have hsa : Summable (fun n : ℕ => (1+n:ℝ) * ρ^n * |a n|) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs3
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have : (1+n:ℝ) ≤ (1+n:ℝ)^3 := le_self_pow₀ (by linarith) (by norm_num)
    gcongr
  refine ⟨T', (w + w⁻¹)/2, fun t z => 1 + F 0 (t,z), ⟨hT'0, hb, contDiffOn_const.add hsm, ?_, ?_, ?_⟩⟩
  · intro z hz
    rw [hF0 w z hw hwρ (abs_lt.2 hz) (fun n => hTw n z hz)]
    simp only [hFdef, hC0]
    rfl
  · intro t ht z hz
    have hz' : z ∈ B_J w := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hg := (hM.hasSum.mul_left t).add hsa.hasSum
    have h2 : ‖F 0 (t,z)‖ ≤ t * KK + ∑' n : ℕ, (1+n:ℝ) * ρ^n * |a n| := by
      refine tsum_of_norm_bounded hg fun n => ?_
      have k1 := hCl n t
      rw [hc0, abs_of_nonneg ht.1] at k1
      have k2 : |C n t| ≤ M n * t + |a n| := by
        have : |C n t| ≤ |C n t - a n| + |a n| := by simpa using abs_add_le (C n t - a n) (a n)
        linarith
      have k3 : |B_T 0 n z| ≤ ρ^n :=
        (hTw n z hz').trans (pow_le_pow_left₀ hw0.le hwρ.le n)
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have k4 : 0 ≤ (n:ℝ) * (ρ^n * |a n|) := by positivity
      rw [Real.norm_eq_abs, abs_mul]
      calc |C n t| * |B_T 0 n z| ≤ (M n * t + |a n|) * ρ^n :=
            mul_le_mul k2 k3 (abs_nonneg _) ((abs_nonneg _).trans k2)
        _ ≤ _ := by linarith
    have h3 : t * KK ≤ 1/4 := by
      have h4 : t < 1/(4*(KK+1)) := ht.2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h4
      nlinarith [ht.1]
    have h5 := hs1.trans (min_le_right _ _)
    have h6 := (abs_le.1 (Real.norm_eq_abs _ ▸ h2)).1
    show 0 < 1 + F 0 (t,z)
    linarith
  · intro t ht z hz
    have ht' : t ∈ Ico 0 T' := ⟨ht.1.le, ht.2⟩
    have k : HasDerivAt (fun s => F 0 (s,z)) (G 0 (t,z)) t := by
      have h : HasDerivAt (fun s => F 0 (s,z)) ((G 0 (t,z) • ContinuousLinearMap.fst ℝ ℝ ℝ
          + F (0+1) (t,z) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((1:ℝ),(0:ℝ))) t :=
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s,z)) t (hFd 0 t ht' z hz)
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
      have e : (G 0 (t,z) • ContinuousLinearMap.fst ℝ ℝ ℝ
          + F (0+1) (t,z) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((1:ℝ),(0:ℝ)) = G 0 (t,z) := by
        simp
      rwa [e] at h
    have d1 : ∀ y ∈ B_J w, deriv (fun y => 1 + F 0 (t,y)) y = F 1 (t,y) := fun y hy =>
      ((hFz 0 t ht' y hy).const_add 1).deriv
    have d2 : deriv (deriv (fun y => 1 + F 0 (t,y))) z = F 2 (t,z) := by
      have : deriv (fun y => 1 + F 0 (t,y)) =ᶠ[𝓝 z] fun y => F 1 (t,y) := by
        filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy using d1 y hy
      rw [this.deriv_eq]
      exact (hFz 1 t ht' z hz).deriv
    have e : rhs r (fun y => 1 + F 0 (t,y)) z = G 0 (t,z) := by
      simp only [rhs]
      rw [d2, d1 z hz, hPDE t ht' z hz]
    show HasDerivAt (fun s => 1 + F 0 (s,z)) (rhs r (fun y => 1 + F 0 (t,y)) z) t
    rw [e]
    exact k.const_add 1

end

section
open Filter Topology

lemma E_j_two : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  first
    | exact_mod_cast (le_top : (2:ℕ∞) ≤ ⊤)
    | exact WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤)

lemma E_j_slope {g : ℝ → ℝ} {g' : ℝ} (h : HasDerivWithinAt g g' (Ici 0) 0) (h0 : g 0 = 0) :
    Tendsto (fun s => g s / s) (𝓝[>] 0) (𝓝 g') := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).1
    (h.mono Ioi_subset_Ici_self)
  refine h1.congr fun s => ?_
  rw [slope_def_field, h0, sub_zero, sub_zero]

lemma E_j_ds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V} {ε t s : ℝ}
    (ht : t ∈ Ico 0 ε) (hf : DifferentiableWithinAt ℝ f (Ico 0 ε ×ˢ univ) (t,s)) :
    HasDerivAt (fun s => f (t,s)) (fderivWithin ℝ f (Ico 0 ε ×ˢ univ) (t,s) (0,1)) s := by
  have h := hf.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => (t,s)) (s := univ) s
    (HasDerivAt.prodMk (hasDerivAt_const s t) (hasDerivAt_id s)).hasDerivWithinAt (fun x _ => ⟨ht, mem_univ _⟩)
  exact hasDerivWithinAt_univ.1 h

lemma E_j_dt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V} {ε s : ℝ}
    (hε : 0 < ε) (hf : DifferentiableWithinAt ℝ f (Ico 0 ε ×ˢ univ) (0,s)) :
    HasDerivWithinAt (fun t => f (t,s)) (fderivWithin ℝ f (Ico 0 ε ×ˢ univ) (0,s) (1,0)) (Ici 0) 0 := by
  have h := hf.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun t : ℝ => (t,s)) (s := Ico 0 ε) 0
    (HasDerivAt.prodMk (hasDerivAt_id (0:ℝ)) (hasDerivAt_const (0:ℝ) s)).hasDerivWithinAt (fun x hx => ⟨hx, mem_univ _⟩)
  exact h.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hε)

set_option maxHeartbeats 1000000 in
theorem E_jets {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m) (D Q : ℝ × ℝ → ℝ)
    (hD : ContDiffOn ℝ ∞ D (Ico 0 ε ×ˢ univ)) (hQ : ContDiffOn ℝ ∞ Q (Ico 0 ε ×ˢ univ))
    (h : ∀ t ∈ Ico 0 ε, ∀ s ∈ Ioo 0 Real.pi, D (t, s) ^ 2 = Real.sin s ^ 2 * Q (t, s))
    (h1 : Filter.Tendsto (fun t => Q (t, 0) / t^2) (nhdsWithin 0 (Ioi 0)) (nhds (36 * m)))
    (h2 : Filter.Tendsto (fun s => Q (0, s) / s^4) (nhdsWithin 0 (Ioi 0)) (nhds (3/8 * m)))
    (h3 : Filter.Tendsto (fun s => derivWithin (fun t => Q (t, s)) (Ici 0) 0 / s^2) (nhdsWithin 0 (Ioi 0))
      (nhds (9 * m))) : False := by
  have h00 : (0:ℝ) ∈ Ico 0 ε := ⟨le_rfl, hε⟩
  have hU : UniqueDiffOn ℝ (Ico 0 ε ×ˢ (univ : Set ℝ)) := (uniqueDiffOn_Ico 0 ε).prod uniqueDiffOn_univ
  have hDd : DifferentiableOn ℝ D (Ico 0 ε ×ˢ univ) := hD.differentiableOn (by simp)
  have hQd : DifferentiableOn ℝ Q (Ico 0 ε ×ˢ univ) := hQ.differentiableOn (by simp)
  have hE : ContDiffOn ℝ ∞ (fderivWithin ℝ D (Ico 0 ε ×ˢ univ)) (Ico 0 ε ×ˢ univ) :=
    hD.fderivWithin hU (m := ∞) le_rfl
  have hEd := hE.differentiableOn (by simp)
  have hsym := (hD (0,0) ⟨h00, mem_univ _⟩).isSymmSndFDerivWithinAt E_j_two hU (by
    rw [interior_prod_eq, interior_Ico, interior_univ, closure_prod_eq, closure_Ioo hε.ne, closure_univ]
    exact ⟨⟨le_rfl, hε.le⟩, mem_univ _⟩) ⟨h00, mem_univ _⟩
  have hs1 := hsym (1,0) (0,1)
  set E := fderivWithin ℝ D (Ico 0 ε ×ˢ univ) with hEdef
  set α := fderivWithin ℝ E (Ico 0 ε ×ˢ univ) (0,0) (1,0) (0,1) with hα
  have hsin : Tendsto (fun s : ℝ => Real.sin s / s) (𝓝[>] 0) (𝓝 1) :=
    E_j_slope (by simpa using (Real.hasDerivAt_sin 0).hasDerivWithinAt) Real.sin_zero
  have hpi : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 Real.pi := Ioo_mem_nhdsGT Real.pi_pos
  have hep : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
  have hz : ∀ t ∈ Ico 0 ε, D (t,0) = 0 := by
    intro t ht
    have a1 : Tendsto (fun s => D (t,s)) (𝓝[>] 0) (𝓝 (D (t,0))) :=
      (E_j_ds ht (hDd (t,0) ⟨ht, mem_univ _⟩)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have a2 : Tendsto (fun s => Q (t,s)) (𝓝[>] 0) (𝓝 (Q (t,0))) :=
      (E_j_ds ht (hQd (t,0) ⟨ht, mem_univ _⟩)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have a3 : Tendsto (fun s => Real.sin s) (𝓝[>] 0) (𝓝 (Real.sin 0)) :=
      Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have a4 := (a3.pow 2).mul a2
    have a5 : Tendsto (fun s => D (t,s)^2) (𝓝[>] 0) (𝓝 (Real.sin 0 ^ 2 * Q (t,0))) := by
      refine a4.congr' ?_
      filter_upwards [hpi] with s hs using (h t ht s hs).symm
    have a6 := tendsto_nhds_unique (a1.pow 2) a5
    rw [Real.sin_zero] at a6
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
  have hA : ∀ t ∈ Ico 0 ε, (E (t,0) (0,1))^2 = Q (t,0) := by
    intro t ht
    have a1 := E_j_slope (E_j_ds ht (hDd (t,0) ⟨ht, mem_univ _⟩)).hasDerivWithinAt (hz t ht)
    have a2 : Tendsto (fun s => Q (t,s)) (𝓝[>] 0) (𝓝 (Q (t,0))) :=
      (E_j_ds ht (hQd (t,0) ⟨ht, mem_univ _⟩)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have a3 := (hsin.pow 2).mul a2
    rw [one_pow, one_mul] at a3
    refine tendsto_nhds_unique ((a1.pow 2).congr' ?_) a3
    filter_upwards [hpi] with s hs
    rw [div_pow, div_pow, h t ht s hs]; ring
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hQ0 : Q (0,0) = 0 := by
    have a1 : Tendsto (fun t => Q (t,0)) (𝓝[>] 0) (𝓝 (Q (0,0))) :=
      (E_j_dt hε (hQd (0,0) ⟨h00, mem_univ _⟩)).continuousWithinAt.tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have a2 := h1.mul (hid.pow 2)
    have a3 : Tendsto (fun t => Q (t,0)) (𝓝[>] 0) (𝓝 (36*m*0^2)) := by
      refine a2.congr' ?_
      filter_upwards [hep] with t ht
      have := ht.1.ne'
      field_simp
    have := tendsto_nhds_unique a1 a3
    rw [this]; ring
  have hA0 : E (0,0) (0,1) = 0 := by
    have := hA 0 h00
    rw [hQ0] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hα2 : α^2 = 36*m := by
    have d := E_j_dt hε (hEd (0,0) ⟨h00, mem_univ _⟩)
    have d2 : HasDerivWithinAt (fun t => E (t,0) (0,1)) α (Ici 0) 0 := by
      have := d.clm_apply (hasDerivWithinAt_const (0:ℝ) (Ici 0) ((0:ℝ),(1:ℝ)))
      simpa using this
    have a1 := (E_j_slope d2 hA0).pow 2
    refine tendsto_nhds_unique (a1.congr' ?_) h1
    filter_upwards [hep] with t ht
    rw [div_pow, hA t ⟨ht.1.le, ht.2⟩]
  have hB0 : E (0,0) (1,0) = 0 := by
    have a1 := E_j_slope (E_j_dt hε (hDd (0,0) ⟨h00, mem_univ _⟩)) (hz 0 h00)
    refine tendsto_nhds_unique (a1.congr' ?_) tendsto_const_nhds
    filter_upwards [hep] with t ht
    rw [hz t ⟨ht.1.le, ht.2⟩, zero_div]
  have hβ : Tendsto (fun s => E (0,s) (1,0) / s) (𝓝[>] 0) (𝓝 α) := by
    have d := (E_j_ds h00 (hEd (0,0) ⟨h00, mem_univ _⟩)).hasDerivWithinAt (s := Ici 0)
    have d2 : HasDerivWithinAt (fun s => E (0,s) (1,0)) α (Ici 0) 0 := by
      have := d.clm_apply (hasDerivWithinAt_const (0:ℝ) (Ici 0) ((1:ℝ),(0:ℝ)))
      rw [hs1]
      simpa using this
    exact E_j_slope d2 hB0
  have hid4 : ∀ s ∈ Ioo 0 Real.pi, 2 * D (0,s) * E (0,s) (1,0)
      = Real.sin s ^ 2 * derivWithin (fun t => Q (t, s)) (Ici 0) 0 := by
    intro s hs
    have d1 := (E_j_dt hε (hDd (0,s) ⟨h00, mem_univ _⟩)).pow 2
    have d2 := (E_j_dt hε (hQd (0,s) ⟨h00, mem_univ _⟩)).differentiableWithinAt.hasDerivWithinAt.const_mul
      (Real.sin s ^ 2)
    have d3 : HasDerivWithinAt (fun t => Real.sin s ^ 2 * Q (t,s)) _ (Ici 0) 0 :=
      d1.congr_of_eventuallyEq (by
        filter_upwards [Ico_mem_nhdsGE hε] with t ht using (h t ht s hs).symm) (h 0 h00 s hs).symm
    have := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ d3 d2
    rw [← this]; push_cast; ring
  have b1 : Tendsto (fun s => D (0,s)^2 / s^6) (𝓝[>] 0) (𝓝 (3/8*m)) := by
    have := (hsin.pow 2).mul h2
    rw [one_pow, one_mul] at this
    refine this.congr' ?_
    filter_upwards [hpi] with s hs
    have := hs.1.ne'
    rw [h 0 h00 s hs]; field_simp
  have b2 : Tendsto (fun s => 2 * D (0,s) * E (0,s) (1,0) / s^4) (𝓝[>] 0) (𝓝 (9*m)) := by
    have := (hsin.pow 2).mul h3
    rw [one_pow, one_mul] at this
    refine this.congr' ?_
    filter_upwards [hpi] with s hs
    have := hs.1.ne'
    rw [hid4 s hs]; field_simp
  have b3 : 4 * ((3/8*m) * α^2) = (9*m)^2 := by
    refine tendsto_nhds_unique (((b1.mul (hβ.pow 2)).const_mul 4).congr' ?_) (b2.pow 2)
    filter_upwards [hpi] with s hs
    have := hs.1.ne'
    field_simp; ring
  rw [hα2] at b3
  nlinarith [mul_pos hm hm]
end

section
open Filter Topology

def E_R0 (r : ℝ) (g : ℕ → ℝ) (z : ℝ) : ℝ :=
  2*g 0^2 + g 0*((1-z^2)*g 2 - 2*z*g 1) - (1-z^2)*g 1^2 - 2*r*g 0
def E_R1 (r : ℝ) (g : ℕ → ℝ) (z : ℝ) : ℝ :=
  2*g 0*g 1 - 4*z*g 0*g 2 + (1-z^2)*(g 0*g 3 - g 1*g 2) - 2*r*g 1
def E_R2 (r : ℝ) (g : ℕ → ℝ) (z : ℝ) : ℝ :=
  2*g 1^2 - 2*g 0*g 2 - 2*z*g 1*g 2 - 6*z*g 0*g 3 + (1-z^2)*(g 0*g 4 - g 2^2) - 2*r*g 2
def E_f0 (d u : ℝ) : ℝ := (1-2*d+d^2/4) + (3*d-d^2/2)*u - (d-d^2/4)*u^2
def E_f1 (d u : ℝ) : ℝ := ((3*d-d^2/2)*u^2 - 2*(d-d^2/4)*u^3)/d
def E_f2 (d u : ℝ) : ℝ := (2*(3*d-d^2/2)*u^3 - 6*(d-d^2/4)*u^4)/d^2
def E_f3 (d u : ℝ) : ℝ := (6*(3*d-d^2/2)*u^4 - 24*(d-d^2/4)*u^5)/d^3

/-- all z-derivatives of the flow profile, with their evolution -/
structure E_Jet (d r T b : ℝ) (F : ℝ → ℝ → ℝ) (G : ℕ → ℝ × ℝ → ℝ) : Prop where
  sm : ∀ j, ContDiffOn ℝ ∞ (G j) (Ico 0 T ×ˢ Ioo (-b) b)
  g0 : ∀ t z, G 0 (t,z) = F t z
  dz : ∀ j, ∀ t ∈ Ico 0 T, ∀ z ∈ Ioo (-b) b, HasDerivAt (fun y => G j (t,y)) (G (j+1) (t,z)) z
  dt0 : ∀ t ∈ Ico 0 T, ∀ z ∈ Ioo (-b) b,
    HasDerivWithinAt (fun s => G 0 (s,z)) (E_R0 r (fun j => G j (t,z)) z) (Ico 0 T) t
  dt1 : ∀ t ∈ Ico 0 T, ∀ z ∈ Ioo (-b) b,
    HasDerivWithinAt (fun s => G 1 (s,z)) (E_R1 r (fun j => G j (t,z)) z) (Ico 0 T) t
  dt2 : ∀ t ∈ Ico 0 T, ∀ z ∈ Ioo (-b) b,
    HasDerivWithinAt (fun s => G 2 (s,z)) (E_R2 r (fun j => G j (t,z)) z) (Ico 0 T) t
  init : ∀ z ∈ Ioo (-b) b, z < 1 + d → G 0 (0,z) = E_f0 d (d/(1+d-z)) ∧ G 1 (0,z) = E_f1 d (d/(1+d-z)) ∧
    G 2 (0,z) = E_f2 d (d/(1+d-z)) ∧ G 3 (0,z) = E_f3 d (d/(1+d-z))

lemma E_a_dz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V} {T b t z : ℝ}
    (ht : t ∈ Ico 0 T) (hz : z ∈ Ioo (-b) b)
    (hf : DifferentiableWithinAt ℝ f (Ico 0 T ×ˢ Ioo (-b) b) (t,z)) :
    HasDerivAt (fun y => f (t,y)) (fderivWithin ℝ f (Ico 0 T ×ˢ Ioo (-b) b) (t,z) (0,1)) z := by
  have h := hf.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => (t,s)) (s := Ioo (-b) b) z
    (HasDerivAt.prodMk (hasDerivAt_const z t) (hasDerivAt_id z)).hasDerivWithinAt (fun x hx => ⟨ht, hx⟩)
  exact h.hasDerivAt (isOpen_Ioo.mem_nhds hz)

lemma E_a_dt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V} {T b t z : ℝ}
    (ht : t ∈ Ico 0 T) (hz : z ∈ Ioo (-b) b)
    (hf : DifferentiableWithinAt ℝ f (Ico 0 T ×ˢ Ioo (-b) b) (t,z)) :
    HasDerivWithinAt (fun s => f (s,z)) (fderivWithin ℝ f (Ico 0 T ×ˢ Ioo (-b) b) (t,z) (1,0)) (Ico 0 T) t :=
  hf.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => (s,z)) (s := Ico 0 T) t
    (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t z)).hasDerivWithinAt (fun x hx => ⟨hx, hz⟩)

lemma E_a_U (T b : ℝ) : UniqueDiffOn ℝ (Ico 0 T ×ˢ Ioo (-b) b) :=
  (uniqueDiffOn_Ico 0 T).prod (uniqueDiffOn_Ioo _ _)

lemma E_a_swap {T b : ℝ} {f H H' : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ Ioo (-b) b))
    (h1 : ∀ t ∈ Ico 0 T, ∀ z ∈ Ioo (-b) b, HasDerivWithinAt (fun s => f (s,z)) (H (t,z)) (Ico 0 T) t)
    (h2 : ∀ t ∈ Ico 0 T, ∀ z ∈ Ioo (-b) b, HasDerivAt (fun y => H (t,y)) (H' (t,z)) z)
    {t z : ℝ} (ht : t ∈ Ico 0 T) (hz : z ∈ Ioo (-b) b) :
    HasDerivWithinAt (fun s => fderivWithin ℝ f (Ico 0 T ×ˢ Ioo (-b) b) (s,z) (0,1)) (H' (t,z))
      (Ico 0 T) t := by
  have hU := E_a_U T b
  have hE : ContDiffOn ℝ ∞ (fderivWithin ℝ f (Ico 0 T ×ˢ Ioo (-b) b)) (Ico 0 T ×ˢ Ioo (-b) b) :=
    hf.fderivWithin hU (m := ∞) le_rfl
  have hEd := hE.differentiableOn (by simp) (t,z) ⟨ht,hz⟩
  have hT : 0 < T := ht.1.trans_lt ht.2
  have hb : -b < b := hz.1.trans hz.2
  have hsym := (hf (t,z) ⟨ht,hz⟩).isSymmSndFDerivWithinAt E_j_two hU (by
    rw [interior_prod_eq, interior_Ico, interior_Ioo, closure_prod_eq, closure_Ioo hT.ne, closure_Ioo hb.ne]
    exact ⟨⟨ht.1, ht.2.le⟩, ⟨hz.1.le, hz.2.le⟩⟩) ⟨ht,hz⟩ (1,0) (0,1)
  set E := fderivWithin ℝ f (Ico 0 T ×ˢ Ioo (-b) b) with hEdef
  have d1 : HasDerivWithinAt (fun s => E (s,z) (0,1))
      (fderivWithin ℝ E (Ico 0 T ×ˢ Ioo (-b) b) (t,z) (1,0) (0,1)) (Ico 0 T) t := by
    simpa using (E_a_dt ht hz hEd).clm_apply (hasDerivWithinAt_const t (Ico 0 T) ((0:ℝ),(1:ℝ)))
  have d2 : HasDerivAt (fun y => E (t,y) (1,0))
      (fderivWithin ℝ E (Ico 0 T ×ˢ Ioo (-b) b) (t,z) (0,1) (1,0)) z := by
    simpa using (E_a_dz ht hz hEd).clm_apply (hasDerivAt_const z ((1:ℝ),(0:ℝ)))
  have e : (fun y => E (t,y) (1,0)) =ᶠ[nhds z] fun y => H (t,y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    exact ((uniqueDiffOn_Ico 0 T) t ht).eq_deriv _
      (E_a_dt ht hy (hf.differentiableOn (by simp) (t,y) ⟨ht,hy⟩)) (h1 t ht y hy)
  rw [← d2.unique ((h2 t ht z hz).congr_of_eventuallyEq e), ← hsym]
  exact d1

lemma E_a_f0 {d : ℝ} (hd : 0 < d) {w : ℝ → ℝ} {z : ℝ} (hw : HasDerivAt w (w z^2/d) z) :
    HasDerivAt (fun y => E_f0 d (w y)) (E_f1 d (w z)) z ∧
    HasDerivAt (fun y => E_f1 d (w y)) (E_f2 d (w z)) z ∧
    HasDerivAt (fun y => E_f2 d (w y)) (E_f3 d (w z)) z := by
  have hd' := hd.ne'
  refine ⟨?_, ?_, ?_⟩
  · have h : HasDerivAt (fun y => E_f0 d (w y)) _ z :=
      ((hw.const_mul (3*d-d^2/2)).const_add (1-2*d+d^2/4)).sub ((hw.pow 2).const_mul (d-d^2/4))
    refine h.congr_deriv ?_
    unfold E_f1; field_simp; push_cast; ring
  · have h : HasDerivAt (fun y => E_f1 d (w y)) _ z :=
      (((hw.pow 2).const_mul (3*d-d^2/2)).sub ((hw.pow 3).const_mul (2*(d-d^2/4)))).div_const d
    refine h.congr_deriv ?_
    unfold E_f2; field_simp; push_cast; ring
  · have h : HasDerivAt (fun y => E_f2 d (w y)) _ z :=
      (((hw.pow 3).const_mul (2*(3*d-d^2/2))).sub ((hw.pow 4).const_mul (6*(d-d^2/4)))).div_const (d^2)
    refine h.congr_deriv ?_
    unfold E_f3; field_simp; push_cast; ring

set_option maxHeartbeats 1000000 in
lemma E_a_jet {d r T b : ℝ} {F : ℝ → ℝ → ℝ} (hd : 0 < d) (hF : Flow d r T b F) :
    ∃ G : ℕ → ℝ × ℝ → ℝ, E_Jet d r T b F G := by
  have h00 : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hF.hT⟩
  obtain ⟨G, hG0, hGs⟩ : ∃ G : ℕ → ℝ × ℝ → ℝ, G 0 = (fun q => F q.1 q.2) ∧
      ∀ j, G (j+1) = fun q => fderivWithin ℝ (G j) (Ico 0 T ×ˢ Ioo (-b) b) q (0,1) :=
    ⟨fun j => (fun f q => fderivWithin ℝ f (Ico 0 T ×ˢ Ioo (-b) b) q (0,1))^[j] (fun q => F q.1 q.2),
      rfl, fun j => Function.iterate_succ_apply' _ _ _⟩
  have hU := E_a_U T b
  have sm : ∀ j, ContDiffOn ℝ ∞ (G j) (Ico 0 T ×ˢ Ioo (-b) b) := by
    intro j
    induction j with
    | zero => rw [hG0]; exact hF.smooth
    | succ j ih =>
      rw [hGs]
      exact (ih.fderivWithin hU (m := ∞) le_rfl).clm_apply contDiffOn_const
  have df : ∀ j, DifferentiableOn ℝ (G j) (Ico 0 T ×ˢ Ioo (-b) b) := fun j =>
    (sm j).differentiableOn (by simp)
  have dz : ∀ j, ∀ t ∈ Ico 0 T, ∀ z ∈ Ioo (-b) b,
      HasDerivAt (fun y => G j (t,y)) (G (j+1) (t,z)) z := fun j t ht z hz => by
    rw [hGs]; exact E_a_dz ht hz (df j _ ⟨ht, hz⟩)
  have hpt : ∀ t ∈ Ioo 0 T, ∀ z ∈ Ioo (-b) b,
      HasDerivAt (fun s => G 0 (s,z)) (E_R0 r (fun j => G j (t,z)) z) t := by
    intro t ht z hz
    have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
    have e0 : ∀ y, F t y = G 0 (t,y) := fun y => by rw [hG0]
    have e1 : ∀ y ∈ Ioo (-b) b, deriv (F t) y = G 1 (t,y) := fun y hy => by
      have := (dz 0 t ht' y hy).deriv
      rw [← this]; congr 1; funext x; exact e0 x
    have e2 : deriv (deriv (F t)) z = G 2 (t,z) := by
      have : deriv (F t) =ᶠ[𝓝 z] fun y => G 1 (t,y) := by
        filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy using e1 y hy
      rw [this.deriv_eq]; exact (dz 1 t ht' z hz).deriv
    have h := hF.pde t ht z hz
    unfold rhs at h
    rw [e0, e1 z hz, e2] at h
    have e3 : (fun s => G 0 (s,z)) = fun s => F s z := by rw [hG0]
    rw [e3]; exact h
  have dt0 : ∀ t ∈ Ico 0 T, ∀ z ∈ Ioo (-b) b,
      HasDerivWithinAt (fun s => G 0 (s,z)) (E_R0 r (fun j => G j (t,z)) z) (Ico 0 T) t := by
    intro t ht z hz
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      have hEd := ((sm 0).fderivWithin hU (m := ∞) le_rfl).differentiableOn (by simp) (0,z) ⟨ht, hz⟩
      have c1 := (((E_a_dt ht hz hEd).clm_apply
        (hasDerivWithinAt_const (0:ℝ) (Ico 0 T) ((1:ℝ),(0:ℝ)))).continuousWithinAt).tendsto
      have c : ∀ j, ContinuousWithinAt (fun s => G j (s,z)) (Ico 0 T) 0 := fun j =>
        (E_a_dt ht hz (df j (0,z) ⟨ht, hz⟩)).continuousWithinAt
      have c2 : ContinuousWithinAt (fun s => E_R0 r (fun j => G j (s,z)) z) (Ico 0 T) 0 := by
        unfold E_R0
        exact ((((c 0).pow 2).const_mul 2).add ((c 0).mul (((c 2).const_mul (1-z^2)).sub
          ((c 1).const_mul (2*z))))).sub (((c 1).pow 2).const_mul (1-z^2)) |>.sub ((c 0).const_mul (2*r))
      have hmono : 𝓝[Ioo 0 T] (0:ℝ) ≤ 𝓝[Ico 0 T] 0 := nhdsWithin_mono _ Ioo_subset_Ico_self
      have : (𝓝[Ioo 0 T] (0:ℝ)).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT hF.hT]; infer_instance
      have e := tendsto_nhds_unique ((c1.mono_left hmono).congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s ∈ Ico 0 T := ⟨hs.1.le, hs.2⟩
        exact ((uniqueDiffOn_Ico 0 T) s hs').eq_deriv _ (E_a_dt hs' hz (df 0 (s,z) ⟨hs', hz⟩))
          (hpt s hs z hz).hasDerivWithinAt)) (c2.tendsto.mono_left hmono)
      rw [← e]
      exact E_a_dt ht hz (df 0 (0,z) ⟨ht, hz⟩)
    · exact (hpt t ⟨h0, ht.2⟩ z hz).hasDerivWithinAt
  have dt1 : ∀ t ∈ Ico 0 T, ∀ z ∈ Ioo (-b) b,
      HasDerivWithinAt (fun s => G 1 (s,z)) (E_R1 r (fun j => G j (t,z)) z) (Ico 0 T) t := by
    intro t ht z hz
    have := E_a_swap (f := G 0) (H := fun q => E_R0 r (fun j => G j q) q.2)
      (H' := fun q => E_R1 r (fun j => G j q) q.2) (sm 0) dt0 (fun t ht z hz => by
        have k0 := dz 0 t ht z hz
        have k1 := dz 1 t ht z hz
        have k2 := dz 2 t ht z hz
        have i := hasDerivAt_id' z
        have h : HasDerivAt (fun y => E_R0 r (fun j => G j (t,y)) y) _ z :=
          ((((k0.pow 2).const_mul 2).add (k0.mul ((((i.pow 2).const_sub 1).mul k2).sub
            ((i.const_mul 2).mul k1)))).sub (((i.pow 2).const_sub 1).mul (k1.pow 2))).sub
              (k0.const_mul (2*r))
        refine h.congr_deriv ?_
        simp only [E_R1, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply]; push_cast; ring) ht hz
    rw [hGs 0]; exact this
  have dt2 : ∀ t ∈ Ico 0 T, ∀ z ∈ Ioo (-b) b,
      HasDerivWithinAt (fun s => G 2 (s,z)) (E_R2 r (fun j => G j (t,z)) z) (Ico 0 T) t := by
    intro t ht z hz
    have := E_a_swap (f := G 1) (H := fun q => E_R1 r (fun j => G j q) q.2)
      (H' := fun q => E_R2 r (fun j => G j q) q.2) (sm 1) dt1 (fun t ht z hz => by
        have k0 := dz 0 t ht z hz
        have k1 := dz 1 t ht z hz
        have k2 := dz 2 t ht z hz
        have k3 := dz 3 t ht z hz
        have i := hasDerivAt_id' z
        have h : HasDerivAt (fun y => E_R1 r (fun j => G j (t,y)) y) _ z :=
          ((((k0.const_mul 2).mul k1).sub (((i.const_mul 4).mul k0).mul k2)).add
            (((i.pow 2).const_sub 1).mul ((k0.mul k3).sub (k1.mul k2)))).sub (k1.const_mul (2*r))
        refine h.congr_deriv ?_
        simp only [E_R2, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply]; push_cast; ring) ht hz
    rw [hGs 1]; exact this
  refine ⟨G, sm, fun t z => by rw [hG0], dz, dt0, dt1, dt2, ?_⟩
  have hu : ∀ z < 1 + d, HasDerivAt (fun y => d/(1+d-y)) ((d/(1+d-z))^2/d) z := fun z hz => by
    have hne : 1 + d - z ≠ 0 := by linarith
    refine ((hasDerivAt_const z d).div ((hasDerivAt_id' z).const_sub (1+d)) hne).congr_deriv ?_
    have := hd.ne'
    field_simp; ring
  have step : ∀ (j : ℕ) (f f' : ℝ → ℝ),
      (∀ z ∈ Ioo (-b) b, z < 1+d → G j (0,z) = f (d/(1+d-z))) →
      (∀ z < 1+d, HasDerivAt (fun y => f (d/(1+d-y))) (f' (d/(1+d-z))) z) →
      ∀ z ∈ Ioo (-b) b, z < 1+d → G (j+1) (0,z) = f' (d/(1+d-z)) := by
    intro j f f' h1 h2 z hz hz1
    refine (dz j 0 h00 z hz).unique ((h2 z hz1).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds hz, isOpen_Iio.mem_nhds hz1] with y hy hy1 using h1 y hy hy1
  have i0 : ∀ z ∈ Ioo (-b) b, z < 1+d → G 0 (0,z) = E_f0 d (d/(1+d-z)) := fun z hz _ => by
    rw [hG0]; exact hF.init z hz
  have i1 := step 0 _ (E_f1 d) i0 fun z hz => (E_a_f0 hd (w := fun y => d/(1+d-y)) (hu z hz)).1
  have i2 := step 1 _ (E_f2 d) i1 fun z hz => (E_a_f0 hd (w := fun y => d/(1+d-y)) (hu z hz)).2.1
  have i3 := step 2 _ (E_f3 d) i2 fun z hz => (E_a_f0 hd (w := fun y => d/(1+d-y)) (hu z hz)).2.2
  exact fun z hz h => ⟨i0 z hz h, i1 z hz h, i2 z hz h, i3 z hz h⟩
end

section
open Filter Topology

lemma E_k_d {d r T b : ℝ} {F : ℝ → ℝ → ℝ} {G : ℕ → ℝ × ℝ → ℝ} (hG : E_Jet d r T b F G) (r' : ℝ) {t z : ℝ}
    (ht : t ∈ Ico 0 T) (hz : z ∈ Ioo (-b) b) :
    HasDerivAt (fun y => E_R0 r' (fun j => G j (t,y)) y) (E_R1 r' (fun j => G j (t,z)) z) z ∧
    HasDerivAt (fun y => E_R1 r' (fun j => G j (t,y)) y) (E_R2 r' (fun j => G j (t,z)) z) z := by
  have k0 := hG.dz 0 t ht z hz
  have k1 := hG.dz 1 t ht z hz
  have k2 := hG.dz 2 t ht z hz
  have k3 := hG.dz 3 t ht z hz
  have i := hasDerivAt_id' z
  constructor
  · have h : HasDerivAt (fun y => E_R0 r' (fun j => G j (t,y)) y) _ z :=
      ((((k0.pow 2).const_mul 2).add (k0.mul ((((i.pow 2).const_sub 1).mul k2).sub
        ((i.const_mul 2).mul k1)))).sub (((i.pow 2).const_sub 1).mul (k1.pow 2))).sub
          (k0.const_mul (2*r'))
    refine h.congr_deriv ?_
    simp only [E_R1, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply]; push_cast; ring
  · have h : HasDerivAt (fun y => E_R1 r' (fun j => G j (t,y)) y) _ z :=
      ((((k0.const_mul 2).mul k1).sub (((i.const_mul 4).mul k0).mul k2)).add
        (((i.pow 2).const_sub 1).mul ((k0.mul k3).sub (k1.mul k2)))).sub (k1.const_mul (2*r'))
    refine h.congr_deriv ?_
    simp only [E_R2, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply]; push_cast; ring

lemma E_k_deriv {d r T b : ℝ} {F : ℝ → ℝ → ℝ} {G : ℕ → ℝ × ℝ → ℝ} (hG : E_Jet d r T b F G) {t z : ℝ}
    (ht : t ∈ Ico 0 T) (hz : z ∈ Ioo (-b) b) :
    deriv (F t) z = G 1 (t,z) ∧ deriv (deriv (F t)) z = G 2 (t,z) := by
  have e0 : F t = fun y => G 0 (t,y) := funext fun y => (hG.g0 t y).symm
  have e1 : ∀ y ∈ Ioo (-b) b, deriv (F t) y = G 1 (t,y) := fun y hy => by
    rw [e0]; exact (hG.dz 0 t ht y hy).deriv
  refine ⟨e1 z hz, ?_⟩
  have : deriv (F t) =ᶠ[𝓝 z] fun y => G 1 (t,y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy using e1 y hy
  rw [this.deriv_eq]; exact (hG.dz 1 t ht z hz).deriv

lemma E_k_one {d r T b : ℝ} {F : ℝ → ℝ → ℝ} {G : ℕ → ℝ × ℝ → ℝ} (hd : 0 < d) (hb : 1 < b)
    (hG : E_Jet d r T b F G) :
    G 0 (0,1) = 1 ∧ G 1 (0,1) = 1 ∧ G 2 (0,1) = 1/2 ∧ G 3 (0,1) = -3*((2-d)/d^2) := by
  obtain ⟨h0, h1, h2, h3⟩ := hG.init 1 ⟨by linarith, hb⟩ (by linarith)
  have hd' := hd.ne'
  have hu : d/(1+d-1) = 1 := by rw [add_sub_cancel_left]; exact div_self hd'
  rw [hu] at h0 h1 h2 h3
  refine ⟨h0.trans ?_, h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · unfold E_f0; ring
  · unfold E_f1; field_simp; ring
  · unfold E_f2; field_simp; ring
  · unfold E_f3; field_simp; ring

/-- time expansion at the pole -/
lemma E_k_g {d r T b : ℝ} {F : ℝ → ℝ → ℝ} {G : ℕ → ℝ × ℝ → ℝ} (hd : 0 < d) (hb : 1 < b) (hT : 0 < T)
    (hG : E_Jet d r T b F G) :
    Tendsto (fun t => (2*G 2 (t,1) - G 1 (t,1))/t) (𝓝[>] 0) (𝓝 (36*((2-d)/d^2))) ∧
    Tendsto (fun t => (G 0 (t,1) - G 1 (t,1))/t^2) (𝓝[>] 0) (𝓝 (36*((2-d)/d^2))) := by
  obtain ⟨v0, v1, v2, v3⟩ := E_k_one hd hb hG
  set m := (2-d)/d^2
  have h00 : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have h1 : (1:ℝ) ∈ Ioo (-b) b := ⟨by linarith, hb⟩
  have hn := Ico_mem_nhdsGE hT
  have d0 := (hG.dt0 0 h00 1 h1).mono_of_mem_nhdsWithin hn
  have d1 := (hG.dt1 0 h00 1 h1).mono_of_mem_nhdsWithin hn
  have d2 := (hG.dt2 0 h00 1 h1).mono_of_mem_nhdsWithin hn
  have e0 : E_R0 r (fun j => G j (0,1)) 1 = -2*r := by simp only [E_R0, v0, v1, v2]; ring
  have e1 : E_R1 r (fun j => G j (0,1)) 1 = -2*r := by simp only [E_R1, v0, v1, v2]; ring
  have e2 : E_R2 r (fun j => G j (0,1)) 1 = 18*m - r := by simp only [E_R2, v0, v1, v2, v3]; ring
  rw [e0] at d0
  rw [e1] at d1
  rw [e2] at d2
  have de : HasDerivWithinAt (fun t => 2*G 2 (t,1) - G 1 (t,1)) (36*m) (Ici 0) 0 :=
    ((d2.const_mul 2).sub d1).congr_deriv (by ring)
  refine ⟨E_j_slope de (by rw [v1, v2]; norm_num), ?_⟩
  have dg : HasDerivWithinAt (fun t => G 0 (t,1) - G 1 (t,1)) 0 (Ici 0) 0 :=
    (d0.sub d1).congr_deriv (by ring)
  have dp : HasDerivWithinAt (fun t => 2*G 0 (t,1)*(G 0 (t,1) - G 1 (t,1))
      - 2*r*(G 0 (t,1) - G 1 (t,1)) + 2*G 0 (t,1)*(2*G 2 (t,1) - G 1 (t,1))) (72*m) (Ici 0) 0 :=
    ((((d0.const_mul 2).mul dg).sub (dg.const_mul (2*r))).add ((d0.const_mul 2).mul de)).congr_deriv (by
      rw [v0, v1, v2]; ring)
  have lp := E_j_slope dp (by rw [v0, v1, v2]; norm_num)
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hep : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 T := Ioo_mem_nhdsGT hT
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun t => 2*G 0 (t,1)*(G 0 (t,1) - G 1 (t,1))
      - 2*r*(G 0 (t,1) - G 1 (t,1)) + 2*G 0 (t,1)*(2*G 2 (t,1) - G 1 (t,1))) (g' := fun t => 2*t)
      ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hep] with t ht
    have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
    have hm : Ico 0 T ∈ 𝓝 t := Ico_mem_nhds ht.1 ht.2
    refine (((hG.dt0 t ht' 1 h1).hasDerivAt hm).sub ((hG.dt1 t ht' 1 h1).hasDerivAt hm)).congr_deriv ?_
    simp only [E_R0, E_R1]; ring
  · filter_upwards with t
    simpa using hasDerivAt_pow 2 t
  · filter_upwards [hep] with t ht
    have := ht.1
    positivity
  · have := dg.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    simpa [v0, v1] using this
  · simpa using hid.pow 2
  · have := lp.mul_const (1/2)
    rw [show 72*m*(1/2) = 36*m by ring] at this
    refine this.congr fun t => ?_
    rw [div_mul_div_comm, mul_one, mul_comm t 2]
end

section
open Filter Topology

lemma E_k_k0 {d u z : ℝ} (hd : 0 < d) (hd1 : d < 1/100) (hu0 : 0 < u) (hu1 : u < 1) (hz : z = 1 - d*(1-u)/u) :
    0 < 2*E_f0 d u^2 + E_f0 d u*((1-z^2)*E_f2 d u - 2*z*E_f1 d u) - (1-z^2)*E_f1 d u^2 - 2*0*E_f0 d u := by
  have hd' := hd.ne'
  have hu' := hu0.ne'
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = -(d^3*(u^4-2*u^3+2*u-1) + d^2*(-6*u^4+20*u^3-6*u^2-24*u+16)
    + d*(-16*u^3+24*u^2+64*u-72) + 32*u^4-128*u^3+72*u^2+32*u+64) := ⟨_, rfl⟩
  have e : 2*E_f0 d u^2 + E_f0 d u*((1-z^2)*E_f2 d u - 2*z*E_f1 d u) - (1-z^2)*E_f1 d u^2 - 2*0*E_f0 d u
      = (1-u)^2*(16 + 32*u + 96*u^2 + d*Q)/8 := by
    rw [hz, hQ]; unfold E_f0 E_f1 E_f2; field_simp; ring
  rw [e]
  have hm : ∀ i j : ℕ, 0 ≤ d^i*u^j ∧ d^i*u^j ≤ 1 := fun i j =>
    ⟨by positivity, mul_le_one₀ (pow_le_one₀ hd.le (by linarith)) (by positivity) (pow_le_one₀ hu0.le hu1.le)⟩
  have hQ1 : -1000 ≤ Q := by
    rw [hQ]
    linarith [(hm 3 4).1, (hm 3 4).2, (hm 3 3).1, (hm 3 3).2, (hm 3 1).1, (hm 3 1).2, (hm 3 0).1, (hm 3 0).2,
      (hm 2 4).1, (hm 2 4).2, (hm 2 3).1, (hm 2 3).2, (hm 2 2).1, (hm 2 2).2, (hm 2 1).1, (hm 2 1).2,
      (hm 2 0).1, (hm 2 0).2, (hm 1 3).1, (hm 1 3).2, (hm 1 2).1, (hm 1 2).2, (hm 1 1).1, (hm 1 1).2,
      (hm 1 0).1, (hm 1 0).2, (hm 0 4).1, (hm 0 4).2, (hm 0 3).1, (hm 0 3).2, (hm 0 2).1, (hm 0 2).2,
      (hm 0 1).1, (hm 0 1).2]
  have h2 : 0 < 16 + 32*u + 96*u^2 + d*Q := by nlinarith [sq_nonneg u]
  have h3 : 0 < (1-u)^2 := pow_pos (by linarith) 2
  positivity

set_option maxHeartbeats 1000000 in
theorem E_kpos : ∃ d₀ > 0, ∀ d, 0 < d → d < d₀ → ∀ (r T b : ℝ) (F : ℝ → ℝ → ℝ), Flow d r T b F →
    ∃ δ > 0, δ ≤ T ∧ ∀ t ∈ Ico 0 δ, E_Prof b (F t) := by
  refine ⟨1/100, by norm_num, fun d hd hd1 r T b F hF => ?_⟩
  obtain ⟨G, hG⟩ := E_a_jet hd hF
  have hT := hF.hT
  have hb := hF.hb
  obtain ⟨v0, v1, v2, v3⟩ := E_k_one hd hb hG
  obtain ⟨l1, l2⟩ := E_k_g hd hb hT hG
  have hm : 0 < (2-d)/d^2 := div_pos (by linarith) (by positivity)
  have h00 : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have h1 : (1:ℝ) ∈ Ioo (-b) b := ⟨by linarith, hb⟩
  have hc : ∀ j, ContinuousOn (G j) (Ico 0 T ×ˢ Ioo (-b) b) := fun j => (hG.sm j).continuousOn
  have hs : ContinuousOn (fun q : ℝ × ℝ => q.2) (Ico 0 T ×ˢ Ioo (-b) b) := continuousOn_snd
  have hs1 : ContinuousOn (fun q : ℝ × ℝ => 1 - q.2^2) (Ico 0 T ×ˢ Ioo (-b) b) :=
    continuousOn_const.sub (hs.pow 2)
  have c0 : ContinuousOn (fun q : ℝ × ℝ => E_R0 0 (fun j => G j q) q.2) (Ico 0 T ×ˢ Ioo (-b) b) := by
    unfold E_R0
    exact (((continuousOn_const.mul ((hc 0).pow 2)).add ((hc 0).mul ((hs1.mul (hc 2)).sub
      ((continuousOn_const.mul hs).mul (hc 1))))).sub (hs1.mul ((hc 1).pow 2))).sub
        (continuousOn_const.mul (hc 0))
  have c2 : ContinuousOn (fun q : ℝ × ℝ => E_R2 0 (fun j => G j q) q.2) (Ico 0 T ×ˢ Ioo (-b) b) := by
    unfold E_R2
    exact ((((((continuousOn_const.mul ((hc 1).pow 2)).sub ((continuousOn_const.mul (hc 0)).mul (hc 2))).sub
      (((continuousOn_const.mul hs).mul (hc 1)).mul (hc 2))).sub
      (((continuousOn_const.mul hs).mul (hc 0)).mul (hc 3))).add
      (hs1.mul (((hc 0).mul (hc 4)).sub ((hc 2).pow 2))))).sub (continuousOn_const.mul (hc 2))
  -- near the pole
  have n2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,1), q ∈ Ico 0 T ×ˢ Ioo (-b) b → 0 < E_R2 0 (fun j => G j q) q.2 := by
    refine eventually_nhdsWithin_iff.1 ((c2 (0,1) ⟨h00, h1⟩).eventually_const_lt ?_)
    simp only [E_R2, v0, v1, v2, v3]
    linarith
  rw [nhds_prod_eq, eventually_prod_iff] at n2
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := n2
  obtain ⟨η, hη, hpb'⟩ := Metric.eventually_nhds_iff.1 hpb
  -- away from the pole
  have n0 : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ Icc (-1:ℝ) (1-η/2), (t,z) ∈ Ico 0 T ×ˢ Ioo (-b) b →
      0 < E_R0 0 (fun j => G j (t,z)) z := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun z hz => ?_
    have hz1 : z < 1 := by linarith [hz.2]
    have hzb : z ∈ Ioo (-b) b := ⟨by linarith [hz.1], by linarith⟩
    have := eventually_nhdsWithin_iff.1 ((c0 (0,z) ⟨h00, hzb⟩).eventually_const_lt (u := 0) (by
      obtain ⟨i0, i1, i2, -⟩ := hG.init z hzb (by linarith)
      simp only [E_R0, i0, i1, i2]
      have hp : 0 < 1 + d - z := by linarith
      refine E_k_k0 hd hd1 (by positivity) (by rw [div_lt_one hp]; linarith) ?_
      have := hd.ne'
      have := hp.ne'
      field_simp; ring))
    exact this
  have hP : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ico 0 T → ∀ z ∈ Ioo (-1:ℝ) 1, 0 < E_R0 0 (fun j => G j (t,z)) z := by
    have hm36 : 0 < 36*((2-d)/d^2) := by linarith
    filter_upwards [hpa, n0, eventually_nhdsWithin_iff.1 (l1.eventually_const_lt hm36),
      eventually_nhdsWithin_iff.1 (l2.eventually_const_lt hm36)] with t t1 t2 t3 t4 ht z hz
    have hzb : z ∈ Ioo (-b) b := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rcases le_or_gt z (1-η/2) with hz2 | hz2
    · exact t2 z ⟨hz.1.le, hz2⟩ ⟨ht, hzb⟩
    have e1 : 0 ≤ 2*G 2 (t,1) - G 1 (t,1) := by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, v1, v2]; norm_num
      · have := mul_pos (t3 h) h
        rw [div_mul_cancel₀ _ h.ne'] at this
        exact this.le
    have e2 : 0 ≤ G 0 (t,1) - G 1 (t,1) := by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, v0, v1]; norm_num
      · have h' : 0 < t^2 := pow_pos h 2
        have := mul_pos (t4 h) h'
        rw [div_mul_cancel₀ _ h'.ne'] at this
        exact this.le
    have e3 : 0 < G 0 (t,1) := by
      rw [hG.g0]; exact hF.pos t ht 1 ⟨by norm_num, le_rfl⟩
    have hsub : ∀ y ∈ Icc z 1, y ∈ Ioo (-b) b := fun y hy => ⟨by linarith [hy.1, hzb.1], by linarith [hy.2]⟩
    have m1 : StrictMonoOn (fun y => E_R1 0 (fun j => G j (t,y)) y) (Icc z 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy =>
        (E_k_d hG 0 ht (hsub y hy)).2.continuousAt.continuousWithinAt) fun y hy => ?_
      have hy' := interior_subset hy
      rw [(E_k_d hG 0 ht (hsub y hy')).2.deriv]
      refine hp t1 (hpb' ?_) ⟨ht, hsub y hy'⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy'.1, hy'.2]
    have m0 : StrictAntiOn (fun y => E_R0 0 (fun j => G j (t,y)) y) (Icc z 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun y hy =>
        (E_k_d hG 0 ht (hsub y hy)).1.continuousAt.continuousWithinAt) fun y hy => ?_
      have hy' := interior_subset hy
      rw [interior_Icc] at hy
      rw [(E_k_d hG 0 ht (hsub y hy')).1.deriv]
      have := m1 hy' (right_mem_Icc.2 hz.2.le) hy.2
      dsimp only at this
      refine this.trans_le ?_
      simp only [E_R1]
      nlinarith [mul_nonneg e3.le e1]
    have := m0 (left_mem_Icc.2 hz.2.le) (right_mem_Icc.2 hz.2.le) hz.2
    dsimp only at this
    refine lt_of_le_of_lt ?_ this
    simp only [E_R0]
    nlinarith [mul_nonneg e3.le e2]
  obtain ⟨ε, hε, hP'⟩ := Metric.eventually_nhds_iff.1 hP
  refine ⟨min ε T, lt_min hε hT, min_le_right _ _, fun t ht => ?_⟩
  have ht' : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  refine ⟨hb, ?_, hF.pos t ht', fun z hz => ?_⟩
  · exact hF.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨ht', hy⟩)
  · have hzb : z ∈ Ioo (-b) b := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have := hP' (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_le (min_le_left _ _)) ht' z hz
    obtain ⟨a1, a2⟩ := E_k_deriv hG ht' hzb
    unfold rhs
    rw [a1, a2, ← hG.g0]
    exact this
end

section
open Filter Topology

def E_PP (G : ℕ → ℝ × ℝ → ℝ) (t z : ℝ) : ℝ :=
  G 0 (t,z)^2 - z*G 0 (t,z)*G 1 (t,z) - (1-z^2)*G 1 (t,z)^2/4
def E_qq (d u : ℝ) : ℝ := u^2/d^2*((d^2*u-d^2-2*d*u+8*d-8*u-4)
  *(d^2*u^3-3*d^2*u^2+3*d^2*u-d^2-4*d*u^3+14*d*u^2-18*d*u+8*d-4))/16

lemma E_y_cos {b : ℝ} (hb : 1 < b) (s : ℝ) : Real.cos s ∈ Ioo (-b) b :=
  ⟨by linarith [Real.neg_one_le_cos s], by linarith [Real.cos_le_one s]⟩

lemma E_y_Q {d r T b : ℝ} {F : ℝ → ℝ → ℝ} {G : ℕ → ℝ × ℝ → ℝ} (hb : 1 < b)
    (hG : E_Jet d r T b F G) {t : ℝ} (ht : t ∈ Ico 0 T) (s : ℝ) :
    E_Q F (t,s) = E_PP G t (Real.cos s) / G 0 (t,Real.cos s)^5 := by
  unfold E_Q E_P E_PP
  dsimp only
  rw [(E_k_deriv hG ht (E_y_cos hb s)).1, hG.g0]

lemma E_y_qq {d w : ℝ} (hd : d ≠ 0) (hw : w ≠ 0) :
    E_f0 d (d/w)^2 - (1+d-w)*E_f0 d (d/w)*E_f1 d (d/w) - (1-(1+d-w)^2)*E_f1 d (d/w)^2/4
      = (w-d)^2 * E_qq d (d/w) := by
  unfold E_f0 E_f1 E_qq
  field_simp
  ring

lemma E_y_lim : Tendsto (fun s : ℝ => (1 - Real.cos s)/s^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hsin : Tendsto (fun s : ℝ => Real.sin s / s) (𝓝[>] 0) (𝓝 1) :=
    E_j_slope (by simpa using (Real.hasDerivAt_sin 0).hasDerivWithinAt) Real.sin_zero
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun s => Real.sin s) (g' := fun t => 2*t)
      ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards with s
    simpa using (Real.hasDerivAt_cos s).const_sub 1
  · filter_upwards with t
    simpa using hasDerivAt_pow 2 t
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have : 0 < t := ht
    positivity
  · have := ((Real.continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_sub 1
    simpa using this
  · simpa using hid.pow 2
  · have := hsin.mul_const (1/2)
    rw [one_mul] at this
    refine this.congr fun t => ?_
    rw [div_mul_div_comm, mul_one, mul_comm t 2]

lemma E_y_init {d r T b : ℝ} {F : ℝ → ℝ → ℝ} {G : ℕ → ℝ × ℝ → ℝ} (hd : 0 < d) (hb : 1 < b) (hT : 0 < T)
    (hG : E_Jet d r T b F G) :
    Tendsto (fun s => E_PP G 0 (Real.cos s) / s^4) (𝓝[>] 0) (𝓝 (3/8 * ((2 - d) / d^2))) := by
  have hcos : Tendsto (fun s => Real.cos s) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hu : Tendsto (fun s => d/(1+d-Real.cos s)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun s => 1+d-Real.cos s) (𝓝[>] 0) (𝓝 d) := by
      simpa using hcos.const_sub (1+d)
    have := (tendsto_const_nhds (x := d)).div h1 hd.ne'
    rwa [div_self hd.ne'] at this
  have hq : Tendsto (fun s => E_qq d (d/(1+d-Real.cos s))) (𝓝[>] 0) (𝓝 (E_qq d 1)) := by
    have hc : Continuous (E_qq d) := by unfold E_qq; fun_prop
    exact (hc.tendsto 1).comp hu
  have h := (E_y_lim.pow 2).mul hq
  have e : (1/2:ℝ)^2 * E_qq d 1 = 3/8 * ((2 - d) / d^2) := by
    have := hd.ne'
    unfold E_qq; field_simp; ring
  rw [e] at h
  refine h.congr fun s => ?_
  have hp : 0 < 1+d-Real.cos s := by linarith [Real.cos_le_one s]
  obtain ⟨i0, i1, -, -⟩ := hG.init (Real.cos s) (E_y_cos hb s) (by linarith)
  have k := E_y_qq hd.ne' hp.ne'
  rw [show 1+d-(1+d-Real.cos s) = Real.cos s by ring, show 1+d-Real.cos s-d = 1 - Real.cos s by ring] at k
  unfold E_PP
  rw [i0, i1, k, div_pow, div_mul_eq_mul_div, ← pow_mul]

def E_PT (r : ℝ) (G : ℕ → ℝ × ℝ → ℝ) (z : ℝ) : ℝ :=
  2*G 0 (0,z)*E_R0 r (fun j => G j (0,z)) z
    - z*(E_R0 r (fun j => G j (0,z)) z*G 1 (0,z) + G 0 (0,z)*E_R1 r (fun j => G j (0,z)) z)
    - (1-z^2)*(G 1 (0,z)*E_R1 r (fun j => G j (0,z)) z)/2

lemma E_y_PT {d r T b : ℝ} {F : ℝ → ℝ → ℝ} {G : ℕ → ℝ × ℝ → ℝ} (hd : 0 < d) (hb : 1 < b) (hT : 0 < T)
    (hG : E_Jet d r T b F G) :
    Tendsto (fun s => E_PT r G (Real.cos s) / s^2) (𝓝[>] 0) (𝓝 (9 * ((2 - d) / d^2))) := by
  obtain ⟨v0, v1, v2, v3⟩ := E_k_one hd hb hG
  set m := (2-d)/d^2
  have h00 : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have h1 : (1:ℝ) ∈ Ioo (-b) b := ⟨by linarith, hb⟩
  have hcos : Tendsto (fun s => Real.cos s) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have e0 : E_R0 r (fun j => G j (0,1)) 1 = -2*r := by simp only [E_R0, v0, v1, v2]; ring
  have e1 : E_R1 r (fun j => G j (0,1)) 1 = -2*r := by simp only [E_R1, v0, v1, v2]; ring
  have e2 : E_R2 r (fun j => G j (0,1)) 1 = 18*m - r := by simp only [E_R2, v0, v1, v2, v3]; ring
  have k0 := hG.dz 0 0 h00 1 h1
  have k1 := hG.dz 1 0 h00 1 h1
  obtain ⟨q0, q1⟩ := E_k_d hG r h00 h1
  have i := hasDerivAt_id' (1:ℝ)
  have hD : HasDerivAt (E_PT r G) (-18*m) 1 := by
    have h : HasDerivAt (E_PT r G) _ 1 :=
      (((k0.const_mul 2).mul q0).sub (i.mul ((q0.mul k1).add (k0.mul q1)))).sub
        ((((i.pow 2).const_sub 1).mul (k1.mul q1)).div_const 2)
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply, e0, e1, e2, v0, v1, v2, zero_add,
      Nat.reduceAdd]
    push_cast; ring
  have hP0 : E_PT r G 1 = 0 := by unfold E_PT; rw [e0, e1, v0, v1]; ring
  have hc' : Tendsto (fun s => Real.cos s) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hcos, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hs.2.le hs.1
    rw [Real.cos_zero] at this
    exact this.ne
  have h := ((hasDerivAt_iff_tendsto_slope.1 hD).comp hc').mul E_y_lim.neg
  rw [show -18*m*(-(1/2)) = 9*m by ring] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.1 hc').2] with s hs
  have hs' : Real.cos s - 1 ≠ 0 := sub_ne_zero.2 hs
  simp only [Function.comp_apply, slope_def_field, hP0, sub_zero]
  rw [← neg_div, neg_sub, div_mul_div_comm, mul_comm (Real.cos s - 1), mul_div_mul_right _ _ hs']

set_option maxHeartbeats 1000000 in
theorem E_asym {d r T b : ℝ} {F : ℝ → ℝ → ℝ} (hd : 0 < d) (hd1 : d < 1) (hF : Flow d r T b F) :
    ContDiffOn ℝ ∞ (E_Q F) (Ico 0 T ×ˢ univ) ∧
    Filter.Tendsto (fun t => E_Q F (t, 0) / t^2) (nhdsWithin 0 (Ioi 0)) (nhds (36 * ((2 - d) / d^2))) ∧
    Filter.Tendsto (fun s => E_Q F (0, s) / s^4) (nhdsWithin 0 (Ioi 0)) (nhds (3/8 * ((2 - d) / d^2))) ∧
    Filter.Tendsto (fun s => derivWithin (fun t => E_Q F (t, s)) (Ici 0) 0 / s^2) (nhdsWithin 0 (Ioi 0))
      (nhds (9 * ((2 - d) / d^2))) := by
  obtain ⟨G, hG⟩ := E_a_jet hd hF
  have hT := hF.hT
  have hb := hF.hb
  obtain ⟨v0, v1, v2, v3⟩ := E_k_one hd hb hG
  have h00 : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have h1 : (1:ℝ) ∈ Ioo (-b) b := ⟨by linarith, hb⟩
  have hpos : ∀ t ∈ Ico 0 T, ∀ s, 0 < G 0 (t, Real.cos s) := fun t ht s => by
    rw [hG.g0]; exact hF.pos t ht _ ⟨Real.neg_one_le_cos s, Real.cos_le_one s⟩
  have hcos : Tendsto (fun s => Real.cos s) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hG0 : Tendsto (fun s => G 0 (0, Real.cos s)) (𝓝[>] 0) (𝓝 1) := by
    have := ((hG.dz 0 0 h00 1 h1).continuousAt.tendsto).comp hcos
    rw [v0] at this; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Real.cos q.2) (Ico 0 T ×ˢ univ) :=
      (Real.contDiff_cos.comp contDiff_snd).contDiffOn
    have a : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => G j (q.1, Real.cos q.2)) (Ico 0 T ×ˢ univ) := fun j =>
      (hG.sm j).comp (contDiffOn_fst.prodMk hc) (fun q hq => ⟨hq.1, E_y_cos hb q.2⟩)
    refine ContDiffOn.congr (((((a 0).pow 2).sub ((hc.mul (a 0)).mul (a 1))).sub
      (((contDiffOn_const (c := (1:ℝ))).sub (hc.pow 2)).mul ((a 1).pow 2) |>.div_const 4)).div ((a 0).pow 5)
        (fun q hq => (pow_pos (hpos q.1 hq.1 q.2) 5).ne')) (fun q hq => ?_)
    exact E_y_Q hb hG hq.1 q.2
  · obtain ⟨-, l2⟩ := E_k_g hd hb hT hG
    have c0 : Tendsto (fun t => G 0 (t,1)) (𝓝[>] 0) (𝓝 1) := by
      have := ((hG.dt0 0 h00 1 h1).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hT)).continuousWithinAt.tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
      rwa [v0] at this
    have h := (c0.mul l2).div (c0.pow 5) (by norm_num)
    rw [one_mul, one_pow, div_one] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have := E_y_Q hb hG (t := t) ⟨ht.1.le, ht.2⟩ 0
    rw [this, Real.cos_zero]
    unfold E_PP
    simp only [Pi.div_apply]
    rw [div_right_comm, ← mul_div_assoc]
    congr 2; ring
  · have h := (E_y_init hd hb hT hG).div (hG0.pow 5) (by norm_num)
    rw [one_pow, div_one] at h
    refine h.congr fun s => ?_
    simp only [Pi.div_apply]
    rw [E_y_Q hb hG h00 s, div_right_comm]
  · have cR : Tendsto (fun s => E_R0 r (fun j => G j (0,Real.cos s)) (Real.cos s)) (𝓝[>] 0)
        (𝓝 (E_R0 r (fun j => G j (0,1)) 1)) :=
      (((E_k_d hG r h00 h1).1.continuousAt).tendsto).comp hcos
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h := ((((E_y_PT hd hb hT hG).mul (hG0.pow 5)).sub
      (((E_y_init hd hb hT hG).mul (hid.pow 2)).mul (((hG0.pow 4).const_mul 5).mul cR)))).div
        ((hG0.pow 5).pow 2) (by norm_num)
    have ev : (9 * ((2 - d) / d^2) * 1^5 - 3/8 * ((2 - d) / d^2) * 0^2
        * (5 * 1^4 * E_R0 r (fun j => G j (0,1)) 1)) / (1^5)^2 = 9 * ((2 - d) / d^2) := by ring
    rw [ev] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hz := E_y_cos hb s
    have d0 := (hG.dt0 0 h00 _ hz).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hT)
    have d1 := (hG.dt1 0 h00 _ hz).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hT)
    have hp := hpos 0 h00 s
    have dP : HasDerivWithinAt (fun t => E_PP G t (Real.cos s)) (E_PT r G (Real.cos s)) (Ici 0) 0 := by
      have h : HasDerivWithinAt (fun t => E_PP G t (Real.cos s)) _ (Ici 0) 0 :=
        (((d0.pow 2).sub ((d0.const_mul (Real.cos s)).mul d1))).sub
          (((d1.pow 2).const_mul (1-Real.cos s^2)).div_const 4)
      refine h.congr_deriv ?_
      simp only [E_PT, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply]
      push_cast; ring
    have dQ := dP.div (d0.pow 5) (pow_pos hp 5).ne'
    have dE : HasDerivWithinAt (fun t => E_Q F (t,s)) _ (Ici 0) 0 :=
      dQ.congr_of_eventuallyEq (by
        filter_upwards [Ico_mem_nhdsGE hT] with t ht using E_y_Q hb hG ht s) (E_y_Q hb hG h00 s)
    rw [dE.derivWithin (uniqueDiffWithinAt_Ici 0)]
    have hp' := hp.ne'
    simp only [Pi.div_apply, Pi.pow_apply]
    push_cast
    generalize E_PT r G (Real.cos s) = x1
    generalize E_PP G 0 (Real.cos s) = x2
    generalize E_R0 r (fun j => G j (0,Real.cos s)) (Real.cos s) = x3
    generalize G 0 (0,Real.cos s) = x4 at hp'
    first
      | (field_simp; done)
      | (field_simp; ring)
end


theorem C_fact : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp [Ambient]⟩

/-- directional derivative bookkeeping -/
def C_H (i : Fin 2) (f : Coordinates → ℝ) (f' : ℝ) (z : Coordinates) : Prop :=
  ∃ L : Coordinates →L[ℝ] ℝ, HasFDerivAt f L z ∧ L (EuclideanSpace.single i 1) = f'

theorem C_H.eq {i f f' z} (h : C_H i f f' z) : coordinateDerivative i f z = f' := by
  obtain ⟨L, h1, h2⟩ := h
  rw [coordinateDerivative, h1.fderiv, h2]

theorem C_H.of_diff {i : Fin 2} {f : Coordinates → ℝ} {z} (h : DifferentiableAt ℝ f z) :
    C_H i f (coordinateDerivative i f z) z := ⟨_, h.hasFDerivAt, rfl⟩

theorem C_H.congr {i f f' f'' z} (h : C_H i f f' z) (h' : f' = f'') : C_H i f f'' z := h' ▸ h

theorem C_H.const (i : Fin 2) (c : ℝ) (z : Coordinates) : C_H i (fun _ => c) 0 z :=
  ⟨0, hasFDerivAt_const c z, rfl⟩

theorem C_H.coord (i j : Fin 2) (z : Coordinates) :
    C_H i (fun y => y j) (if j = i then 1 else 0) z :=
  ⟨EuclideanSpace.proj j, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).hasFDerivAt,
    by simp [EuclideanSpace.single_apply]⟩

theorem C_H.add {i f f' g g' z} (hf : C_H i f f' z) (hg : C_H i g g' z) :
    C_H i (fun y => f y + g y) (f' + g') z := by
  obtain ⟨L, h1, h2⟩ := hf
  obtain ⟨M, h3, h4⟩ := hg
  exact ⟨L + M, h1.add h3, by rw [ContinuousLinearMap.add_apply, h2, h4]⟩

theorem C_H.mul {i f f' g g' z} (hf : C_H i f f' z) (hg : C_H i g g' z) :
    C_H i (fun y => f y * g y) (f' * g z + f z * g') z := by
  obtain ⟨L, h1, h2⟩ := hf
  obtain ⟨M, h3, h4⟩ := hg
  refine ⟨_, h1.mul h3, ?_⟩
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, h2, h4, smul_eq_mul]
  ring

theorem C_H.comp {i f f' z} {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f z)) (hf : C_H i f f' z) :
    C_H i (fun y => φ (f y)) (φ' * f') z := by
  obtain ⟨L, h1, h2⟩ := hf
  refine ⟨_, hφ.comp_hasFDerivAt z h1, ?_⟩
  simp only [ContinuousLinearMap.smul_apply, h2, smul_eq_mul]

theorem C_H.inv {i f f' z} (hf : C_H i f f' z) (h0 : f z ≠ 0) :
    C_H i (fun y => (f y)⁻¹) (-f' / f z ^ 2) z :=
  (C_H.comp (hasDerivAt_inv h0) hf).congr (by field_simp)

/-- Christoffel symbols of a conformal metric -/
theorem C_chr {G : Coefficients} {V : Coordinates → ℝ} {V1 : Fin 2 → Coordinates → ℝ}
    (hG : ∀ y, G y = (V y)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (h0 : ∀ y, V y ≠ 0)
    (h1 : ∀ i y, C_H i V (V1 i y) y) (y : Coordinates) (a i j : Fin 2) :
    christoffel G y a i j = ((if i = j then V1 a y else 0) - (if j = a then V1 i y else 0)
      - (if i = a then V1 j y else 0)) * (2 * V y)⁻¹ := by
  have hinv : (G y)⁻¹ = V y • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [hG y, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ (h0 y), one_smul]
  have hd : ∀ k l m : Fin 2, coordinateDerivative k (fun y => G y l m) y =
      if l = m then -(V1 k y) / V y ^ 2 else 0 := by
    intro k l m
    by_cases hlm : l = m
    · have : (fun y => G y l m) = fun y => (V y)⁻¹ := by
        funext y'; rw [hG y']; simp [hlm]
      rw [this, if_pos hlm]
      exact ((h1 k y).inv (h0 y)).eq
    · have : (fun y => G y l m) = fun _ => (0 : ℝ) := by
        funext y'; rw [hG y']; simp [hlm]
      rw [this, if_neg hlm]
      exact (C_H.const k 0 y).eq
  have h0y := h0 y
  unfold christoffel
  simp only [hd, hinv, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- curvature of a conformal metric -/
theorem C_conf {G : Coefficients} {V : Coordinates → ℝ} {V1 : Fin 2 → Coordinates → ℝ}
    {V2 : Fin 2 → ℝ} {z : Coordinates}
    (hG : ∀ y, G y = (V y)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (h0 : ∀ y, V y ≠ 0)
    (h1 : ∀ i y, C_H i V (V1 i y) y) (h2 : ∀ i, C_H i (V1 i) (V2 i) z) :
    gaussianCurvature G z =
      (V z * (V2 0 + V2 1) - (V1 0 z ^ 2 + V1 1 z ^ 2)) / (2 * V z) := by
  have h0z := h0 z
  have hc := C_chr hG h0 h1
  have hq : ∀ i, C_H i (fun y => (2 * V y)⁻¹) (-(2 * V1 i z) / (2 * V z) ^ 2) z := fun i =>
    (((C_H.const i 2 z).mul (h1 i z)).inv (mul_ne_zero two_ne_zero h0z)).congr (by ring)
  have e1 : coordinateDerivative 0 (fun y => christoffel G y 0 1 1) z =
      V2 0 * (2 * V z)⁻¹ + V1 0 z * (-(2 * V1 0 z) / (2 * V z) ^ 2) := by
    have : (fun y => christoffel G y 0 1 1) = fun y => V1 0 y * (2 * V y)⁻¹ := by
      funext y; rw [hc]; simp
    rw [this]
    exact ((h2 0).mul (hq 0)).eq
  have e2 : coordinateDerivative 1 (fun y => christoffel G y 0 0 1) z =
      (-1 : ℝ) * (V2 1 * (2 * V z)⁻¹ + V1 1 z * (-(2 * V1 1 z) / (2 * V z) ^ 2)) := by
    have : (fun y => christoffel G y 0 0 1) = fun y => (-1 : ℝ) * (V1 1 y * (2 * V y)⁻¹) := by
      funext y; rw [hc]; simp
    rw [this]
    exact (((C_H.const 1 (-1) z).mul ((h2 1).mul (hq 1))).congr (by ring)).eq
  have ecurv : curvature G z 0 0 1 1 =
      (V z * (V2 0 + V2 1) - (V1 0 z ^ 2 + V1 1 z ^ 2)) / (2 * V z ^ 2) := by
    unfold curvature
    rw [e1, e2]
    simp only [hc, Fin.sum_univ_two]
    simp
    field_simp
    ring
  have hG0 : G z 0 0 = (V z)⁻¹ := by rw [hG]; simp
  have hG1 : G z 1 0 = 0 := by rw [hG]; simp
  have hdet : (G z).det = (V z)⁻¹ ^ 2 := by
    rw [hG, Matrix.det_smul]; simp
  unfold gaussianCurvature
  rw [Fin.sum_univ_two, hG0, hG1, hdet, ecurv]
  field_simp
  ring

theorem C_alg {f f1 f2 ζ q x y s0 s1 t0 t1 : ℝ} (hf : f ≠ 0) (hq0 : q ≠ 0) (hq : q = x * x + y * y + 4)
    (hg : q ^ 2 * (s0 ^ 2 + s1 ^ 2) = 16 * (1 - ζ ^ 2)) (hL : q ^ 2 * (t0 + t1) = -32 * ζ) :
    ((q * q * (1/16) * f) * (((q + x * (2 * x)) * (1/4) * f + x * q * (1/4) * (f1 * s0)
        + (x * q * (1/4) * (f1 * s0) + q * q * (1/16) * (f2 * s0 * s0 + f1 * t0)))
      + ((q + y * (2 * y)) * (1/4) * f + y * q * (1/4) * (f1 * s1)
        + (y * q * (1/4) * (f1 * s1) + q * q * (1/16) * (f2 * s1 * s1 + f1 * t1))))
      - ((x * q * (1/4) * f + q * q * (1/16) * (f1 * s0)) ^ 2
        + (y * q * (1/4) * f + q * q * (1/16) * (f1 * s1)) ^ 2)) / (2 * (q * q * (1/16) * f)) =
    f + ((1 - ζ ^ 2) * f2 - 2 * ζ * f1) / 2 - (1 - ζ ^ 2) * f1 ^ 2 / (2 * f) := by
  have hK : (f + ((1 - ζ ^ 2) * f2 - 2 * ζ * f1) / 2 - (1 - ζ ^ 2) * f1 ^ 2 / (2 * f)) *
      (2 * (q * q * (1/16) * f)) =
      q ^ 2 / 16 * (2 * f ^ 2 + f * ((1 - ζ ^ 2) * f2 - 2 * ζ * f1) - (1 - ζ ^ 2) * f1 ^ 2) := by
    field_simp
  rw [div_eq_iff (by positivity), hK]
  linear_combination (f^2*q^2/32)*hq + (q^2*f*f2/256 - q^2*f1^2/256)*hg + (q^2*f*f1/256)*hL

theorem C_grad {a0 a1 c q p P x y : ℝ} (ha : a0 ^ 2 + a1 ^ 2 + c ^ 2 = 1) (hqp : q * p = 1)
    (hq : q = x * x + y * y + 4) (hP : P = 4 * (a0 * x + a1 * y) + (-8) * c) :
    q ^ 2 * ((4 * a0 * p + (-1) * (P * (2 * x) * (p * p))) ^ 2 +
      (4 * a1 * p + (-1) * (P * (2 * y) * (p * p))) ^ 2) = 16 * (1 - (c + P * p) ^ 2) := by
  have e : ∀ a x : ℝ, q ^ 2 * (4 * a * p + (-1) * (P * (2 * x) * (p * p))) ^ 2 =
      (4 * a - 2 * P * x * p) ^ 2 := by
    intro a x
    have : q * (4 * a * p + (-1) * (P * (2 * x) * (p * p))) = 4 * a - 2 * P * x * p := by
      linear_combination (4 * a - 2 * P * x * p) * hqp
    rw [← this]; ring
  rw [mul_add, e, e]
  linear_combination 16*ha + 4*P^2*p*hqp - (4*P^2*p^2)*hq + 4*p*P*hP

theorem C_lap {a0 a1 c q p P x y : ℝ} (hqp : q * p = 1)
    (hq : q = x * x + y * y + 4) (hP : P = 4 * (a0 * x + a1 * y) + (-8) * c) :
    q ^ 2 * ((-16 * a0 * x * p ^ 2 - 2 * P * p ^ 2 + 8 * P * x ^ 2 * p ^ 3) +
      (-16 * a1 * y * p ^ 2 - 2 * P * p ^ 2 + 8 * P * y ^ 2 * p ^ 3)) = -32 * (c + P * p) := by
  linear_combination ((q*p+1)*(-16*(a0*x+a1*y) - 4*P + 8*P*(x*x+y*y)*p) + 8*P)*hqp
    + 4*hP - 8*P*p*hq

def C_q (y : Coordinates) : ℝ := y 0 * y 0 + y 1 * y 1 + 4
def C_P (a : Fin 2 → ℝ) (c : ℝ) (y : Coordinates) : ℝ := 4 * (a 0 * y 0 + a 1 * y 1) + (-8) * c
/-- the height function in the chart -/
def C_z (a : Fin 2 → ℝ) (c : ℝ) (y : Coordinates) : ℝ := c + C_P a c y * (C_q y)⁻¹
def C_z1 (a : Fin 2 → ℝ) (c : ℝ) (i : Fin 2) (y : Coordinates) : ℝ :=
  4 * a i * (C_q y)⁻¹ + (-1) * (C_P a c y * (2 * y i) * ((C_q y)⁻¹ * (C_q y)⁻¹))

theorem C_q_pos (y : Coordinates) : 0 < C_q y := by
  unfold C_q; nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1)]

theorem C_q_H (i : Fin 2) (y : Coordinates) : C_H i C_q (2 * y i) y := by
  refine C_H.congr ((((C_H.coord i 0 y).mul (C_H.coord i 0 y)).add
    ((C_H.coord i 1 y).mul (C_H.coord i 1 y))).add (C_H.const i 4 y)) ?_
  fin_cases i <;> simp <;> ring

theorem C_P_H (a : Fin 2 → ℝ) (c : ℝ) (i : Fin 2) (y : Coordinates) : C_H i (C_P a c) (4 * a i) y := by
  refine C_H.congr (((C_H.const i 4 y).mul (((C_H.const i (a 0) y).mul (C_H.coord i 0 y)).add
    ((C_H.const i (a 1) y).mul (C_H.coord i 1 y)))).add (C_H.const i ((-8) * c) y)) ?_
  fin_cases i <;> simp

theorem C_p_H (i : Fin 2) (y : Coordinates) :
    C_H i (fun y => (C_q y)⁻¹) (-(2 * y i) * ((C_q y)⁻¹ * (C_q y)⁻¹)) y :=
  ((C_q_H i y).inv (C_q_pos y).ne').congr (by rw [div_eq_mul_inv, pow_two, mul_inv])

theorem C_z_H (a : Fin 2 → ℝ) (c : ℝ) (i : Fin 2) (y : Coordinates) :
    C_H i (C_z a c) (C_z1 a c i y) y := by
  refine C_H.congr ((C_H.const i c y).add ((C_P_H a c i y).mul (C_p_H i y))) ?_
  unfold C_z1; ring

theorem C_z1_H (a : Fin 2 → ℝ) (c : ℝ) (i : Fin 2) (y : Coordinates) :
    C_H i (C_z1 a c i) (-16 * a i * y i * (C_q y)⁻¹ ^ 2 - 2 * C_P a c y * (C_q y)⁻¹ ^ 2
      + 8 * C_P a c y * y i ^ 2 * (C_q y)⁻¹ ^ 3) y := by
  refine C_H.congr (((C_H.const i (4 * a i) y).mul (C_p_H i y)).add ((C_H.const i (-1) y).mul
    (((C_P_H a c i y).mul ((C_H.const i 2 y).mul (C_H.coord i i y))).mul
      ((C_p_H i y).mul (C_p_H i y))))) ?_
  simp only [if_true, eq_self_iff_true]
  ring

/-- Gauss curvature of the conformal metric of the flow in a chart -/
theorem C_curv {f f1 f2 : ℝ → ℝ} {a : Fin 2 → ℝ} {c : ℝ} (ha : a 0 ^ 2 + a 1 ^ 2 + c ^ 2 = 1)
    (hf : ∀ y, f (C_z a c y) ≠ 0) (h1 : ∀ y, HasDerivAt f (f1 (C_z a c y)) (C_z a c y))
    (h2 : ∀ y, HasDerivAt f1 (f2 (C_z a c y)) (C_z a c y)) {G : Coefficients}
    (hG : ∀ y, G y = (C_q y * C_q y * (1/16) * f (C_z a c y))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (z : Coordinates) :
    gaussianCurvature G z = f (C_z a c z) + ((1 - C_z a c z ^ 2) * f2 (C_z a c z)
      - 2 * C_z a c z * f1 (C_z a c z)) / 2
      - (1 - C_z a c z ^ 2) * f1 (C_z a c z) ^ 2 / (2 * f (C_z a c z)) := by
  have hq0 : ∀ y, C_q y ≠ 0 := fun y => (C_q_pos y).ne'
  rw [C_conf (V := fun y => C_q y * C_q y * (1/16) * f (C_z a c y))
    (V1 := fun i y => y i * C_q y * (1/4) * f (C_z a c y)
      + C_q y * C_q y * (1/16) * (f1 (C_z a c y) * C_z1 a c i y))
    (V2 := fun i => (C_q z + z i * (2 * z i)) * (1/4) * f (C_z a c z)
      + z i * C_q z * (1/4) * (f1 (C_z a c z) * C_z1 a c i z)
      + (z i * C_q z * (1/4) * (f1 (C_z a c z) * C_z1 a c i z)
        + C_q z * C_q z * (1/16) * (f2 (C_z a c z) * C_z1 a c i z * C_z1 a c i z
          + f1 (C_z a c z) * (-16 * a i * z i * (C_q z)⁻¹ ^ 2 - 2 * C_P a c z * (C_q z)⁻¹ ^ 2
      + 8 * C_P a c z * z i ^ 2 * (C_q z)⁻¹ ^ 3)))) hG
    (fun y => mul_ne_zero (mul_ne_zero (mul_ne_zero (hq0 y) (hq0 y)) (by norm_num)) (hf y)) ?_ ?_]
  · exact C_alg (hf z) (hq0 z) rfl
      (C_grad (x := z 0) (y := z 1) (P := C_P a c z) (a0 := a 0) (a1 := a 1) ha (mul_inv_cancel₀ (hq0 z)) rfl rfl)
      (C_lap (x := z 0) (y := z 1) (P := C_P a c z) (a0 := a 0) (a1 := a 1) (c := c) (mul_inv_cancel₀ (hq0 z)) rfl rfl)
  · intro i y
    refine C_H.congr ((((C_q_H i y).mul (C_q_H i y)).mul (C_H.const i (1/16) y)).mul
      (C_H.comp (h1 y) (C_z_H a c i y))) ?_
    beta_reduce
    ring
  · intro i
    refine C_H.congr (((((C_H.coord i i z).mul (C_q_H i z)).mul (C_H.const i (1/4) z)).mul
      (C_H.comp (h1 z) (C_z_H a c i z))).add
      ((((C_q_H i z).mul (C_q_H i z)).mul (C_H.const i (1/16) z)).mul
      ((C_H.comp (h2 z) (C_z_H a c i z)).mul (C_z1_H a c i z)))) ?_
    simp only [if_true, eq_self_iff_true]
    beta_reduce
    ring

theorem C_bdd (A : Coordinates →L[ℝ] Ambient) (hA : Function.Injective A) {c : ℝ} (hc : 0 < c) :
    Bornology.IsVonNBounded ℝ {v : Coordinates | c * @inner ℝ Ambient inferInstance (A v) (A v) < 1} := by
  rw [NormedSpace.isVonNBounded_iff]
  obtain ⟨K, hK, hK'⟩ := (A : Coordinates →ₗ[ℝ] Ambient).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr hA)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨K * (c⁻¹ + 1), fun v hv => ?_⟩
  have h1 : ‖v‖ ≤ K * ‖A v‖ := by
    have := hK'.le_mul_dist v 0
    simpa using this
  have h2 : c * ‖A v‖ ^ 2 < 1 := by
    have : c * @inner ℝ Ambient inferInstance (A v) (A v) < 1 := hv
    rwa [real_inner_self_eq_norm_sq] at this
  have h3 : ‖A v‖ ^ 2 < c⁻¹ := by
    rw [← one_div, lt_div_iff₀ hc]; linarith
  have h4 : ‖A v‖ ≤ c⁻¹ + 1 := by nlinarith [norm_nonneg (A v)]
  exact h1.trans (mul_le_mul_of_nonneg_left h4 K.2)

/-- the bilinear form c <A v, A w> -/
def C_bil (c : ℝ) (A : Coordinates →L[ℝ] Ambient) : Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ Coordinates Ambient ℝ).flip A).comp
    ((innerSL ℝ).comp ((ContinuousLinearMap.lsmul ℝ ℝ c : Ambient →L[ℝ] Ambient).comp A))

theorem C_bil_apply (c : ℝ) (A : Coordinates →L[ℝ] Ambient) (v w : Coordinates) :
    C_bil c A v w = c * @inner ℝ Ambient inferInstance (A v) (A w) := by
  simp [C_bil, real_inner_smul_left]

theorem C_comp_smooth {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {B : ℝ × V → W} (hB : ContDiff ℝ ∞ B) {c : Sphere → ℝ} {A : Sphere → V} {p : Sphere}
    (hc : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ c p) (hA : ContMDiffAt (𝓡 2) 𝓘(ℝ, V) ∞ A p) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, W) ∞ (fun x => B (c x, A x)) p :=
  ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × V)) p hB.contMDiff.contMDiffAt (hc.prodMk_space hA)

theorem C_bil_smooth {c : Sphere → ℝ} {A : Sphere → (Coordinates →L[ℝ] Ambient)} {p : Sphere}
    (hc : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ c p)
    (hA : ContMDiffAt (𝓡 2) 𝓘(ℝ, Coordinates →L[ℝ] Ambient) ∞ A p) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ) ∞ (fun x => C_bil (c x) (A x)) p := by
  have h : ContDiff ℝ ∞ (fun q : ℝ × (Coordinates →L[ℝ] Ambient) => C_bil q.1 q.2) := by
    refine contDiff_clm_apply_iff.mpr fun v => contDiff_clm_apply_iff.mpr fun w => ?_
    simp only [C_bil_apply]
    exact contDiff_fst.mul ((contDiff_snd.clm_apply contDiff_const).inner ℝ
      (contDiff_snd.clm_apply contDiff_const))
  exact C_comp_smooth h hc hA

theorem C_val_smooth : ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : Sphere → Ambient) :=
  haveI := C_fact
  contMDiff_coe_sphere

theorem C_metric (c : Sphere → ℝ) (hc : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ c) (hpos : ∀ p, 0 < c p) :
    ∃ g : SmoothMetric, ∀ (p : Sphere) (v w : TangentSpace (𝓡 2) p),
      g.inner p v w = c p * @inner ℝ Ambient inferInstance
        (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient) p v)
        (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient) p w) := by
  haveI := C_fact
  have hinj : ∀ p : Sphere, Function.Injective
      (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient) p) := fun p =>
    mfderiv_coe_sphere_injective p
  refine ⟨{ inner := fun p => C_bil (c p) (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient) p)
            symm := ?_, pos := ?_, isVonNBounded := ?_, contMDiff := ?_ }, ?_⟩
  · intro p v w
    refine (C_bil_apply _ _ _ _).trans (Eq.trans ?_ (C_bil_apply _ _ _ _).symm)
    rw [real_inner_comm]
  · intro p v hv
    refine lt_of_lt_of_eq ?_ (C_bil_apply _ _ _ _).symm
    refine mul_pos (hpos p) (real_inner_self_pos.mpr ?_)
    intro h
    exact hv (hinj p (h.trans (map_zero _).symm))
  · intro p
    have := C_bdd (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient) p) (hinj p) (hpos p)
    refine this.subset ?_
    intro v hv
    exact lt_of_eq_of_lt (C_bil_apply _ _ _ _).symm hv
  · intro p
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hA := ContMDiffAt.mfderiv_const (m := ∞) (C_val_smooth p) (le_of_eq rfl)
    refine (C_bil_smooth (hc p) hA).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt Coordinates (TangentSpace (𝓡 2)) p).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt Coordinates (TangentSpace (𝓡 2)) p)] with x hx
    ext v w
    have hA' : ∀ v : Coordinates, inTangentCoordinates (𝓡 2) (𝓡 3) id (Subtype.val : Sphere → Ambient)
        (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient)) p x v =
        mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient) x
          ((trivializationAt Coordinates (TangentSpace (𝓡 2)) p).symm x v) := by
      intro v
      have e1 := Bundle.Trivialization.symmL_apply (R := ℝ)
        (trivializationAt Coordinates (TangentSpace (𝓡 2)) p) hx v
      have e2 := TangentBundle.continuousLinearMapAt_model_space (𝕜 := ℝ) p.1 x.1
      refine Eq.trans (b := (trivializationAt Ambient (TangentSpace 𝓘(ℝ, Ambient)) p.1).continuousLinearMapAt ℝ x.1
        (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient) x
          ((trivializationAt Coordinates (TangentSpace (𝓡 2)) p).symmL ℝ x v))) rfl ?_
      rw [e2, e1]
      rfl
    have ht : ∀ y : ℝ, (trivializationAt ℝ (Bundle.Trivial Sphere ℝ) p).linearMapAt ℝ x y = y := by
      intro y; simp
    refine Eq.trans ?_ (C_bil_apply _ _ _ _).symm
    rw [hA', hA']
    refine (inCoordinates_apply_eq₂ hx hx (Set.mem_univ _)).trans ?_
    exact (ht _).trans (C_bil_apply _ _ _ _)
  · intro p v w
    exact C_bil_apply _ _ _ _

/-- the chart inverse of the sphere is explicit -/
theorem C_param (p : Sphere) : ∃ (L : Coordinates →ₗᵢ[ℝ] Ambient) (v : Ambient), ‖v‖ = 1 ∧
    (∀ z, @inner ℝ Ambient inferInstance (L z) v = 0) ∧
    ∀ z, (((chartAt Coordinates p).symm z : Sphere) : Ambient) =
      (‖z‖ ^ 2 + 4)⁻¹ • ((4:ℝ) • L z + (‖z‖ ^ 2 - 4) • v) := by
  haveI := C_fact
  refine ⟨((ℝ ∙ ((-p : Sphere) : Ambient))ᗮ).subtypeₗᵢ.comp
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
      (ne_zero_of_mem_unit_sphere (-p))).repr.symm.toLinearIsometry,
    ((-p : Sphere) : Ambient), norm_eq_of_mem_sphere (-p), ?_, ?_⟩
  · intro z
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
        (ne_zero_of_mem_unit_sphere (-p))).repr.symm z).2
  · intro z
    have h := stereographic'_symm_apply (n := 2) (-p) z
    have hn : ‖(((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
        (ne_zero_of_mem_unit_sphere (-p))).repr.symm z : (ℝ ∙ ((-p : Sphere) : Ambient))ᗮ) : Ambient)‖
        = ‖z‖ := by
      exact (Submodule.coe_norm _).symm.trans (LinearIsometryEquiv.norm_map _ _)
    refine Eq.trans h ?_
    simp only [hn]
    refine Eq.trans ?_ (smul_add _ _ _).symm
    rfl

theorem C_X_deriv (L : Coordinates →ₗᵢ[ℝ] Ambient) (v : Ambient) (z : Coordinates) :
    ∃ D : Coordinates →L[ℝ] Ambient,
      HasFDerivAt (fun y : Coordinates => (‖y‖ ^ 2 + 4)⁻¹ • ((4:ℝ) • L y + (‖y‖ ^ 2 - 4) • v)) D z ∧
      ∀ w, D w = (-(2 * @inner ℝ Coordinates inferInstance z w) * ((‖z‖ ^ 2 + 4)⁻¹ ^ 2)) •
          ((4:ℝ) • L z + (‖z‖ ^ 2 - 4) • v)
        + (‖z‖ ^ 2 + 4)⁻¹ • ((4:ℝ) • L w + (2 * @inner ℝ Coordinates inferInstance z w) • v) := by
  have h0 : ‖z‖ ^ 2 + 4 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun y : Coordinates => ‖y‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Coordinates => (‖y‖ ^ 2 + 4)⁻¹)
      ((-((‖z‖ ^ 2 + 4)⁻¹ ^ 2)) • (2 • innerSL ℝ z)) z := by
    have := (hasDerivAt_inv h0).comp_hasFDerivAt z (h1.add_const 4)
    rw [← inv_pow] at this
    exact this
  have h3 : HasFDerivAt (fun y : Coordinates => (4:ℝ) • L y + (‖y‖ ^ 2 - 4) • v)
      ((4:ℝ) • L.toContinuousLinearMap + (2 • innerSL ℝ z).smulRight v) z :=
    ((L.toContinuousLinearMap.hasFDerivAt (x := z)).const_smul (4:ℝ)).add
      ((h1.sub_const 4).smul_const v)
  refine ⟨_, h2.smul h3, fun w => ?_⟩
  have e2 : (2 • innerSL ℝ z) w = 2 * @inner ℝ Coordinates inferInstance z w := by
    simp
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, e2, LinearIsometry.coe_toContinuousLinearMap, smul_eq_mul]
  module

theorem C_push (p : Sphere) (z w : Coordinates) (L : Coordinates →ₗᵢ[ℝ] Ambient) (v : Ambient)
    (hX : ∀ z, (((chartAt Coordinates p).symm z : Sphere) : Ambient) =
      (‖z‖ ^ 2 + 4)⁻¹ • ((4:ℝ) • L z + (‖z‖ ^ 2 - 4) • v))
    (D : Coordinates →L[ℝ] Ambient)
    (hD : HasFDerivAt (fun y : Coordinates => (‖y‖ ^ 2 + 4)⁻¹ • ((4:ℝ) • L y + (‖y‖ ^ 2 - 4) • v)) D z) :
    mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient) ((chartAt Coordinates p).symm z)
      (mfderiv (𝓡 2) (𝓡 2) (chartAt Coordinates p).symm z w) = D w := by
  haveI := C_fact
  have htar : (chartAt Coordinates p).target = univ := stereographic'_target (n := 2) (-p)
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (chartAt Coordinates p).symm z :=
    ((contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := p)).contMDiffAt
      (by rw [htar]; exact Filter.univ_mem)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient)
      ((chartAt Coordinates p).symm z) :=
    ((contMDiff_coe_sphere (E := Ambient) (n := 2) (m := ∞)) _).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp z h2 h1
  have h4 : (Subtype.val : Sphere → Ambient) ∘ (chartAt Coordinates p).symm =
      fun y : Coordinates => (‖y‖ ^ 2 + 4)⁻¹ • ((4:ℝ) • L y + (‖y‖ ^ 2 - 4) • v) := funext hX
  rw [h4, mfderiv_eq_fderiv, hD.fderiv] at h3
  exact (congrArg (fun T : Coordinates →L[ℝ] Ambient => T w) h3).symm

theorem C_inner (L : Coordinates →ₗᵢ[ℝ] Ambient) (v : Ambient) (hv : ‖v‖ = 1)
    (hL : ∀ z, @inner ℝ Ambient inferInstance (L z) v = 0) (z w w' : Coordinates) (D : Coordinates → Ambient)
    (hD : ∀ w, D w = (-(2 * @inner ℝ Coordinates inferInstance z w) * ((‖z‖ ^ 2 + 4)⁻¹ ^ 2)) •
          ((4:ℝ) • L z + (‖z‖ ^ 2 - 4) • v)
        + (‖z‖ ^ 2 + 4)⁻¹ • ((4:ℝ) • L w + (2 * @inner ℝ Coordinates inferInstance z w) • v)) :
    @inner ℝ Ambient inferInstance (D w) (D w') =
      16 / (‖z‖ ^ 2 + 4) ^ 2 * @inner ℝ Coordinates inferInstance w w' := by
  have h0 : ‖z‖ ^ 2 + 4 ≠ 0 := by positivity
  have hL' : ∀ z, @inner ℝ Ambient inferInstance v (L z) = 0 := fun z => by
    rw [real_inner_comm]; exact hL z
  have hvv : @inner ℝ Ambient inferInstance v v = 1 := by
    rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hzz : @inner ℝ Coordinates inferInstance z z = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
  rw [hD, hD]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    LinearIsometry.inner_map_map, hL, hL', hvv, hzz, real_inner_comm z w]
  generalize @inner ℝ Coordinates inferInstance z w = α
  generalize @inner ℝ Coordinates inferInstance z w' = β
  generalize @inner ℝ Coordinates inferInstance w w' = γ
  field_simp
  ring

theorem C_rnd (p : Sphere) (z w w' : Coordinates) :
    rnd ((chartAt Coordinates p).symm z) (mfderiv (𝓡 2) (𝓡 2) (chartAt Coordinates p).symm z w)
      (mfderiv (𝓡 2) (𝓡 2) (chartAt Coordinates p).symm z w') =
      16 / (‖z‖ ^ 2 + 4) ^ 2 * @inner ℝ Coordinates inferInstance w w' := by
  obtain ⟨L, v, hv, hL, hX⟩ := C_param p
  obtain ⟨D, hD, hD'⟩ := C_X_deriv L v z
  unfold rnd
  rw [C_push p z w L v hX D hD, C_push p z w' L v hX D hD]
  exact C_inner L v hv hL z w w' D hD'

theorem C_coef (L : Coordinates →ₗᵢ[ℝ] Ambient) (v : Ambient) (hv : ‖v‖ = 1)
    (hL : ∀ z, @inner ℝ Ambient inferInstance (L z) v = 0) :
    (L (EuclideanSpace.single 0 1) 2) ^ 2 + (L (EuclideanSpace.single 1 1) 2) ^ 2 + (v 2) ^ 2 = 1 := by
  have hL' : ∀ z, @inner ℝ Ambient inferInstance v (L z) = 0 := fun z => by
    rw [real_inner_comm]; exact hL z
  have hvv : @inner ℝ Ambient inferInstance v v = 1 := by
    rw [real_inner_self_eq_norm_sq, hv]; norm_num
  let u : Fin 3 → Ambient := ![L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1), v]
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => u j i
  have hM : M.transpose * M = 1 := by
    ext j k
    have h1 : (M.transpose * M) j k = @inner ℝ Ambient inferInstance (u j) (u k) := by
      rw [Matrix.mul_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      show (u j) i * (u k) i = @inner ℝ ℝ _ ((u j) i) ((u k) i)
      simp [mul_comm]
    rw [h1]
    fin_cases j <;> fin_cases k <;>
      simp [u, hL, hL', hv, hvv, Matrix.one_apply, LinearIsometry.inner_map_map, EuclideanSpace.inner_single_left]
  have h3 : M * M.transpose = 1 := mul_eq_one_comm.mp hM
  have h2 := congrFun (congrFun h3 2) 2
  rw [Matrix.mul_apply, Fin.sum_univ_three] at h2
  simp only [Matrix.transpose_apply] at h2
  simp [M, u] at h2
  linarith [h2]

theorem C_height (p : Sphere) : ∃ (a : Fin 2 → ℝ) (c : ℝ), a 0 ^ 2 + a 1 ^ 2 + c ^ 2 = 1 ∧
    ∀ z : Coordinates, ((chartAt Coordinates p).symm z).1 2 =
      c + (4 * (a 0 * z 0 + a 1 * z 1) + (-8) * c) * (z 0 * z 0 + z 1 * z 1 + 4)⁻¹ := by
  obtain ⟨L, v, hv, hL, hX⟩ := C_param p
  refine ⟨fun i => L (EuclideanSpace.single i 1) 2, v 2, C_coef L v hv hL, fun z => ?_⟩
  have hz : z = z 0 • EuclideanSpace.single 0 (1:ℝ) + z 1 • EuclideanSpace.single 1 (1:ℝ) := by
    ext i
    fin_cases i <;> simp
  have hLz : L z 2 = z 0 * L (EuclideanSpace.single 0 1) 2 + z 1 * L (EuclideanSpace.single 1 1) 2 := by
    conv_lhs => rw [hz, map_add, map_smul, map_smul]
    simp
  have hn : ‖z‖ ^ 2 = z 0 * z 0 + z 1 * z 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring
  have h0 : z 0 * z 0 + z 1 * z 1 + 4 ≠ 0 := by nlinarith [mul_self_nonneg (z 0), mul_self_nonneg (z 1)]
  rw [hX z]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hLz, hn]
  field_simp
  ring


theorem C_hz (p : Sphere) : p.1 2 ∈ Icc (-1:ℝ) 1 := by
  have h1 : ‖p.1‖ = 1 := by simpa using p.2
  have h2 := PiLp.norm_apply_le p.1 2
  rw [h1, Real.norm_eq_abs, abs_le] at h2
  exact h2

/-- a slice of the flow is smooth in the height -/
theorem C_slice {d r T b : ℝ} {F : ℝ → ℝ → ℝ} (h : Flow d r T b F) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiffOn ℝ ∞ (F t) (Ioo (-b) b) := by
  show ContDiffOn ℝ ∞ ((fun q : ℝ × ℝ => F q.1 q.2) ∘ (fun x : ℝ => (t, x))) _
  exact h.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨ht, hz⟩)

theorem C_d1 {b : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo (-b) b)) {x : ℝ} (hx : x ∈ Ioo (-b) b) :
    HasDerivAt f (deriv f x) x :=
  ((hf.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt

theorem C_d2 {b : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo (-b) b)) {x : ℝ} (hx : x ∈ Ioo (-b) b) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  C_d1 (((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hf).2) hx

/-- one metric of the flow -/
theorem C_slice_metric {d r T b : ℝ} {F : ℝ → ℝ → ℝ} (h : Flow d r T b F) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ g : SmoothMetric, ∀ (p : Sphere) (v w : TangentSpace (𝓡 2) p),
      g.inner p v w = (F t (p.1 2))⁻¹ * rnd p v w := by
  have hb := h.hb
  have hI : ∀ p : Sphere, p.1 2 ∈ Ioo (-b) b := fun p =>
    ⟨by linarith [(C_hz p).1], by linarith [(C_hz p).2]⟩
  refine C_metric (fun p => (F t (p.1 2))⁻¹) ?_ (fun p => inv_pos.mpr (h.pos t ht _ (C_hz p)))
  intro p
  have h1 : ContDiffAt ℝ ∞ (fun x : Ambient => (F t (x 2))⁻¹) p.1 := by
    refine ContDiffAt.fun_inv ?_ (h.pos t ht _ (C_hz p)).ne'
    exact ((C_slice h ht).contDiffAt (isOpen_Ioo.mem_nhds (hI p))).comp p.1
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.contDiffAt
  exact h1.contMDiffAt.comp p (C_val_smooth p)

theorem ricci_of_flow {d r T b : ℝ} {F : ℝ → ℝ → ℝ} (h : Flow d r T b F) :
    ∃ g : ℝ → SmoothMetric,
      (∀ t ∈ Ico 0 T, ∀ (p : Sphere) (v w : TangentSpace (𝓡 2) p),
        (g t).inner p v w = (F t (p.1 2))⁻¹ * rnd p v w) ∧
      ∀ A₀ : ℝ, 4 * Real.pi / A₀ = r → IsNormalizedRicciFlow T A₀ g := by
  have hb := h.hb
  have hT := h.hT
  have hex : ∀ t : ℝ, ∃ g : SmoothMetric, t ∈ Ico 0 T → ∀ (p : Sphere) (v w : TangentSpace (𝓡 2) p),
      g.inner p v w = (F t (p.1 2))⁻¹ * rnd p v w := by
    intro t
    by_cases ht : t ∈ Ico 0 T
    · obtain ⟨g, hg⟩ := C_slice_metric h ht
      exact ⟨g, fun _ => hg⟩
    · obtain ⟨g, hg⟩ := C_slice_metric h (left_mem_Ico.mpr hT)
      exact ⟨g, fun h => absurd h ht⟩
  choose g hg using hex
  refine ⟨g, fun t ht => hg t ht, fun A₀ hA => ?_⟩
  -- the metric in a chart
  have key : ∀ p : Sphere, ∃ (a : Fin 2 → ℝ) (c : ℝ), a 0 ^ 2 + a 1 ^ 2 + c ^ 2 = 1 ∧
      (∀ z, C_z a c z ∈ Icc (-1:ℝ) 1) ∧
      ∀ t ∈ Ico 0 T, ∀ z, chartMetric (g t) p z =
        (C_q z * C_q z * (1/16) * F t (C_z a c z))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro p
    obtain ⟨a, c, hac, hzz⟩ := C_height p
    have hzz' : ∀ z, ((chartAt Coordinates p).symm z).1 2 = C_z a c z := hzz
    refine ⟨a, c, hac, fun z => hzz' z ▸ C_hz _, fun t ht z => ?_⟩
    have hn : ‖z‖ ^ 2 + 4 = C_q z := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, C_q]; ring
    ext i j
    have e1 : chartMetric (g t) p z i j = (F t (((chartAt Coordinates p).symm z).1 2))⁻¹ *
        (16 / (‖z‖ ^ 2 + 4) ^ 2 * @inner ℝ Coordinates inferInstance
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
      (hg t ht _ _ _).trans (congrArg _ (C_rnd p z _ _))
    rw [e1, hzz', hn, EuclideanSpace.inner_single_left]
    have hq := (C_q_pos z).ne'
    simp only [Matrix.smul_apply, Matrix.one_apply, EuclideanSpace.single_apply, smul_eq_mul, map_one,
      one_mul, mul_inv]
    split_ifs
    · field_simp
    · simp
  refine ⟨fun p i j => ?_, fun t ht p z _ i j => ?_⟩
  · obtain ⟨a, c, hac, hI, hm⟩ := key p
    have hc2 : ∀ j : Fin 2, ContDiff ℝ ∞ (fun tz : ℝ × Coordinates => tz.2 j) := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).contDiff.comp contDiff_snd
    have hq : ContDiff ℝ ∞ (fun tz : ℝ × Coordinates => C_q tz.2) := by
      unfold C_q
      exact (((hc2 0).mul (hc2 0)).add ((hc2 1).mul (hc2 1))).add contDiff_const
    have hz : ContDiff ℝ ∞ (fun tz : ℝ × Coordinates => C_z a c tz.2) := by
      unfold C_z C_P
      exact contDiff_const.add (((contDiff_const.mul ((contDiff_const.mul (hc2 0)).add
        (contDiff_const.mul (hc2 1)))).add contDiff_const).mul
        (hq.fun_inv fun tz => (C_q_pos tz.2).ne'))
    have hF : ContDiffOn ℝ ∞ (fun tz : ℝ × Coordinates => F tz.1 (C_z a c tz.2))
        (Ico 0 T ×ˢ (chartAt Coordinates p).target) :=
      h.smooth.comp (contDiff_fst.prodMk hz).contDiffOn (fun tz htz =>
        ⟨htz.1, by linarith [(hI tz.2).1], by linarith [(hI tz.2).2]⟩)
    have hV : ContDiffOn ℝ ∞ (fun tz : ℝ × Coordinates =>
        (C_q tz.2 * C_q tz.2 * (1/16) * F tz.1 (C_z a c tz.2))⁻¹ *
          (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) (Ico 0 T ×ˢ (chartAt Coordinates p).target) := by
      refine (ContDiffOn.fun_inv ((((hq.mul hq).mul contDiff_const).contDiffOn).mul hF) ?_).mul
        contDiffOn_const
      intro tz htz
      have h1 := C_q_pos tz.2
      have h2 := h.pos tz.1 htz.1 _ (hI tz.2)
      positivity
    refine hV.congr fun tz htz => ?_
    exact congrFun (congrFun (hm tz.1 htz.1 tz.2) i) j
  · obtain ⟨a, c, hac, hI, hm⟩ := key p
    have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
    have hIo : ∀ y, C_z a c y ∈ Ioo (-b) b := fun y =>
      ⟨by linarith [(hI y).1], by linarith [(hI y).2]⟩
    have hK := C_curv (f := F t) (f1 := deriv (F t)) (f2 := deriv (deriv (F t))) hac
      (fun y => (h.pos t ht' _ (hI y)).ne') (fun y => C_d1 (C_slice h ht') (hIo y))
      (fun y => C_d2 (C_slice h ht') (hIo y)) (hm t ht') z
    have hev : (fun s => chartMetric (g s) p z i j) =ᶠ[nhds t]
        fun s => (C_q z * C_q z * (1/16) * F s (C_z a c z))⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact congrFun (congrFun (hm s ⟨hs.1.le, hs.2⟩ z) i) j
    have hF0 := (h.pos t ht' _ (hI z)).ne'
    have hq0 := (C_q_pos z).ne'
    have hd := (((h.pde t ht _ (hIo z)).const_mul (C_q z * C_q z * (1/16))).fun_inv
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 hq0) (by norm_num)) hF0)).mul_const
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    rw [hev.deriv_eq]
    refine hd.deriv.trans ?_
    rw [hK, hm t ht' z, hA, rhs, Matrix.smul_apply, smul_eq_mul]
    generalize (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = δ
    field_simp
    ring

theorem Ext_ip (a b : Ambient) : E_ip a b = @inner ℝ Ambient inferInstance a b := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [E_ip, mul_comm]

theorem Ext_unit {v : Ambient} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Ambient) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

open Classical in
/-- radial projection to the sphere, with a junk value at the origin -/
def Ext_proj (v : Ambient) : Sphere :=
  if h : v ≠ 0 then ⟨‖v‖⁻¹ • v, Ext_unit h⟩ else ⟨EuclideanSpace.single 0 1, by simp⟩

theorem Ext_proj_val {v : Ambient} (hv : v ≠ 0) : (Ext_proj v).1 = ‖v‖⁻¹ • v := by
  rw [Ext_proj, dif_pos hv]

theorem Ext_proj_self (p : Sphere) : Ext_proj p.1 = p := by
  have h : ‖p.1‖ = 1 := by simpa using p.2
  have h0 : p.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  apply Subtype.ext
  rw [Ext_proj_val h0, h, inv_one, one_smul]

theorem Ext_proj_hom {v : Ambient} (hv : v ≠ 0) {c : ℝ} (hc : 0 < c) : Ext_proj (c • v) = Ext_proj v := by
  apply Subtype.ext
  rw [Ext_proj_val hv, Ext_proj_val (smul_ne_zero hc.ne' hv), norm_smul, smul_smul, Real.norm_eq_abs,
    abs_of_pos hc]
  congr 1
  field_simp

theorem Ext_nsmooth {v : Ambient} (hv : v ≠ 0) : ContDiffAt ℝ ∞ (fun v : Ambient => ‖v‖⁻¹ • v) v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

theorem Ext_proj_smooth {v : Ambient} (hv : v ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Ambient) (𝓡 2) ∞ Ext_proj v := by
  have : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp [Ambient]⟩
  let U : TopologicalSpace.Opens Ambient := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hU : ∀ x : U, (x : Ambient) ≠ 0 := fun x => x.2
  have h1 : ContMDiff 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) ∞ (fun x : U => ‖(x : Ambient)‖⁻¹ • (x : Ambient)) := by
    intro x
    exact (contMDiffAt_subtype_iff (f := fun v : Ambient => ‖v‖⁻¹ • v)).mpr (Ext_nsmooth (hU x)).contMDiffAt
  have h2 := h1.codRestrict_sphere (n := 2) (fun x => Ext_unit (hU x))
  refine (contMDiffAt_subtype_iff (U := U) (f := Ext_proj) (x := ⟨v, hv⟩)).mp ?_
  refine (h2 ⟨v, hv⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  exact Subtype.ext (Ext_proj_val (hU x))

theorem Ext_dn {p v : Ambient} (hp : ‖p‖ = 1) (hv : E_ip p v = 0) :
    fderiv ℝ (fun v : Ambient => ‖v‖⁻¹ • v) p v = v := by
  have h0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  have h1 : HasFDerivAt (fun x : Ambient => ‖x‖) (fderiv ℝ (fun x : Ambient => ‖x‖) p) p :=
    ((contDiffAt_norm ℝ h0 (n := 1)).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.mul h1
  have h3 : HasFDerivAt (fun x : Ambient => ‖x‖ * ‖x‖) (2 • innerSL ℝ p) p := by
    have := (hasStrictFDerivAt_norm_sq p).hasFDerivAt
    simpa only [pow_two] using this
  have h4 := congrArg (fun L : Ambient →L[ℝ] ℝ => L v) (h2.unique h3)
  have h5 : (2 • innerSL ℝ p) v = 0 := by
    rw [Ext_ip] at hv
    simp [hv]
  have h6 : fderiv ℝ (fun x : Ambient => ‖x‖) p v = 0 := by
    simp only [h5, hp, one_smul] at h4
    have h7 : fderiv ℝ (fun x : Ambient => ‖x‖) p v + fderiv ℝ (fun x : Ambient => ‖x‖) p v = 0 := h4
    linarith
  have h8 := ((hasDerivAt_inv (norm_ne_zero_iff.mpr h0)).comp_hasFDerivAt p h1).smul (hasFDerivAt_id p)
  have h9 := h8.fderiv
  refine (congrArg (fun L : Ambient →L[ℝ] Ambient => L v) h9).trans ?_
  simp [h6, hp]

theorem Ext_dproj (P : Sphere) {v : Ambient} (hv : E_ip P.1 v = 0) :
    mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient) P (mfderiv 𝓘(ℝ, Ambient) (𝓡 2) Ext_proj P.1 v) = v := by
  have : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp [Ambient]⟩
  have hp : ‖P.1‖ = 1 := by simpa using P.2
  have h0 : P.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  have h1 : MDifferentiableAt 𝓘(ℝ, Ambient) (𝓡 2) Ext_proj P.1 := (Ext_proj_smooth h0).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient) (Ext_proj P.1) :=
    ((contMDiff_coe_sphere (E := Ambient) (n := 2) (m := ∞)) _).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp P.1 h2 h1
  have h4 : (Subtype.val : Sphere → Ambient) ∘ Ext_proj =ᶠ[nhds P.1] fun v : Ambient => ‖v‖⁻¹ • v := by
    filter_upwards [isOpen_ne.mem_nhds h0] with x hx
    exact Ext_proj_val hx
  rw [h4.mfderiv_eq, mfderiv_eq_fderiv, Ext_proj_self] at h3
  exact (congrArg (fun L : Ambient →L[ℝ] Ambient => L v) h3).symm.trans (Ext_dn hp hv)

theorem E_ext {ε : ℝ} (hε : 0 < ε) (φ : ℝ × Sphere → Ambient)
    (hφ : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 3) ∞ φ (Ico 0 ε ×ˢ univ)) :
    ∃ Φ : ℝ × Ambient → Ambient, ContDiffOn ℝ ∞ Φ (Ico 0 ε ×ˢ {0}ᶜ) ∧
      ∀ t ∈ Ico 0 ε, ∀ f : ℝ → ℝ, (∀ (p : Sphere) (v w : TangentSpace (𝓡 2) p),
        (f (p.1 2))⁻¹ * rnd p v w =
          @inner ℝ Ambient inferInstance (mfderiv (𝓡 2) (𝓡 3) (fun x => φ (t, x)) p v)
            (mfderiv (𝓡 2) (𝓡 3) (fun x => φ (t, x)) p w)) → E_Iso f (fun v => Φ (t, v)) := by
  have hs : ContDiffOn ℝ ∞ (fun q : ℝ × Ambient => φ (q.1, Ext_proj q.2)) (Ico 0 ε ×ˢ {0}ᶜ) := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × Ambient) ((𝓘(ℝ, ℝ)).prod (𝓡 2)) ∞
        (fun q : ℝ × Ambient => (q.1, Ext_proj q.2)) (Ico 0 ε ×ˢ {0}ᶜ) := by
      intro q hq
      refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk contDiff_fst.contMDiff.contMDiffAt ?_)
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, Ambient)) q (Ext_proj_smooth hq.2) contDiff_snd.contMDiff.contMDiffAt
    exact hφ.comp h1 (fun q hq => ⟨hq.1, mem_univ _⟩)
  refine ⟨fun q => φ (q.1, Ext_proj q.2), hs, fun t ht f hf => ⟨?_, ?_, ?_⟩⟩
  · exact hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun v hv => ⟨ht, hv⟩)
  · intro v hv c hc
    show φ (t, Ext_proj (c • v)) = φ (t, Ext_proj v)
    rw [Ext_proj_hom hv hc]
  · intro p hp v w hv hw
    let P : Sphere := ⟨p, by simpa using hp⟩
    have h0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
    have hPP : Ext_proj p = P := Ext_proj_self P
    have h1 : MDifferentiableAt 𝓘(ℝ, Ambient) (𝓡 2) Ext_proj p := (Ext_proj_smooth h0).mdifferentiableAt (by simp)
    have hsl : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun x : Sphere => φ (t, x)) := by
      rw [← contMDiffOn_univ]
      exact hφ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun x hx => ⟨ht, hx⟩)
    have h2 : MDifferentiableAt (𝓡 2) (𝓡 3) (fun x : Sphere => φ (t, x)) (Ext_proj p) :=
      (hsl _).mdifferentiableAt (by simp)
    have h3 := mfderiv_comp p h2 h1
    rw [mfderiv_eq_fderiv, hPP] at h3
    have h4 : ∀ v, fderiv ℝ (fun v => φ (t, Ext_proj v)) p v =
        mfderiv (𝓡 2) (𝓡 3) (fun x : Sphere => φ (t, x)) P (mfderiv 𝓘(ℝ, Ambient) (𝓡 2) Ext_proj p v) :=
      fun v => congrArg (fun L : Ambient →L[ℝ] Ambient => L v) h3
    have h5 := hf P (mfderiv 𝓘(ℝ, Ambient) (𝓡 2) Ext_proj p v) (mfderiv 𝓘(ℝ, Ambient) (𝓡 2) Ext_proj p w)
    refine (congrArg₂ E_ip (h4 v) (h4 w)).trans ((Ext_ip _ _).trans (h5.symm.trans ?_))
    rw [Ext_ip v w]
    exact congrArg (fun r => (f (p 2))⁻¹ * r) (congrArg₂ (fun a b : Ambient => @inner ℝ Ambient inferInstance a b)
      (Ext_dproj P hv) (Ext_dproj P hw))

theorem D_imm {e : Sphere → Ambient} (he : ContMDiff (𝓡 2) (𝓡 3) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 2) (𝓡 3) e p)) : IsImmersion (𝓡 2) (𝓡 3) ∞ e := by
  have : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp [Ambient]⟩
  refine IsImmersionOfComplement.isImmersion (F := ℝ) (fun x => ?_)
  have htar : (chartAt Coordinates x).target = univ := stereographic'_target (n := 2) (-x)
  have hsym : ContMDiff (𝓡 2) (𝓡 2) ∞ (chartAt Coordinates x).symm := by
    have := contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := x)
    rwa [htar, contMDiffOn_univ] at this
  have hx0 : (chartAt Coordinates x).symm (chartAt Coordinates x x) = x :=
    (chartAt Coordinates x).left_inv (mem_chart_source _ x)
  obtain ⟨g, hgdef⟩ : ∃ g : Coordinates → Ambient, g = fun z => e ((chartAt Coordinates x).symm z) := ⟨_, rfl⟩
  obtain ⟨z0, hz0⟩ : ∃ z0 : Coordinates, z0 = chartAt Coordinates x x := ⟨_, rfl⟩
  have hg : ContDiff ℝ ∞ g := by
    rw [hgdef]
    exact contMDiff_iff_contDiff.mp (he.comp hsym)
  have hdg : Function.Injective (fderiv ℝ g z0) := by
    have h1 := mfderiv_comp z0 ((he ((chartAt Coordinates x).symm z0)).mdifferentiableAt (by simp))
      ((hsym z0).mdifferentiableAt (by simp))
    have h2 : e ∘ (chartAt Coordinates x).symm = g := by rw [hgdef]; rfl
    rw [h2, mfderiv_eq_fderiv] at h1
    have h3 := (mdifferentiable_chart (I := 𝓡 2) x).comp_symm_deriv (x := z0) (by rw [htar]; trivial)
    intro v w hvw
    rw [h1] at hvw
    have h4 := hinj _ hvw
    have h5 := congrArg (mfderiv (𝓡 2) (𝓡 2) (chartAt Coordinates x) ((chartAt Coordinates x).symm z0)) h4
    have h6 : ∀ v, mfderiv (𝓡 2) (𝓡 2) (chartAt Coordinates x) ((chartAt Coordinates x).symm z0)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt Coordinates x).symm z0 v) = v := fun v =>
      congrArg (fun L : Coordinates →L[ℝ] Coordinates => L v) h3
    exact (h6 v).symm.trans (h5.trans (h6 w))
  obtain ⟨n, hn⟩ : ∃ n : Ambient, ∀ w, fderiv ℝ g z0 w ≠ n := by
    by_contra hc
    have hcon : ∀ n, ∃ w, fderiv ℝ g z0 w = n := fun n => by
      by_contra h
      exact hc ⟨n, fun w hw => h ⟨w, hw⟩⟩
    have h1 := LinearMap.finrank_range_le (fderiv ℝ g z0 : Coordinates →ₗ[ℝ] Ambient)
    rw [LinearMap.range_eq_top.mpr hcon, finrank_top] at h1
    simp [Ambient, Coordinates] at h1
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : Coordinates × ℝ → Ambient, Ψ = fun q => g q.1 + q.2 • n := ⟨_, rfl⟩
  have hΨ : ContDiff ℝ ∞ Ψ := by
    rw [hΨdef]
    exact (hg.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  let L : Coordinates × ℝ →L[ℝ] Ambient := (fderiv ℝ g z0).comp (ContinuousLinearMap.fst ℝ Coordinates ℝ) +
    (ContinuousLinearMap.snd ℝ Coordinates ℝ).smulRight n
  have hLa : ∀ q, L q = fderiv ℝ g z0 q.1 + q.2 • n := fun q => rfl
  have hL : HasFDerivAt Ψ L (z0, 0) := by
    rw [hΨdef]
    have h1 : HasFDerivAt g (fderiv ℝ g z0) ((z0, (0:ℝ)) : Coordinates × ℝ).1 :=
      (hg.differentiable (by simp) z0).hasFDerivAt
    exact (h1.comp (z0, (0:ℝ)) hasFDerivAt_fst).add (hasFDerivAt_snd.smul_const n)
  have hLi : Function.Injective (L : Coordinates × ℝ →ₗ[ℝ] Ambient) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, s⟩ hw
    have hw' : fderiv ℝ g z0 w + s • n = 0 := hw
    have hs : s = 0 := by
      by_contra hs
      apply hn (-(s⁻¹ • w))
      rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left hw', smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ hs, one_smul]
    subst hs
    rw [zero_smul, add_zero] at hw'
    rw [hdg (hw'.trans (map_zero _).symm)]
    rfl
  have hfin : Module.finrank ℝ (Coordinates × ℝ) = Module.finrank ℝ Ambient := by
    simp [Ambient, Coordinates]
  let E : (Coordinates × ℝ) ≃L[ℝ] Ambient :=
    (LinearEquiv.ofInjectiveOfFinrankEq (L : Coordinates × ℝ →ₗ[ℝ] Ambient) hLi hfin).toContinuousLinearEquiv
  have hE : (E : Coordinates × ℝ →L[ℝ] Ambient) = L := by
    exact ContinuousLinearMap.ext fun q => rfl
  have hE' : HasFDerivAt Ψ (E : Coordinates × ℝ →L[ℝ] Ambient) (z0, 0) := by rw [hE]; exact hL
  have hc : ContDiffAt ℝ ∞ Ψ (z0, (0:ℝ)) := hΨ.contDiffAt
  let ψ : OpenPartialHomeomorph (Coordinates × ℝ) Ambient :=
    hc.toOpenPartialHomeomorph Ψ hE' (by simp)
  have hψ : ∀ q, ψ q = Ψ q := fun q => rfl
  have hψ0 : (z0, (0:ℝ)) ∈ ψ.source := hc.mem_toOpenPartialHomeomorph_source hE' (by simp)
  let S : Set (Coordinates × ℝ) := fderiv ℝ Ψ ⁻¹'
    (range ((↑) : ((Coordinates × ℝ) ≃L[ℝ] Ambient) → (Coordinates × ℝ →L[ℝ] Ambient)))
  have hS : IsOpen S := ContinuousLinearEquiv.isOpen.preimage (hΨ.continuous_fderiv (by simp))
  have hS0 : (z0, (0:ℝ)) ∈ S := ⟨E, hE'.fderiv.symm⟩
  let ψ' := ψ.restrOpen S hS
  have hsrc : ψ'.source = ψ.source ∩ S := ψ.restrOpen_source S hS
  have hψ' : ∀ q, ψ' q = Ψ q := fun q => rfl
  have hinv : ContDiffOn ℝ ∞ ψ'.symm ψ'.target := by
    intro y hy
    have h1 := ψ'.map_target hy
    rw [hsrc] at h1
    obtain ⟨E', hE'⟩ := h1.2
    refine (ψ'.contDiffAt_symm hy (f₀' := E') ?_ ?_).contDiffWithinAt
    · rw [hE']
      exact (hΨ.differentiable (by simp) _).hasFDerivAt
    · exact hΨ.contDiffAt
  let cod : OpenPartialHomeomorph Ambient Ambient := ψ'.symm.transHomeomorph E.toHomeomorph
  let V : Set Coordinates := (fun z => (z, (0:ℝ))) ⁻¹' ψ'.source
  have hV : IsOpen V := ψ'.open_source.preimage (by fun_prop)
  have hV0 : z0 ∈ V := by
    show (z0, (0:ℝ)) ∈ ψ'.source
    rw [hsrc]; exact ⟨hψ0, hS0⟩
  let s : Set Sphere := (chartAt Coordinates x).source ∩ chartAt Coordinates x ⁻¹' V
  have hs : IsOpen s := (chartAt Coordinates x).isOpen_inter_preimage hV
  have hxs : x ∈ s := ⟨mem_chart_source _ x, by show chartAt Coordinates x x ∈ V; rw [← hz0]; exact hV0⟩
  have hkey : ∀ z ∈ V, cod (e ((chartAt Coordinates x).symm z)) = E (z, 0) := by
    intro z hz
    have h1 : e ((chartAt Coordinates x).symm z) = ψ' (z, 0) := by
      rw [hψ', hΨdef, hgdef]; simp
    rw [h1]
    show E (ψ'.symm (ψ' (z, 0))) = E (z, 0)
    rw [ψ'.left_inv hz]
  refine IsImmersionAtOfComplement.mk_of_continuousAt he.continuous.continuousAt E
    ((chartAt Coordinates x).restr s) cod ?_ ?_ ?_ ?_ ?_
  · rw [OpenPartialHomeomorph.restr_source, hs.interior_eq]
    exact ⟨mem_chart_source _ x, hxs⟩
  · show e x ∈ ψ'.target
    have h1 := ψ'.map_source hV0
    rw [hψ', hΨdef, hgdef] at h1
    simp only [zero_smul, add_zero] at h1
    rwa [hz0, hx0] at h1
  · exact restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hs
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · rw [contMDiffOn_iff_contDiffOn]
      exact E.contDiff.comp_contDiffOn hinv
    · rw [contMDiffOn_iff_contDiffOn]
      exact (hΨ.comp E.symm.contDiff).contDiffOn
  · intro z hz
    have hz1 : z ∈ ((chartAt Coordinates x).restr s).target := by simpa using hz
    have hz2 := ((chartAt Coordinates x).restr s).map_target hz1
    rw [OpenPartialHomeomorph.restr_source, hs.interior_eq] at hz2
    have hz3 : chartAt Coordinates x ((chartAt Coordinates x).symm z) ∈ V := hz2.2.2
    rw [(chartAt Coordinates x).right_inv (by rw [htar]; trivial)] at hz3
    exact hkey z hz3

theorem D_prof : ∃ d₀ > 0, ∀ d, 0 < d → d < d₀ → ∃ (A A1 B B1 : ℝ → ℝ) (c : ℝ), 1 < c ∧
    ContDiffOn ℝ ∞ A (Iio c) ∧ ContDiffOn ℝ ∞ B (Iio c) ∧ (∀ z ∈ Iio c, HasDerivAt A (A1 z) z) ∧
    (∀ z ∈ Iio c, HasDerivAt B (B1 z) z) ∧ (∀ z ∈ Icc (-1:ℝ) 1, A z ≠ 0) ∧
    InjOn B (Icc (-1:ℝ) 1) ∧ (∀ z ∈ Icc (-1:ℝ) 1, (F0 d z)⁻¹ = A z ^ 2 ∧
      B1 z ^ 2 = A z ^ 2 + 2 * z * A z * A1 z - (1 - z ^ 2) * A1 z ^ 2) := by
  refine ⟨1/8, by norm_num, fun d hd hd' => ?_⟩
  have g1 : 0 < d^2 - 8*d + 4 := by nlinarith
  have g2 : 0 < 4*d + 4*d^2 - d^3 := by nlinarith [mul_pos hd hd, mul_pos hd (mul_pos hd hd)]
  have g3 : 0 < 10*d - 2*d^2 - d^3/2 := by nlinarith [mul_pos hd hd, mul_pos hd (mul_pos hd hd)]
  have g4 : 0 < 6*d + 6*d^2 - 3*d^3/2 := by nlinarith [mul_pos hd hd, mul_pos hd (mul_pos hd hd)]
  have g5 : 0 < 3*d^2 - 2*d^3 + 3*d^4/4 := by
    have : 0 < d^2 * (3 - 2*d + 3*d^2/4) := mul_pos (by positivity) (by nlinarith)
    nlinarith
  have g6 : 0 < d^3/2 + d^4/2 - d^5/8 := by
    have : 0 < d^3 * (1/2 + d/2 - d^2/8) := mul_pos (by positivity) (by nlinarith)
    nlinarith
  have hV : ∀ z ∈ Iio (1 + d/2), 0 < 1 + d - z := fun z hz => by
    have : z < 1 + d/2 := hz
    linarith
  -- polynomials
  let a : ℝ → ℝ := fun z => (1 + d/2 - z) * (d^2 - 8*d + 4) + (10*d - 2*d^2 - d^3/2)
  let S : ℝ → ℝ := fun z => (1 + d/2 - z)^3 * (d^2 - 8*d + 4) + (1 + d/2 - z)^2 * (6*d + 6*d^2 - 3*d^3/2)
    + (1 + d/2 - z) * (3*d^2 - 2*d^3 + 3*d^4/4) + (d^3/2 + d^4/2 - d^5/8)
  let q : ℝ → ℝ := fun z => a z * S z / (16 * (1 + d - z)^6)
  let F1 : ℝ → ℝ := fun z => (3*d - d^2/2) * (d/(1+d-z)^2) - (d - d^2/4) * (2 * d^2/(1+d-z)^3)
  have hF : ∀ z ∈ Iio (1 + d/2), 0 < F0 d z := by
    intro z hz
    have hv := hV z hz
    have hk : 0 < 1 + d/2 - z := sub_pos.mpr hz
    have : F0 d z = ((1 + d/2 - z)^2 * (d^2 - 8*d + 4) + (1 + d/2 - z) * (4*d + 4*d^2 - d^3) + (d^2 + d^4/4))
        / (4 * (1 + d - z)^2) := by
      unfold F0
      field_simp
      ring
    rw [this]
    positivity
  have hq : ∀ z ∈ Iio (1 + d/2), 0 < q z := by
    intro z hz
    have hv := hV z hz
    have hk : 0 < 1 + d/2 - z := sub_pos.mpr hz
    have ha : 0 < a z := by positivity
    have hS : 0 < S z := by positivity
    positivity
  have hP : ∀ z ∈ Iio (1 + d/2), (1 - z)^2 * q z = F0 d z ^ 2 - z * F0 d z * F1 z - (1 - z^2) * F1 z ^ 2 / 4 := by
    intro z hz
    have hv := (hV z hz).ne'
    simp only [q, a, S, F1, F0]
    field_simp
    ring
  have hdF : ∀ z ∈ Iio (1 + d/2), HasDerivAt (F0 d) (F1 z) z := by
    intro z hz
    have hv := (hV z hz).ne'
    have h1 : HasDerivAt (fun z : ℝ => 1 + d - z) (-1) z := (hasDerivAt_id z).const_sub (1 + d)
    have h2 : HasDerivAt (fun z : ℝ => d / (1 + d - z)) (d / (1+d-z)^2) z := by
      refine ((hasDerivAt_const z d).div h1 hv).congr_deriv ?_
      simp
    refine (((h2.const_mul (3*d - d^2/2)).const_add (1 - 2*d + d^2/4)).sub
      ((h2.pow 2).const_mul (d - d^2/4))).congr_deriv ?_
    simp only [F1]
    push_cast
    rw [pow_one]
    field_simp
  have hVs : ContDiffOn ℝ ∞ (fun z : ℝ => 1 + d - z) (Iio (1 + d/2)) := (contDiff_const.sub contDiff_id).contDiffOn
  have hFs : ContDiffOn ℝ ∞ (F0 d) (Iio (1 + d/2)) := by
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ => d / (1 + d - z)) (Iio (1 + d/2)) :=
      contDiffOn_const.div hVs fun z hz => (hV z hz).ne'
    exact (contDiffOn_const.add (contDiffOn_const.mul h2)).sub (contDiffOn_const.mul (h2.pow 2))
  have hqs : ContDiffOn ℝ ∞ q (Iio (1 + d/2)) := by
    have ha : ContDiff ℝ ∞ (fun z => a z * S z) := by
      simp only [a, S]
      fun_prop
    exact ha.contDiffOn.div (contDiffOn_const.mul (hVs.pow 6)) fun z hz => by
      have := hV z hz
      positivity
  let β : ℝ → ℝ := fun z => (1 - z) * Real.sqrt (q z / F0 d z ^ 3)
  have hβs : ContDiffOn ℝ ∞ β (Iio (1 + d/2)) := by
    refine (contDiff_const.sub contDiff_id).contDiffOn.mul (ContDiffOn.sqrt (hqs.div (hFs.pow 3) ?_) ?_)
    · intro z hz; exact pow_ne_zero 3 (hF z hz).ne'
    · intro z hz; exact (div_pos (hq z hz) (pow_pos (hF z hz) 3)).ne'
  let B : ℝ → ℝ := fun z => ∫ x in (0:ℝ)..z, β x
  have h0m : (0:ℝ) ∈ Iio (1 + d/2) := by show (0:ℝ) < 1 + d/2; linarith
  have hdB : ∀ z ∈ Iio (1 + d/2), HasDerivAt B (β z) z := by
    intro z hz
    have hsub : uIcc 0 z ⊆ Iio (1 + d/2) := (convex_Iio _).ordConnected.uIcc_subset h0m hz
    exact intervalIntegral.integral_hasDerivAt_right ((hβs.continuousOn.mono hsub).intervalIntegrable)
      (hβs.continuousOn.stronglyMeasurableAtFilter isOpen_Iio z hz)
      (hβs.continuousOn.continuousAt (isOpen_Iio.mem_nhds hz))
  have hBs : ContDiffOn ℝ ∞ B (Iio (1 + d/2)) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio]
    exact ⟨fun z hz => (hdB z hz).differentiableAt.differentiableWithinAt,
      hβs.congr fun z hz => (hdB z hz).deriv⟩
  have hsub : ∀ z ∈ Icc (-1:ℝ) 1, z ∈ Iio (1 + d/2) := fun z hz => by
    show z < 1 + d/2
    linarith [hz.2]
  refine ⟨fun z => (Real.sqrt (F0 d z))⁻¹, fun z => -(F1 z / (2 * Real.sqrt (F0 d z))) / Real.sqrt (F0 d z) ^ 2,
    B, β, 1 + d/2, by linarith, ?_, hBs, ?_, hdB, ?_, ?_, ?_⟩
  · exact (hFs.sqrt fun z hz => (hF z hz).ne').inv fun z hz => (Real.sqrt_pos.mpr (hF z hz)).ne'
  · intro z hz
    exact ((hdF z hz).sqrt (hF z hz).ne').inv (Real.sqrt_pos.mpr (hF z hz)).ne'
  · intro z hz
    exact inv_ne_zero (Real.sqrt_pos.mpr (hF z (hsub z hz))).ne'
  · refine (strictMonoOn_of_deriv_pos (convex_Icc _ _) (hBs.continuousOn.mono hsub) fun z hz => ?_).injOn
    rw [interior_Icc] at hz
    have hz' := hsub z ⟨hz.1.le, hz.2.le⟩
    rw [(hdB z hz').deriv]
    exact mul_pos (sub_pos.mpr hz.2) (Real.sqrt_pos.mpr (div_pos (hq z hz') (pow_pos (hF z hz') 3)))
  · intro z hz
    have hz' := hsub z hz
    have h1 := hF z hz'
    have h2 := Real.sqrt_pos.mpr h1
    have h3 := Real.sq_sqrt h1.le
    have h4 : β z ^ 2 = (1 - z)^2 * q z / F0 d z ^ 3 := by
      simp only [β]
      rw [mul_pow, Real.sq_sqrt (div_pos (hq z hz') (pow_pos h1 3)).le]
      ring
    beta_reduce
    rw [h4, hP z hz']
    generalize Real.sqrt (F0 d z) = s at h2 h3
    rw [← h3]
    constructor
    · rw [inv_pow]
    · field_simp
      ring

theorem D_alg {x0 x1 z u0 u1 u2 w0 w1 w2 a a1 b1 : ℝ} (h : x0 ^ 2 + x1 ^ 2 + z ^ 2 = 1)
    (hu : x0 * u0 + x1 * u1 + z * u2 = 0) (hw : x0 * w0 + x1 * w1 + z * w2 = 0)
    (hb : b1 ^ 2 = a ^ 2 + 2 * z * a * a1 - (1 - z ^ 2) * a1 ^ 2) :
    a ^ 2 * (u0 * w0 + u1 * w1 + u2 * w2) =
      (a1 * u2 * x0 + a * u0) * (a1 * w2 * x0 + a * w0) + (a1 * u2 * x1 + a * u1) * (a1 * w2 * x1 + a * w1)
        + (b1 * u2) * (b1 * w2) := by
  linear_combination (-(a1 ^ 2 * u2 * w2)) * h - a * a1 * w2 * hu - a * a1 * u2 * hw - u2 * w2 * hb

theorem D_inner (a b : Ambient) : @inner ℝ Ambient inferInstance a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

def D_E (A B : ℝ → ℝ) (x : Ambient) : Ambient := !₂[A (x 2) * x 0, A (x 2) * x 1, B (x 2)]

theorem D_co (i : Fin 3) (x : Ambient) : HasFDerivAt (fun y : Ambient => y i)
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt

theorem D_Esmooth {A B : ℝ → ℝ} {x : Ambient} (hA : ContDiffAt ℝ ∞ A (x 2)) (hB : ContDiffAt ℝ ∞ B (x 2)) :
    ContDiffAt ℝ ∞ (D_E A B) x := by
  have h : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : Ambient => y i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff.contDiffAt
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact (hA.comp x (h 2)).mul (h 0)
  · exact (hA.comp x (h 2)).mul (h 1)
  · exact hB.comp x (h 2)

theorem D_Ed {A B : ℝ → ℝ} {a1 b1 : ℝ} {x : Ambient} (hE : DifferentiableAt ℝ (D_E A B) x)
    (hA : HasDerivAt A a1 (x 2)) (hB : HasDerivAt B b1 (x 2)) (u : Ambient) :
    fderiv ℝ (D_E A B) x u 0 = a1 * u 2 * x 0 + A (x 2) * u 0 ∧
    fderiv ℝ (D_E A B) x u 1 = a1 * u 2 * x 1 + A (x 2) * u 1 ∧
    fderiv ℝ (D_E A B) x u 2 = b1 * u 2 := by
  have h : ∀ i : Fin 3, HasFDerivAt (fun y => D_E A B y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp (fderiv ℝ (D_E A B) x)) x := fun i =>
    (D_co i _).comp x hE.hasFDerivAt
  have hA' := hA.comp_hasFDerivAt x (D_co 2 x)
  have hB' := hB.comp_hasFDerivAt x (D_co 2 x)
  have h0 := congrArg (fun L : Ambient →L[ℝ] ℝ => L u) ((h 0).unique (hA'.mul (D_co 0 x)))
  have h1 := congrArg (fun L : Ambient →L[ℝ] ℝ => L u) ((h 1).unique (hA'.mul (D_co 1 x)))
  have h2 := congrArg (fun L : Ambient →L[ℝ] ℝ => L u) ((h 2).unique hB')
  refine ⟨?_, ?_, ?_⟩
  · refine (show _ = _ from h0).trans ?_
    simp; ring
  · refine (show _ = _ from h1).trans ?_
    simp; ring
  · refine (show _ = _ from h2).trans ?_
    simp

theorem D_hz (p : Sphere) : p.1 2 ∈ Icc (-1:ℝ) 1 := by
  have h1 : ‖p.1‖ = 1 := by simpa using p.2
  have h2 := PiLp.norm_apply_le p.1 2
  rw [h1, Real.norm_eq_abs, abs_le] at h2
  exact h2

theorem D_sq (p : Sphere) : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
  have h1 : ‖p.1‖ = 1 := by simpa using p.2
  have h2 := D_inner p.1 p.1
  rw [real_inner_self_eq_norm_sq, h1] at h2
  linarith

def D_u (p : Sphere) (v : TangentSpace (𝓡 2) p) : Ambient :=
  mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Sphere → Ambient) p v

theorem D_tan (p : Sphere) (v : TangentSpace (𝓡 2) p) :
    p.1 0 * D_u p v 0 +
    p.1 1 * D_u p v 1 +
    p.1 2 * D_u p v 2 = 0 := by
  have : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp [Ambient]⟩
  have h1 : D_u p v ∈ (ℝ ∙ (p : Ambient))ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := 2) p]
    exact ⟨v, rfl⟩
  have h2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp h1
  exact (D_inner _ _).symm.trans h2

theorem D_abs {A A1 B B1 f : ℝ → ℝ} {c : ℝ} (hc : 1 < c) (hA : ContDiffOn ℝ ∞ A (Iio c))
    (hB : ContDiffOn ℝ ∞ B (Iio c)) (dA : ∀ z ∈ Iio c, HasDerivAt A (A1 z) z)
    (dB : ∀ z ∈ Iio c, HasDerivAt B (B1 z) z) (h0 : ∀ z ∈ Icc (-1:ℝ) 1, A z ≠ 0)
    (hi : InjOn B (Icc (-1:ℝ) 1)) (hf : ∀ z ∈ Icc (-1:ℝ) 1, (f z)⁻¹ = A z ^ 2 ∧
      B1 z ^ 2 = A z ^ 2 + 2 * z * A z * A1 z - (1 - z ^ 2) * A1 z ^ 2) :
    ∃ e : Sphere → Ambient, IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e ∧
    ∀ (p : Sphere) (v w : TangentSpace (𝓡 2) p),
      (f (p.1 2))⁻¹ * rnd p v w =
        @inner ℝ Ambient inferInstance (mfderiv (𝓡 2) (𝓡 3) e p v) (mfderiv (𝓡 2) (𝓡 3) e p w) := by
  have : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp [Ambient]⟩
  have hc' : ∀ p : Sphere, p.1 2 ∈ Iio c := fun p => lt_of_le_of_lt (D_hz p).2 hc
  have hE : ∀ p : Sphere, ContDiffAt ℝ ∞ (D_E A B) p.1 := fun p =>
    D_Esmooth (hA.contDiffAt (isOpen_Iio.mem_nhds (hc' p))) (hB.contDiffAt (isOpen_Iio.mem_nhds (hc' p)))
  have hval : ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : Sphere → Ambient) := contMDiff_coe_sphere
  have he : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun p : Sphere => D_E A B p.1) := fun p =>
    (hE p).contMDiffAt.comp p (hval p)
  have hd : ∀ (p : Sphere) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) (𝓡 3) (fun p : Sphere => D_E A B p.1) p v =
        fderiv ℝ (D_E A B) p.1 (D_u p v) := by
    intro p v
    have h1 := mfderiv_comp p ((hE p).contMDiffAt.mdifferentiableAt (by simp)) ((hval p).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h1
    exact congrArg (fun L : Coordinates →L[ℝ] Ambient => L v) h1
  have hmet : ∀ (p : Sphere) (v w : TangentSpace (𝓡 2) p),
      (f (p.1 2))⁻¹ * rnd p v w = @inner ℝ Ambient inferInstance
        (mfderiv (𝓡 2) (𝓡 3) (fun p : Sphere => D_E A B p.1) p v)
        (mfderiv (𝓡 2) (𝓡 3) (fun p : Sphere => D_E A B p.1) p w) := by
    intro p v w
    rw [hd, hd, D_inner]
    obtain ⟨a0, a1, a2⟩ := D_Ed ((hE p).differentiableAt (by simp)) (dA _ (hc' p)) (dB _ (hc' p))
      (D_u p v)
    obtain ⟨b0, b1, b2⟩ := D_Ed ((hE p).differentiableAt (by simp)) (dA _ (hc' p)) (dB _ (hc' p))
      (D_u p w)
    rw [a0, a1, a2, b0, b1, b2, (hf _ (D_hz p)).1]
    have h1 : rnd p v w = _ := D_inner (D_u p v) (D_u p w)
    rw [h1]
    exact D_alg (D_sq p) (D_tan p v) (D_tan p w) (hf _ (D_hz p)).2
  refine ⟨fun p => D_E A B p.1, ⟨D_imm he fun p => ?_, ?_⟩, hmet⟩
  · refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h1 := (hmet p v v).trans
      ((congrArg (fun a : Ambient => @inner ℝ Ambient inferInstance a a) hv).trans (inner_zero_left _))
    rw [(hf _ (D_hz p)).1] at h1
    have h2 : @inner ℝ Ambient inferInstance (D_u p v) (D_u p v) = 0 :=
      (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 (h0 _ (D_hz p)))
    have h3 : D_u p v = 0 := inner_self_eq_zero.mp h2
    exact mfderiv_coe_sphere_injective (n := 2) p (h3.trans (map_zero _).symm)
  · refine (he.continuous.isClosedEmbedding fun p p' h => ?_).isEmbedding
    have e0 : A (p.1 2) * p.1 0 = A (p'.1 2) * p'.1 0 := congrArg (fun x : Ambient => x 0) h
    have e1 : A (p.1 2) * p.1 1 = A (p'.1 2) * p'.1 1 := congrArg (fun x : Ambient => x 1) h
    have e2 : B (p.1 2) = B (p'.1 2) := congrArg (fun x : Ambient => x 2) h
    have e3 := hi (D_hz p) (D_hz p') e2
    rw [e3] at e0 e1
    have hn := h0 _ (D_hz p')
    apply Subtype.ext
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hn e0
    · exact mul_left_cancel₀ hn e1
    · exact e3

theorem init_embedding : ∃ d₀ > 0, ∀ d, 0 < d → d < d₀ → ∃ e : Sphere → Ambient,
    IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e ∧
    ∀ (p : Sphere) (v w : TangentSpace (𝓡 2) p),
      (F0 d (p.1 2))⁻¹ * rnd p v w =
        @inner ℝ Ambient inferInstance (mfderiv (𝓡 2) (𝓡 3) e p v) (mfderiv (𝓡 2) (𝓡 3) e p w) := by
  obtain ⟨d₀, h0, H⟩ := D_prof
  refine ⟨d₀, h0, fun d hd hd' => ?_⟩
  obtain ⟨A, A1, B, B1, c, hc, h1, h2, h3, h4, h5, h6, h7⟩ := H d hd hd'
  exact D_abs hc h1 h2 h3 h4 h5 h6 h7

theorem Ds_param {P V W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {Ψ : P × V → W} {A : Set P} {U : Set V} (hU : IsOpen U)
    (h : ContDiffOn ℝ ∞ Ψ (A ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun q : P × V => fderiv ℝ (fun v => Ψ (q.1, v)) q.2) (A ×ˢ U) := by
  have h1 : ContDiffOn ℝ ∞ (Function.uncurry fun (q : P × V) (v : V) => Ψ (q.1, v)) ((A ×ˢ U) ×ˢ U) :=
    h.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun q hq => ⟨hq.1.1, hq.2⟩)
  have h2 : ContDiffOn ℝ ∞ (fun q : P × V => fderivWithin ℝ (fun v => Ψ (q.1, v)) U q.2) (A ×ˢ U) := by
    intro q hq
    exact ContDiffWithinAt.fderivWithin (f := fun (q : P × V) (v : V) => Ψ (q.1, v)) (g := fun q => q.2)
      (h1 (q, q.2) ⟨hq, hq.2⟩) contDiff_snd.contDiffWithinAt hU.uniqueDiffOn (by simp) hq (fun q hq => hq.2)
  exact h2.congr fun q hq => (fderivWithin_of_isOpen hU hq.2).symm

theorem Ds_S : ContDiff ℝ ∞ (fun p : ℝ × ℝ => E_S p.1 p.2) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
  · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  · exact Real.contDiff_cos.comp contDiff_fst

theorem Ds_E : ContDiff ℝ ∞ E_E := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_sin.neg
  · exact Real.contDiff_cos
  · exact contDiff_const

theorem Ds_T : ContDiff ℝ ∞ (fun s : ℝ => (!₂[Real.cos s, 0, -Real.sin s] : Ambient)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact contDiff_const
  · exact Real.contDiff_sin.neg

theorem Ds_S0 (s y : ℝ) : E_S s y ≠ 0 := by
  intro h
  have h0 : Real.sin s * Real.cos y = 0 := congrArg (fun v : Ambient => v 0) h
  have h1 : Real.sin s * Real.sin y = 0 := congrArg (fun v : Ambient => v 1) h
  have h2 : Real.cos s = 0 := congrArg (fun v : Ambient => v 2) h
  have h3 : Real.sin s ^ 2 = 0 := by
    linear_combination (Real.sin s * Real.cos y) * h0 + (Real.sin s * Real.sin y) * h1
      - Real.sin s ^ 2 * Real.sin_sq_add_cos_sq y
  have h4 := Real.sin_sq_add_cos_sq s
  rw [h3, h2] at h4
  norm_num at h4

theorem Ds_ip {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {A : Set P} {a b : P → Ambient}
    (ha : ContDiffOn ℝ ∞ a A) (hb : ContDiffOn ℝ ∞ b A) : ContDiffOn ℝ ∞ (fun q => E_ip (a q) (b q)) A := by
  have ha' := contDiffOn_euclidean.mp ha
  have hb' := contDiffOn_euclidean.mp hb
  exact (((ha' 0).mul (hb' 0)).add ((ha' 1).mul (hb' 1))).add ((ha' 2).mul (hb' 2))

theorem Ds_cr {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {A : Set P} {a b : P → Ambient}
    (ha : ContDiffOn ℝ ∞ a A) (hb : ContDiffOn ℝ ∞ b A) : ContDiffOn ℝ ∞ (fun q => E_cr (a q) (b q)) A := by
  have ha' := contDiffOn_euclidean.mp ha
  have hb' := contDiffOn_euclidean.mp hb
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact ((ha' 1).mul (hb' 2)).sub ((ha' 2).mul (hb' 1))
  · exact ((ha' 2).mul (hb' 0)).sub ((ha' 0).mul (hb' 2))
  · exact ((ha' 0).mul (hb' 1)).sub ((ha' 1).mul (hb' 0))

theorem E_Dsmooth {ε : ℝ} (hε : 0 < ε) (Φ : ℝ × Ambient → Ambient)
    (hΦ : ContDiffOn ℝ ∞ Φ (Ico 0 ε ×ˢ {0}ᶜ)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => E_D (fun v => Φ (q.1, v)) q.2) (Ico 0 ε ×ˢ univ) := by
  have hG := Ds_param isOpen_compl_singleton hΦ
  have hS : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => fderiv ℝ (fun v => Φ (q.1, v)) (E_S q.2 0)) (Ico 0 ε ×ˢ univ) :=
    hG.comp (contDiff_fst.prodMk (Ds_S.comp (contDiff_snd.prodMk contDiff_const))).contDiffOn
      (fun q hq => ⟨hq.1, Ds_S0 _ _⟩)
  have hH : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => fderiv ℝ (fun v => Φ (p.1.1, v)) (E_S p.1.2 p.2) (E_E p.2))
      ((Ico 0 ε ×ˢ univ) ×ˢ univ) := by
    refine ContDiffOn.clm_apply ?_ (Ds_E.comp contDiff_snd).contDiffOn
    exact hG.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (Ds_S.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))).contDiffOn
      (fun q hq => ⟨hq.1.1, Ds_S0 _ _⟩)
  have hH' := Ds_param isOpen_univ hH
  have hd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ =>
      deriv (fun y => fderiv ℝ (fun v => Φ (q.1, v)) (E_S q.2 y) (E_E y)) 0) (Ico 0 ε ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (q, (0:ℝ))) (Ico 0 ε ×ˢ univ) :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    exact (hH'.comp h1 (fun q hq => ⟨hq, mem_univ _⟩)).clm_apply (contDiffOn_const (c := (1:ℝ)))
  exact Ds_ip hd (Ds_cr (hS.clm_apply (Ds_T.comp contDiff_snd).contDiffOn)
    (hS.clm_apply contDiffOn_const))

def St_P (q : ℝ × ℝ) : Ambient := !₂[Real.cos q.2 / Real.cosh q.1, Real.sin q.2 / Real.cosh q.1, Real.tanh q.1]
def St_x (q : ℝ × ℝ) : Ambient := !₂[-(Real.cos q.2 * Real.sinh q.1 / Real.cosh q.1 ^ 2),
  -(Real.sin q.2 * Real.sinh q.1 / Real.cosh q.1 ^ 2), (Real.cosh q.1 ^ 2)⁻¹]
def St_y (q : ℝ × ℝ) : Ambient := !₂[-(Real.sin q.2 / Real.cosh q.1), Real.cos q.2 / Real.cosh q.1, 0]

theorem St_nrm (a : Ambient) : E_ip a a = ‖a‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, E_ip]
  ring

theorem St_ipi (a b : Ambient) : E_ip a b = @inner ℝ Ambient inferInstance a b := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [E_ip, mul_comm]

theorem St_ips (q : ℝ × ℝ) : E_ip (St_P q) (St_P q) = 1 ∧ E_ip (St_P q) (St_x q) = 0 ∧ E_ip (St_P q) (St_y q) = 0 ∧
    E_ip (St_x q) (St_x q) = (Real.cosh q.1 ^ 2)⁻¹ ∧ E_ip (St_x q) (St_y q) = 0 ∧
    E_ip (St_y q) (St_y q) = (Real.cosh q.1 ^ 2)⁻¹ ∧ E_cr (St_x q) (St_y q) = -(Real.cosh q.1 ^ 2)⁻¹ • St_P q := by
  have hcs := Real.cos_sq_add_sin_sq q.2
  have hk := Real.cosh_sq q.1
  have hkk := mul_inv_cancel₀ (Real.cosh_pos q.1).ne'
  have ht := Real.tanh_eq_sinh_div_cosh q.1
  have a0 : St_P q 0 = Real.cos q.2 / Real.cosh q.1 := rfl
  have a1 : St_P q 1 = Real.sin q.2 / Real.cosh q.1 := rfl
  have a2 : St_P q 2 = Real.sinh q.1 / Real.cosh q.1 := ht
  have b0 : St_x q 0 = -(Real.cos q.2 * Real.sinh q.1 / Real.cosh q.1 ^ 2) := rfl
  have b1 : St_x q 1 = -(Real.sin q.2 * Real.sinh q.1 / Real.cosh q.1 ^ 2) := rfl
  have b2 : St_x q 2 = (Real.cosh q.1 ^ 2)⁻¹ := rfl
  have c0 : St_y q 0 = -(Real.sin q.2 / Real.cosh q.1) := rfl
  have c1 : St_y q 1 = Real.cos q.2 / Real.cosh q.1 := rfl
  have c2 : St_y q 2 = 0 := rfl
  have e0 : E_cr (St_x q) (St_y q) 0 = St_x q 1 * St_y q 2 - St_x q 2 * St_y q 1 := rfl
  have e1 : E_cr (St_x q) (St_y q) 1 = St_x q 2 * St_y q 0 - St_x q 0 * St_y q 2 := rfl
  have e2 : E_cr (St_x q) (St_y q) 2 = St_x q 0 * St_y q 1 - St_x q 1 * St_y q 0 := rfl
  have e3 : E_cr (St_x q) (St_y q) = -(Real.cosh q.1 ^ 2)⁻¹ • St_P q := by
    ext i
    rw [PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · show E_cr (St_x q) (St_y q) 0 = _ * St_P q 0
      rw [e0, a0, b1, b2, c1, c2]; ring
    · show E_cr (St_x q) (St_y q) 1 = _ * St_P q 1
      rw [e1, a1, b0, b2, c0, c2]; ring
    · show E_cr (St_x q) (St_y q) 2 = _ * St_P q 2
      rw [e2, a2, b0, b1, c0, c1]
      linear_combination (-Real.sinh q.1 / Real.cosh q.1 ^ 3) * hcs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, e3⟩ <;> unfold E_ip <;> simp only [a0, a1, a2, b0, b1, b2, c0, c1, c2] <;>
    generalize Real.cos q.2 = c at * <;> generalize Real.sin q.2 = s at * <;>
    generalize Real.cosh q.1 = k at * <;> generalize Real.sinh q.1 = m at *
  · linear_combination (1/k^2)*hcs - (1/k^2)*hk + (k*k⁻¹+1)*hkk
  · linear_combination (-m/k^3)*hcs
  · ring
  · linear_combination (m^2/k^4)*hcs - (1/k^4)*hk + (k⁻¹^2*(k*k⁻¹+1))*hkk
  · ring
  · linear_combination (1/k^2)*hcs

theorem St_P1 (q : ℝ × ℝ) : ‖St_P q‖ = 1 := by
  have h := (St_ips q).1
  rw [St_nrm] at h
  nlinarith [norm_nonneg (St_P q)]

theorem St_P0 (q : ℝ × ℝ) : St_P q ≠ 0 := norm_ne_zero_iff.mp (by rw [St_P1]; exact one_ne_zero)

theorem St_sm : ContDiff ℝ ∞ St_P ∧ ContDiff ℝ ∞ St_x ∧ ContDiff ℝ ∞ St_y := by
  have c2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Real.cos q.2) := Real.contDiff_cos.comp contDiff_snd
  have s2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Real.sin q.2) := Real.contDiff_sin.comp contDiff_snd
  have c1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Real.cosh q.1) := Real.contDiff_cosh.comp contDiff_fst
  have s1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Real.sinh q.1) := Real.contDiff_sinh.comp contDiff_fst
  have h0 : ∀ q : ℝ × ℝ, Real.cosh q.1 ≠ 0 := fun q => (Real.cosh_pos q.1).ne'
  have h1 : ∀ q : ℝ × ℝ, Real.cosh q.1 ^ 2 ≠ 0 := fun q => pow_ne_zero 2 (h0 q)
  refine ⟨?_, ?_, ?_⟩ <;> rw [contDiff_euclidean] <;> intro i <;> fin_cases i
  · exact c2.div c1 h0
  · exact s2.div c1 h0
  · have e : (fun q : ℝ × ℝ => Real.tanh q.1) = fun q : ℝ × ℝ => Real.sinh q.1 / Real.cosh q.1 :=
      funext fun q => Real.tanh_eq_sinh_div_cosh q.1
    show ContDiff ℝ ∞ (fun q : ℝ × ℝ => Real.tanh q.1)
    rw [e]
    exact s1.div c1 h0
  · exact ((c2.mul s1).div (c1.pow 2) h1).neg
  · exact ((s2.mul s1).div (c1.pow 2) h1).neg
  · exact (c1.pow 2).inv h1
  · exact (s2.div c1 h0).neg
  · exact c2.div c1 h0
  · exact contDiff_const

theorem St_dP (q : ℝ × ℝ) : E_dx St_P q = St_x q ∧ E_dy St_P q = St_y q := by
  have hd : HasFDerivAt St_P (fderiv ℝ St_P q) q := (St_sm.1.differentiable (by simp) q).hasFDerivAt
  have hc := (Real.cosh_pos q.1).ne'
  have h1 : ∀ i : Fin 3, HasDerivAt (fun s => St_P (s, q.2) i) (E_dx St_P q i) q.1 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp_hasDerivAt q.1
      (HasFDerivAt.comp_hasDerivAt q.1 (f := fun s : ℝ => (s, q.2)) hd
        (HasDerivAt.prodMk (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2)))
  have h2 : ∀ i : Fin 3, HasDerivAt (fun s => St_P (q.1, s) i) (E_dy St_P q i) q.2 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp_hasDerivAt q.2
      (HasFDerivAt.comp_hasDerivAt q.2 (f := fun s : ℝ => (q.1, s)) hd
        (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2)))
  constructor
  · ext i
    fin_cases i
    · refine (h1 0).unique (((hasDerivAt_const q.1 (Real.cos q.2)).fun_div (Real.hasDerivAt_cosh q.1) hc).congr_deriv ?_)
      show _ = -(Real.cos q.2 * Real.sinh q.1 / Real.cosh q.1 ^ 2)
      ring
    · refine (h1 1).unique (((hasDerivAt_const q.1 (Real.sin q.2)).fun_div (Real.hasDerivAt_cosh q.1) hc).congr_deriv ?_)
      show _ = -(Real.sin q.2 * Real.sinh q.1 / Real.cosh q.1 ^ 2)
      ring
    · have h3 := (Real.hasDerivAt_sinh q.1).fun_div (Real.hasDerivAt_cosh q.1) hc
      have h4 : (fun s => Real.sinh s / Real.cosh s) = fun s => St_P (s, q.2) 2 :=
        funext fun s => (Real.tanh_eq_sinh_div_cosh s).symm
      rw [h4] at h3
      refine (h1 2).unique (h3.congr_deriv ?_)
      show _ = (Real.cosh q.1 ^ 2)⁻¹
      rw [← one_div, ← Real.cosh_sq_sub_sinh_sq q.1]
      ring
  · ext i
    fin_cases i
    · refine (h2 0).unique (((Real.hasDerivAt_cos q.2).div_const (Real.cosh q.1)).congr_deriv ?_)
      show _ = -(Real.sin q.2 / Real.cosh q.1)
      ring
    · exact (h2 1).unique ((Real.hasDerivAt_sin q.2).div_const (Real.cosh q.1))
    · exact (h2 2).unique (hasDerivAt_const q.2 (Real.tanh q.1))

theorem St_X {f : ℝ → ℝ} {Y : Ambient → Ambient} (hY : E_Iso f Y) (q : ℝ × ℝ) : E_X Y q = Y (St_P q) := by
  have hc := Real.cosh_pos q.1
  have h : (!₂[Real.cos q.2, Real.sin q.2, Real.sinh q.1] : Ambient) = Real.cosh q.1 • St_P q := by
    ext i
    rw [PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · show Real.cos q.2 = Real.cosh q.1 * (Real.cos q.2 / Real.cosh q.1)
      field_simp
    · show Real.sin q.2 = Real.cosh q.1 * (Real.sin q.2 / Real.cosh q.1)
      field_simp
    · show Real.sinh q.1 = Real.cosh q.1 * Real.tanh q.1
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp
  rw [E_X, h, hY.hom _ (St_P0 q) _ hc]

theorem St_dX {f : ℝ → ℝ} {Y : Ambient → Ambient} (hY : E_Iso f Y) :
    E_dx (E_X Y) = (fun q => fderiv ℝ Y (St_P q) (St_x q)) ∧
    E_dy (E_X Y) = (fun q => fderiv ℝ Y (St_P q) (St_y q)) := by
  have h : E_X Y = fun q => Y (St_P q) := funext (St_X hY)
  have hd : ∀ q, fderiv ℝ (fun q => Y (St_P q)) q = (fderiv ℝ Y (St_P q)).comp (fderiv ℝ St_P q) := fun q =>
    fderiv_comp q ((hY.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds (St_P0 q))).differentiableAt (by simp))
      (St_sm.1.differentiable (by simp) q)
  constructor
  · funext q
    rw [h, E_dx, hd, ← (St_dP q).1]
    rfl
  · funext q
    rw [h, E_dy, hd, ← (St_dP q).2]
    rfl


theorem St_surf {b : ℝ} {f : ℝ → ℝ} {Y : Ambient → Ambient} (hf : E_Prof b f) (hY : E_Iso f Y)
    (hs : ContDiff ℝ ∞ (E_lam f)) : E_Surf (E_lam f) (E_X Y) := by
  have hm : ∀ q v w, E_ip (St_P q) v = 0 → E_ip (St_P q) w = 0 →
      E_ip (fderiv ℝ Y (St_P q) v) (fderiv ℝ Y (St_P q) w) = (f (Real.tanh q.1))⁻¹ * E_ip v w := fun q =>
    hY.metric (St_P q) (St_P1 q)
  have hl : ∀ q : ℝ × ℝ, (f (Real.tanh q.1))⁻¹ * (Real.cosh q.1 ^ 2)⁻¹ = E_lam f q.1 := fun q => by
    rw [E_lam, mul_inv, mul_comm]
  refine ⟨hs, fun x => ?_, ?_, fun x y => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · exact inv_pos.mpr (mul_pos (pow_pos (Real.cosh_pos x) 2)
      (hf.pos _ ⟨(Real.neg_one_lt_tanh x).le, (Real.tanh_lt_one x).le⟩))
  · have h : E_X Y = fun q => Y (St_P q) := funext (St_X hY)
    rw [h, contDiff_iff_contDiffAt]
    intro q
    exact (hY.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds (St_P0 q))).comp q St_sm.1.contDiffAt
  · simp only [E_X, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := St_ips q
    rw [(St_dX hY).1, hm q _ _ h2 h2, h4, hl]
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := St_ips q
    rw [(St_dX hY).1, (St_dX hY).2, hm q _ _ h2 h3, h5, mul_zero]
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := St_ips q
    rw [(St_dX hY).2, hm q _ _ h3 h3, h6, hl]

theorem St_v {b : ℝ} {f : ℝ → ℝ} (hf : E_Prof b f) (x : ℝ) :
    0 < Real.cosh x ^ 2 * f (Real.tanh x) ∧
    HasDerivAt (fun x => Real.cosh x ^ 2 * f (Real.tanh x))
      (2 * Real.cosh x * Real.sinh x * f (Real.tanh x) + deriv f (Real.tanh x)) x ∧
    HasDerivAt (fun x => 2 * Real.cosh x * Real.sinh x * f (Real.tanh x) + deriv f (Real.tanh x))
      (2 * (Real.cosh x ^ 2 + Real.sinh x ^ 2) * f (Real.tanh x) + 2 * Real.tanh x * deriv f (Real.tanh x)
        + deriv (deriv f) (Real.tanh x) / Real.cosh x ^ 2) x := by
  have hc := Real.cosh_pos x
  have hb := hf.hb
  have h1 := Real.tanh_lt_one x
  have h2 := Real.neg_one_lt_tanh x
  have hz : Real.tanh x ∈ Ioo (-b) b := ⟨by linarith, by linarith⟩
  have d0 : HasDerivAt f (deriv f (Real.tanh x)) (Real.tanh x) :=
    ((hf.smooth.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)).hasDerivAt
  have d1 : HasDerivAt (deriv f) (deriv (deriv f) (Real.tanh x)) (Real.tanh x) :=
    ((((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hf.smooth).2.contDiffAt
      (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)).hasDerivAt
  have ht : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
    have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc.ne'
    have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [e]
    refine h.congr_deriv ?_
    rw [← Real.cosh_sq_sub_sinh_sq x]
    ring
  have e0 := d0.comp x ht
  have e1 := d1.comp x ht
  have hth := Real.tanh_eq_sinh_div_cosh x
  refine ⟨mul_pos (pow_pos hc 2) (hf.pos _ ⟨h2.le, h1.le⟩), ?_, ?_⟩
  · refine (((Real.hasDerivAt_cosh x).fun_pow 2).fun_mul e0).congr_deriv ?_
    simp only [Function.comp]
    push_cast
    field_simp
    try ring
  · refine (((((Real.hasDerivAt_cosh x).const_mul 2).fun_mul (Real.hasDerivAt_sinh x)).fun_mul e0).fun_add e1).congr_deriv ?_
    simp only [Function.comp, hth]
    field_simp
    try ring

theorem St_inv2 {V V1 : ℝ → ℝ} {V2 x : ℝ} (h0 : ∀ x, 0 < V x) (h1 : ∀ x, HasDerivAt V (V1 x) x)
    (h2 : HasDerivAt V1 V2 x) : E_G (fun x => (V x)⁻¹) x = (V x * V2 - V1 x ^ 2) / (2 * V x ^ 3) := by
  have hd : deriv (fun x => (V x)⁻¹) = fun x => -V1 x / V x ^ 2 :=
    funext fun x => ((h1 x).fun_inv (h0 x).ne').deriv
  have hV := (h0 x).ne'
  have hd2 : deriv (fun x => -V1 x / V x ^ 2) x = (2 * V1 x ^ 2 - V x * V2) / V x ^ 3 := by
    refine ((h2.fun_neg.fun_div ((h1 x).fun_pow 2) (pow_ne_zero 2 hV)).congr_deriv ?_).deriv
    push_cast
    rw [pow_one]
    field_simp
    ring
  unfold E_G
  rw [hd, hd2]
  field_simp
  ring

theorem St_Galg {c s f0 f1 f2 : ℝ} (hc : c ≠ 0) (h : c ^ 2 = s ^ 2 + 1) :
    c ^ 2 * f0 * (2 * (c ^ 2 + s ^ 2) * f0 + 2 * (s / c) * f1 + f2 / c ^ 2) - (2 * c * s * f0 + f1) ^ 2 =
      c ^ 2 * (2 * f0 ^ 2 + f0 * ((1 - (s / c) ^ 2) * f2 - 2 * (s / c) * f1)
        - (1 - (s / c) ^ 2) * f1 ^ 2 - 2 * 0 * f0) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t * c := ⟨s / c, by field_simp⟩
  obtain ⟨g, rfl⟩ : ∃ g, f2 = g * c ^ 2 := ⟨f2 / c ^ 2, by field_simp⟩
  rw [mul_div_cancel_right₀ _ hc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hc)]
  linear_combination (2 * c ^ 2 * f0 ^ 2 - f0 * g * c ^ 2 + f1 ^ 2) * h

theorem St_lam {b : ℝ} {f : ℝ → ℝ} (hf : E_Prof b f) (x : ℝ) :
    deriv (E_lam f) x = -(2 * Real.cosh x * Real.sinh x * f (Real.tanh x) + deriv f (Real.tanh x)) /
      (Real.cosh x ^ 2 * f (Real.tanh x)) ^ 2 :=
  ((St_v hf x).2.1.fun_inv (St_v hf x).1.ne').deriv

theorem St_G {b : ℝ} {f : ℝ → ℝ} (hf : E_Prof b f) (x : ℝ) : 0 < E_G (E_lam f) x := by
  obtain ⟨hV, h1, h2⟩ := St_v hf x
  have hk := hf.kpos _ ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩
  have hc := Real.cosh_pos x
  have h3 := St_inv2 (fun x => (St_v hf x).1) (fun x => (St_v hf x).2.1) h2
  have h4 : E_G (E_lam f) x = Real.cosh x ^ 2 * rhs 0 f (Real.tanh x) /
      (2 * (Real.cosh x ^ 2 * f (Real.tanh x)) ^ 3) := by
    refine Eq.trans h3 ?_
    congr 1
    unfold rhs
    rw [Real.tanh_eq_sinh_div_cosh]
    exact St_Galg hc.ne' (Real.cosh_sq x)
  rw [h4]
  positivity

theorem St_smooth {b : ℝ} {f : ℝ → ℝ} (hf : E_Prof b f) : ContDiff ℝ ∞ (E_lam f) := by
  have hb := hf.hb
  have ht : ContDiff ℝ ∞ Real.tanh := by
    have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [e]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'
  refine ContDiff.fun_inv ?_ fun x => (St_v hf x).1.ne'
  refine (Real.contDiff_cosh.pow 2).mul ?_
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (hf.smooth.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [Real.neg_one_lt_tanh x],
    by linarith [Real.tanh_lt_one x]⟩)).comp x ht.contDiffAt

theorem St_tanh_top : Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 : Filter.Tendsto (fun x : ℝ => (1 - Real.exp (-x) ^ 2) / (1 + Real.exp (-x) ^ 2)) Filter.atTop
      (nhds ((1 - 0 ^ 2) / (1 + 0 ^ 2))) :=
    (tendsto_const_nhds.sub (h1.pow 2)).div (tendsto_const_nhds.add (h1.pow 2)) (by norm_num)
  refine (h2.congr fun x => ?_).trans (le_of_eq (by norm_num))
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have := (Real.exp_pos x).ne'
  field_simp

theorem St_tanh_bot : Filter.Tendsto Real.tanh Filter.atBot (nhds (-1)) := by
  have h := (St_tanh_top.comp Filter.tendsto_neg_atBot_atTop).neg
  refine h.congr fun x => ?_
  simp [Real.tanh_neg]

theorem St_lims {b : ℝ} {f : ℝ → ℝ} (hf : E_Prof b f) :
    Filter.Tendsto (E_c (E_lam f)) Filter.atBot (nhds 1) ∧
    Filter.Tendsto (E_c (E_lam f)) Filter.atTop (nhds (-1)) ∧
    Filter.Tendsto (E_lam f) Filter.atBot (nhds 0) ∧ Filter.Tendsto (E_lam f) Filter.atTop (nhds 0) := by
  have hb := hf.hb
  have hs1 : ∀ x, 1 - Real.tanh x ^ 2 = (Real.cosh x ^ 2)⁻¹ := fun x => by
    have hc := (Real.cosh_pos x).ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linarith [Real.cosh_sq x]
  have e1 : ∀ x, (1 - Real.tanh x ^ 2) * (f (Real.tanh x))⁻¹ = E_lam f x := fun x => by
    rw [hs1, E_lam, mul_inv]
  have e2 : ∀ x, -Real.tanh x - (1 - Real.tanh x ^ 2) * deriv f (Real.tanh x) * (2 * f (Real.tanh x))⁻¹ =
      E_c (E_lam f) x := fun x => by
    have hfp : 0 < f (Real.tanh x) := hf.pos _ ⟨(Real.neg_one_lt_tanh x).le, (Real.tanh_lt_one x).le⟩
    have hc := (Real.cosh_pos x).ne'
    have hf' := hfp.ne'
    rw [hs1, E_c, St_lam hf, E_lam]
    generalize f (Real.tanh x) = f0 at *
    generalize deriv f (Real.tanh x) = f1 at *
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  have hcont : ∀ z ∈ Icc (-1:ℝ) 1, ContinuousAt f z ∧ ContinuousAt (deriv f) z := fun z hz => by
    have hz' : z ∈ Ioo (-b) b := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact ⟨(hf.smooth.contDiffAt (isOpen_Ioo.mem_nhds hz')).continuousAt,
      (((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hf.smooth).2.contDiffAt
      (isOpen_Ioo.mem_nhds hz')).continuousAt⟩
  have hL : ∀ z ∈ Icc (-1:ℝ) 1, ContinuousAt (fun z => (1 - z ^ 2) * (f z)⁻¹) z := fun z hz =>
    (continuousAt_const.sub (continuousAt_id.pow 2)).mul ((hcont z hz).1.inv₀ (hf.pos z hz).ne')
  have hC : ∀ z ∈ Icc (-1:ℝ) 1, ContinuousAt (fun z => -z - (1 - z ^ 2) * deriv f z * (2 * f z)⁻¹) z := fun z hz =>
    continuousAt_id.neg.sub (((continuousAt_const.sub (continuousAt_id.pow 2)).mul (hcont z hz).2).mul
      ((continuousAt_const.mul (hcont z hz).1).inv₀ (mul_pos two_pos (hf.pos z hz)).ne'))
  have m1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have m2 : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨le_rfl, by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (hC _ m2).tendsto.comp St_tanh_bot
    refine (h.congr e2).trans (le_of_eq ?_)
    norm_num
  · have h := (hC _ m1).tendsto.comp St_tanh_top
    refine (h.congr e2).trans (le_of_eq ?_)
    norm_num
  · have h := (hL _ m2).tendsto.comp St_tanh_bot
    refine (h.congr e1).trans (le_of_eq ?_)
    norm_num
  · have h := (hL _ m1).tendsto.comp St_tanh_top
    refine (h.congr e1).trans (le_of_eq ?_)
    norm_num

theorem St_exp (A B v : Ambient) : (E_ip A A * E_ip B B - E_ip A B ^ 2) • v = E_ip v (E_cr A B) • E_cr A B
    + (E_ip v A * E_ip B B - E_ip v B * E_ip A B) • A + (E_ip v B * E_ip A A - E_ip v A * E_ip A B) • B := by
  have e0 : E_cr A B 0 = A 1 * B 2 - A 2 * B 1 := rfl
  have e1 : E_cr A B 1 = A 2 * B 0 - A 0 * B 2 := rfl
  have e2 : E_cr A B 2 = A 0 * B 1 - A 1 * B 0 := rfl
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  unfold E_ip
  rw [e0, e1, e2]
  fin_cases i
  · show _ * v 0 = _ * E_cr A B 0 + _ * A 0 + _ * B 0
    rw [e0]; ring
  · show _ * v 1 = _ * E_cr A B 1 + _ * A 1 + _ * B 1
    rw [e1]; ring
  · show _ * v 2 = _ * E_cr A B 2 + _ * A 2 + _ * B 2
    rw [e2]; ring

theorem St_smul (c : ℝ) (a b : Ambient) : E_ip (c • a) b = c * E_ip a b := by
  unfold E_ip; simp only [PiLp.smul_apply, smul_eq_mul]; ring
theorem St_comm (a b : Ambient) : E_ip a b = E_ip b a := by unfold E_ip; ring

theorem St_nor {A B v : Ambient} {g : ℝ} (hg : 0 < g) (hA : E_ip A A = g) (hB : E_ip B B = g) (hAB : E_ip A B = 0)
    (hvA : E_ip v A = 0) (hvB : E_ip v B = 0) (hv : E_ip v v = 1) :
    v = g⁻¹ • E_cr A B ∨ v = -(g⁻¹ • E_cr A B) := by
  have h := St_exp A B v
  rw [hA, hB, hAB, hvA, hvB] at h
  simp only [zero_mul, mul_zero, sub_zero, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h
  have h1 := congrArg (fun a => E_ip a v) h
  simp only [St_smul, hv] at h1
  rw [St_comm (E_cr A B) v] at h1
  have hv' : v = (g * g)⁻¹ • ((g * g) • v) := by
    rw [smul_smul, inv_mul_cancel₀ (mul_pos hg hg).ne', one_smul]
  have h2 : (E_ip v (E_cr A B) - g) * (E_ip v (E_cr A B) + g) = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    rw [hv', h, sub_eq_zero.mp h3, smul_smul]
    congr 1
    field_simp
  · right
    rw [hv', h, eq_neg_of_add_eq_zero_left h3, smul_smul, ← neg_smul]
    congr 1
    field_simp

theorem St_surj {Y : Ambient → Ambient} {f : ℝ → ℝ} (hY : E_Iso f Y) (p : Ambient) (hp : ¬ (p 0 = 0 ∧ p 1 = 0)) :
    ∃ q, E_X Y q = Y p := by
  have hw : (⟨p 0, p 1⟩ : ℂ) ≠ 0 := fun h => hp ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  have hr : 0 < ‖(⟨p 0, p 1⟩ : ℂ)‖ := norm_pos_iff.mpr hw
  have hp0 : p ≠ 0 := fun h => hp (by rw [h]; exact ⟨rfl, rfl⟩)
  refine ⟨(Real.arsinh (p 2 / ‖(⟨p 0, p 1⟩ : ℂ)‖), Complex.arg ⟨p 0, p 1⟩), ?_⟩
  rw [← hY.hom p hp0 _ (inv_pos.mpr hr), E_X]
  congr 1
  ext i
  rw [PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · show Real.cos (Complex.arg ⟨p 0, p 1⟩) = _ * p 0
    rw [Complex.cos_arg hw, div_eq_inv_mul]
  · show Real.sin (Complex.arg ⟨p 0, p 1⟩) = _ * p 1
    rw [Complex.sin_arg, div_eq_inv_mul]
  · show Real.sinh (Real.arsinh (p 2 / ‖(⟨p 0, p 1⟩ : ℂ)‖)) = _ * p 2
    rw [Real.sinh_arsinh, div_eq_inv_mul]

theorem St_hmin {b : ℝ} {f : ℝ → ℝ} {Y : Ambient → Ambient} (hf : E_Prof b f) (hY : E_Iso f Y) :
    ∃ O a₁ a₂ : Ambient, ∀ v : Ambient, ‖v‖ = 1 → v ≠ a₁ → v ≠ -a₁ → v ≠ a₂ → v ≠ -a₂ →
      ∃ q, (∀ q', E_ip (E_X Y q) v ≤ E_ip (E_X Y q') v) ∧ E_ip (E_X Y q) v ≤ E_ip O v := by
  let e1 : Ambient := !₂[1, 0, 0]
  let e2 : Ambient := !₂[0, 1, 0]
  let e3 : Ambient := !₂[0, 0, 1]
  let a : Ambient → Ambient := fun p => (f (p 2))⁻¹⁻¹ • E_cr (fderiv ℝ Y p e1) (fderiv ℝ Y p e2)
  have he3 : ‖e3‖ = 1 := by
    have h : E_ip e3 e3 = 1 := by show (0:ℝ) * 0 + 0 * 0 + 1 * 1 = 1; norm_num
    rw [St_nrm] at h
    nlinarith [norm_nonneg e3]
  refine ⟨Y e3, a e3, a (-e3), fun v hv h1 h2 h3 h4 => ?_⟩
  have hne : ∀ u : Ambient, ‖u‖ = 1 → u ≠ 0 := fun u hu => norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hcont : ContinuousOn (fun u => E_ip (Y u) v) (Metric.sphere (0 : Ambient) 1) := by
    simp only [St_ipi]
    refine ContinuousOn.inner (hY.smooth.continuousOn.mono fun u hu => ?_) continuousOn_const
    exact hne u (by simpa using hu)
  obtain ⟨p, hp, hmin⟩ := (isCompact_sphere (0 : Ambient) 1).exists_isMinOn ⟨e3, by simpa using he3⟩ hcont
  have hp1 : ‖p‖ = 1 := by simpa using hp
  have hall : ∀ u, u ≠ 0 → E_ip (Y p) v ≤ E_ip (Y u) v := fun u hu => by
    have hn := norm_pos_iff.mpr hu
    rw [← hY.hom u hu _ (inv_pos.mpr hn)]
    refine hmin ?_
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  by_cases hpp : p 0 = 0 ∧ p 1 = 0
  · exfalso
    have hd : DifferentiableAt ℝ Y p :=
      (hY.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds (hne p hp1))).differentiableAt (by simp)
    have hloc : IsLocalMin (fun u => @inner ℝ Ambient inferInstance (Y u) v) p := by
      filter_upwards [isOpen_ne.mem_nhds (hne p hp1)] with u hu
      rw [← St_ipi, ← St_ipi]
      exact hall u hu
    have hz : ∀ w, E_ip v (fderiv ℝ Y p w) = 0 := fun w => by
      have h5 := (hd.hasFDerivAt.inner ℝ (hasFDerivAt_const v p)).fderiv.symm.trans hloc.fderiv_eq_zero
      have h6 := congrArg (fun L : Ambient →L[ℝ] ℝ => L w) h5
      rw [St_comm, St_ipi]
      simpa using h6
    have hp2 : p 2 = 1 ∨ p 2 = -1 := by
      have h5 := St_nrm p
      rw [hp1, E_ip, hpp.1, hpp.2] at h5
      have h6 : (p 2 - 1) * (p 2 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h6 with h | h
      · left; linarith
      · right; linarith
    have hfp : 0 < f (p 2) := hf.pos _ (by rcases hp2 with h | h <;> rw [h] <;> constructor <;> norm_num)
    have o1 : E_ip p e1 = 0 := by show p 0 * 1 + p 1 * 0 + p 2 * 0 = 0; rw [hpp.1]; ring
    have o2 : E_ip p e2 = 0 := by show p 0 * 0 + p 1 * 1 + p 2 * 0 = 0; rw [hpp.2]; ring
    have m1 : E_ip e1 e1 = 1 := by show (1:ℝ) * 1 + 0 * 0 + 0 * 0 = 1; norm_num
    have m2 : E_ip e2 e2 = 1 := by show (0:ℝ) * 0 + 1 * 1 + 0 * 0 = 1; norm_num
    have m3 : E_ip e1 e2 = 0 := by show (1:ℝ) * 0 + 0 * 1 + 0 * 0 = 0; norm_num
    have key : v = a p ∨ v = -a p := St_nor (inv_pos.mpr hfp)
      (by rw [hY.metric p hp1 _ _ o1 o1, m1, mul_one]) (by rw [hY.metric p hp1 _ _ o2 o2, m2, mul_one])
      (by rw [hY.metric p hp1 _ _ o1 o2, m3, mul_zero]) (hz _) (hz _) (by rw [St_nrm, hv]; norm_num)
    have hpe : p = e3 ∨ p = -e3 := by
      rcases hp2 with h | h
      · left; ext i; fin_cases i
        · exact hpp.1
        · exact hpp.2
        · exact h
      · right; ext i; fin_cases i
        · exact hpp.1.trans neg_zero.symm
        · exact hpp.2.trans neg_zero.symm
        · exact h
    rcases hpe with h | h <;> rw [h] at key <;> rcases key with k | k
    · exact h1 k
    · exact h2 k
    · exact h3 k
    · exact h4 k
  · obtain ⟨q, hq⟩ := St_surj hY p hpp
    refine ⟨q, fun q' => ?_, ?_⟩
    · rw [hq, St_X hY]
      exact hall _ (St_P0 q')
    · rw [hq]
      exact hall _ (hne _ he3)

theorem St_cont {Y : Ambient → Ambient} {f : ℝ → ℝ} (hY : E_Iso f Y) :
    ContDiffOn ℝ ∞ (fderiv ℝ Y) {0}ᶜ := hY.smooth.fderiv_of_isOpen isOpen_compl_singleton (by simp)

theorem St_self {Y : Ambient → Ambient} {f : ℝ → ℝ} (hY : E_Iso f Y) {p : Ambient} (hp : p ≠ 0) :
    fderiv ℝ Y p p = 0 := by
  have hd : HasFDerivAt Y (fderiv ℝ Y p) ((1:ℝ) • p) := by
    rw [one_smul]
    exact ((hY.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => s • p) ((1:ℝ) • p) 1 := (hasDerivAt_id (1:ℝ)).smul_const p
  have h2 := hd.comp_hasDerivAt (1:ℝ) h1
  have h3 : (Y ∘ fun s : ℝ => s • p) =ᶠ[nhds 1] fun _ => Y p := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (0:ℝ) < 1 from one_pos)] with s hs
    exact hY.hom p hp s hs
  have h4 := h2.unique ((hasDerivAt_const (1:ℝ) (Y p)).congr_of_eventuallyEq h3)
  rwa [one_smul] at h4

theorem St_sr (c : ℝ) (a b : Ambient) : E_ip a (c • b) = c * E_ip a b := by
  unfold E_ip; simp only [PiLp.smul_apply, smul_eq_mul]; ring
theorem St_sl (c : ℝ) (a b : Ambient) : E_ip (c • a) b = c * E_ip a b := by
  unfold E_ip; simp only [PiLp.smul_apply, smul_eq_mul]; ring
theorem St_al (a b c : Ambient) : E_ip (a + b) c = E_ip a c + E_ip b c := by
  unfold E_ip; simp only [PiLp.add_apply]; ring
theorem St_c1 (A B : Ambient) : E_ip A (E_cr A B) = 0 := by
  show A 0 * (A 1 * B 2 - A 2 * B 1) + A 1 * (A 2 * B 0 - A 0 * B 2) + A 2 * (A 0 * B 1 - A 1 * B 0) = 0; ring
theorem St_c2 (A B : Ambient) : E_ip B (E_cr A B) = 0 := by
  show B 0 * (A 1 * B 2 - A 2 * B 1) + B 1 * (A 2 * B 0 - A 0 * B 2) + B 2 * (A 0 * B 1 - A 1 * B 0) = 0; ring
theorem St_cc (A B : Ambient) : E_ip (E_cr A B) (E_cr A B) = E_ip A A * E_ip B B - E_ip A B ^ 2 := by
  show (A 1 * B 2 - A 2 * B 1) * (A 1 * B 2 - A 2 * B 1) + (A 2 * B 0 - A 0 * B 2) * (A 2 * B 0 - A 0 * B 2)
    + (A 0 * B 1 - A 1 * B 0) * (A 0 * B 1 - A 1 * B 0) = _
  unfold E_ip; ring

/-- the image of the differential is orthogonal to the normal -/
theorem St_tan {b : ℝ} {f : ℝ → ℝ} {Y : Ambient → Ambient} (hf : E_Prof b f) (hY : E_Iso f Y)
    (q : ℝ × ℝ) (w : Ambient) : E_ip (fderiv ℝ Y (St_P q) w) (E_n (E_lam f) (E_X Y) q) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := St_ips q
  have hc := pow_pos (Real.cosh_pos q.1) 2
  have hx := congrArg (fderiv ℝ Y (St_P q)) (St_exp (St_x q) (St_y q) w)
  rw [h7, h4, h5, h6] at hx
  simp only [map_add, map_smul, St_self hY (St_P0 q), smul_zero, zero_add] at hx
  have hy := congrArg (fun a => E_ip a (E_n (E_lam f) (E_X Y) q)) hx
  have n1 : E_ip (fderiv ℝ Y (St_P q) (St_x q)) (E_n (E_lam f) (E_X Y) q) = 0 := by
    rw [E_n, (St_dX hY).1, (St_dX hY).2, St_sr, St_c1, mul_zero]
  have n2 : E_ip (fderiv ℝ Y (St_P q) (St_y q)) (E_n (E_lam f) (E_X Y) q) = 0 := by
    rw [E_n, (St_dX hY).1, (St_dX hY).2, St_sr, St_c2, mul_zero]
  simp only [St_al, St_sl, n1, n2, mul_zero, add_zero] at hy
  refine (mul_eq_zero.mp hy).resolve_left ?_
  have := inv_pos.mpr hc
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  positivity

theorem St_n1 {b : ℝ} {f : ℝ → ℝ} {Y : Ambient → Ambient} (hS : E_Surf (E_lam f) (E_X Y)) (q : ℝ × ℝ) :
    ‖E_n (E_lam f) (E_X Y) q‖ = 1 := by
  have h0 := hS.lam_pos q.1
  have h : E_ip (E_n (E_lam f) (E_X Y) q) (E_n (E_lam f) (E_X Y) q) = 1 := by
    rw [E_n, St_sl, St_sr, St_cc, hS.g11, hS.g12, hS.g22]
    field_simp
    ring
  rw [St_nrm] at h
  nlinarith [norm_nonneg (E_n (E_lam f) (E_X Y) q)]

theorem St_dd {Y : Ambient → Ambient} {f : ℝ → ℝ} (hY : E_Iso f Y) (q e : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ Y (St_P q) (St_y q)) q e =
      fderiv ℝ (fderiv ℝ Y) (St_P q) (fderiv ℝ St_P q e) (St_y q) + fderiv ℝ Y (St_P q) (fderiv ℝ St_y q e) := by
  have h1 : HasFDerivAt (fderiv ℝ Y) (fderiv ℝ (fderiv ℝ Y) (St_P q)) (St_P q) :=
    (((St_cont hY).contDiffAt (isOpen_compl_singleton.mem_nhds (St_P0 q))).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt St_P (fderiv ℝ St_P q) q := (St_sm.1.differentiable (by simp) q).hasFDerivAt
  have h3 : HasFDerivAt St_y (fderiv ℝ St_y q) q := (St_sm.2.2.differentiable (by simp) q).hasFDerivAt
  have h4 := ((h1.comp q h2).clm_apply h3).fderiv
  refine (congrArg (fun L : ℝ × ℝ →L[ℝ] Ambient => L e) h4).trans ?_
  simp [add_comm]

theorem St_bdd {b : ℝ} {f : ℝ → ℝ} {Y : Ambient → Ambient} (hf : E_Prof b f) (hY : E_Iso f Y)
    (hS : E_Surf (E_lam f) (E_X Y)) : ∃ C : ℝ, ∀ q, ‖E_X Y q‖ ≤ C ∧
      |E_M (E_lam f) (E_X Y) q| ≤ C * E_lam f q.1 ∧ |E_N (E_lam f) (E_X Y) q| ≤ C * E_lam f q.1 := by
  have hsub : Metric.sphere (0 : Ambient) 1 ⊆ {0}ᶜ := fun u hu => by
    have h1 : ‖u‖ = 1 := by simpa using hu
    exact norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)
  have hPs : ∀ q, St_P q ∈ Metric.sphere (0 : Ambient) 1 := fun q => by simpa using St_P1 q
  obtain ⟨K0, hK0⟩ := (isCompact_sphere (0 : Ambient) 1).exists_bound_of_continuousOn
    (hY.smooth.continuousOn.mono hsub)
  obtain ⟨K2, hK2⟩ := (isCompact_sphere (0 : Ambient) 1).exists_bound_of_continuousOn
    (((St_cont hY).fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)).continuousOn.mono hsub)
  have hb := hf.hb
  obtain ⟨K1, hK1⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hf.smooth.continuousOn.mono fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have k0 : 0 ≤ K0 := (norm_nonneg _).trans (hK0 _ (hPs 0))
  have k2 : 0 ≤ K2 := (norm_nonneg _).trans (hK2 _ (hPs 0))
  have k1 : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0 ⟨by norm_num, by norm_num⟩)
  have hc : ∀ q : ℝ × ℝ, (Real.cosh q.1 ^ 2)⁻¹ ≤ K1 * E_lam f q.1 := fun q => by
    have hz : Real.tanh q.1 ∈ Icc (-1:ℝ) 1 := ⟨(Real.neg_one_lt_tanh q.1).le, (Real.tanh_lt_one q.1).le⟩
    have h1 := hf.pos _ hz
    have h2 : f (Real.tanh q.1) ≤ K1 := (le_abs_self _).trans (hK1 _ hz)
    have h3 := inv_pos.mpr (pow_pos (Real.cosh_pos q.1) 2)
    have h4 : (Real.cosh q.1 ^ 2)⁻¹ = f (Real.tanh q.1) * E_lam f q.1 := by
      rw [E_lam]
      have := (Real.cosh_pos q.1).ne'
      field_simp
    rw [h4]
    exact mul_le_mul_of_nonneg_right h2 (hS.lam_pos q.1).le
  have hnx : ∀ q, ‖St_x q‖ ^ 2 = (Real.cosh q.1 ^ 2)⁻¹ := fun q => by rw [← St_nrm, (St_ips q).2.2.2.1]
  have hny : ∀ q, ‖St_y q‖ ^ 2 = (Real.cosh q.1 ^ 2)⁻¹ := fun q => by rw [← St_nrm, (St_ips q).2.2.2.2.2.1]
  have main : ∀ q (u w : Ambient), ‖u‖ ^ 2 = (Real.cosh q.1 ^ 2)⁻¹ →
      |E_ip (fderiv ℝ (fderiv ℝ Y) (St_P q) u (St_y q) + fderiv ℝ Y (St_P q) w) (E_n (E_lam f) (E_X Y) q)| ≤
        (K0 + K2 * K1) * E_lam f q.1 := fun q u w hu => by
    rw [St_al, St_tan hf hY, add_zero, St_ipi]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [St_n1 (b := b) hS, mul_one]
    have h1 : ‖fderiv ℝ (fderiv ℝ Y) (St_P q) u (St_y q)‖ ≤ K2 * ‖u‖ * ‖St_y q‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hK2 _ (hPs q)) (norm_nonneg _)))
        (norm_nonneg _))
    have h2 : ‖u‖ * ‖St_y q‖ ≤ (Real.cosh q.1 ^ 2)⁻¹ := by
      nlinarith [sq_nonneg (‖u‖ - ‖St_y q‖), hny q]
    have h3 : K2 * (‖u‖ * ‖St_y q‖) ≤ K2 * (K1 * E_lam f q.1) :=
      mul_le_mul_of_nonneg_left (h2.trans (hc q)) k2
    have h4 := mul_nonneg k0 (hS.lam_pos q.1).le
    nlinarith
  refine ⟨K0 + K2 * K1, fun q => ⟨?_, ?_, ?_⟩⟩
  · rw [St_X hY]
    have := hK0 _ (hPs q)
    nlinarith [mul_nonneg k2 k1]
  · rw [E_M, (St_dX hY).2, E_dx, St_dd hY]
    refine main q _ _ ?_
    have h : fderiv ℝ St_P q (1, 0) = St_x q := (St_dP q).1
    rw [h, hnx]
  · rw [E_N, (St_dX hY).2, E_dy, St_dd hY]
    refine main q _ _ ?_
    have h : fderiv ℝ St_P q (0, 1) = St_y q := (St_dP q).2
    rw [h, hny]

/-- everything the abstract surface lemmas need, from a profile and an isometric embedding -/
theorem E_setup {b : ℝ} {f : ℝ → ℝ} {Y : Ambient → Ambient} (hf : E_Prof b f) (hY : E_Iso f Y) :
    E_Surf (E_lam f) (E_X Y) ∧ (∀ x, 0 < E_G (E_lam f) x) ∧
    Filter.Tendsto (E_c (E_lam f)) Filter.atBot (nhds 1) ∧
    Filter.Tendsto (E_c (E_lam f)) Filter.atTop (nhds (-1)) ∧
    Filter.Tendsto (E_lam f) Filter.atBot (nhds 0) ∧ Filter.Tendsto (E_lam f) Filter.atTop (nhds 0) ∧
    (∃ O a₁ a₂ : Ambient, ∀ v : Ambient, ‖v‖ = 1 → v ≠ a₁ → v ≠ -a₁ → v ≠ a₂ → v ≠ -a₂ →
      ∃ q, (∀ q', E_ip (E_X Y q) v ≤ E_ip (E_X Y q') v) ∧ E_ip (E_X Y q) v ≤ E_ip O v) ∧
    ∃ C : ℝ, ∀ q, ‖E_X Y q‖ ≤ C ∧ |E_M (E_lam f) (E_X Y) q| ≤ C * E_lam f q.1 ∧
      |E_N (E_lam f) (E_X Y) q| ≤ C * E_lam f q.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := St_lims hf
  have hS := St_surf hf hY (St_smooth hf)
  exact ⟨hS, St_G hf, h1, h2, h3, h4, St_hmin hf hY, St_bdd hf hY hS⟩


lemma E3_co {f : ℝ × ℝ → Ambient} (hf : Differentiable ℝ f) (q : ℝ × ℝ) (i : Fin 3) :
    HasFDerivAt (fun q => f q i) ((EuclideanSpace.proj i : Ambient →L[ℝ] ℝ).comp (fderiv ℝ f q)) q :=
  ((EuclideanSpace.proj i : Ambient →L[ℝ] ℝ).hasFDerivAt).comp q (hf q).hasFDerivAt

lemma E3_ip_fd {f g : ℝ × ℝ → Ambient} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (q v : ℝ × ℝ) :
    fderiv ℝ (fun q => E_ip (f q) (g q)) q v
      = E_ip (fderiv ℝ f q v) (g q) + E_ip (f q) (fderiv ℝ g q v) := by
  have h := (((E3_co hf q 0).mul (E3_co hg q 0)).add ((E3_co hf q 1).mul (E3_co hg q 1))).add
    ((E3_co hf q 2).mul (E3_co hg q 2))
  have h2 : HasFDerivAt (fun q => E_ip (f q) (g q)) _ q := h
  rw [h2.fderiv]
  simp [E_ip]
  ring

lemma E3_lam_fd {l : ℝ → ℝ} (hl : Differentiable ℝ l) (q v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => l q.1) q v = deriv l q.1 * v.1 := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => l q.1) _ q :=
    (hl q.1).hasDerivAt.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  rw [h.fderiv]
  simp [mul_comm]

lemma E3_fd_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V}
    (hf : ContDiff ℝ ∞ f) (v : ℝ × ℝ) : ContDiff ℝ ∞ (fun q => fderiv ℝ f q v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma E3_dx_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (E_dx f) := E3_fd_smooth hf (1, 0)
lemma E3_dy_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (E_dy f) := E3_fd_smooth hf (0, 1)

lemma E3_comm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V}
    (hf : ContDiff ℝ ∞ f) (q : ℝ × ℝ) : E_dy (E_dx f) q = E_dx (E_dy f) q := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) q :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) q
  have hs : IsSymmSndFDerivAt ℝ f q := hf.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))
  have e : ∀ v w : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ f q v) q w = fderiv ℝ (fderiv ℝ f) q w v := by
    intro v w
    have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v q)
    rw [this.fderiv]
    simp
  show fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) q (0, 1) = fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) q (1, 0)
  rw [e, e]
  exact hs _ _

lemma E3_ip_smooth {f g : ℝ × ℝ → Ambient} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun q => E_ip (f q) (g q)) := by
  have hf' := contDiff_euclidean.1 hf
  have hg' := contDiff_euclidean.1 hg
  unfold E_ip
  exact (((hf' 0).mul (hg' 0)).add ((hf' 1).mul (hg' 1))).add ((hf' 2).mul (hg' 2))

lemma E3_cr_smooth {f g : ℝ × ℝ → Ambient} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun q => E_cr (f q) (g q)) := by
  have hf' := contDiff_euclidean.1 hf
  have hg' := contDiff_euclidean.1 hg
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact ((hf' 1).mul (hg' 2)).sub ((hf' 2).mul (hg' 1))
  · exact ((hf' 2).mul (hg' 0)).sub ((hf' 0).mul (hg' 2))
  · exact ((hf' 0).mul (hg' 1)).sub ((hf' 1).mul (hg' 0))

lemma E3_n_smooth {lam : ℝ → ℝ} {X : ℝ × ℝ → Ambient} (h : E_Surf lam X) :
    ContDiff ℝ ∞ (E_n lam X) := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (lam q.1)⁻¹) :=
    (h.lam_smooth.comp contDiff_fst).inv fun q => (h.lam_pos q.1).ne'
  exact h1.smul (E3_cr_smooth (E3_dx_smooth h.smooth) (E3_dy_smooth h.smooth))

theorem E_smooth {lam : ℝ → ℝ} {X : ℝ × ℝ → Ambient} (h : E_Surf lam X) :
    ContDiff ℝ ∞ (E_n lam X) ∧ ContDiff ℝ ∞ (E_L lam X) ∧ ContDiff ℝ ∞ (E_M lam X) ∧
      ContDiff ℝ ∞ (E_N lam X) := by
  have hn := E3_n_smooth h
  have hx := E3_dx_smooth h.smooth
  have hy := E3_dy_smooth h.smooth
  exact ⟨hn, E3_ip_smooth (E3_dx_smooth hx) hn, E3_ip_smooth (E3_dx_smooth hy) hn,
    E3_ip_smooth (E3_dy_smooth hy) hn⟩

/-- algebra: orthogonal frame -/
lemma E3_alg_n {l : ℝ} (hl : 0 < l) {a b : Ambient} (ha : E_ip a a = l) (hb : E_ip b b = l)
    (hab : E_ip a b = 0) : E_ip (l⁻¹ • E_cr a b) (l⁻¹ • E_cr a b) = 1 ∧ E_ip (l⁻¹ • E_cr a b) a = 0 ∧
      E_ip (l⁻¹ • E_cr a b) b = 0 := by
  have k : E_ip (E_cr a b) (E_cr a b) = E_ip a a * E_ip b b - E_ip a b ^ 2 := by
    simp [E_ip, E_cr]; ring
  rw [ha, hb, hab] at k
  refine ⟨?_, ?_, ?_⟩
  · have : E_ip (l⁻¹ • E_cr a b) (l⁻¹ • E_cr a b) = l⁻¹ * l⁻¹ * E_ip (E_cr a b) (E_cr a b) := by
      simp [E_ip]; ring
    rw [this, k]; field_simp; ring
  · simp [E_ip, E_cr]; ring
  · simp [E_ip, E_cr]; ring

lemma E3_alg_exp {l : ℝ} (hl : 0 < l) {a b : Ambient} (ha : E_ip a a = l) (hb : E_ip b b = l)
    (hab : E_ip a b = 0) (w : Ambient) :
    w = (E_ip w a / l) • a + (E_ip w b / l) • b + E_ip w (l⁻¹ • E_cr a b) • (l⁻¹ • E_cr a b) := by
  have h3 : E_ip w (l⁻¹ • E_cr a b) = l⁻¹ * E_ip w (E_cr a b) := by simp [E_ip]; ring
  rw [h3]
  have k : ∀ i, (E_ip a a * E_ip b b - E_ip a b ^ 2) * w i =
      E_ip w a * (E_ip b b * a i - E_ip a b * b i) + E_ip w b * (E_ip a a * b i - E_ip a b * a i)
       + E_ip w (E_cr a b) * E_cr a b i := by
    intro i
    fin_cases i <;> simp [E_ip, E_cr] <;> ring
  rw [ha, hb, hab] at k
  ext i
  have := k i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  linear_combination this

lemma E3_ip_comm (a b : Ambient) : E_ip a b = E_ip b a := by simp [E_ip]; ring
lemma E3_ip_add (a b c : Ambient) : E_ip (a + b) c = E_ip a c + E_ip b c := by simp [E_ip]; ring
lemma E3_ip_sub (a b c : Ambient) : E_ip (a - b) c = E_ip a c - E_ip b c := by simp [E_ip]; ring
lemma E3_ip_smul (r : ℝ) (a c : Ambient) : E_ip (r • a) c = r * E_ip a c := by simp [E_ip]; ring

lemma E3_ip_addr (a b c : Ambient) : E_ip c (a + b) = E_ip c a + E_ip c b := by simp [E_ip]; ring
lemma E3_ip_subr (a b c : Ambient) : E_ip c (a - b) = E_ip c a - E_ip c b := by simp [E_ip]; ring
lemma E3_ip_smulr (r : ℝ) (a c : Ambient) : E_ip c (r • a) = r * E_ip c a := by simp [E_ip]; ring

/-- first order relations -/
lemma E3_rel {lam : ℝ → ℝ} {X : ℝ × ℝ → Ambient} (h : E_Surf lam X) (q : ℝ × ℝ) :
    E_ip (E_dx (E_dx X) q) (E_dx X q) = deriv lam q.1 / 2 ∧ E_ip (E_dx (E_dx X) q) (E_dy X q) = 0 ∧
    E_ip (E_dx (E_dy X) q) (E_dx X q) = 0 ∧ E_ip (E_dx (E_dy X) q) (E_dy X q) = deriv lam q.1 / 2 ∧
    E_ip (E_dy (E_dy X) q) (E_dx X q) = -(deriv lam q.1 / 2) ∧ E_ip (E_dy (E_dy X) q) (E_dy X q) = 0 := by
  have hx := (E3_dx_smooth h.smooth).differentiable (by simp)
  have hy := (E3_dy_smooth h.smooth).differentiable (by simp)
  have hl := h.lam_smooth.differentiable (by simp)
  have c := E3_comm h.smooth q
  have a1 := E3_ip_fd hx hx q (1, 0)
  have a2 := E3_ip_fd hx hx q (0, 1)
  have b1 := E3_ip_fd hx hy q (1, 0)
  have b2 := E3_ip_fd hx hy q (0, 1)
  have c1 := E3_ip_fd hy hy q (1, 0)
  have c2 := E3_ip_fd hy hy q (0, 1)
  rw [show (fun q => E_ip (E_dx X q) (E_dx X q)) = fun q => lam q.1 from funext h.g11, E3_lam_fd hl] at a1 a2
  rw [show (fun q => E_ip (E_dx X q) (E_dy X q)) = fun q => (0:ℝ) from funext h.g12] at b1 b2
  rw [show (fun q => E_ip (E_dy X q) (E_dy X q)) = fun q => lam q.1 from funext h.g22, E3_lam_fd hl] at c1 c2
  change _ = E_ip (E_dx (E_dx X) q) _ + E_ip _ (E_dx (E_dx X) q) at a1
  change _ = E_ip (E_dy (E_dx X) q) _ + E_ip _ (E_dy (E_dx X) q) at a2
  change _ = E_ip (E_dx (E_dx X) q) _ + E_ip _ (E_dx (E_dy X) q) at b1
  change _ = E_ip (E_dy (E_dx X) q) _ + E_ip _ (E_dy (E_dy X) q) at b2
  change _ = E_ip (E_dx (E_dy X) q) _ + E_ip _ (E_dx (E_dy X) q) at c1
  change _ = E_ip (E_dy (E_dy X) q) _ + E_ip _ (E_dy (E_dy X) q) at c2
  rw [c] at a2 b2
  rw [E3_ip_comm (E_dx X q)] at a1 a2 b1 b2
  rw [E3_ip_comm (E_dy X q)] at c1 c2
  simp at a1 a2 b1 b2 c1 c2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem E_frame {lam : ℝ → ℝ} {X : ℝ × ℝ → Ambient} (h : E_Surf lam X) (q : ℝ × ℝ) :
    E_ip (E_n lam X q) (E_n lam X q) = 1 ∧ E_ip (E_n lam X q) (E_dx X q) = 0 ∧
    E_ip (E_n lam X q) (E_dy X q) = 0 ∧
    E_dx (E_dx X) q = E_c lam q.1 • E_dx X q + E_L lam X q • E_n lam X q ∧
    E_dx (E_dy X) q = E_c lam q.1 • E_dy X q + E_M lam X q • E_n lam X q ∧
    E_dy (E_dx X) q = E_c lam q.1 • E_dy X q + E_M lam X q • E_n lam X q ∧
    E_dy (E_dy X) q = -(E_c lam q.1) • E_dx X q + E_N lam X q • E_n lam X q ∧
    E_dx (E_n lam X) q = -(E_L lam X q / lam q.1) • E_dx X q - (E_M lam X q / lam q.1) • E_dy X q ∧
    E_dy (E_n lam X) q = -(E_M lam X q / lam q.1) • E_dx X q - (E_N lam X q / lam q.1) • E_dy X q := by
  have hx := (E3_dx_smooth h.smooth).differentiable (by simp)
  have hy := (E3_dy_smooth h.smooth).differentiable (by simp)
  have hn := (E3_n_smooth h).differentiable (by simp)
  have c := E3_comm h.smooth q
  have al := fun q => E3_alg_n (h.lam_pos q.1) (h.g11 q) (h.g22 q) (h.g12 q)
  have ex := E3_alg_exp (h.lam_pos q.1) (h.g11 q) (h.g22 q) (h.g12 q)
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := E3_rel h q
  have hl := (h.lam_pos q.1).ne'
  have n1 : ∀ v, fderiv ℝ (fun q => E_ip (E_n lam X q) (E_n lam X q)) q v = 0 := by
    rw [show (fun q => E_ip (E_n lam X q) (E_n lam X q)) = fun q => (1:ℝ) from funext fun q => (al q).1]
    simp
  have n2 : ∀ v, fderiv ℝ (fun q => E_ip (E_n lam X q) (E_dx X q)) q v = 0 := by
    rw [show (fun q => E_ip (E_n lam X q) (E_dx X q)) = fun q => (0:ℝ) from funext fun q => (al q).2.1]
    simp
  have n3 : ∀ v, fderiv ℝ (fun q => E_ip (E_n lam X q) (E_dy X q)) q v = 0 := by
    rw [show (fun q => E_ip (E_n lam X q) (E_dy X q)) = fun q => (0:ℝ) from funext fun q => (al q).2.2]
    simp
  simp only [E3_ip_fd hn hn, E3_ip_fd hn hx, E3_ip_fd hn hy] at n1 n2 n3
  have x1 := n1 (1, 0)
  have x2 := n2 (1, 0)
  have x3 := n3 (1, 0)
  have y1 := n1 (0, 1)
  have y2 := n2 (0, 1)
  have y3 := n3 (0, 1)
  change E_ip (E_dx (E_n lam X) q) _ + E_ip _ (E_dx (E_n lam X) q) = 0 at x1
  change E_ip (E_dx (E_n lam X) q) _ + E_ip _ (E_dx (E_dx X) q) = 0 at x2
  change E_ip (E_dx (E_n lam X) q) _ + E_ip _ (E_dx (E_dy X) q) = 0 at x3
  change E_ip (E_dy (E_n lam X) q) _ + E_ip _ (E_dy (E_n lam X) q) = 0 at y1
  change E_ip (E_dy (E_n lam X) q) _ + E_ip _ (E_dy (E_dx X) q) = 0 at y2
  change E_ip (E_dy (E_n lam X) q) _ + E_ip _ (E_dy (E_dy X) q) = 0 at y3
  rw [c] at y2
  rw [E3_ip_comm (E_n lam X q)] at x1 x2 x3 y1 y2 y3
  have hL : E_ip (E_dx (E_dx X) q) (E_n lam X q) = E_L lam X q := rfl
  have hM : E_ip (E_dx (E_dy X) q) (E_n lam X q) = E_M lam X q := rfl
  have hN : E_ip (E_dy (E_dy X) q) (E_n lam X q) = E_N lam X q := rfl
  rw [hL] at x2
  rw [hM] at x3 y2
  rw [hN] at y3
  have ex' : ∀ w, w = (E_ip w (E_dx X q) / lam q.1) • E_dx X q + (E_ip w (E_dy X q) / lam q.1) • E_dy X q +
    E_ip w (E_n lam X q) • E_n lam X q := ex
  have m2 : E_dx (E_dy X) q = E_c lam q.1 • E_dy X q + E_M lam X q • E_n lam X q := by
    refine (ex' _).trans ?_
    rw [r3, r4, hM, E_c, zero_div, zero_smul, zero_add, div_div]
  refine ⟨(al q).1, (al q).2.1, (al q).2.2, ?_, m2, c.trans m2, ?_, ?_, ?_⟩
  · refine (ex' _).trans ?_
    rw [r1, r2, hL, E_c, zero_div, zero_smul, add_zero, div_div]
  · refine (ex' _).trans ?_
    rw [r5, r6, hN, E_c, zero_div, zero_smul, add_zero, neg_div, div_div]
  · refine (ex' _).trans ?_
    rw [show E_ip (E_dx (E_n lam X) q) (E_dx X q) = -E_L lam X q by linarith,
      show E_ip (E_dx (E_n lam X) q) (E_dy X q) = -E_M lam X q by linarith,
      show E_ip (E_dx (E_n lam X) q) (E_n lam X q) = 0 by linarith]
    rw [neg_div, neg_div, zero_smul, add_zero, neg_smul (E_M lam X q / lam q.1), ← sub_eq_add_neg]
  · refine (ex' _).trans ?_
    rw [show E_ip (E_dy (E_n lam X) q) (E_dx X q) = -E_M lam X q by linarith,
      show E_ip (E_dy (E_n lam X) q) (E_dy X q) = -E_N lam X q by linarith,
      show E_ip (E_dy (E_n lam X) q) (E_n lam X q) = 0 by linarith]
    rw [neg_div, neg_div, zero_smul, add_zero, neg_smul (E_N lam X q / lam q.1), ← sub_eq_add_neg]

theorem E_gauss {lam : ℝ → ℝ} {X : ℝ × ℝ → Ambient} (h : E_Surf lam X) (q : ℝ × ℝ) :
    E_L lam X q * E_N lam X q - E_M lam X q ^ 2 = E_G lam q.1 ∧
    E_dx (E_M lam X) q = E_dy (E_L lam X) q ∧
    E_dx (E_N lam X) q = E_dy (E_M lam X) q + E_c lam q.1 * (E_L lam X q + E_N lam X q) := by
  have hX := h.smooth
  have hxx := (E3_dx_smooth (E3_dx_smooth hX)).differentiable (by simp)
  have hxy := (E3_dx_smooth (E3_dy_smooth hX)).differentiable (by simp)
  have hyy := (E3_dy_smooth (E3_dy_smooth hX)).differentiable (by simp)
  have hy := (E3_dy_smooth hX).differentiable (by simp)
  have hn := (E3_n_smooth h).differentiable (by simp)
  have hl2 : Differentiable ℝ (fun x => deriv lam x / 2) :=
    ((contDiff_infty_iff_deriv.1 h.lam_smooth).2.differentiable (by simp)).div_const 2
  have c := E3_comm hX
  have cf : E_dy (E_dx X) = E_dx (E_dy X) := funext c
  have c1 : E_dy (E_dx (E_dx X)) q = E_dx (E_dx (E_dy X)) q := by
    rw [E3_comm (E3_dx_smooth hX), cf]
  have c2 : E_dy (E_dx (E_dy X)) q = E_dx (E_dy (E_dy X)) q := E3_comm (E3_dy_smooth hX) q
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := E_frame h q
  have g1 := h.g11 q
  have g2 := h.g12 q
  have g3 := h.g22 q
  have g2' := (E3_ip_comm _ _).trans g2
  have f2' := (E3_ip_comm _ _).trans f2
  have f3' := (E3_ip_comm _ _).trans f3
  have hl := (h.lam_pos q.1).ne'
  have d1 := E3_ip_fd hxx hy q (0, 1)
  have d2 := E3_ip_fd hxy hy q (1, 0)
  rw [show (fun q => E_ip (E_dx (E_dx X) q) (E_dy X q)) = fun q => (0:ℝ) from
    funext fun q => (E3_rel h q).2.1] at d1
  rw [show (fun q => E_ip (E_dx (E_dy X) q) (E_dy X q)) = fun q => (fun x => deriv lam x / 2) q.1 from
    funext fun q => (E3_rel h q).2.2.2.1, E3_lam_fd hl2] at d2
  have m1 := E3_ip_fd hxy hn q (1, 0)
  have m2 := E3_ip_fd hxy hn q (0, 1)
  have l1 := E3_ip_fd hxx hn q (0, 1)
  have n1 := E3_ip_fd hyy hn q (1, 0)
  change _ = E_ip (E_dy (E_dx (E_dx X)) q) _ + E_ip _ (E_dy (E_dy X) q) at d1
  change _ = E_ip (E_dx (E_dx (E_dy X)) q) _ + E_ip _ (E_dx (E_dy X) q) at d2
  change E_dx (E_M lam X) q = E_ip (E_dx (E_dx (E_dy X)) q) _ + E_ip _ (E_dx (E_n lam X) q) at m1
  change E_dy (E_M lam X) q = E_ip (E_dy (E_dx (E_dy X)) q) _ + E_ip _ (E_dy (E_n lam X) q) at m2
  change E_dy (E_L lam X) q = E_ip (E_dy (E_dx (E_dx X)) q) _ + E_ip _ (E_dy (E_n lam X) q) at l1
  change E_dx (E_N lam X) q = E_ip (E_dx (E_dy (E_dy X)) q) _ + E_ip _ (E_dx (E_n lam X) q) at n1
  rw [c1] at d1 l1
  rw [c2] at m2
  have e1 : E_ip (E_dx (E_dx X) q) (E_dy (E_dy X) q) = -(E_c lam q.1)^2 * lam q.1 + E_L lam X q * E_N lam X q := by
    rw [f4, f7]
    simp only [E3_ip_add, E3_ip_smul, E3_ip_addr, E3_ip_smulr, g1, g2, g3, g2', f1, f2, f3, f2', f3']
    ring
  have e2 : E_ip (E_dx (E_dy X) q) (E_dx (E_dy X) q) = (E_c lam q.1)^2 * lam q.1 + E_M lam X q ^ 2 := by
    rw [f5]
    simp only [E3_ip_add, E3_ip_smul, E3_ip_addr, E3_ip_smulr, g1, g2, g3, g2', f1, f2, f3, f2', f3']
    ring
  have e3 : E_ip (E_dx (E_dy X) q) (E_dx (E_n lam X) q) = -E_c lam q.1 * E_M lam X q := by
    rw [f5, f8]
    simp only [E3_ip_add, E3_ip_sub, E3_ip_smul, E3_ip_addr, E3_ip_subr, E3_ip_smulr, g1, g2, g3, g2', f1, f2, f3, f2', f3']
    field_simp
    ring
  have e4 : E_ip (E_dx (E_dy X) q) (E_dy (E_n lam X) q) = -E_c lam q.1 * E_N lam X q := by
    rw [f5, f9]
    simp only [E3_ip_add, E3_ip_sub, E3_ip_smul, E3_ip_addr, E3_ip_subr, E3_ip_smulr, g1, g2, g3, g2', f1, f2, f3, f2', f3']
    field_simp
    ring
  have e5 : E_ip (E_dx (E_dx X) q) (E_dy (E_n lam X) q) = -E_c lam q.1 * E_M lam X q := by
    rw [f4, f9]
    simp only [E3_ip_add, E3_ip_sub, E3_ip_smul, E3_ip_addr, E3_ip_subr, E3_ip_smulr, g1, g2, g3, g2', f1, f2, f3, f2', f3']
    field_simp
    ring
  have e6 : E_ip (E_dy (E_dy X) q) (E_dx (E_n lam X) q) = E_c lam q.1 * E_L lam X q := by
    rw [f7, f8]
    simp only [E3_ip_add, E3_ip_sub, E3_ip_smul, E3_ip_addr, E3_ip_subr, E3_ip_smulr, g1, g2, g3, g2', f1, f2, f3, f2', f3']
    field_simp
    ring
  rw [e1] at d1
  rw [e2] at d2
  rw [e3] at m1
  rw [e4] at m2
  rw [e5] at l1
  rw [e6] at n1
  refine ⟨?_, by rw [m1, l1], by rw [n1, m2]; ring⟩
  simp at d1 d2
  have e7 : (E_c lam q.1)^2 * lam q.1 = (deriv lam q.1)^2 / (4 * lam q.1) := by
    rw [E_c]; field_simp; ring
  have e8 : E_G lam q.1 = 2 * ((deriv lam q.1)^2 / (4 * lam q.1)) - deriv (deriv lam) q.1 / 2 := by
    rw [E_G]; field_simp; ring
  rw [e8, ← e7]
  linarith
lemma E3_c_facts {lam : ℝ → ℝ} (hs : ContDiff ℝ ∞ lam) (hp : ∀ x, 0 < lam x) (hG : ∀ x, 0 < E_G lam x)
    (hbot : Filter.Tendsto (E_c lam) Filter.atBot (nhds 1))
    (htop : Filter.Tendsto (E_c lam) Filter.atTop (nhds (-1))) :
    (∀ x, HasDerivAt lam (2 * lam x * E_c lam x) x) ∧
    (∀ x, HasDerivAt (E_c lam) (-(E_G lam x / lam x)) x) ∧ StrictAnti (E_c lam) ∧
    (∀ x, -1 < E_c lam x ∧ E_c lam x < 1) := by
  have h1 : Differentiable ℝ lam := hs.differentiable (by simp)
  have h2 : Differentiable ℝ (deriv lam) := (contDiff_infty_iff_deriv.1 hs).2.differentiable (by simp)
  have hc : ∀ x, HasDerivAt (E_c lam) (-(E_G lam x / lam x)) x := by
    intro x
    have hx := (hp x).ne'
    refine ((h2 x).hasDerivAt.div ((h1 x).hasDerivAt.const_mul 2) (by positivity)).congr_deriv ?_
    unfold E_G
    field_simp
    ring
  have ha : StrictAnti (E_c lam) := strictAnti_of_deriv_neg fun x => by
    rw [(hc x).deriv]
    exact neg_neg_of_pos (div_pos (hG x) (hp x))
  refine ⟨fun x => ?_, hc, ha, fun x => ⟨?_, ?_⟩⟩
  · refine (h1 x).hasDerivAt.congr_deriv ?_
    have hx := (hp x).ne'
    unfold E_c
    field_simp
  · exact (ha.antitone.le_of_tendsto htop (x + 1)).trans_lt (ha (by linarith))
  · exact (ha (by linarith : x - 1 < x)).trans_le (ha.antitone.ge_of_tendsto hbot (x - 1))

lemma E3_prof {lam : ℝ → ℝ} (hs : ContDiff ℝ ∞ lam) (hp : ∀ x, 0 < lam x) (hG : ∀ x, 0 < E_G lam x)
    (hbot : Filter.Tendsto (E_c lam) Filter.atBot (nhds 1))
    (htop : Filter.Tendsto (E_c lam) Filter.atTop (nhds (-1))) :
    ∃ N0 L0 Ze : ℝ → ℝ, ∃ K, Continuous L0 ∧ ∀ x, 0 < N0 x ∧ N0 x ^ 2 = lam x * (1 - E_c lam x ^ 2) ∧
      L0 x * N0 x = E_G lam x ∧ HasDerivAt N0 (E_c lam x * (L0 x + N0 x)) x ∧ HasDerivAt Ze (N0 x) x ∧
      |Ze x| ≤ K ∧ Ze x * E_c lam x ≤ 0 := by
  obtain ⟨hl, hc, ha, hb⟩ := E3_c_facts hs hp hG hbot htop
  have cc : Continuous (E_c lam) := continuous_iff_continuousAt.2 fun x => (hc x).continuousAt
  have hq : ∀ x, 0 < lam x * (1 - E_c lam x ^ 2) := fun x =>
    mul_pos (hp x) (by nlinarith [(hb x).1, (hb x).2])
  obtain ⟨xe, he⟩ : ∃ x, E_c lam x = 0 :=
    mem_range_of_exists_le_of_exists_ge cc
      ((htop.eventually_lt_const (by norm_num : (-1:ℝ) < 0)).exists.imp fun _ h => h.le)
      ((hbot.eventually_const_lt (by norm_num : (0:ℝ) < 1)).exists.imp fun _ h => h.le)
  set N0 : ℝ → ℝ := fun x => √(lam x * (1 - E_c lam x ^ 2)) with hN0
  have n0 : ∀ x, 0 < N0 x := fun x => Real.sqrt_pos.2 (hq x)
  have n2 : ∀ x, N0 x ^ 2 = lam x * (1 - E_c lam x ^ 2) := fun x => Real.sq_sqrt (hq x).le
  have cN : Continuous N0 := (hs.continuous.mul (continuous_const.sub (cc.pow 2))).sqrt
  have cG : Continuous (E_G lam) := by
    have h2 := (contDiff_infty_iff_deriv.1 hs).2
    have h3 := (contDiff_infty_iff_deriv.1 h2).2
    exact ((h2.continuous.pow 2).div (continuous_const.mul hs.continuous)
      (fun x => mul_ne_zero two_ne_zero (hp x).ne')).sub (h3.continuous.div_const 2)
  have hZ : ∀ x, HasDerivAt (fun x => ∫ t in xe..x, N0 t) (N0 x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (cN.intervalIntegrable _ _)
      (cN.stronglyMeasurableAtFilter _ _) cN.continuousAt
  set Ze : ℝ → ℝ := fun x => ∫ t in xe..x, N0 t with hZe
  have z0 : Ze xe = 0 := intervalIntegral.integral_same
  have zm : StrictMono Ze := strictMono_of_deriv_pos fun x => by rw [(hZ x).deriv]; exact n0 x
  have hu : ∀ x, HasDerivAt (fun x => √(lam x)) (E_c lam x * √(lam x)) x := by
    intro x
    refine ((hl x).sqrt (hp x).ne').congr_deriv ?_
    have h1 := Real.sqrt_pos.2 (hp x)
    have h2 := Real.sq_sqrt (hp x).le
    rw [div_eq_iff (by positivity)]
    linear_combination (-2 * E_c lam x) * h2
  have nu : ∀ x, N0 x ≤ √(lam x) := fun x => Real.sqrt_le_sqrt (by nlinarith [hp x, sq_nonneg (E_c lam x)])
  have up : ∀ x, 0 < √(lam x) := fun x => Real.sqrt_pos.2 (hp x)
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.1 (htop.eventually_lt_const (by norm_num : (-1:ℝ) < -1/2))
  obtain ⟨B, hB⟩ := Filter.eventually_atBot.1 (hbot.eventually_const_lt (by norm_num : (1/2:ℝ) < 1))
  have k1 : AntitoneOn (fun x => Ze x + 2 * √(lam x)) (Ici A) := by
    have d : ∀ x, HasDerivAt (fun x => Ze x + 2 * √(lam x)) (N0 x + 2 * (E_c lam x * √(lam x))) x :=
      fun x => (hZ x).add ((hu x).const_mul 2)
    refine antitoneOn_of_deriv_nonpos (convex_Ici A) (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(d x).deriv]
    have h1 := hA x (interior_subset hx)
    nlinarith [nu x, up x]
  have k2 : AntitoneOn (fun x => Ze x - 2 * √(lam x)) (Iic B) := by
    have d : ∀ x, HasDerivAt (fun x => Ze x - 2 * √(lam x)) (N0 x - 2 * (E_c lam x * √(lam x))) x :=
      fun x => (hZ x).sub ((hu x).const_mul 2)
    refine antitoneOn_of_deriv_nonpos (convex_Iic B) (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(d x).deriv]
    have hx' : x ∈ Iic B := interior_subset hx
    have h1 := hB x hx'
    nlinarith [nu x, up x]
  have b1 : ∀ x, Ze x ≤ Ze A + 2 * √(lam A) := by
    intro x
    rcases le_total x A with h | h
    · linarith [zm.monotone h, up A]
    · have := k1 (mem_Ici.2 le_rfl) h h
      simp only at this
      linarith [up x]
  have b2 : ∀ x, Ze B - 2 * √(lam B) ≤ Ze x := by
    intro x
    rcases le_total B x with h | h
    · linarith [zm.monotone h, up B]
    · have := k2 h (mem_Iic.2 le_rfl) h
      simp only at this
      linarith [up x]
  refine ⟨N0, fun x => E_G lam x / N0 x, Ze, |Ze A + 2 * √(lam A)| + |Ze B - 2 * √(lam B)|,
    cG.div cN fun x => (n0 x).ne', fun x => ⟨n0 x, n2 x, div_mul_cancel₀ _ (n0 x).ne', ?_, hZ x, ?_, ?_⟩⟩
  · refine (((hl x).mul (((hc x).pow 2).const_sub 1)).sqrt (hq x).ne').congr_deriv ?_
    have h1 := (n0 x).ne'
    have h2 := (hp x).ne'
    change _ / (2 * N0 x) = _
    have h3 : (E_c lam x * (E_G lam x / N0 x + N0 x)) = (E_c lam x * (E_G lam x + N0 x ^ 2)) / N0 x := by
      field_simp
    rw [h3, n2, div_eq_div_iff (by positivity) h1]
    simp only [Pi.pow_apply]
    field_simp
    ring
  · rw [abs_le]
    constructor
    · linarith [b2 x, neg_abs_le (Ze B - 2 * √(lam B)), abs_nonneg (Ze A + 2 * √(lam A))]
    · linarith [b1 x, le_abs_self (Ze A + 2 * √(lam A)), abs_nonneg (Ze B - 2 * √(lam B))]
  · rcases le_total x xe with h | h
    · have h1 := zm.monotone h
      have h2 := ha.antitone h
      rw [z0] at h1
      rw [he] at h2
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    · have h1 := zm.monotone h
      have h2 := ha.antitone h
      rw [z0] at h1
      rw [he] at h2
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
lemma E3_diffint {F F' : ℝ → ℝ → ℝ} (hd : ∀ x y, HasDerivAt (fun x => F x y) (F' x y) x)
    (hF : Continuous (fun q : ℝ × ℝ => F q.1 q.2)) (hF' : Continuous (fun q : ℝ × ℝ => F' q.1 q.2)) (a b x0 : ℝ) :
    HasDerivAt (fun x => ∫ y in a..b, F x y) (∫ y in a..b, F' x0 y) x0 := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := x0 - 1) (b := x0 + 1)).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    hF'.continuousOn
  have c1 : ∀ x, Continuous (F x) := fun x => hF.comp (continuous_const.prodMk continuous_id)
  have c2 : ∀ x, Continuous (F' x) := fun x => hF'.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := MeasureTheory.volume) (bound := fun _ => C)
    (s := Icc (x0 - 1) (x0 + 1)) (F := F) (F' := F')
    (Icc_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun x => (c1 x).aestronglyMeasurable)
    ((c1 x0).intervalIntegrable _ _) (c2 x0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y hy x hx => hC (x, y) ⟨hx, uIoc_subset_uIcc hy⟩)
    (continuous_const.intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun y _ x _ => hd x y)).2

lemma E3_div {H1 H2 P H2y : ℝ → ℝ → ℝ} {B : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h1 : ∀ x y, HasDerivAt (fun x => H1 x y) (P x y - H2y x y) x)
    (h2 : ∀ x y, HasDerivAt (fun y => H2 x y) (H2y x y) y)
    (c1 : Continuous (fun q : ℝ × ℝ => H1 q.1 q.2)) (cP : Continuous (fun q : ℝ × ℝ => P q.1 q.2))
    (c2 : Continuous (fun q : ℝ × ℝ => H2y q.1 q.2)) (hper : ∀ x, H2 x b = H2 x a)
    (hP : ∀ x y, P x y ≤ 0) (hB : ∀ x y, |H1 x y| ≤ B x) (hbot : Filter.Tendsto B Filter.atBot (nhds 0))
    (htop : Filter.Tendsto B Filter.atTop (nhds 0)) (x : ℝ) : P x a = 0 := by
  have cP' : ∀ x, Continuous (P x) := fun x => cP.comp (continuous_const.prodMk continuous_id)
  have c2' : ∀ x, Continuous (H2y x) := fun x => c2.comp (continuous_const.prodMk continuous_id)
  have hJ : ∀ x, HasDerivAt (fun x => ∫ y in a..b, H1 x y) (∫ y in a..b, P x y) x := by
    intro x
    refine (E3_diffint h1 c1 (cP.sub c2) a b x).congr_deriv ?_
    rw [intervalIntegral.integral_sub ((cP' x).intervalIntegrable _ _) ((c2' x).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h2 x y) ((c2' x).intervalIntegrable _ _),
      hper, sub_self, sub_zero]
  have hle : ∀ x, ∫ y in a..b, P x y ≤ 0 := fun x => by
    have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (f := fun y => -P x y) hab.le
      fun y _ => neg_nonneg.2 (hP x y)
    rw [intervalIntegral.integral_neg] at this
    linarith
  have ha : Antitone (fun x => ∫ y in a..b, H1 x y) := antitone_of_deriv_nonpos
    (fun x => (hJ x).differentiableAt) fun x => by rw [(hJ x).deriv]; exact hle x
  have hb : ∀ x, ‖∫ y in a..b, H1 x y‖ ≤ B x * |b - a| := fun x =>
    intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => hB x y
  have t1 : Filter.Tendsto (fun x => ∫ y in a..b, H1 x y) Filter.atBot (nhds 0) :=
    squeeze_zero_norm hb (by simpa using hbot.mul_const |b - a|)
  have t2 : Filter.Tendsto (fun x => ∫ y in a..b, H1 x y) Filter.atTop (nhds 0) :=
    squeeze_zero_norm hb (by simpa using htop.mul_const |b - a|)
  have hz : (fun x => ∫ y in a..b, H1 x y) = fun _ => 0 := funext fun x =>
    le_antisymm (ha.ge_of_tendsto t1 x) (ha.le_of_tendsto t2 x)
  have h0 : ∫ y in a..b, P x y = 0 := by
    have := hJ x
    rw [hz] at this
    exact this.unique (hasDerivAt_const x 0)
  by_contra hne
  have hlt : 0 < ∫ y in a..b, -P x y :=
    intervalIntegral.integral_pos hab (cP' x).neg.continuousOn (fun y _ => neg_nonneg.2 (hP x y))
      ⟨a, left_mem_Icc.2 hab.le, neg_pos.2 (lt_of_le_of_ne (hP x a) hne)⟩
  rw [intervalIntegral.integral_neg, h0, neg_zero] at hlt
  exact lt_irrefl _ hlt

lemma E3_H1d {l N N0 V0 V1 M V2 : ℝ → ℝ} {x c L L0 p p0 G My Ly : ℝ} (hl0 : l x ≠ 0)
    (hl : HasDerivAt l (2 * l x * c) x) (hN : HasDerivAt N (My + c * (L + N x)) x)
    (hN0 : HasDerivAt N0 (c * (L0 + N0 x)) x) (hV0 : HasDerivAt V0 (l x + c * V0 x + L0 * p0) x)
    (hV1 : HasDerivAt V1 (l x + c * V1 x + L * p) x) (hM : HasDerivAt M Ly x)
    (hV2 : HasDerivAt V2 (c * V2 x + M x * p) x) (e0 : l x - c * V0 x + N0 x * p0 = 0)
    (e1 : L * N x - M x ^ 2 = G) (e2 : L0 * N0 x = G) :
    HasDerivAt (fun x => ((N x - N0 x) * (V0 x - V1 x) + M x * V2 x) / l x)
      ((p0 + p) * (N0 x * L + L0 * N x - 2 * G) / l x -
        (-(My * V0 x) - (Ly * V2 x + (L - L0) * (l x - c * V1 x + N x * p)) +
          (My * V1 x + M x * (c * V2 x + M x * p))) / l x) x := by
  have key := (((hN.sub hN0).mul (hV0.sub hV1)).add (hM.mul hV2)).div hl hl0
  refine key.congr_deriv ?_
  rw [← sub_div, div_eq_div_iff (by positivity) hl0]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  linear_combination (l x ^ 2) * (-(L - L0) * e0 - 2 * p0 * e2 - 2 * p * e1)

lemma E3_Q {G L N M L0 N0 : ℝ} (hG : 0 < G) (hL : 0 < L) (hN : 0 < N) (hN0 : 0 < N0)
    (e1 : L * N - M ^ 2 = G) (e2 : L0 * N0 = G) :
    0 ≤ N0 * L + L0 * N - 2 * G ∧ (N0 * L + L0 * N - 2 * G = 0 → N = N0) := by
  have hL0 : 0 < L0 := by by_contra h; nlinarith [not_lt.1 h]
  have a : 0 < N0 * L := mul_pos hN0 hL
  have b : 0 < L0 * N := mul_pos hL0 hN
  have ab : (N0 * L) * (L0 * N) = G * (G + M ^ 2) := by
    linear_combination (L * N) * e2 + G * e1
  constructor
  · nlinarith [sq_nonneg (N0 * L - L0 * N), mul_nonneg hG.le (sq_nonneg M)]
  · intro h
    have h1 : (N0 * L - L0 * N) ^ 2 = 0 := by
      have : (N0 * L - L0 * N) ^ 2 = -(4 * G * M ^ 2) := by
        linear_combination (N0 * L + L0 * N + 2 * G) * h - 4 * ab
      nlinarith [sq_nonneg (N0 * L - L0 * N), mul_nonneg hG.le (sq_nonneg M)]
    have h2 : N0 * L - L0 * N = 0 := by simpa using h1
    have h3 : L0 * N = L0 * N0 := by linarith
    exact mul_left_cancel₀ hL0.ne' h3
lemma E3_sl_x {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V} (hf : ContDiff ℝ ∞ f)
    (x y : ℝ) : HasDerivAt (fun x => f (x, y)) (E_dx f (x, y)) x :=
  ((hf.differentiable (by simp)) (x, y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

lemma E3_sl_y {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V} (hf : ContDiff ℝ ∞ f)
    (x y : ℝ) : HasDerivAt (fun y => f (x, y)) (E_dy f (x, y)) y :=
  ((hf.differentiable (by simp)) (x, y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

lemma E3_per_fd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V}
    (hf : ∀ x y, f (x, y + 2 * Real.pi) = f (x, y)) (x y : ℝ) :
    fderiv ℝ f (x, y + 2 * Real.pi) = fderiv ℝ f (x, y) := by
  have h : (fun q : ℝ × ℝ => f (q + (0, 2 * Real.pi))) = f := by
    funext q
    have := hf q.1 q.2
    simpa [Prod.ext_iff, Prod.add_def] using this
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (x, y)) (0, 2 * Real.pi)
  rw [h] at h2
  rw [h2]
  simp

lemma E3_per {lam : ℝ → ℝ} {X : ℝ × ℝ → Ambient} (h : E_Surf lam X) (x y : ℝ) :
    E_dx X (x, y + 2 * Real.pi) = E_dx X (x, y) ∧ E_dy X (x, y + 2 * Real.pi) = E_dy X (x, y) ∧
    E_n lam X (x, y + 2 * Real.pi) = E_n lam X (x, y) ∧ E_L lam X (x, y + 2 * Real.pi) = E_L lam X (x, y) ∧
    E_M lam X (x, y + 2 * Real.pi) = E_M lam X (x, y) ∧ E_N lam X (x, y + 2 * Real.pi) = E_N lam X (x, y) := by
  have a : ∀ x y, E_dx X (x, y + 2 * Real.pi) = E_dx X (x, y) := fun x y => by
    unfold E_dx; rw [E3_per_fd h.per]
  have b : ∀ x y, E_dy X (x, y + 2 * Real.pi) = E_dy X (x, y) := fun x y => by
    unfold E_dy; rw [E3_per_fd h.per]
  have n : E_n lam X (x, y + 2 * Real.pi) = E_n lam X (x, y) := by
    unfold E_n; rw [a, b]
  have a2 : E_dx (E_dx X) (x, y + 2 * Real.pi) = E_dx (E_dx X) (x, y) := by
    show fderiv ℝ (E_dx X) _ _ = fderiv ℝ (E_dx X) _ _; rw [E3_per_fd a]
  have b2 : E_dx (E_dy X) (x, y + 2 * Real.pi) = E_dx (E_dy X) (x, y) := by
    show fderiv ℝ (E_dy X) _ _ = fderiv ℝ (E_dy X) _ _; rw [E3_per_fd b]
  have c2 : E_dy (E_dy X) (x, y + 2 * Real.pi) = E_dy (E_dy X) (x, y) := by
    show fderiv ℝ (E_dy X) _ _ = fderiv ℝ (E_dy X) _ _; rw [E3_per_fd b]
  exact ⟨a x y, b x y, n, by unfold E_L; rw [a2, n], by unfold E_M; rw [b2, n], by unfold E_N; rw [c2, n]⟩

lemma E3_V {lam : ℝ → ℝ} {X : ℝ × ℝ → Ambient} (h : E_Surf lam X) (O : Ambient) (q : ℝ × ℝ) :
    E_dx (fun q => E_ip (X q - O) (E_dx X q)) q = lam q.1 + E_c lam q.1 * E_ip (X q - O) (E_dx X q)
      + E_L lam X q * E_ip (X q - O) (E_n lam X q) ∧
    E_dy (fun q => E_ip (X q - O) (E_dx X q)) q = E_c lam q.1 * E_ip (X q - O) (E_dy X q)
      + E_M lam X q * E_ip (X q - O) (E_n lam X q) ∧
    E_dx (fun q => E_ip (X q - O) (E_dy X q)) q = E_c lam q.1 * E_ip (X q - O) (E_dy X q)
      + E_M lam X q * E_ip (X q - O) (E_n lam X q) ∧
    E_dy (fun q => E_ip (X q - O) (E_dy X q)) q = lam q.1 - E_c lam q.1 * E_ip (X q - O) (E_dx X q)
      + E_N lam X q * E_ip (X q - O) (E_n lam X q) := by
  have hZ : Differentiable ℝ (fun q => X q - O) := (h.smooth.differentiable (by simp)).sub_const O
  have hx := (E3_dx_smooth h.smooth).differentiable (by simp)
  have hy := (E3_dy_smooth h.smooth).differentiable (by simp)
  have e : ∀ v, fderiv ℝ (fun q => X q - O) q v = fderiv ℝ X q v := fun v => by rw [fderiv_sub_const]
  obtain ⟨-, -, -, f4, f5, f6, f7, -, -⟩ := E_frame h q
  have g2' := (E3_ip_comm _ _).trans (h.g12 q)
  have a1 := E3_ip_fd hZ hx q (1, 0)
  have a2 := E3_ip_fd hZ hx q (0, 1)
  have a3 := E3_ip_fd hZ hy q (1, 0)
  have a4 := E3_ip_fd hZ hy q (0, 1)
  rw [e] at a1 a2 a3 a4
  change _ = E_ip (E_dx X q) _ + E_ip _ (E_dx (E_dx X) q) at a1
  change _ = E_ip (E_dy X q) _ + E_ip _ (E_dy (E_dx X) q) at a2
  change _ = E_ip (E_dx X q) _ + E_ip _ (E_dx (E_dy X) q) at a3
  change _ = E_ip (E_dy X q) _ + E_ip _ (E_dy (E_dy X) q) at a4
  rw [h.g11, f4, E3_ip_addr, E3_ip_smulr, E3_ip_smulr] at a1
  rw [g2', f6, E3_ip_addr, E3_ip_smulr, E3_ip_smulr] at a2
  rw [h.g12, f5, E3_ip_addr, E3_ip_smulr, E3_ip_smulr] at a3
  rw [h.g22, f7, E3_ip_addr, E3_ip_smulr, E3_ip_smulr] at a4
  exact ⟨a1.trans (by ring), a2.trans (by ring), a3.trans (by ring), a4.trans (by ring)⟩

lemma E3_cs (a b : Ambient) : |E_ip a b| ≤ ‖a‖ * ‖b‖ := by
  have : E_ip a b = @inner ℝ Ambient inferInstance a b := by
    simp [E_ip, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  rw [this]
  exact abs_real_inner_le_norm a b

lemma E3_nsq (a : Ambient) : E_ip a a = ‖a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [E_ip, Fin.sum_univ_three, sq]

lemma E3_am {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma E3_bd {u s c n m w1 w2 Z C K R : ℝ} (hu : 0 < u) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hc : |c| ≤ 1)
    (hn : |n| ≤ C) (hm : |m| ≤ C) (h1 : |w1| ≤ R) (h2 : |w2| ≤ R) (hZ : |Z| ≤ K) :
    |((n * u ^ 2 - s * u) * (u ^ 2 * c + Z * (s * u) - w1 * u) + m * u ^ 2 * (w2 * u)) / u ^ 2|
      ≤ C * u ^ 2 + (C * K + 2 * C * R + 1) * u + K * s ^ 2 + R * s := by
  have e : ((n * u ^ 2 - s * u) * (u ^ 2 * c + Z * (s * u) - w1 * u) + m * u ^ 2 * (w2 * u)) / u ^ 2
      = n * (u ^ 2 * c) + n * (Z * (s * u)) - n * (w1 * u) + m * (w2 * u) - s * u * c - Z * s ^ 2 + w1 * s := by
    field_simp
    ring
  have au : |u| ≤ u := (abs_of_pos hu).le
  have as : |s| ≤ s := (abs_of_nonneg hs).le
  have su : |s * u| ≤ 1 * u := E3_am (as.trans hs1) au
  have u2 : |u ^ 2| ≤ u ^ 2 := (abs_of_nonneg (sq_nonneg u)).le
  have s2 : |s ^ 2| ≤ s ^ 2 := (abs_of_nonneg (sq_nonneg s)).le
  have t1 := abs_le.1 (E3_am hn (E3_am u2 hc))
  have t2 := abs_le.1 (E3_am hn (E3_am hZ su))
  have t3 := abs_le.1 (E3_am hn (E3_am h1 au))
  have t4 := abs_le.1 (E3_am hm (E3_am h2 au))
  have t5 := abs_le.1 (E3_am su hc)
  have t6 := abs_le.1 (E3_am hZ s2)
  have t7 := abs_le.1 (E3_am h1 as)
  rw [e, abs_le]
  constructor
  · linarith [t1.1, t2.1, t3.2, t4.1, t5.2, t6.2, t7.1]
  · linarith [t1.2, t2.2, t3.1, t4.2, t5.1, t6.1, t7.2]
theorem E_integral {lam : ℝ → ℝ} {X : ℝ × ℝ → Ambient} (h : E_Surf lam X) (hG : ∀ x, 0 < E_G lam x)
    (hL : ∀ q, 0 < E_L lam X q) (hN : ∀ q, 0 < E_N lam X q)
    (hbot : Filter.Tendsto (E_c lam) Filter.atBot (nhds 1))
    (htop : Filter.Tendsto (E_c lam) Filter.atTop (nhds (-1)))
    (lbot : Filter.Tendsto lam Filter.atBot (nhds 0)) (ltop : Filter.Tendsto lam Filter.atTop (nhds 0))
    (O : Ambient) (hconv : ∀ q, E_ip (X q - O) (E_n lam X q) ≤ 0)
    (C : ℝ) (hC : ∀ q, ‖X q‖ ≤ C ∧ |E_M lam X q| ≤ C * lam q.1 ∧ |E_N lam X q| ≤ C * lam q.1)
    (q : ℝ × ℝ) :
    E_N lam X q ^ 2 = lam q.1 - (deriv lam q.1)^2 / (4 * lam q.1) := by
  obtain ⟨hl, hc, -, hb⟩ := E3_c_facts h.lam_smooth h.lam_pos hG hbot htop
  obtain ⟨N0, L0, Ze, K, cL0, hh⟩ := E3_prof h.lam_smooth h.lam_pos hG hbot htop
  obtain ⟨sn, sL, sM, sN⟩ := E_smooth h
  have hp := h.lam_pos
  have sX := h.smooth
  have sZ : ContDiff ℝ ∞ (fun q => X q - O) := sX.sub contDiff_const
  set V1 : ℝ × ℝ → ℝ := fun q => E_ip (X q - O) (E_dx X q) with hV1
  set V2 : ℝ × ℝ → ℝ := fun q => E_ip (X q - O) (E_dy X q) with hV2
  set p : ℝ × ℝ → ℝ := fun q => E_ip (X q - O) (E_n lam X q) with hpp
  have sV1 : ContDiff ℝ ∞ V1 := E3_ip_smooth sZ (E3_dx_smooth sX)
  have sV2 : ContDiff ℝ ∞ V2 := E3_ip_smooth sZ (E3_dy_smooth sX)
  have sp : ContDiff ℝ ∞ p := E3_ip_smooth sZ sn
  set c := E_c lam with hcc
  set V0 : ℝ → ℝ := fun x => lam x * c x + Ze x * N0 x with hV0
  set p0 : ℝ → ℝ := fun x => -N0 x + Ze x * c x with hp0
  have cc : Continuous c := continuous_iff_continuousAt.2 fun x => (hc x).continuousAt
  have cN0 : Continuous N0 := continuous_iff_continuousAt.2 fun x => (hh x).2.2.2.1.continuousAt
  have cZe : Continuous Ze := continuous_iff_continuousAt.2 fun x => (hh x).2.2.2.2.1.continuousAt
  have cl : Continuous lam := h.lam_smooth.continuous
  have cV0 : Continuous V0 := (cl.mul cc).add (cZe.mul cN0)
  have cp0 : Continuous p0 := cN0.neg.add (cZe.mul cc)
  have cG : Continuous (E_G lam) := by
    have : E_G lam = fun x => L0 x * N0 x := funext fun x => (hh x).2.2.1.symm
    rw [this]; exact cL0.mul cN0
  have cL := sL.continuous
  have cM := sM.continuous
  have cN := sN.continuous
  have cV1 := sV1.continuous
  have cV2 := sV2.continuous
  have cp := sp.continuous
  have cMy := (E3_dy_smooth sM).continuous
  have cLy := (E3_dy_smooth sL).continuous
  have dV0 : ∀ x, HasDerivAt V0 (lam x + c x * V0 x + L0 x * p0 x) x := by
    intro x
    obtain ⟨n0, n2, n3, n4, n5, -, -⟩ := hh x
    refine (((hl x).mul (hc x)).add (n5.mul n4)).congr_deriv ?_
    have e : lam x * -(E_G lam x / lam x) = -E_G lam x := by
      have := (hp x).ne'
      field_simp
    rw [e]
    simp only [hV0, hp0]
    linear_combination n2 + n3
  have hdiv := E3_div (a := q.2) (b := q.2 + 2 * Real.pi)
    (H1 := fun x y => ((E_N lam X (x, y) - N0 x) * (V0 x - V1 (x, y)) + E_M lam X (x, y) * V2 (x, y)) / lam x)
    (H2 := fun x y => (-(E_M lam X (x, y) * V0 x) - (E_L lam X (x, y) - L0 x) * V2 (x, y) +
      E_M lam X (x, y) * V1 (x, y)) / lam x)
    (P := fun x y => (p0 x + p (x, y)) * (N0 x * E_L lam X (x, y) + L0 x * E_N lam X (x, y) - 2 * E_G lam x) / lam x)
    (H2y := fun x y => (-(E_dy (E_M lam X) (x, y) * V0 x) - (E_dy (E_L lam X) (x, y) * V2 (x, y) +
        (E_L lam X (x, y) - L0 x) * (lam x - c x * V1 (x, y) + E_N lam X (x, y) * p (x, y))) +
          (E_dy (E_M lam X) (x, y) * V1 (x, y) + E_M lam X (x, y) * (c x * V2 (x, y) + E_M lam X (x, y) * p (x, y)))) / lam x)
    (B := fun x => C * √(lam x) ^ 2 + (C * K + 2 * C * (C + ‖O‖) + 1) * √(lam x) + K * √(1 - c x ^ 2) ^ 2 +
      (C + ‖O‖) * √(1 - c x ^ 2))
    (by linarith [Real.pi_pos]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ q.1
  · obtain ⟨n0, n2, n3, n4, n5, -, n7⟩ := hh q.1
    have hq := E3_Q (hG q.1) (hL q) (hN q) n0 (E_gauss h q).1 n3
    have hneg : p0 q.1 + p q < 0 := by
      have := hconv q
      simp only [hp0, hpp]
      linarith
    have h0 : (p0 q.1 + p q) * (N0 q.1 * E_L lam X q + L0 q.1 * E_N lam X q - 2 * E_G lam q.1) / lam q.1 = 0 := hdiv
    rw [div_eq_zero_iff, or_iff_left (hp q.1).ne', mul_eq_zero, or_iff_right hneg.ne] at h0
    rw [hq.2 h0, n2, hcc]
    unfold E_c
    have := (hp q.1).ne'
    field_simp
    ring
  · intro x y
    obtain ⟨n0, n2, n3, n4, n5, -, -⟩ := hh x
    obtain ⟨v1, v2, v3, v4⟩ := E3_V h O (x, y)
    obtain ⟨g1, g2, g3⟩ := E_gauss h (x, y)
    refine E3_H1d (l := lam) (N := fun x => E_N lam X (x, y)) (N0 := N0) (V0 := V0) (V1 := fun x => V1 (x, y))
      (M := fun x => E_M lam X (x, y)) (V2 := fun x => V2 (x, y)) (hp x).ne' (hl x) ?_ n4 (dV0 x) ?_ ?_ ?_ ?_ g1 n3
    · exact g3 ▸ E3_sl_x sN x y
    · exact v1 ▸ E3_sl_x sV1 x y
    · exact g2 ▸ E3_sl_x sM x y
    · exact v3 ▸ E3_sl_x sV2 x y
    · simp only [hV0, hp0]
      linear_combination -n2
  · intro x y
    obtain ⟨v1, v2, v3, v4⟩ := E3_V h O (x, y)
    have d1 : HasDerivAt (fun y => V1 (x, y)) _ y := v2 ▸ E3_sl_y sV1 x y
    have d2 : HasDerivAt (fun y => V2 (x, y)) _ y := v4 ▸ E3_sl_y sV2 x y
    have dM := E3_sl_y sM x y
    have dL := E3_sl_y sL x y
    exact ((((dM.mul_const (V0 x)).neg).sub ((dL.sub_const (L0 x)).mul d2)).add (dM.mul d1)).div_const (lam x)
  · exact Continuous.div (by fun_prop) (by fun_prop) fun q => (hp q.1).ne'
  · exact Continuous.div (by fun_prop) (by fun_prop) fun q => (hp q.1).ne'
  · exact Continuous.div (by fun_prop) (by fun_prop) fun q => (hp q.1).ne'
  · intro x
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := E3_per h x q.2
    simp only [hV1, hV2, a1, a2, a4, a5, h.per]
  · intro x y
    obtain ⟨n0, n2, n3, n4, n5, -, n7⟩ := hh x
    have hq := (E3_Q (hG x) (hL (x, y)) (hN (x, y)) n0 (E_gauss h (x, y)).1 n3).1
    have hneg : p0 x + p (x, y) < 0 := by
      have := hconv (x, y)
      simp only [hp0, hpp]
      linarith
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg.le hq) (hp x).le
  · intro x y
    obtain ⟨n0, n2, n3, n4, n5, n6, n7⟩ := hh x
    obtain ⟨c1, c2, c3⟩ := hC (x, y)
    have hu : 0 < √(lam x) := Real.sqrt_pos.2 (hp x)
    have hu2 : √(lam x) ^ 2 = lam x := Real.sq_sqrt (hp x).le
    have h1c : 0 ≤ 1 - c x ^ 2 := by nlinarith [(hb x).1, (hb x).2]
    have e0 : N0 x = √(1 - c x ^ 2) * √(lam x) := by
      rw [← Real.sqrt_mul h1c, mul_comm, ← n2, Real.sqrt_sq n0.le]
    have hZ : ‖X (x, y) - O‖ ≤ C + ‖O‖ := (norm_sub_le _ _).trans (by linarith)
    have nx : ‖E_dx X (x, y)‖ = √(lam x) := by
      rw [← h.g11 (x, y), E3_nsq, Real.sqrt_sq (norm_nonneg _)]
    have ny : ‖E_dy X (x, y)‖ = √(lam x) := by
      rw [← h.g22 (x, y), E3_nsq, Real.sqrt_sq (norm_nonneg _)]
    have w1 : |V1 (x, y) / √(lam x)| ≤ C + ‖O‖ := by
      rw [abs_div, abs_of_pos hu, div_le_iff₀ hu]
      refine (E3_cs _ _).trans ?_
      rw [nx]
      exact mul_le_mul_of_nonneg_right hZ hu.le
    have w2 : |V2 (x, y) / √(lam x)| ≤ C + ‖O‖ := by
      rw [abs_div, abs_of_pos hu, div_le_iff₀ hu]
      refine (E3_cs _ _).trans ?_
      rw [ny]
      exact mul_le_mul_of_nonneg_right hZ hu.le
    have w3 : |E_N lam X (x, y) / lam x| ≤ C := by
      rw [abs_div, abs_of_pos (hp x), div_le_iff₀ (hp x)]; exact c3
    have w4 : |E_M lam X (x, y) / lam x| ≤ C := by
      rw [abs_div, abs_of_pos (hp x), div_le_iff₀ (hp x)]; exact c2
    have key := E3_bd (c := c x) hu (Real.sqrt_nonneg (1 - c x ^ 2))
      (Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (c x)])) (abs_le.2 ⟨(hb x).1.le, (hb x).2.le⟩) w3 w4 w1 w2 n6
    have hne := (hp x).ne'
    rw [← e0, div_mul_cancel₀ _ hu.ne', div_mul_cancel₀ _ hu.ne', hu2, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at key
    rw [← hu2] at key
    simpa only [hV0, hu2] using key
  · have t1 : Filter.Tendsto (fun x => √(lam x)) Filter.atBot (nhds 0) := by simpa using lbot.sqrt
    have t2 : Filter.Tendsto (fun x => √(1 - c x ^ 2)) Filter.atBot (nhds 0) := by
      simpa using ((hbot.pow 2).const_sub 1).sqrt
    simpa using (((t1.pow 2).const_mul C).add (t1.const_mul (C * K + 2 * C * (C + ‖O‖) + 1))).add ((t2.pow 2).const_mul K)
      |>.add (t2.const_mul (C + ‖O‖))
  · have t1 : Filter.Tendsto (fun x => √(lam x)) Filter.atTop (nhds 0) := by simpa using ltop.sqrt
    have t2 : Filter.Tendsto (fun x => √(1 - c x ^ 2)) Filter.atTop (nhds 0) := by
      simpa using ((htop.pow 2).const_sub 1).sqrt
    simpa using (((t1.pow 2).const_mul C).add (t1.const_mul (C * K + 2 * C * (C + ‖O‖) + 1))).add ((t2.pow 2).const_mul K)
      |>.add (t2.const_mul (C + ‖O‖))
lemma E3_dv {f : ℝ × ℝ → Ambient} (hf : ContDiff ℝ ∞ f) (v : Ambient) (q w : ℝ × ℝ) :
    fderiv ℝ (fun q => E_ip (f q) v) q w = E_ip (fderiv ℝ f q w) v := by
  rw [E3_ip_fd (hf.differentiable (by simp)) (differentiable_const v)]
  simp [E_ip]

lemma E3_min_n {lam : ℝ → ℝ} {X : ℝ × ℝ → Ambient} (h : E_Surf lam X) (hL : ∀ q, 0 < E_L lam X q)
    {v : Ambient} (hv : ‖v‖ = 1) {q : ℝ × ℝ} (hm : ∀ q', E_ip (X q) v ≤ E_ip (X q') v) :
    v = E_n lam X q := by
  have hX := h.smooth
  have hx := E3_dx_smooth hX
  have sv : ∀ {f : ℝ × ℝ → Ambient}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (fun q => E_ip (f q) v) :=
    fun hf => E3_ip_smooth hf contDiff_const
  have d1 : ∀ t, HasDerivAt (fun t => E_ip (X (t, q.2)) v) (E_ip (E_dx X (t, q.2)) v) t := fun t =>
    (E3_sl_x (sv hX) t q.2).congr_deriv (E3_dv hX v _ _)
  have d2 : ∀ t, HasDerivAt (fun t => E_ip (E_dx X (t, q.2)) v) (E_ip (E_dx (E_dx X) (t, q.2)) v) t := fun t =>
    (E3_sl_x (sv hx) t q.2).congr_deriv (E3_dv hx v _ _)
  have d3 : HasDerivAt (fun t => E_ip (X (q.1, t)) v) (E_ip (E_dy X q) v) q.2 :=
    (E3_sl_y (sv hX) q.1 q.2).congr_deriv (E3_dv hX v _ _)
  have mx : IsLocalMin (fun t => E_ip (X (t, q.2)) v) q.1 := Filter.Eventually.of_forall fun t => hm (t, q.2)
  have my : IsLocalMin (fun t => E_ip (X (q.1, t)) v) q.2 := Filter.Eventually.of_forall fun t => hm (q.1, t)
  have z1 : E_ip (E_dx X q) v = 0 := mx.hasDerivAt_eq_zero (d1 q.1)
  have z2 : E_ip (E_dy X q) v = 0 := my.hasDerivAt_eq_zero d3
  have ex : v = (E_ip v (E_dx X q) / lam q.1) • E_dx X q + (E_ip v (E_dy X q) / lam q.1) • E_dy X q +
    E_ip v (E_n lam X q) • E_n lam X q := E3_alg_exp (h.lam_pos q.1) (h.g11 q) (h.g22 q) (h.g12 q) v
  obtain ⟨f1, f2, f3, f4, -⟩ := E_frame h q
  rw [E3_ip_comm v (E_dx X q), E3_ip_comm v (E_dy X q), z1, z2, zero_div, zero_smul, zero_smul, zero_add, zero_add] at ex
  have h1 : E_ip v (E_n lam X q) ^ 2 = 1 := by
    have e1 : E_ip v v = 1 := by rw [E3_nsq, hv]; norm_num
    have e2 : E_ip v v = E_ip v (E_n lam X q) * E_ip v (E_n lam X q) := by
      nth_rewrite 2 [ex]
      rw [E3_ip_smulr]
    rw [sq, ← e2, e1]
  rcases mul_eq_zero.1 (show (E_ip v (E_n lam X q) - 1) * (E_ip v (E_n lam X q) + 1) = 0 by
    linear_combination h1) with h2 | h2
  · rw [sub_eq_zero.1 h2, one_smul] at ex
    exact ex
  · exfalso
    replace h2 := eq_neg_of_add_eq_zero_left h2
    have h3 : E_ip (E_dx (E_dx X) q) v < 0 := by
      rw [f4, E3_ip_add, E3_ip_smul, E3_ip_smul, z1, E3_ip_comm (E_n lam X q), h2]
      linarith [hL q]
    have e1 : deriv (fun t => E_ip (X (t, q.2)) v) = fun t => E_ip (E_dx X (t, q.2)) v :=
      funext fun t => (d1 t).deriv
    have e2 : deriv (deriv (fun t => E_ip (X (t, q.2)) v)) q.1 = E_ip (E_dx (E_dx X) q) v := by
      rw [e1]; exact (d2 q.1).deriv
    have mm := isLocalMax_of_deriv_deriv_neg (by rw [e2]; exact h3) (by rw [e1]; exact z1) (d1 q.1).continuousAt
    have ec : (fun t => E_ip (X (t, q.2)) v) =ᶠ[nhds q.1] fun _ => E_ip (X q) v := by
      filter_upwards [mm] with t ht
      exact le_antisymm ht (hm (t, q.2))
    have := ec.deriv.deriv_eq
    rw [e2] at this
    simp at this
    linarith

def E3_Phi (lam : ℝ → ℝ) (X : ℝ × ℝ → Ambient) (v : Ambient) : Ambient := v 2 • E_n lam X (v 0, v 1)

lemma E3_det3 (A : Ambient →L[ℝ] Ambient) :
    A.det = E_ip (E_cr (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1))) (A (EuclideanSpace.single 2 1)) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, E_ip, E_cr]
  ring

lemma E3_Phi_deriv {lam : ℝ → ℝ} {X : ℝ × ℝ → Ambient} (h : E_Surf lam X) (v : Ambient) :
    ∃ A : Ambient →L[ℝ] Ambient, HasFDerivAt (E3_Phi lam X) A v ∧
      A.det = v 2 ^ 2 * (E_G lam (v 0) / lam (v 0)) := by
  let P : Ambient →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 0 : Ambient →L[ℝ] ℝ).prod (EuclideanSpace.proj 1 : Ambient →L[ℝ] ℝ)
  have h1 : HasFDerivAt (fun v : Ambient => E_n lam X (v 0, v 1)) ((fderiv ℝ (E_n lam X) (v 0, v 1)).comp P) v :=
    HasFDerivAt.comp (g := E_n lam X) (f := P) v
      (((E3_n_smooth h).differentiable (by simp)) (v 0, v 1)).hasFDerivAt P.hasFDerivAt
  have h2 : HasFDerivAt (fun v : Ambient => v 2) (EuclideanSpace.proj 2 : Ambient →L[ℝ] ℝ) v :=
    (EuclideanSpace.proj 2 : Ambient →L[ℝ] ℝ).hasFDerivAt
  refine ⟨_, h2.smul h1, ?_⟩
  rw [E3_det3]
  have p0 : P (EuclideanSpace.single 0 1) = (1, 0) := by simp [P]
  have p1 : P (EuclideanSpace.single 1 1) = (0, 1) := by simp [P]
  have p2 : P (EuclideanSpace.single 2 1) = 0 := by simp [P]
  obtain ⟨f1, -, -, -, -, -, -, f8, f9⟩ := E_frame h (v 0, v 1)
  have g1 := (E_gauss h (v 0, v 1)).1
  have hl := (h.lam_pos (v 0)).ne'
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, p0, p1, p2]
  change E_ip (E_cr (v 2 • E_dx (E_n lam X) (v 0, v 1) + _) (v 2 • E_dy (E_n lam X) (v 0, v 1) + _)) _ = _
  rw [f8, f9]
  have k : ∀ (a b : Ambient) (r l L M N : ℝ), l ≠ 0 →
      E_cr (r • (-(L / l) • a - (M / l) • b)) (r • (-(M / l) • a - (N / l) • b)) =
        (r ^ 2 * ((L * N - M ^ 2) / l)) • (l⁻¹ • E_cr a b) := by
    intro a b r l L M N hl
    ext i
    fin_cases i <;> simp [E_cr] <;> field_simp <;> ring
  have k2 := k (E_dx X (v 0, v 1)) (E_dy X (v 0, v 1)) (v 2) (lam (v 0)) (E_L lam X (v 0, v 1)) (E_M lam X (v 0, v 1))
    (E_N lam X (v 0, v 1)) hl
  simp
  simp at k2
  rw [k2]
  change E_ip (_ • E_n lam X (v 0, v 1)) _ = _
  rw [E3_ip_smul, f1, g1]
  ring
lemma E3_area {lam : ℝ → ℝ} (hs : ContDiff ℝ ∞ lam) (hp : ∀ x, 0 < lam x) (hG : ∀ x, 0 < E_G lam x)
    (hbot : Filter.Tendsto (E_c lam) Filter.atBot (nhds 1))
    (htop : Filter.Tendsto (E_c lam) Filter.atTop (nhds (-1))) :
    ∫⁻ v in {v : Ambient | v 1 ∈ Ioc 0 (2 * Real.pi) ∧ v 2 ∈ Ioo 0 1},
      ENNReal.ofReal (v 2 ^ 2 * (E_G lam (v 0) / lam (v 0))) = ENNReal.ofReal (4 * Real.pi / 3) := by
  obtain ⟨hl, hc, -, hb⟩ := E3_c_facts hs hp hG hbot htop
  have cG : Continuous (E_G lam) := by
    have h2 := (contDiff_infty_iff_deriv.1 hs).2
    have h3 := (contDiff_infty_iff_deriv.1 h2).2
    exact ((h2.continuous.pow 2).div (continuous_const.mul hs.continuous)
      (fun x => mul_ne_zero two_ne_zero (hp x).ne')).sub (h3.continuous.div_const 2)
  have cg : Continuous (fun x => E_G lam x / lam x) := cG.div hs.continuous fun x => (hp x).ne'
  have g0 : ∀ x, 0 < E_G lam x / lam x := fun x => div_pos (hG x) (hp x)
  have hd : ∀ x, HasDerivAt (fun x => -E_c lam x) (E_G lam x / lam x) x := fun x =>
    (hc x).neg.congr_deriv (neg_neg _)
  have i0 : MeasureTheory.Integrable (fun x => E_G lam x / lam x) := by
    refine MeasureTheory.integrable_of_intervalIntegral_norm_bounded (l := Filter.atTop)
      (a := fun n : ℕ => -(n : ℝ)) (b := fun n : ℕ => (n : ℝ)) 2 (fun n => cg.integrableOn_Ioc)
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
      (Filter.Eventually.of_forall fun n => ?_)
    have : (fun x => ‖E_G lam x / lam x‖) = fun x => E_G lam x / lam x :=
      funext fun x => Real.norm_of_nonneg (g0 x).le
    rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (cg.intervalIntegrable _ _)]
    linarith [(hb n).1, (hb (-n)).2]
  have v0 : ∫ x, E_G lam x / lam x = 2 := by
    rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hd i0 hbot.neg htop.neg]
    norm_num
  let f : Fin 3 → ℝ → ℝ := ![fun x => E_G lam x / lam x, (Ioc 0 (2 * Real.pi)).indicator fun _ => 1,
    (Ioo 0 1).indicator fun r => r ^ 2]
  have hpi := Real.pi_pos
  have i1 : MeasureTheory.Integrable ((Ioc 0 (2 * Real.pi)).indicator fun _ => (1:ℝ)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have i2 : MeasureTheory.Integrable ((Ioo (0:ℝ) 1).indicator fun r => r ^ 2) :=
    (((continuous_pow 2).integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have v1 : ∫ x, (Ioc 0 (2 * Real.pi)).indicator (fun _ => (1:ℝ)) x = 2 * Real.pi := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
    simp
  have v2 : ∫ x, (Ioo (0:ℝ) 1).indicator (fun r => r ^ 2) x = 1 / 3 := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num), integral_pow]
    norm_num
  have hi : ∀ i, MeasureTheory.Integrable (f i) := by
    intro i
    fin_cases i
    · exact i0
    · exact i1
    · exact i2
  have fn : ∀ i x, 0 ≤ f i x := by
    intro i x
    fin_cases i
    · exact (g0 x).le
    · exact indicator_nonneg (fun _ _ => zero_le_one) x
    · exact indicator_nonneg (fun r _ => sq_nonneg r) x
  have e1 : ∫⁻ x : Fin 3 → ℝ, ENNReal.ofReal (∏ i, f i (x i)) = ENNReal.ofReal (4 * Real.pi / 3) := by
    refine (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (MeasureTheory.Integrable.fintype_prod hi)
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => fn i (x i))).symm.trans ?_
    rw [MeasureTheory.integral_fintype_prod_eq_prod, Fin.prod_univ_three]
    change ENNReal.ofReal ((∫ x, E_G lam x / lam x) * (∫ x, (Ioc 0 (2 * Real.pi)).indicator (fun _ => (1:ℝ)) x) *
      ∫ x, (Ioo (0:ℝ) 1).indicator (fun r => r ^ 2) x) = _
    rw [v0, v1, v2]
    congr 1
    ring
  rw [← e1, ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _), ← MeasureTheory.lintegral_indicator]
  · refine MeasureTheory.lintegral_congr fun v => ?_
    change _ = ENNReal.ofReal (∏ i, f i (v i))
    rw [Fin.prod_univ_three]
    change _ = ENNReal.ofReal ((E_G lam (v 0) / lam (v 0)) * (Ioc 0 (2 * Real.pi)).indicator (fun _ => (1:ℝ)) (v 1) *
      (Ioo (0:ℝ) 1).indicator (fun r => r ^ 2) (v 2))
    by_cases h1 : v 1 ∈ Ioc 0 (2 * Real.pi)
    · by_cases h2 : v 2 ∈ Ioo (0:ℝ) 1
      · rw [indicator_of_mem (show v ∈ {v : Ambient | v 1 ∈ Ioc 0 (2 * Real.pi) ∧ v 2 ∈ Ioo 0 1} from ⟨h1, h2⟩),
          indicator_of_mem h1, indicator_of_mem h2]
        congr 1
        ring
      · rw [indicator_of_notMem (fun h : v ∈ {v : Ambient | v 1 ∈ Ioc 0 (2 * Real.pi) ∧ v 2 ∈ Ioo 0 1} => h2 h.2),
          indicator_of_notMem h2]
        simp
    · rw [indicator_of_notMem (fun h : v ∈ {v : Ambient | v 1 ∈ Ioc 0 (2 * Real.pi) ∧ v 2 ∈ Ioo 0 1} => h1 h.1),
        indicator_of_notMem h1]
      simp
  · exact ((measurableSet_Ioc.preimage (EuclideanSpace.proj 1 : Ambient →L[ℝ] ℝ).continuous.measurable).inter
      (measurableSet_Ioo.preimage (EuclideanSpace.proj 2 : Ambient →L[ℝ] ℝ).continuous.measurable))
lemma E3_line (a : Ambient) : MeasureTheory.volume ((Submodule.span ℝ {a} : Submodule ℝ Ambient) : Set Ambient) = 0 := by
  refine MeasureTheory.Measure.addHaar_submodule _ _ fun h => ?_
  have h1 := finrank_span_le_card (R := ℝ) ({a} : Set Ambient)
  rw [h, finrank_top] at h1
  simp at h1

lemma E3_per_red {F : ℝ × ℝ → ℝ} (cF : Continuous F) (hF : ∀ x y, F (x, y + 2 * Real.pi) = F (x, y))
    (h : ∀ x, ∀ y ∈ Ioo 0 (2 * Real.pi), F (x, y) ≤ 0) (q : ℝ × ℝ) : F q ≤ 0 := by
  have hpi := Real.pi_pos
  have hP : Function.Periodic (fun y => F (q.1, y)) (2 * Real.pi) := fun y => hF q.1 y
  obtain ⟨y, hy, he⟩ := hP.exists_mem_Ioc (by positivity) q.2 0
  have hcl : IsClosed {y | F (q.1, y) ≤ 0} :=
    isClosed_le (cF.comp (continuous_const.prodMk continuous_id)) continuous_const
  have h1 := hcl.closure_subset_iff.2 (show Ioo 0 (2 * Real.pi) ⊆ {y | F (q.1, y) ≤ 0} from fun y hy => h q.1 y hy)
  rw [closure_Ioo (by positivity)] at h1
  have h2 : F (q.1, y) ≤ 0 := h1 ⟨hy.1.le, by simpa using hy.2⟩
  exact (le_of_eq he).trans h2

theorem E_convex {lam : ℝ → ℝ} {X : ℝ × ℝ → Ambient} (h : E_Surf lam X) (hG : ∀ x, 0 < E_G lam x)
    (hL : ∀ q, 0 < E_L lam X q) (hN : ∀ q, 0 < E_N lam X q)
    (hbot : Filter.Tendsto (E_c lam) Filter.atBot (nhds 1))
    (htop : Filter.Tendsto (E_c lam) Filter.atTop (nhds (-1)))
    (O a₁ a₂ : Ambient)
    (hmin : ∀ v : Ambient, ‖v‖ = 1 → v ≠ a₁ → v ≠ -a₁ → v ≠ a₂ → v ≠ -a₂ →
      ∃ q, (∀ q', E_ip (X q) v ≤ E_ip (X q') v) ∧ E_ip (X q) v ≤ E_ip O v) (q : ℝ × ℝ) :
    E_ip (X q - O) (E_n lam X q) ≤ 0 := by
  have hpi := Real.pi_pos
  set F : ℝ × ℝ → ℝ := fun q => E_ip (X q - O) (E_n lam X q) with hF
  have cF : Continuous F := (E3_ip_smooth (h.smooth.sub contDiff_const) (E3_n_smooth h)).continuous
  have pF : ∀ x y, F (x, y + 2 * Real.pi) = F (x, y) := fun x y => by
    simp only [hF, h.per, (E3_per h x y).2.2.1]
  refine E3_per_red cF pF (fun x0 y0 hy0 => ?_) q
  by_contra hq
  rw [not_le] at hq
  have c0 : Continuous (fun v : Ambient => v 0) := (EuclideanSpace.proj 0 : Ambient →L[ℝ] ℝ).continuous
  have c1 : Continuous (fun v : Ambient => v 1) := (EuclideanSpace.proj 1 : Ambient →L[ℝ] ℝ).continuous
  have c2 : Continuous (fun v : Ambient => v 2) := (EuclideanSpace.proj 2 : Ambient →L[ℝ] ℝ).continuous
  set S : Set Ambient := {v : Ambient | v 1 ∈ Ioc 0 (2 * Real.pi) ∧ v 2 ∈ Ioo 0 1} with hS
  set U : Set Ambient := {v : Ambient | 0 < F (v 0, v 1)} with hU
  have oU : IsOpen U := isOpen_lt continuous_const (cF.comp (c0.prodMk c1))
  have mS : MeasurableSet S := (measurableSet_Ioc.preimage c1.measurable).inter (measurableSet_Ioo.preimage c2.measurable)
  have mT : MeasurableSet (S \ U) := mS.diff oU.measurableSet
  choose A hA hdet using E3_Phi_deriv h
  set w : Ambient → ENNReal := fun v => ENNReal.ofReal (v 2 ^ 2 * (E_G lam (v 0) / lam (v 0))) with hw
  have g0 : ∀ x, 0 < E_G lam x / lam x := fun x => div_pos (hG x) (h.lam_pos x)
  have a1 : MeasureTheory.volume (E3_Phi lam X '' (S \ U)) ≤ ∫⁻ v in S \ U, w v := by
    refine (MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv MeasureTheory.volume mT
      (fun v _ => (hA v).hasFDerivWithinAt)).trans (le_of_eq ?_)
    refine MeasureTheory.lintegral_congr fun v => ?_
    rw [hdet, abs_of_nonneg (mul_nonneg (sq_nonneg _) (g0 _).le)]
  have cov : Metric.ball (0 : Ambient) 1 ⊆ (E3_Phi lam X '' (S \ U)) ∪
      (((Submodule.span ℝ {a₁} : Submodule ℝ Ambient) : Set Ambient) ∪ ((Submodule.span ℝ {a₂} : Submodule ℝ Ambient) : Set Ambient)) := by
    intro z hz
    by_cases z1 : z ∈ (Submodule.span ℝ {a₁} : Submodule ℝ Ambient)
    · exact Or.inr (Or.inl z1)
    by_cases z2 : z ∈ (Submodule.span ℝ {a₂} : Submodule ℝ Ambient)
    · exact Or.inr (Or.inr z2)
    left
    have z0 : z ≠ 0 := fun e => z1 (e ▸ Submodule.zero_mem _)
    have nz : 0 < ‖z‖ := norm_pos_iff.2 z0
    have ez : z = ‖z‖ • (‖z‖⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ nz.ne', one_smul]
    have m1 : ∀ a : Ambient, z ∉ (Submodule.span ℝ {a} : Submodule ℝ Ambient) → ‖z‖⁻¹ • z ≠ a ∧ ‖z‖⁻¹ • z ≠ -a := by
      intro a ha
      constructor
      · intro e
        rw [e] at ez
        exact ha (Submodule.mem_span_singleton.2 ⟨‖z‖, ez.symm⟩)
      · intro e
        rw [e] at ez
        exact ha (Submodule.mem_span_singleton.2 ⟨-‖z‖, by rw [neg_smul, ← smul_neg]; exact ez.symm⟩)
    have nv : ‖‖z‖⁻¹ • z‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nz.ne']
    obtain ⟨q1, hq1, hq2⟩ := hmin _ nv (m1 a₁ z1).1 (m1 a₁ z1).2 (m1 a₂ z2).1 (m1 a₂ z2).2
    have en := E3_min_n h hL nv hq1
    have hP : Function.Periodic (fun y => (X (q1.1, y), E_n lam X (q1.1, y))) (2 * Real.pi) := fun y => by
      simp only [h.per, (E3_per h q1.1 y).2.2.1]
    obtain ⟨y, hy, he⟩ := hP.exists_mem_Ioc (by positivity) q1.2 0
    simp only [Prod.mk.injEq] at he
    rw [zero_add] at hy
    have hz1 : ‖z‖ < 1 := by simpa using hz
    refine ⟨!₂[q1.1, y, ‖z‖], ⟨⟨by simpa using hy, by simpa using ⟨z0, hz1⟩⟩, ?_⟩, ?_⟩
    · intro hu
      have hu' : 0 < F (q1.1, y) := by simpa [hU] using hu
      simp only [hF] at hu'
      rw [← he.1, ← he.2, E3_ip_sub] at hu'
      change 0 < E_ip (X q1) (E_n lam X q1) - E_ip O (E_n lam X q1) at hu'
      rw [← en] at hu'
      linarith
    · have : E3_Phi lam X !₂[q1.1, y, ‖z‖] = ‖z‖ • E_n lam X (q1.1, y) := by simp [E3_Phi]
      rw [this, ← he.2]
      change ‖z‖ • E_n lam X q1 = z
      rw [← en]
      exact ez.symm
  have a2 : ENNReal.ofReal (4 * Real.pi / 3) ≤ ∫⁻ v in S \ U, w v := by
    have e : MeasureTheory.volume (Metric.ball (0 : Ambient) 1) = ENNReal.ofReal (4 * Real.pi / 3) := by
      rw [EuclideanSpace.volume_ball_fin_three]
      simp
      congr 1
      ring
    rw [← e]
    refine (MeasureTheory.measure_mono cov).trans ((MeasureTheory.measure_union_le _ _).trans ?_)
    have : MeasureTheory.volume (((Submodule.span ℝ {a₁} : Submodule ℝ Ambient) : Set Ambient) ∪
        ((Submodule.span ℝ {a₂} : Submodule ℝ Ambient) : Set Ambient)) = 0 :=
      MeasureTheory.measure_union_null (E3_line a₁) (E3_line a₂)
    rw [this, add_zero]
    exact a1
  have a3 := MeasureTheory.lintegral_inter_add_diff (μ := MeasureTheory.volume) w S oU.measurableSet
  have a4 : ∫⁻ v in S, w v = ENNReal.ofReal (4 * Real.pi / 3) := E3_area h.lam_smooth h.lam_pos hG hbot htop
  rw [a4] at a3
  have cG : Continuous (fun x => E_G lam x / lam x) := by
    have h2 := (contDiff_infty_iff_deriv.1 h.lam_smooth).2
    have h3 := (contDiff_infty_iff_deriv.1 h2).2
    exact (((h2.continuous.pow 2).div (continuous_const.mul h.lam_smooth.continuous)
      (fun x => mul_ne_zero two_ne_zero (h.lam_pos x).ne')).sub (h3.continuous.div_const 2)).div
        h.lam_smooth.continuous fun x => (h.lam_pos x).ne'
  have mw : Measurable w := ((c2.pow 2).mul (cG.comp c0)).measurable.ennreal_ofReal
  have a5 : 0 < ∫⁻ v in S ∩ U, w v := by
    rw [MeasureTheory.setLIntegral_pos_iff mw]
    set W : Set Ambient := {v : Ambient | v 1 ∈ Ioo 0 (2 * Real.pi)} ∩ {v : Ambient | v 2 ∈ Ioo (0:ℝ) 1} ∩ U with hW
    have oW : IsOpen W := ((isOpen_Ioo.preimage c1).inter (isOpen_Ioo.preimage c2)).inter oU
    have nW : W.Nonempty := by
      refine ⟨!₂[x0, y0, 1/2], ⟨by simpa using hy0, ?_⟩, by simpa [hU] using hq⟩
      show (1/2 : ℝ) ∈ Ioo (0:ℝ) 1
      constructor <;> norm_num
    refine (oW.measure_pos MeasureTheory.volume nW).trans_le (MeasureTheory.measure_mono ?_)
    rintro v ⟨⟨v1, v2⟩, v3⟩
    refine ⟨?_, ⟨⟨v1.1, v1.2.le⟩, v2⟩, v3⟩
    rw [Function.mem_support]
    exact (ENNReal.ofReal_pos.2 (mul_pos (pow_pos v2.1 2) (g0 _))).ne'
  have ht : ∫⁻ v in S \ U, w v ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b := ENNReal.ofReal (4 * Real.pi / 3)) ?_
    rw [← a3]
    exact le_add_self
  have := ENNReal.lt_add_right ht a5.ne'
  rw [add_comm, a3] at this
  exact absurd a2 (not_le.2 this)

lemma E3_neg_dx (Z : ℝ × ℝ → Ambient) : E_dx (fun q => -Z q) = fun q => -E_dx Z q := by
  funext q; unfold E_dx; rw [fderiv_fun_neg]; rfl
lemma E3_neg_dy (Z : ℝ × ℝ → Ambient) : E_dy (fun q => -Z q) = fun q => -E_dy Z q := by
  funext q; unfold E_dy; rw [fderiv_fun_neg]; rfl

lemma E3_neg_n (lam : ℝ → ℝ) (X : ℝ × ℝ → Ambient) : E_n lam (fun q => -X q) = E_n lam X := by
  funext q
  unfold E_n
  rw [E3_neg_dx, E3_neg_dy]
  congr 1
  ext i
  fin_cases i <;> simp [E_cr]

lemma E3_neg_L (lam : ℝ → ℝ) (X : ℝ × ℝ → Ambient) (q : ℝ × ℝ) :
    E_L lam (fun q => -X q) q = -E_L lam X q := by
  unfold E_L
  rw [E3_neg_n, E3_neg_dx, E3_neg_dx]
  simp [E_ip]; ring

lemma E3_neg_N (lam : ℝ → ℝ) (X : ℝ × ℝ → Ambient) (q : ℝ × ℝ) :
    E_N lam (fun q => -X q) q = -E_N lam X q := by
  unfold E_N
  rw [E3_neg_n, E3_neg_dy, E3_neg_dy]
  simp [E_ip]; ring

lemma E3_neg_iso {f : ℝ → ℝ} {Y : Ambient → Ambient} (hY : E_Iso f Y) : E_Iso f (fun v => -Y v) := by
  refine ⟨hY.smooth.neg, fun v hv c hc => by rw [hY.hom v hv c hc], fun p hp v w hv hw => ?_⟩
  rw [← hY.metric p hp v w hv hw, fderiv_fun_neg]
  simp [E_ip]

lemma E3_poscase {b : ℝ} {f : ℝ → ℝ} {Y : Ambient → Ambient} (hf : E_Prof b f) (hY : E_Iso f Y)
    (hL : ∀ q, 0 < E_L (E_lam f) (E_X Y) q) (q : ℝ × ℝ) :
    E_N (E_lam f) (E_X Y) q ^ 2 = E_lam f q.1 - (deriv (E_lam f) q.1)^2 / (4 * E_lam f q.1) := by
  obtain ⟨h, hG, hb, ht, lb, lt, ⟨O, a1, a2, hm⟩, C, hC⟩ := E_setup hf hY
  have hN : ∀ q, 0 < E_N (E_lam f) (E_X Y) q := fun q => by
    have h1 := (E_gauss h q).1
    have h2 : 0 < E_L (E_lam f) (E_X Y) q * E_N (E_lam f) (E_X Y) q := by
      nlinarith [hG q.1, sq_nonneg (E_M (E_lam f) (E_X Y) q)]
    exact (mul_pos_iff_of_pos_left (hL q)).1 h2
  exact E_integral h hG hL hN hb ht lb lt O (E_convex h hG hL hN hb ht O a1 a2 hm) C hC q

lemma E3_key {b : ℝ} {f : ℝ → ℝ} {Y : Ambient → Ambient} (hf : E_Prof b f) (hY : E_Iso f Y) (q : ℝ × ℝ) :
    E_N (E_lam f) (E_X Y) q ^ 2 = E_lam f q.1 - (deriv (E_lam f) q.1)^2 / (4 * E_lam f q.1) := by
  obtain ⟨h, hG, -⟩ := E_setup hf hY
  have hne : ∀ q, E_L (E_lam f) (E_X Y) q ≠ 0 := fun q h0 => by
    have h1 := (E_gauss h q).1
    rw [h0] at h1
    nlinarith [hG q.1, sq_nonneg (E_M (E_lam f) (E_X Y) q)]
  have cL := (E_smooth h).2.1.continuous
  by_cases hL : ∀ q, 0 < E_L (E_lam f) (E_X Y) q
  · exact E3_poscase hf hY hL q
  · simp only [not_forall, not_lt] at hL
    obtain ⟨q0, h0⟩ := hL
    have hL2 : ∀ q, E_L (E_lam f) (E_X Y) q < 0 := by
      intro q1
      by_contra h1
      obtain ⟨q2, h2⟩ := mem_range_of_exists_le_of_exists_ge cL ⟨q0, h0⟩ ⟨q1, not_lt.1 h1⟩
      exact hne q2 h2
    have key := E3_poscase hf (E3_neg_iso hY) (fun q => by
      change 0 < E_L (E_lam f) (fun q => -E_X Y q) q
      rw [E3_neg_L]
      exact neg_pos.2 (hL2 q)) q
    change E_N (E_lam f) (fun q => -E_X Y q) q ^ 2 = _ at key
    rw [E3_neg_N, neg_sq] at key
    exact key
lemma E3_curve {g : ℝ → Ambient} {v : Ambient} {t : ℝ} (h : ∀ i, HasDerivAt (fun t => g t i) (v i) t) :
    HasDerivAt g v t := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  refine ((h i).hasFDerivAt.congr_fderiv ?_).hasFDerivWithinAt
  ext
  simp

lemma E3_Yd {f : ℝ → ℝ} {Y : Ambient → Ambient} (hY : E_Iso f Y) {v : Ambient} (hv : v ≠ 0) :
    HasFDerivAt Y (fderiv ℝ Y v) v :=
  ((hY.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt

lemma E3_euler {f : ℝ → ℝ} {Y : Ambient → Ambient} (hY : E_Iso f Y) {v : Ambient} (hv : v ≠ 0) :
    fderiv ℝ Y v v = 0 := by
  have h1 : HasDerivAt (fun c : ℝ => c • v) v 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const v
  have h2 : HasFDerivAt Y (fderiv ℝ Y v) ((1:ℝ) • v) := by rw [one_smul]; exact E3_Yd hY hv
  have h3 := h2.comp_hasDerivAt (1:ℝ) h1
  have h4 : (Y ∘ fun c : ℝ => c • v) =ᶠ[nhds 1] fun _ => Y v := by
    filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with c hc
    exact hY.hom v hv c hc
  exact (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_const _ _)

lemma E3_scal {f : ℝ → ℝ} {Y : Ambient → Ambient} (hY : E_Iso f Y) {v : Ambient} (hv : v ≠ 0) {c : ℝ}
    (hc : 0 < c) (w : Ambient) : fderiv ℝ Y (c • v) w = c⁻¹ • fderiv ℝ Y v w := by
  have h1 : HasFDerivAt (fun v : Ambient => c • v) (c • ContinuousLinearMap.id ℝ Ambient) v :=
    (hasFDerivAt_id v).const_smul c
  have h3 := (E3_Yd hY (smul_ne_zero hc.ne' hv)).comp v h1
  have h4 : (Y ∘ fun v : Ambient => c • v) =ᶠ[nhds v] Y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hv] with u hu
    exact hY.hom u hu c hc
  have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (E3_Yd hY hv)
  rw [← h5]
  simp [smul_smul, inv_mul_cancel₀ hc.ne']

lemma E3_D {f lam : ℝ → ℝ} {Y : Ambient → Ambient} (hY : E_Iso f Y) (h : E_Surf lam (E_X Y))
    {s x : ℝ} (hs : 0 < Real.sin s) (h1 : Real.sinh x = Real.cos s / Real.sin s)
    (h2 : Real.cosh x = 1 / Real.sin s) :
    Real.sin s ^ 3 * E_D Y s = -(lam x * E_N lam (E_X Y) (x, 0)) := by
  set σ := Real.sin s with hσ
  have hP : ∀ y, !₂[Real.cos y, Real.sin y, Real.sinh x] = σ⁻¹ • E_S s y := by
    intro y
    ext i
    fin_cases i
    · simp [E_S, ← hσ]; field_simp
    · simp [E_S, ← hσ]; field_simp
    · simp [E_S, h1]; field_simp
  have hS0 : ∀ y, E_S s y ≠ 0 := by
    intro y h0
    have a0 : E_S s y 0 = 0 := by rw [h0]; rfl
    have a1 : E_S s y 1 = 0 := by rw [h0]; rfl
    simp [E_S, ← hσ, hs.ne'] at a0 a1
    have := Real.sin_sq_add_cos_sq y
    rw [a0, a1] at this
    norm_num at this
  have hQ0 : ∀ y, !₂[Real.cos y, Real.sin y, Real.sinh x] ≠ (0 : Ambient) := fun y => by
    rw [hP]; exact smul_ne_zero (inv_pos.2 hs).ne' (hS0 y)
  have sX := h.smooth
  have dy : ∀ y, E_dy (E_X Y) (x, y) = σ • fderiv ℝ Y (E_S s y) (E_E y) := by
    intro y
    have c1 : HasDerivAt (fun y => (!₂[Real.cos y, Real.sin y, Real.sinh x] : Ambient)) (E_E y) y := by
      refine E3_curve fun i => ?_
      fin_cases i
      · simpa [E_E] using Real.hasDerivAt_cos y
      · simpa [E_E] using Real.hasDerivAt_sin y
      · simpa [E_E] using hasDerivAt_const y (Real.sinh x)
    have c2 := (E3_Yd hY (hQ0 y)).comp_hasDerivAt y c1
    have c3 := (E3_sl_y sX x y).unique c2
    rw [c3, hP, E3_scal hY (hS0 y) (inv_pos.2 hs), inv_inv]
  have dx : E_dx (E_X Y) (x, 0) = -σ • fderiv ℝ Y (E_S s 0) !₂[Real.cos s, 0, -Real.sin s] := by
    have c1 : HasDerivAt (fun x => (!₂[Real.cos 0, Real.sin 0, Real.sinh x] : Ambient)) !₂[0, 0, Real.cosh x] x := by
      refine E3_curve fun i => ?_
      fin_cases i
      · simpa using hasDerivAt_const x (1:ℝ)
      · simpa using hasDerivAt_const x (0:ℝ)
      · simpa using Real.hasDerivAt_sinh x
    have c2 := (E3_Yd hY (hQ0 0)).comp_hasDerivAt x c1
    have c3 := (E3_sl_x sX x 0).unique c2
    have c4 : (!₂[0, 0, Real.cosh x] : Ambient) = (Real.cos s / σ) • E_S s 0 - !₂[Real.cos s, 0, -Real.sin s] := by
      ext i
      fin_cases i
      · simp [E_S, ← hσ]; field_simp; ring
      · simp [E_S]
      · simp [E_S, h2, ← hσ]
        field_simp
        have := Real.sin_sq_add_cos_sq s
        rw [← hσ] at this
        linarith
    rw [c3, hP, E3_scal hY (hS0 0) (inv_pos.2 hs), inv_inv, c4, map_sub, map_smul, E3_euler hY (hS0 0), smul_zero,
      zero_sub, smul_neg, neg_smul]
  have dyy : deriv (fun y => fderiv ℝ Y (E_S s y) (E_E y)) 0 = σ⁻¹ • E_dy (E_dy (E_X Y)) (x, 0) := by
    have e : (fun y => fderiv ℝ Y (E_S s y) (E_E y)) = fun y => σ⁻¹ • E_dy (E_X Y) (x, y) := by
      funext y
      rw [dy, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [e]
    exact ((E3_sl_y (E3_dy_smooth sX) x 0).const_smul σ⁻¹).deriv
  have hl := (h.lam_pos x).ne'
  have hN : lam x * E_N lam (E_X Y) (x, 0) =
      E_ip (E_dy (E_dy (E_X Y)) (x, 0)) (E_cr (E_dx (E_X Y) (x, 0)) (E_dy (E_X Y) (x, 0))) := by
    unfold E_N E_n
    rw [E3_ip_smulr, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]
  rw [hN, dx, dy 0]
  unfold E_D
  rw [dyy]
  have k : ∀ a b c : Ambient, σ ^ 3 * E_ip (σ⁻¹ • a) (E_cr b c) = -E_ip a (E_cr (-σ • b) (σ • c)) := by
    intro a b c
    have := hs.ne'
    simp [E_ip, E_cr]
    field_simp
    ring
  exact k _ _ _

lemma E3_lamd {b : ℝ} {f : ℝ → ℝ} (hf : E_Prof b f) {x z σ : ℝ} (hσ : 0 < σ) (hz : z ^ 2 + σ ^ 2 = 1)
    (h1 : Real.sinh x = z / σ) (h2 : Real.cosh x = 1 / σ) :
    0 < f z ∧ E_lam f x = σ ^ 2 / f z ∧
    E_lam f x - (deriv (E_lam f) x)^2 / (4 * E_lam f x) = σ ^ 4 * E_P f z / f z ^ 3 := by
  have hz1 : z ∈ Ioo (-1:ℝ) 1 := by constructor <;> nlinarith [sq_pos_of_pos hσ]
  have hzb : z ∈ Ioo (-b) b := ⟨by linarith [hz1.1, hf.hb], by linarith [hz1.2, hf.hb]⟩
  have hp := hf.pos z ⟨hz1.1.le, hz1.2.le⟩
  have ht : Real.tanh x = z := by rw [Real.tanh_eq_sinh_div_cosh, h1, h2]; field_simp
  have hd : HasDerivAt f (deriv f z) (Real.tanh x) := by
    rw [ht]
    exact ((hf.smooth.contDiffAt (isOpen_Ioo.mem_nhds hzb)).differentiableAt (by simp)).hasDerivAt
  have htd : HasDerivAt Real.tanh (σ ^ 2) x := by
    have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [e]
    refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv ?_
    rw [h1, h2]
    field_simp
    linarith
  have hu : HasDerivAt (fun x => (Real.cosh x) ^ 2 * f (Real.tanh x)) (2 * z * f z / σ ^ 2 + deriv f z) x := by
    refine (((Real.hasDerivAt_cosh x).pow 2).mul (hd.comp x htd)).congr_deriv ?_
    simp [h1, h2, ht]
    field_simp
  have hu0 : (Real.cosh x) ^ 2 * f (Real.tanh x) = f z / σ ^ 2 := by rw [ht, h2]; field_simp
  have el : E_lam f x = σ ^ 2 / f z := by unfold E_lam; rw [hu0, inv_div]
  have dl : deriv (E_lam f) x = -((2 * z * f z + σ ^ 2 * deriv f z) * σ ^ 2 / f z ^ 2) := by
    have := (hu.inv (by rw [hu0]; positivity)).deriv
    change deriv (E_lam f) x = _ at this
    rw [this, hu0]
    field_simp
  refine ⟨hp, el, ?_⟩
  rw [el, dl]
  have e1 : E_P f z = f z ^ 2 - z * f z * deriv f z - σ ^ 2 * (deriv f z)^2 / 4 := by
    unfold E_P
    rw [show 1 - z ^ 2 = σ ^ 2 by linarith]
  rw [e1]
  have e2 : σ ^ 2 / f z - (-((2 * z * f z + σ ^ 2 * deriv f z) * σ ^ 2 / f z ^ 2)) ^ 2 / (4 * (σ ^ 2 / f z)) -
      σ ^ 4 * (f z ^ 2 - z * f z * deriv f z - σ ^ 2 * (deriv f z)^2 / 4) / f z ^ 3 =
      σ ^ 2 * (1 - (z ^ 2 + σ ^ 2)) / f z := by
    field_simp
    ring
  rw [hz, sub_self, mul_zero, zero_div] at e2
  linarith
/-- rigidity: from E_setup, E_convex, E_integral applied to `Y` or `-Y` -/
theorem E_rigid {b : ℝ} {f : ℝ → ℝ} {Y : Ambient → Ambient} (hf : E_Prof b f) (hY : E_Iso f Y)
    (s : ℝ) (hs : s ∈ Ioo 0 Real.pi) :
    E_D Y s ^ 2 = Real.sin s ^ 2 * (E_P f (Real.cos s) / f (Real.cos s)^5) := by
  have h0 : 0 < Real.sin s := Real.sin_pos_of_mem_Ioo hs
  have hz : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq s]
  set x := Real.arsinh (Real.cos s / Real.sin s) with hx
  have h1 : Real.sinh x = Real.cos s / Real.sin s := Real.sinh_arsinh _
  have h2 : Real.cosh x = 1 / Real.sin s := by
    have e : Real.cosh x ^ 2 = (1 / Real.sin s) ^ 2 := by
      rw [Real.cosh_sq, h1]
      field_simp
      linarith
    exact (pow_left_inj₀ (Real.cosh_pos x).le (by positivity) two_ne_zero).1 e
  obtain ⟨p, l1, l2⟩ := E3_lamd hf h0 hz h1 h2
  have k1 := E3_D hY (E_setup hf hY).1 h0 h1 h2
  have k2 := E3_key hf hY (x, 0)
  change _ = E_lam f x - (deriv (E_lam f) x)^2 / (4 * E_lam f x) at k2
  rw [l2] at k2
  rw [l1] at k1
  have k3 : Real.sin s ^ 6 * E_D Y s ^ 2 =
      (Real.sin s ^ 2 / f (Real.cos s)) ^ 2 * (Real.sin s ^ 4 * E_P f (Real.cos s) / f (Real.cos s) ^ 3) := by
    rw [← k2]
    linear_combination (Real.sin s ^ 3 * E_D Y s - Real.sin s ^ 2 / f (Real.cos s) * E_N (E_lam f) (E_X Y) (x, 0)) * k1
  have h6 : Real.sin s ^ 6 ≠ 0 := by positivity
  apply mul_left_cancel₀ h6
  rw [k3]
  field_simp

theorem no_family : ∃ d₀ > 0, ∀ d, 0 < d → d < d₀ → ∀ (r T b : ℝ) (F : ℝ → ℝ → ℝ), Flow d r T b F →
    ∀ (ε : ℝ) (φ : ℝ × Sphere → Ambient), 0 < ε → ε ≤ T →
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 3) ∞ φ (Ico 0 ε ×ˢ univ) →
      (∀ t ∈ Ico (0:ℝ) ε, ∀ (p : Sphere) (v w : TangentSpace (𝓡 2) p),
        (F t (p.1 2))⁻¹ * rnd p v w =
          @inner ℝ Ambient inferInstance (mfderiv (𝓡 2) (𝓡 3) (fun x => φ (t, x)) p v)
            (mfderiv (𝓡 2) (𝓡 3) (fun x => φ (t, x)) p w)) → False := by
  obtain ⟨d0, h0, H⟩ := E_kpos
  refine ⟨min d0 1, lt_min h0 one_pos, fun d hd hd' r T b F hF ε φ hε hεT hφ hiso => ?_⟩
  obtain ⟨δ, hδ, hδT, hprof⟩ := H d hd (hd'.trans_le (min_le_left _ _)) r T b F hF
  have hd1 : d < 1 := hd'.trans_le (min_le_right _ _)
  obtain ⟨Φ, hΦ, hE⟩ := E_ext hε φ hφ
  obtain ⟨q0, q1, q2, q3⟩ := E_asym hd hd1 hF
  have hsub : Ico 0 (min ε δ) ⊆ Ico 0 ε := Ico_subset_Ico_right (min_le_left _ _)
  refine E_jets (ε := min ε δ) (m := (2 - d) / d^2) (lt_min hε hδ) (by apply div_pos <;> nlinarith)
    (fun q : ℝ × ℝ => E_D (fun v => Φ (q.1, v)) q.2) (E_Q F)
    ((E_Dsmooth hε Φ hΦ).mono (prod_mono hsub le_rfl))
    (q0.mono (prod_mono (Ico_subset_Ico_right ((min_le_right _ _).trans hδT)) le_rfl)) ?_ q1 q2 q3
  intro t ht s hs
  exact E_rigid (hprof t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩)
    (hE t (hsub ht) (F t) (hiso t (hsub ht))) s hs


end Sol
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426072.main) := by
  intro H
  obtain ⟨d1, h1, H1⟩ := Sol.flow_exists
  obtain ⟨d2, h2, H2⟩ := Sol.init_embedding
  obtain ⟨d3, h3, H3⟩ := Sol.no_family
  obtain ⟨d, hd0, hd⟩ := exists_between (lt_min h1 (lt_min h2 h3))
  have hd1 := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 := lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 := lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e, he, hiso⟩ := H2 d hd0 hd2
  obtain ⟨T, b, F, hF⟩ := H1 d hd0 hd1 (4 * Real.pi / surfaceArea e)
  obtain ⟨g, hg, hR⟩ := Sol.ricci_of_flow hF
  have h0 : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hF.hT⟩
  have hb := hF.hb
  have hz : ∀ p : Sphere, p.1 2 ∈ Icc (-1:ℝ) 1 := by
    intro p
    have h1 : ‖p.1‖ = 1 := by simpa using p.2
    have h2 := PiLp.norm_apply_le p.1 2
    rw [h1, Real.norm_eq_abs, abs_le] at h2
    exact h2
  have hinit : IsIsometricEmbedding (g 0) e := by
    refine ⟨he, fun p v w => ?_⟩
    have := hiso p v w
    rw [hg 0 h0 p v w, hF.init _ ⟨by linarith [(hz p).1], by linarith [(hz p).2]⟩]
    exact this
  obtain ⟨ε, φ, hε, hεT, hφ, hall⟩ := H T hF.hT e g hinit (hR _ rfl)
  refine H3 d hd0 hd3 _ T b F hF ε φ hε hεT hφ fun t ht p v w => ?_
  have := (hall t ht).2 p v w
  rw [hg t ⟨ht.1, ht.2.trans_le hεT⟩ p v w] at this
  exact this
