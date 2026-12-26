import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Saddle-point method for complex functional of real field

Source: https://mathoverflow.net/questions/295633
Credit: @yuanli19960805

The question asks which part of a complex action should be made stationary. There
are two different scalings. In exp(i(rX+iY)) the fixed factor exp(-Y) is an amplitude.
In exp(irS) the magnitude is exp(-r Im S), which depends on the parameter. The
Fréchet derivative criterion gives the equation for an interior critical point of
the whole exponent on any real normed field space. This criterion alone cannot
justify a contour deformation or guarantee a contributing saddle.

For the posted functional on a positive finite time interval, we compute all first
variations on the complexified space of continuous paths. The unique stationary
path on that interval is the constant -i/2. On the real axis the local real part is
x², minimized at zero, and the imaginary part is x, unbounded below. No real
point is stationary. Already the undamped one-variable exponential is not
Lebesgue integrable.

The symbol Dφ in the question specifies neither a measure nor a regularization.
For an explicit interpretation take any finite time slicing with positive weights
w, which may include the large parameter, and damp each coordinate by exp(-εwx²).
The theorem computes the actual integral, its nonzero free normalization, and the
Abel limits of the integral and ratio. The Gaussian formula is exact. Its exponent
is the full regularized exponent at its complex saddle. The limiting ratio is
exp(i sum(w)/4), independent of the mesh at fixed total weight. This supplies
a prescription for the example without assuming a translation-invariant
Lebesgue measure on the infinite-dimensional path space.
-/

namespace OMA.S_mo_295633

open Complex MeasureTheory Set Filter Topology

noncomputable def lagrangian (z : ℂ) : ℂ := z ^ 2 + I * z

/-- The posted action on the complexification of the real field space. -/
noncomputable def action (T : ℝ) (φ : ℝ → ℂ) : ℂ :=
  ∫ t in Icc 0 T, lagrangian (φ t)

/-- Vanishing of every first variation of the whole complex functional. -/
def Stationary (T : ℝ) (φ : ℝ → ℂ) : Prop :=
  ∀ h : ℝ → ℂ, Continuous h →
    HasDerivAt (fun r : ℂ => action T (fun t => φ t + r * h t)) 0 0

/-- Complex exponent at one site, after damping the real integration variable. -/
noncomputable def exponent (ε : ℝ) (z : ℂ) : ℂ :=
  I * lagrangian z - ε * z ^ 2

noncomputable def saddle (ε : ℝ) : ℂ := -1 / (2 * (ε - I))

/-- The time widths may include the overall positive large parameter. -/
noncomputable def kernel {n : ℕ} (w : Fin n → ℝ) (ε : ℝ) (v : Fin n → ℝ) : ℂ :=
  exp (∑ j, w j * exponent ε (v j))

/-- The same regularization with the linear term omitted. -/
noncomputable def freeKernel {n : ℕ} (w : Fin n → ℝ) (ε : ℝ) (v : Fin n → ℝ) : ℂ :=
  exp (∑ j, (w j : ℂ) * ((I - ε) * (v j : ℂ) ^ 2))

noncomputable def ratio {n : ℕ} (w : Fin n → ℝ) (ε : ℝ) : ℂ :=
  (∫ v, kernel w ε v) / (∫ v, freeKernel w ε v)

/-- Gaussian prefactor with the principal square root. -/
noncomputable def prefactor {n : ℕ} (w : Fin n → ℝ) (ε : ℝ) : ℂ :=
  ∏ j, ((Real.pi : ℂ) / ((w j : ℂ) * ((ε : ℂ) - I))) ^ (1 / 2 : ℂ)

theorem main :
    (∀ (r : ℝ) (z : ℂ), ‖exp (I * r * z)‖ = Real.exp (-r * z.im)) ∧
    (∀ r x y : ℝ, exp (I * ((r : ℂ) * x + I * y)) =
      (Real.exp (-y) : ℂ) * exp (I * (r : ℂ) * x)) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (S : E → ℂ) (x : E) (r : ℝ), r ≠ 0 → DifferentiableAt ℝ S x →
        (fderiv ℝ (fun y => exp (I * r * S y)) x = 0 ↔ fderiv ℝ S x = 0)) ∧
    (∀ (T : ℝ), 0 < T → ∀ φ : ℝ → ℂ, Continuous φ →
      (Stationary T φ ↔ ∀ t ∈ Icc 0 T, φ t = -I / 2)) ∧
    (∀ x : ℝ, (lagrangian x).re = x ^ 2 ∧ (lagrangian x).im = x ∧
      deriv (exponent 0) (x : ℂ) ≠ 0) ∧
    (¬ Integrable (fun x : ℝ => exp (exponent 0 x))) ∧
    (∀ (ε : ℝ) (z : ℂ), deriv (exponent ε) z = 0 ↔ z = saddle ε) ∧
    saddle 0 = -I / 2 ∧
    (∀ (n : ℕ) (w : Fin n → ℝ), (∀ j, 0 < w j) →
      (∀ ε : ℝ, 0 < ε → Integrable (kernel w ε) ∧ Integrable (freeKernel w ε) ∧
        (∫ v, freeKernel w ε v) ≠ 0 ∧
        (∫ v, kernel w ε v) = prefactor w ε *
          exp (((∑ j, w j : ℝ) : ℂ) / (4 * (ε - I))) ∧
        ratio w ε = exp (((∑ j, w j : ℝ) : ℂ) * exponent ε (saddle ε)) ∧
        ratio w ε = exp (((∑ j, w j : ℝ) : ℂ) / (4 * (ε - I)))) ∧
      Tendsto (fun ε => ∫ v, kernel w ε v) (𝓝[>] 0)
        (𝓝 (prefactor w 0 * exp (I * (∑ j, w j : ℝ) / 4))) ∧
      Tendsto (ratio w) (𝓝[>] 0) (𝓝 (exp (I * (∑ j, w j : ℝ) / 4)))) := by
  sorry

end OMA.S_mo_295633
