import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Poisson summation for a real quadratic theta period

After stretching the two real coordinates by reciprocal factors, take
their sum and difference. The kernel separates into a Gaussian moment
in the first coordinate and a conjugate Gaussian in the second.
The moment supplies the sign and the factor of the modular parameter
in the inversion formula.

For the two-dimensional Poisson identity first sum along one axis.
Compute the Fourier coefficients of that sum by integration term by
term, then use one-dimensional Poisson summation on each partial
transform. Only a Gaussian majorant on the original function and
summability on the dual lattice are needed.

The finite Gaussian sums and the calculation with the translated
lattice adapt the binary theta argument below. The discriminant now
has the opposite sign, and the kernel is odd under simultaneous
negation. Integration over a bounded interval preserves the modular
law and decay at all cusps. This needs no periodicity assumption.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8267da04f4b74732b465dac9e7501dce0d7566bb/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.lean

namespace RealHecke

open Filter NumberField UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup MeasureTheory
open scoped Classical Topology ModularForm MatrixGroups UpperHalfPlane nonZeroDivisors Manifold
noncomputable section

/-! ## Lattice notation -/

abbrev Pair := ℤ × ℤ

def delta (a b c : ℤ) : ℤ := 4*a*c-b^2

def Q (a b c : ℤ) (r : Pair) : ℤ := a*r.1^2 + b*r.1*r.2 + c*r.2^2

def dot (u v : Pair) : ℤ := u.1*v.1 + u.2*v.2

def shift (h : Pair) (m : ℕ) (v : Pair) : Pair :=
  (h.1 + (m : ℤ)*v.1, h.2 + (m : ℤ)*v.2)

def res {n : ℕ} (r : ZMod n × ZMod n) : Pair := (r.1.val,r.2.val)

def phase (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)

def gauss (a b c t : ℤ) (n : ℕ) [NeZero n] : ℂ :=
  ∑ r : ZMod n × ZMod n, phase ((t : ℂ) * (Q a b c (res r) : ℂ) / (n : ℂ))

lemma phase_add (z w : ℂ) : phase (z+w) = phase z * phase w := by
  simp only [phase, mul_add, Complex.exp_add]

lemma phase_int (t : ℤ) : phase (t : ℂ) = 1 := by
  apply Complex.exp_eq_one_iff.mpr
  exact ⟨t, by ring⟩

/-! ## The odd theta kernel -/

def K (x y t : ℝ) (z : ℂ) : ℂ :=
  let X := x * Real.exp t
  let Y := y * Real.exp (-t)
  (↑(Real.sqrt z.im * (X + Y)) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z * (↑(x * y) : ℂ) -
      (↑(Real.pi * z.im * (X - Y)^2) : ℂ))

lemma K_zero (t : ℝ) (z : ℂ) : K 0 0 t z = 0 := by simp [K]

lemma K_neg (x y t : ℝ) (z : ℂ) : K (-x) (-y) t z = -K x y t z := by
  dsimp only [K]
  rw [neg_mul,neg_mul,← neg_add,neg_sub_neg,sub_sq_comm (y * Real.exp (-t)),neg_mul_neg,
    mul_neg,Complex.ofReal_neg,neg_mul]

/-! ## A complex Gaussian and its first moment -/

private lemma ip_plain_int (b c : ℂ) (hb : 0 < b.re) :
    Integrable (fun x : ℝ => Complex.exp (-b * (x : ℂ)^2 + c * x)) := by
  simpa only [add_zero] using integrable_cexp_quadratic hb c 0

/-- Bound the linear factor by the sum of exponentials in the two directions. -/
lemma ip_moment_int (b c : ℂ) (hb : 0 < b.re) :
    Integrable (fun x : ℝ => (x : ℂ) * Complex.exp (-b * (x : ℂ)^2 + c * x)) := by
  have hp := (ip_plain_int b (c+1) hb).norm
  have hm := (ip_plain_int b (c-1) hb).norm
  refine (hp.add hm).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  let z := -b * (x : ℂ)^2 + c * x
  have h₁ : -b * (x : ℂ)^2 + (c+1) * x = (x : ℂ) + z := by unfold z; ring
  have h₂ : -b * (x : ℂ)^2 + (c-1) * x = (↑(-x) : ℂ) + z := by
    unfold z
    rw [Complex.ofReal_neg]
    ring
  have hx : |x| ≤ Real.exp x + Real.exp (-x) := by
    apply abs_le.mpr
    constructor <;> linarith only [Real.add_one_le_exp x, Real.add_one_le_exp (-x),
      Real.exp_pos x, Real.exp_pos (-x)]
  change ‖(x : ℂ) * Complex.exp z‖ ≤
    ‖Complex.exp (-b * (x : ℂ)^2 + (c+1) * x)‖ +
    ‖Complex.exp (-b * (x : ℂ)^2 + (c-1) * x)‖
  rw [h₁, h₂, Complex.exp_add (x : ℂ) z, Complex.exp_add (↑(-x) : ℂ) z,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
    Complex.norm_exp_ofReal, Complex.norm_exp_ofReal, ← add_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The first Gaussian moment, by integrating the derivative of the Gaussian. -/
lemma ip_moment (b c : ℂ) (hb : 0 < b.re) :
    (∫ x : ℝ, (x : ℂ) * Complex.exp (-b * (x : ℂ)^2 + c * x)) =
      c / (2*b) * ((Real.pi / b : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (c^2 / (4*b))) := by
  let f (x : ℝ) := Complex.exp (-b * (x : ℂ)^2 + c * x)
  have hf : Integrable f := ip_plain_int b c hb
  have hg : Integrable (fun x : ℝ => (x : ℂ) * f x) := ip_moment_int b c hb
  have hd (z : ℂ) : HasDerivAt (fun w : ℂ => Complex.exp (-b * w^2 + c * w))
      (c * Complex.exp (-b * z^2 + c*z) - (2*b) * (z * Complex.exp (-b * z^2 + c*z))) z := by
    convert! (((hasDerivAt_pow 2 z).const_mul (-b)).add
      ((hasDerivAt_id' z).const_mul c)).cexp using 1
    norm_num <;> ring
  have hz : (∫ x : ℝ, c * f x - (2*b) * ((x : ℂ) * f x)) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable (fun x : ℝ => (hd (x : ℂ)).comp_ofReal)
      ((hf.const_mul c).sub' (hg.const_mul (2*b))) hf
  rw [integral_sub (hf.const_mul c) (hg.const_mul (2*b)), integral_const_mul,
    integral_const_mul, sub_eq_zero] at hz
  have hq : (∫ x : ℝ, f x) = (Real.pi / b : ℂ) ^ (1 / 2 : ℂ) *
      Complex.exp (c^2 / (4*b)) := by
    have hn : (-b).re < 0 := by rw [Complex.neg_re, neg_lt_zero]; exact hb
    have h := integral_cexp_quadratic hn c 0
    simp only [add_zero, neg_neg, zero_sub, mul_neg, div_neg] at h
    exact h
  have hb' : b ≠ 0 := fun h => hb.ne' (by rw [h, Complex.zero_re])
  have h2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb'
  rw [← hq, div_mul_eq_mul_div, eq_div_iff h2, mul_comm _ (2*b)]
  exact hz.symm

/-! ## The conjugate pair of square roots -/

open scoped ComplexConjugate

private def B (w : ℂ) := (Real.pi : ℂ) * Complex.I / (2*w)
private def L (u : ℝ) := -(Real.pi : ℂ) * Complex.I * u

lemma ip_nonzero {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by
  intro e
  rw [e,Complex.zero_im] at hz
  exact lt_irrefl _ hz

lemma reciprocal_im {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  rw [neg_div,one_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr (ip_nonzero hz))

private lemma ip_bpos {z : ℂ} (hz : 0 < z.im) : 0 < (B z).re := by
  have he : B z = -(Real.pi : ℂ) * Complex.I * (-1 / z) / 2 := by unfold B; ring
  rw [he,Complex.div_ofNat_re, mul_assoc, neg_mul,Complex.neg_re,
    Complex.mul_re, Complex.I_mul_re, Complex.ofReal_im, Complex.ofReal_re]
  have hs := reciprocal_im hz
  simp only [zero_mul,sub_zero,mul_neg,neg_neg]
  positivity

private lemma ip_sqrt {z : ℂ} (hz : 0 < z.im) :
    Real.sqrt (-1 / z).im = Real.sqrt z.im / ‖z‖ := by
  rw [neg_div,one_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg, Complex.normSq_eq_norm_sq,
      Real.sqrt_div hz.le,Real.sqrt_sq (norm_nonneg z)]

private lemma ip_conj_pow {u : ℂ} (hu : 0 < u.re) :
    u ^ (1/2 : ℂ) * conj u ^ (1/2 : ℂ) = (‖u‖ : ℂ) := by
  have ha : u.arg ≠ Real.pi := fun h => (not_lt_of_ge hu.le) (Complex.arg_eq_pi_iff.mp h).1
  rw [Complex.conj_cpow _ _ ha,map_div₀,map_one,map_ofNat,Complex.mul_conj']
  rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real,← Complex.ofReal_pow,← Real.sqrt_eq_rpow,Real.sq_sqrt (norm_nonneg _)]

private lemma ip_const {z : ℂ} (hz : 0 < z.im) :
    ((Real.pi : ℂ)/B z)^(1/2 : ℂ) * ((Real.pi : ℂ)/conj (B z))^(1/2 : ℂ) =
      2 * (‖z‖ : ℂ) := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hi := Complex.I_ne_zero
  have hz0 := ip_nonzero hz
  have he : (Real.pi : ℂ)/B z = -Complex.I * (2*z) := by
    unfold B
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hr : 0 < ((Real.pi : ℂ)/B z).re := by
    rw [he,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]
    simpa [two_mul] using add_pos hz hz
  rw [show (Real.pi : ℂ)/conj (B z) = conj ((Real.pi : ℂ)/B z) by simp,
    ip_conj_pow hr,he,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_mul,Complex.norm_ofNat]
  push_cast
  rfl

/-! ## Diagonal coordinates -/

private def diagExp (z : ℂ) (U V : ℝ) : ℂ :=
  Real.pi * Complex.I * z / 2 * (U : ℂ)^2 -
    Real.pi * Complex.I * conj z / 2 * (V : ℂ)^2

lemma K_diag (x y t : ℝ) (z : ℂ) :
    K x y t z = (Real.sqrt z.im : ℂ) * ↑(x * Real.exp t + y * Real.exp (-t)) *
      Complex.exp (diagExp z (x * Real.exp t + y * Real.exp (-t))
        (x * Real.exp t - y * Real.exp (-t))) := by
  let X := x * Real.exp t
  let Y := y * Real.exp (-t)
  have hxy : x*y = X*Y := by
    dsimp only [X,Y]
    rw [mul_mul_mul_comm x, ← Real.exp_add, add_neg_cancel,Real.exp_zero,mul_one]
  dsimp only [K]
  rw [Complex.ofReal_mul (Real.sqrt z.im),hxy]
  congr 2
  change 2 * (Real.pi : ℂ) * Complex.I * z * (↑(X * Y) : ℂ) -
    (↑(Real.pi * z.im * (X - Y)^2) : ℂ) = diagExp z (X+Y) (X-Y)
  unfold diagExp
  push_cast
  rw [Complex.im_eq_sub_conj]
  field_simp [Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

private def G (z : ℂ) (u v : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Real.sqrt (-1/z).im : ℂ) * (((p.1 : ℂ) *
    Complex.exp (-B z * (p.1 : ℂ)^2 + L u * p.1)) *
    Complex.exp (-(conj (B z)) * (p.2 : ℂ)^2 + (conj (L v)) * p.2))

private lemma ip_mod (z : ℂ) (u v : ℝ) (hz : 0 < z.im) :
    L u ^ 2 / (4 * B z) + conj (L v) ^ 2 / (4 * conj (B z)) = diagExp z u v := by
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h0 := ip_nonzero hz
  have h0' : conj z ≠ 0 := by simpa using h0
  simp only [L,B,diagExp,map_div₀,map_mul,map_neg,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  field_simp [Complex.I_ne_zero]
  ring

private lemma ip_pre (z : ℂ) (u : ℝ) (hz : 0 < z.im) :
    L u / (2*B z) = -z * u := by
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h0 := ip_nonzero hz
  unfold L B
  field_simp [Complex.I_ne_zero]

private lemma ip_integral (z : ℂ) (u v : ℝ) (hz : 0 < z.im) :
    (∫ p : ℝ × ℝ, G z u v p) =
      2 * (-z) * ((Real.sqrt z.im : ℂ) * u * Complex.exp (diagExp z u v)) := by
  have hb := ip_bpos hz
  have hb' : 0 < (conj (B z)).re := hb
  have hq : (∫ y : ℝ, Complex.exp (-(conj (B z)) * (y : ℂ)^2 + (conj (L v)) * y)) =
      (Real.pi / conj (B z) : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (conj (L v)^2 / (4 * conj (B z))) := by
    have hn : (-(conj (B z))).re < 0 := by simpa using hb'
    simpa only [add_zero,neg_neg,zero_sub,mul_neg,div_neg] using
      integral_cexp_quadratic hn (conj (L v)) 0
  let f (x : ℝ) := (x : ℂ) * Complex.exp (-B z * (x : ℂ)^2 + L u * x)
  let g (y : ℝ) := Complex.exp (-(conj (B z)) * (y : ℂ)^2 + (conj (L v)) * y)
  change (∫ p : ℝ × ℝ, (Real.sqrt (-1/z).im : ℂ) * (f p.1 * g p.2)
    ∂(volume.prod volume)) = _
  rw [integral_const_mul,integral_prod_mul]
  dsimp only [f,g]
  rw [ip_moment _ _ hb,hq,ip_pre _ _ hz,ip_sqrt hz, Complex.ofReal_div,
    ← ip_mod z u v hz, Complex.exp_add]
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (ip_nonzero hz))
  generalize Complex.exp (L u ^ 2 / (4 * B z)) = a
  generalize Complex.exp (conj (L v) ^ 2 / (4 * conj (B z))) = b
  have hc := ip_const hz
  field_simp [hn]
  linear_combination -(z * Real.sqrt z.im * (u : ℂ) * a * b) * hc

/-! ## Gaussian decay and Fourier normalisation -/

lemma ip_decay {f : ℝ → ℂ} {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (h : ∀ x, ‖f x‖ ≤ M * Real.exp (-c*x^2)) :
    Asymptotics.IsBigO (cocompact ℝ) f (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (M * c⁻¹) ?_
  have h0 : ∀ᶠ x in cocompact ℝ, x ≠ 0 :=
    (eventually_cofinite_ne (0 : ℝ)).filter_mono cocompact_le_cofinite
  filter_upwards [h0] with x hx
  have hle : c * x^2 ≤ Real.exp (c * x^2) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    ‖f x‖ ≤ M * Real.exp (-c*x^2) := h x
    _ = M * (Real.exp (c*x^2))⁻¹ := by rw [neg_mul,Real.exp_neg]
    _ ≤ M * (c*x^2)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hc (sq_pos_of_ne_zero hx)) hle) hM
    _ = M * c⁻¹ * ‖|x| ^ (-(2:ℝ))‖ := by
      rw [Real.norm_eq_abs,Real.rpow_neg (abs_nonneg x),Real.rpow_two,sq_abs,
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x)),mul_inv_rev]
      ring

lemma ip_summable {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c*(n:ℝ)^2)) := by
  have hn : Summable (fun n : ℕ => Real.exp (-c*(n:ℝ)^2)) := by
    refine Real.summable_exp_nat_mul_of_ge (f := fun n => (n:ℝ)^2) (neg_lt_zero.mpr hc) ?_
    intro n
    exact_mod_cast Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) n
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [Int.cast_natCast,Int.cast_neg,neg_sq] using And.intro hn hn

open scoped FourierTransform

private def osc (u w : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * u * w) * Complex.I)

private lemma norm_osc (u w : ℝ) : ‖osc u w‖ = 1 := by
  simp [osc, Complex.norm_exp]

private lemma ft_real (f : ℝ → ℂ) (w : ℝ) : 𝓕 f w = ∫ u : ℝ, osc u w * f u := by
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rfl

def ft (f : ℝ → ℝ → ℂ) (v : ℝ × ℝ) : ℂ :=
  ∫ z : ℝ × ℝ, osc z.1 v.1 * (osc z.2 v.2 * f z.1 z.2)

private lemma poisson_one {f : ℝ → ℂ} (hf : Continuous f)
    {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (h : ∀ x, ‖f x‖ ≤ M * Real.exp (-c*x^2))
    (hs : Summable fun n : ℤ => 𝓕 f n) :
    (∑' n : ℤ, f n) = ∑' n : ℤ, 𝓕 f n := by
  simpa using Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf one_lt_two
    (ip_decay hc hM h) hs 0

/-! ## Change of variables in the plane -/

lemma ip_det (a b c d : ℝ) (h : a*d - b*c ≠ 0) (f : ℝ × ℝ → ℂ) :
    (∫ z : ℝ × ℝ, f (a*z.1 + b*z.2, c*z.1 + d*z.2)) =
      (|a*d - b*c| : ℝ)⁻¹ • (∫ z : ℝ × ℝ, f z) := by
  let L := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![a, b; c, d]
  have hdet : LinearMap.det L = a*d - b*c := by
    unfold L
    rw [LinearMap.det_toLin, Matrix.det_fin_two_of]
  have hL : LinearMap.det L ≠ 0 := by rwa [hdet]
  have he : MeasurableEmbedding L :=
    (L.equivOfDetNeZero hL).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  calc
    _ = ∫ z : ℝ × ℝ, f (L z) := by simp only [L, Matrix.toLin_finTwoProd_apply]
    _ = ∫ z, f z ∂Measure.map L volume := (he.integral_map f).symm
    _ = _ := by
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL, integral_smul_measure,
        ENNReal.toReal_ofReal (abs_nonneg _), hdet, abs_inv]

private lemma ip_dexp {z : ℂ} (hz : 0 < z.im) (u v : ℝ) :
    diagExp (-1 / z) u v =
      -B z * (u : ℂ)^2 + -(conj (B z)) * (v : ℂ)^2 := by
  simp only [diagExp,B,map_div₀,map_mul,map_neg,map_ofNat,map_one,Complex.conj_ofReal,
    Complex.conj_I]
  have h0 := ip_nonzero hz
  have h0' : conj z ≠ 0 := by simpa using h0
  field_simp
  ring

private lemma ip_factor {z : ℂ} (hz : 0 < z.im) (x y t u v r s j k : ℝ)
    (h : 2 * (r*j+s*k) = (x*Real.exp t+y*Real.exp (-t))*u -
      (x*Real.exp t-y*Real.exp (-t))*v) :
    osc r j * (osc s k * K x y t (-1/z)) =
      G z u v (x*Real.exp t+y*Real.exp (-t),x*Real.exp t-y*Real.exp (-t)) := by
  let U := x*Real.exp t+y*Real.exp (-t)
  let V := x*Real.exp t-y*Real.exp (-t)
  have he : ↑(-2 * Real.pi * r * j) * Complex.I + ↑(-2 * Real.pi * s * k) * Complex.I =
      L u * U + conj (L v) * V := by
    have h' : 2 * ((r : ℂ)*j+(s : ℂ)*k) = (U : ℂ)*u - (V : ℂ)*v := by
      exact_mod_cast h
    simp only [L,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    linear_combination -(Real.pi * Complex.I) * h'
  rw [K_diag,ip_dexp hz]
  change Complex.exp _ * (Complex.exp _ * (↑(Real.sqrt (-1/z).im) * (U : ℂ) *
    Complex.exp (-B z * (U : ℂ)^2 + -(conj (B z)) * (V : ℂ)^2))) = G z u v (U,V)
  have hx (a b c d e : ℂ) : a * (b * (c * d * e)) = c * d * (a * b * e) := by ring
  rw [hx,← Complex.exp_add,he]
  dsimp only [G]
  simp only [Complex.exp_add]
  ring

/-! ## The two linear forms and their dual -/

structure Frame where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  reg : a*d-b*c ≠ 0

namespace Frame

def det (q : Frame) := q.a*q.d-q.b*q.c

lemma nonzero (q : Frame) : q.det ≠ 0 := q.reg

def X (q : Frame) (r s : ℝ) := q.a*r+q.b*s
def Y (q : Frame) (r s : ℝ) := q.c*r+q.d*s

def F (q : Frame) (t : ℝ) (z : ℂ) (r s : ℝ) : ℂ := K (q.X r s) (q.Y r s) t z

def scale (q : Frame) (s : ℝ) (hs : s ≠ 0) : Frame :=
  ⟨q.a*s,q.b*s,q.c*s,q.d*s,by
    rw [show q.a*s*(q.d*s)-q.b*s*(q.c*s) = q.det*s^2 by unfold det; ring]
    exact mul_ne_zero q.nonzero (pow_ne_zero 2 hs)⟩

lemma scale_det (q : Frame) (s : ℝ) (hs : s ≠ 0) : (q.scale s hs).det = q.det*s^2 := by
  dsimp only [scale,det]
  ring

def inv (q : Frame) : Frame :=
  ⟨-q.b/q.det,q.a/q.det,q.d/q.det,-q.c/q.det,by
    have h := q.nonzero
    rw [show -q.b/q.det*(-q.c/q.det)-q.a/q.det*(q.d/q.det) = -q.det/(q.det ^ 2) by
      rw [div_mul_div_comm,div_mul_div_comm,← sub_div,← sq]
      unfold det
      ring]
    exact div_ne_zero (neg_ne_zero.mpr h) (pow_ne_zero _ h)⟩

lemma inv_scale_X (q : Frame) (s : ℝ) (hs : s ≠ 0) (r l : ℝ) :
    (q.scale s hs).inv.X r l = q.inv.X r l / s := by
  dsimp only [inv,X]
  rw [scale_det]
  have h := q.nonzero
  dsimp only [scale]
  field_simp

lemma inv_scale_Y (q : Frame) (s : ℝ) (hs : s ≠ 0) (r l : ℝ) :
    (q.scale s hs).inv.Y r l = q.inv.Y r l / s := by
  dsimp only [inv,Y]
  rw [scale_det]
  have h := q.nonzero
  dsimp only [scale]
  field_simp

lemma pairing (q : Frame) (r s j k : ℝ) :
    q.X r s * q.inv.Y j k + q.Y r s * q.inv.X j k = r*j+s*k := by
  have h := q.nonzero
  dsimp only [X,Y,inv]
  field_simp
  unfold det
  ring

lemma diag_pairing (q : Frame) (t r s j k : ℝ) :
    2*(r*j+s*k) =
      (q.X r s*Real.exp t+q.Y r s*Real.exp (-t))*
      (q.inv.X j k*Real.exp t+q.inv.Y j k*Real.exp (-t)) -
      (q.X r s*Real.exp t-q.Y r s*Real.exp (-t))*
      (q.inv.X j k*Real.exp t-q.inv.Y j k*Real.exp (-t)) := by
  rw [← q.pairing, Real.exp_neg]
  field_simp
  ring

end Frame

/-! ## Fourier inversion for the kernel -/

namespace Frame

set_option maxHeartbeats 600000 in
private lemma coord_integral (q : Frame) (t : ℝ) (g : ℝ × ℝ → ℂ) :
    (∫ p : ℝ × ℝ, g (q.X p.1 p.2*Real.exp t+q.Y p.1 p.2*Real.exp (-t),
                        q.X p.1 p.2*Real.exp t-q.Y p.1 p.2*Real.exp (-t))) =
      (2*|q.det| : ℝ)⁻¹ • (∫ p : ℝ × ℝ, g p) := by
  let a := q.a*Real.exp t+q.c*Real.exp (-t)
  let b := q.b*Real.exp t+q.d*Real.exp (-t)
  let c := q.a*Real.exp t-q.c*Real.exp (-t)
  let d := q.b*Real.exp t-q.d*Real.exp (-t)
  have h : a*d-b*c = -2*q.det := by
    dsimp only [a,b,c,d,det]
    rw [Real.exp_neg]
    field_simp
    ring
  have hn : a*d-b*c ≠ 0 := by rw [h]; exact mul_ne_zero (by norm_num) q.nonzero
  have hi := ip_det a b c d hn g
  rw [h,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at hi
  rw [← hi]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  dsimp only
  apply congrArg g
  apply Prod.ext <;> dsimp only [X,Y,a,b,c,d] <;> ring

lemma inversion (q : Frame) (t : ℝ) {z : ℂ} (hz : 0 < z.im) (j k : ℝ) :
    ft (q.F t (-1/z)) (j,k) =
      (-z / ↑|q.det|) * q.inv.F t z j k := by
  let u := q.inv.X j k*Real.exp t+q.inv.Y j k*Real.exp (-t)
  let v := q.inv.X j k*Real.exp t-q.inv.Y j k*Real.exp (-t)
  have h (p : ℝ × ℝ) := ip_factor hz (q.X p.1 p.2) (q.Y p.1 p.2) t u v p.1 p.2 j k
    (q.diag_pairing t p.1 p.2 j k)
  change (∫ p : ℝ × ℝ, osc p.1 j * (osc p.2 k * K (q.X p.1 p.2) (q.Y p.1 p.2) t (-1/z))) = _
  simp_rw [h]
  rw [q.coord_integral,ip_integral _ _ _ hz,F,K_diag,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat]
  change ((2*↑|q.det| : ℂ)⁻¹ * (2 * -z * _)) =
    -z / ↑|q.det| * (↑(Real.sqrt z.im) * (u : ℂ) * Complex.exp (diagExp z u v))
  have hn := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr q.nonzero)
  field_simp

end Frame

/-! ## Shifted lattices -/

private lemma osc_shift (p u w : ℝ) : osc (p+u) w = phase (-(u:ℂ)*w) * osc p w := by
  rw [osc,osc,phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ft_shift (f : ℝ → ℝ → ℂ) (u v j k : ℝ) :
    ft (fun x y => f (x+u) (y+v)) (j,k) =
      phase ((u:ℂ)*j + (v:ℂ)*k) * ft f (j,k) := by
  let g (p : ℝ × ℝ) := osc p.1 j * (osc p.2 k * f p.1 p.2)
  have hi := integral_add_right_eq_self g (u,v) (μ := volume)
  change (∫ p : ℝ × ℝ, osc p.1 j * (osc p.2 k * f (p.1+u) (p.2+v))) =
    phase _ * ∫ p : ℝ × ℝ, g p
  rw [← hi,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  dsimp only [g,Prod.fst_add,Prod.snd_add]
  rw [osc_shift,osc_shift]
  have he : phase ((u:ℂ)*j + (v:ℂ)*k) * phase (-(u:ℂ)*j) * phase (-(v:ℂ)*k) = 1 := by
    rw [← phase_add,← phase_add]
    convert phase_int 0 using 2
    push_cast
    ring
  linear_combination -(osc p.1 j * (osc p.2 k * f (p.1+u) (p.2+v))) * he

def theta (q : Frame) (t : ℝ) (m : ℕ) (h : Pair) (z : ℂ) : ℂ :=
  ∑' v : Pair, q.F t z (shift h m v).1 (shift h m v).2

def thetaF (q : Frame) (t : ℝ) (m : ℕ) (h : Pair) (τ : ℍ) : ℂ := theta q t m h τ

def dualTerm (q : Frame) (t : ℝ) (m : ℕ) (h : Pair) (z : ℂ) (p : Pair) : ℂ :=
  phase ((dot p h : ℂ) / (m : ℂ)) *
    K (q.inv.X p.1 p.2 / m) (q.inv.Y p.1 p.2 / m) t z

def dual (q : Frame) (t : ℝ) (m : ℕ) (h : Pair) (z : ℂ) : ℂ :=
  ∑' v : Pair, dualTerm q t m h z v

private lemma phase_norm (t : ℤ) (m : ℕ) : ‖phase ((t : ℂ) / m)‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]

private def sample (q : Frame) (t : ℝ) (m : ℕ) (h : Pair) (z : ℂ) (x y : ℝ) :=
  q.F t z ((h.1:ℝ)+m*x) ((h.2:ℝ)+m*y)

private lemma sample_value (q : Frame) (t : ℝ) (m : ℕ) (h : Pair) (z : ℂ) (p : Pair) :
    sample q t m h z p.1 p.2 = q.F t z (shift h m p).1 (shift h m p).2 := by
  simp [sample,shift]

private lemma sample_ft (q : Frame) (t : ℝ) {m : ℕ} (hm : 0 < m) (h : Pair)
    {z : ℂ} (hz : 0 < z.im) (p : Pair) :
    ft (sample q t m h (-1/z)) (p.1,p.2) =
      (-z / ((m : ℂ)^2 * ↑|q.det|)) * dualTerm q t m h z p := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let r := q.scale m hm0
  have he : sample q t m h (-1/z) =
      fun x y => r.F t (-1/z) (x+h.1/(m:ℝ)) (y+h.2/(m:ℝ)) := by
    funext x y
    dsimp only [sample,r,Frame.scale,Frame.F,Frame.X,Frame.Y]
    congr 1 <;> field_simp <;> ring
  rw [he,ft_shift,Frame.inversion _ t hz]
  have hd : ↑((h.1 : ℝ)/m) * (p.1 : ℝ) + ↑((h.2 : ℝ)/m) * (p.2 : ℝ) =
      ((dot p h : ℤ) : ℂ)/(m:ℂ) := by
    unfold dot
    push_cast
    ring
  rw [hd,dualTerm]
  unfold r
  rw [Frame.scale_det,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)),
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,Frame.F,
    Frame.inv_scale_X,Frame.inv_scale_Y,mul_comm (↑|q.det| : ℂ)]
  ring

/-! ## Majorants uniform on bounded intervals -/

private lemma ip_absorb (X Y u : ℝ) (hu : 0 < u) :
    |Real.sqrt u * (X+Y)| * Real.exp (-Real.pi * u * (X^2 + Y^2)) ≤
      2 * Real.exp (-u * (X^2 + Y^2)) := by
  let A := u * (X^2 + Y^2)
  have hA : 0 ≤ A := mul_nonneg hu.le (add_nonneg (sq_nonneg X) (sq_nonneg Y))
  have hs : |Real.sqrt u * (X+Y)|^2 ≤ 2*A := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hu.le]
    calc
      u * (X+Y)^2 ≤ u * (2 * (X^2 + Y^2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (X-Y)]) hu.le
      _ = 2*A := by unfold A; ring
  have hb : |Real.sqrt u * (X+Y)| ≤ 2 * Real.exp A := by
    nlinarith only [hs, hA, Real.add_one_le_exp A, sq_nonneg (|Real.sqrt u * (X+Y)|-1)]
  calc
    _ ≤ (2 * Real.exp A) * Real.exp (-Real.pi * u * (X^2 + Y^2)) :=
      mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = 2 * Real.exp (A + -Real.pi * u * (X^2 + Y^2)) := by rw [Real.exp_add, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul, neg_mul, mul_assoc Real.pi]
      change A + -(Real.pi * A) ≤ -A
      have hπ : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
      linarith only [mul_le_mul_of_nonneg_right hπ hA]

lemma ip_major (x y t : ℝ) (z : ℂ) (hz : 0 < z.im) :
    ‖K x y t z‖ ≤ 2 * Real.exp (-z.im * ((x*Real.exp t)^2 + (y*Real.exp (-t))^2)) := by
  let X := x * Real.exp t
  let Y := y * Real.exp (-t)
  have hxy : X * Y = x * y := by
    unfold X Y
    rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * z * (↑(x*y) : ℂ) -
      (↑(Real.pi * z.im * (X-Y)^2) : ℂ)).re = -Real.pi * z.im * (X^2 + Y^2) := by
    rw [← hxy]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  dsimp only [K]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre]
  exact ip_absorb X Y z.im hz

lemma ip_uniform (x y t T : ℝ) (ht : |t| ≤ T) (z : ℂ) (hz : 0 < z.im) :
    ‖K x y t z‖ ≤ 2 * Real.exp (-z.im * Real.exp (-2*T) * (x^2 + y^2)) := by
  have hterm (a r : ℝ) (hr : -T ≤ r) :
      Real.exp (-2*T) * a^2 ≤ (a * Real.exp r)^2 := by
    rw [mul_pow, mul_comm (a^2), sq (Real.exp r), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hr])) (sq_nonneg a)
  apply (ip_major x y t z hz).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [mul_assoc (-z.im) (Real.exp (-2*T))]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hz.le)
  rw [mul_add]
  exact add_le_add (hterm x t (abs_le.mp ht).1) (hterm y (-t) (neg_le_neg (abs_le.mp ht).2))

lemma ip_coercive {A B C D : ℝ} (h : A*D-B*C ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v : ℝ,
      c*(u^2+v^2) ≤ (A*u+B*v)^2+(C*u+D*v)^2 := by
  let S := A^2+B^2+C ^ 2+D^2+1
  have hS : 0 < S := by unfold S; positivity
  refine ⟨(A*D-B*C)^2 / S, div_pos (sq_pos_of_ne_zero h) hS, ?_⟩
  intro u v
  let X := A*u+B*v
  let Y := C*u+D*v
  rw [div_mul_eq_mul_div, div_le_iff₀ hS]
  have he : (X^2+Y^2)*S = (A*D-B*C)^2*(u^2+v^2) +
      ((A*X+C*Y)^2+(B*X+D*Y)^2+X^2+Y^2) := by
    unfold X Y S
    ring
  change (A*D-B*C)^2*(u^2+v^2) ≤ (X^2+Y^2)*S
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

lemma ip_affine {A B C D : ℝ} (h : A*D-B*C ≠ 0) (p q : ℝ) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ u v : ℝ,
      c*(u^2+v^2)-M ≤ (A*u+B*v+p)^2+(C*u+D*v+q)^2 := by
  obtain ⟨c,hc,hbound⟩ := ip_coercive h
  refine ⟨c/2,p^2+q^2,half_pos hc,add_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  intro u v
  linarith only [hbound u v, sq_nonneg (A*u+B*v+2*p), sq_nonneg (C*u+D*v+2*q)]

/-! ## Partial transforms and absolute convergence -/

private def bell (c x : ℝ) := Real.exp (-c*x^2)

private lemma bell_nonneg (c x : ℝ) : 0 ≤ bell c x := (Real.exp_pos _).le

private lemma bell_le {c : ℝ} (hc : 0 < c) (x : ℝ) : bell c x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg x))

private lemma bell_sum {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => bell c n) := ip_summable hc

private lemma bell_int {c : ℝ} (hc : 0 < c) : Integrable (bell c) := integrable_exp_neg_mul_sq hc

private lemma bell_prod {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℤ × ℤ => bell c p.1 * bell c p.2) :=
  (bell_sum hc).mul_of_nonneg (bell_sum hc) (fun _ => bell_nonneg _ _) (fun _ => bell_nonneg _ _)

section
variable {f : ℝ → ℝ → ℂ} {c M : ℝ}
  (hf : Continuous (Function.uncurry f)) (hc : 0 < c) (hM : 0 ≤ M)
  (h : ∀ x y, ‖f x y‖ ≤ M * bell c x * bell c y)

include hc h in
private lemma ip_sample : Summable (fun p : ℤ × ℤ => f p.1 p.2) := by
  refine Summable.of_norm_bounded ((bell_prod hc).mul_left M) fun p => ?_
  simpa only [mul_assoc] using h p.1 p.2

include hf hc h in
private lemma ip_fubini (v : ℝ × ℝ) :
    𝓕 (fun x : ℝ => ∫ y : ℝ, osc y v.2 * f x y) v.1 = ft f v := by
  have hi : Integrable (fun z : ℝ × ℝ => osc z.1 v.1 * (osc z.2 v.2 * f z.1 z.2))
      (volume.prod volume) := by
    refine ((bell_int hc).const_mul M |>.mul_prod (bell_int hc)).mono' ?_
      (ae_of_all _ fun z => ?_)
    · change AEStronglyMeasurable
        (fun z : ℝ × ℝ => osc z.1 v.1 * (osc z.2 v.2 * Function.uncurry f z)) _
      unfold osc
      fun_prop
    · rw [norm_mul,norm_osc,one_mul,norm_mul,norm_osc,one_mul]
      exact h _ _
  rw [ft_real,ft,show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,integral_prod _ hi]
  simp_rw [integral_const_mul]

include hf hc h in
private lemma ip_swap (w : ℝ) :
    𝓕 (fun y : ℝ => ∑' n : ℤ, f n y) w =
      ∑' n : ℤ, ∫ y : ℝ, osc y w * f n y := by
  let g (n : ℤ) (y : ℝ) := osc y w * f n y
  have hi (n : ℤ) : Integrable (g n) := by
    refine ((bell_int hc).const_mul (M * bell c n)).mono' ?_ (ae_of_all _ fun y => ?_)
    · have hn : Continuous (f n) := hf.comp (continuous_const.prodMk continuous_id')
      unfold g osc
      fun_prop
    · simp only [g,norm_mul,norm_osc,one_mul]
      exact h _ _
  have hs : Summable (fun n : ℤ => ∫ y : ℝ, ‖g n y‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun y => norm_nonneg _)) ?_
      (((bell_sum hc).mul_left M).mul_right (∫ y : ℝ, bell c y))
    intro n
    rw [← integral_const_mul]
    apply integral_mono (hi n).norm ((bell_int hc).const_mul _)
    intro y
    simp only [g,norm_mul,norm_osc,one_mul]
    exact h _ _
  rw [ft_real]
  simp_rw [← tsum_mul_left]
  exact (integral_tsum_of_summable_integral_norm hi hs).symm
end

private lemma ip_partial {f : ℝ → ℝ → ℂ} {c M : ℝ}
    (hf : Continuous (Function.uncurry f)) (hc : 0 < c) (hM : 0 ≤ M)
    (h : ∀ x y, ‖f x y‖ ≤ M * bell c x * bell c y)
    (k : ℤ) (hk : Summable (fun n : ℤ => ft f (n,k))) :
    𝓕 (fun y : ℝ => ∑' n : ℤ, f n y) k = ∑' n : ℤ, ft f (n,k) := by
    let g (y : ℝ) := ∑' n : ℤ, f n y
    let G (x y : ℝ) := osc y k * f x y
    let F (x : ℝ) := ∫ y : ℝ, G x y
    have hG (x y : ℝ) : ‖G x y‖ ≤ M * bell c x * bell c y := by
      simp only [G,norm_mul,norm_osc,one_mul]
      exact h x y
    have hFc : Continuous F := by
      refine continuous_of_dominated (F := G) ?_ ?_ ((bell_int hc).const_mul M) ?_
      · intro x
        have hn : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id')
        unfold G osc
        fun_prop
      · intro x
        exact ae_of_all _ fun y => (hG x y).trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM (bell_le hc _)) (bell_nonneg _ _))
      · refine ae_of_all _ fun y => ?_
        have hy : Continuous (fun x : ℝ => f x y) := hf.comp (continuous_id'.prodMk continuous_const)
        exact continuous_const.mul hy
    have hFb (x : ℝ) : ‖F x‖ ≤ (M * ∫ y, bell c y) * bell c x := by
      have hb := norm_integral_le_of_norm_le ((bell_int hc).const_mul (M * bell c x))
          (ae_of_all _ (hG x))
      rw [integral_const_mul] at hb
      simpa only [F,mul_right_comm M (bell c x)] using hb
    have hi (n : ℤ) : 𝓕 F n = ft f (n,k) := ip_fubini hf hc h (n,k)
    have hsum : Summable fun n : ℤ => 𝓕 F n :=
      hk.congr fun n => (hi n).symm
    rw [show 𝓕 g k = ∑' n : ℤ, F n from ip_swap hf hc h k,
      poisson_one hFc hc (mul_nonneg hM (integral_nonneg (bell_nonneg c))) hFb hsum]
    exact tsum_congr hi


private lemma ip_order (F : ℤ × ℤ → ℂ) (hs : Summable F) :
    (∑' p, F p) = ∑' k : ℤ, ∑' n : ℤ, F (n,k) := by
  let e := Equiv.prodComm ℤ ℤ
  exact (e.tsum_eq F).symm.trans (hs.comp_injective e.injective).tsum_prod

private lemma ip_end (F H : ℤ × ℤ → ℂ) (g : ℝ → ℂ)
    {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hg : Continuous g) (hg' : ∀ y, ‖g y‖ ≤ M * bell c y)
    (hf : Summable F) (ht : Summable H)
    (h1 : ∀ k : ℤ, g k = ∑' n : ℤ, F (n,k))
    (h2 : ∀ k : ℤ, Summable (fun n : ℤ => H (n,k)) → 𝓕 g k = ∑' n : ℤ, H (n,k)) :
    (∑' p, F p) = ∑' p, H p := by
  have hs : Summable (fun p : ℤ × ℤ => H (p.2,p.1)) :=
    ht.comp_injective (Equiv.prodComm ℤ ℤ).injective
  have he (k : ℤ) := h2 k (hs.prod_factor k)
  have hgs : Summable (fun n : ℤ => 𝓕 g n) := hs.prod.congr (fun k => (he k).symm)
  rw [ip_order F hf,ip_order H ht]
  exact (tsum_congr h1).symm.trans ((poisson_one hg hc hM hg' hgs).trans (tsum_congr he))

/- Poisson summation in two variables using a Gaussian bound on the original
function and only summability on the dual lattice. First sum in x and
transform in y. For each dual y, apply Poisson to the partial transform. -/
set_option maxHeartbeats 400000 in
lemma ip_poisson {f : ℝ → ℝ → ℂ} {c M : ℝ}
    (hf : Continuous (Function.uncurry f)) (hc : 0 < c) (hM : 0 ≤ M)
    (h : ∀ x y, ‖f x y‖ ≤ M * bell c x * bell c y)
    (ht : Summable (fun p : ℤ × ℤ => ft f (p.1,p.2))) :
    (∑' p : ℤ × ℤ, f p.1 p.2) = ∑' p : ℤ × ℤ, ft f (p.1,p.2) := by
  let g (y : ℝ) := ∑' n : ℤ, f n y
  have hx (n : ℤ) : Continuous (f n) := hf.comp (continuous_const.prodMk continuous_id')
  have hg : Continuous g := by
    refine continuous_tsum (f := fun n : ℤ => f n) hx ((bell_sum hc).mul_left M) ?_
    intro n y
    exact (h _ _).trans (mul_le_of_le_one_right
      (mul_nonneg hM (bell_nonneg _ _)) (bell_le hc _))
  have hg' (y : ℝ) : ‖g y‖ ≤ (M * ∑' n : ℤ, bell c n) * bell c y := by
    rw [← tsum_mul_left,← tsum_mul_right]
    have hu := ((bell_sum hc).mul_left M).mul_right (bell c y)
    have hv : Summable (fun n : ℤ => ‖f n y‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => h n y) hu
    exact (norm_tsum_le_tsum_norm hv).trans (hv.tsum_le_tsum (fun n => h n y) hu)
  exact ip_end (fun p => f p.1 p.2) (fun p => ft f (p.1,p.2)) g hc
    (mul_nonneg hM (tsum_nonneg fun n : ℤ => bell_nonneg c n)) hg hg'
    (ip_sample hc h) ht (fun _ => rfl) (ip_partial hf hc hM h)

/-! ## Applying Poisson summation to the shifted lattice -/

private lemma ip_bound {A B C D : ℝ} (hn : A*D-B*C ≠ 0)
    (p q T : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ T → ∀ z : ℂ, b ≤ z.im → ∀ x y : ℝ,
      ‖K (A*x+B*y+p) (C*x+D*y+q) t z‖ ≤ M * bell c x * bell c y := by
  obtain ⟨c,M,hc,_,h⟩ := ip_affine hn p q
  let r := b * Real.exp (-2*T)
  have hr : 0 < r := mul_pos hb (Real.exp_pos _)
  refine ⟨r*c,2*Real.exp (r*M),mul_pos hr hc,by positivity,?_⟩
  intro t ht z hz x y
  refine (ip_uniform _ _ t T ht z (hb.trans_le hz)).trans ?_
  unfold bell
  rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  let S := (A*x+B*y+p)^2+(C*x+D*y+q)^2
  have hs : 0 ≤ S := by dsimp only [S]; positivity
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hz (Real.exp_pos (-2*T)).le) hs
  have h2 := mul_le_mul_of_nonneg_left (h x y) hr.le
  change r*S ≤ z.im * Real.exp (-2*T) * S at h1
  change r*(c*(x^2+y^2)-M) ≤ r*S at h2
  rw [neg_mul,neg_mul]
  change -(z.im * Real.exp (-2*T)*S) ≤ _
  linarith only [h1,h2]

private lemma ip_sample_bound (q : Frame) {m : ℕ} (hm : 0 < m) (h : Pair)
    (T : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ T → ∀ z : ℂ, b ≤ z.im → ∀ x y : ℝ,
      ‖sample q t m h z x y‖ ≤ M * bell c x * bell c y := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let r := q.scale m hm0
  obtain ⟨c,M,hc,hM,hb'⟩ := ip_bound r.reg (q.X h.1 h.2) (q.Y h.1 h.2) T hb
  refine ⟨c,M,hc,hM,fun t ht z hz x y => ?_⟩
  refine le_trans (le_of_eq ?_) (hb' t ht z hz x y)
  apply congrArg norm
  dsimp only [sample,Frame.F,Frame.X,Frame.Y,r,Frame.scale]
  congr 1 <;> ring

private lemma ip_dual_bound (q : Frame) {m : ℕ} (hm : 0 < m) (h : Pair)
    (T : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ T → ∀ z : ℂ, b ≤ z.im → ∀ p : Pair,
      ‖dualTerm q t m h z p‖ ≤ M * bell c p.1 * bell c p.2 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let r := q.inv.scale (m : ℝ)⁻¹ (inv_ne_zero hm0)
  obtain ⟨c,M,hc,hM,hb'⟩ := ip_bound r.reg 0 0 T hb
  refine ⟨c,M,hc,hM,fun t ht z hz p => ?_⟩
  rw [dualTerm,norm_mul,phase_norm,one_mul]
  refine le_trans (le_of_eq ?_) (hb' t ht z hz p.1 p.2)
  apply congrArg norm
  dsimp only [Frame.X,Frame.Y,r,Frame.scale]
  simp only [div_eq_mul_inv]
  congr 1 <;> ring

lemma theta_summable (q : Frame) (t : ℝ) {m : ℕ} (hm : 0 < m) (h : Pair)
    {z : ℂ} (hz : 0 < z.im) :
    Summable (fun v : Pair => q.F t z (shift h m v).1 (shift h m v).2) := by
  obtain ⟨c,M,hc,_,hb⟩ := ip_sample_bound q hm h |t| hz
  exact (ip_sample hc (hb t le_rfl z le_rfl)).congr (sample_value q t m h z)

lemma dual_summable (q : Frame) (t : ℝ) {m : ℕ} (hm : 0 < m) (h : Pair)
    {z : ℂ} (hz : 0 < z.im) : Summable (dualTerm q t m h z) := by
  obtain ⟨c,M,hc,_,hb⟩ := ip_dual_bound q hm h |t| hz
  refine Summable.of_norm_bounded ((bell_prod hc).mul_left M) fun p => ?_
  simpa only [mul_assoc] using hb t le_rfl z le_rfl p

lemma theta_reciprocal (q : Frame) (t : ℝ) {m : ℕ} (hm : 0 < m) (h : Pair)
    {z : ℂ} (hz : 0 < z.im) :
    theta q t m h (-1 / z) =
      (-z / ((m : ℂ)^2 * ↑|q.det|)) * dual q t m h z := by
  obtain ⟨c,M,hc,hM,hb⟩ := ip_sample_bound q hm h |t| (reciprocal_im hz)
  have hf : Continuous (Function.uncurry (sample q t m h (-1/z))) := by
    unfold Function.uncurry sample Frame.F Frame.X Frame.Y K
    fun_prop
  have ht : Summable fun p : Pair => ft (sample q t m h (-1/z)) (p.1,p.2) :=
    ((dual_summable q t hm h hz).mul_left (-z / ((m : ℂ)^2 * ↑|q.det|))).congr
      (fun p => (sample_ft q t hm h hz p).symm)
  rw [dual,← tsum_mul_left]
  exact (tsum_congr (sample_value q t m h (-1/z))).symm.trans
    ((ip_poisson hf hc hM (hb t le_rfl _ le_rfl) ht).trans (tsum_congr (sample_ft q t hm h hz)))

/-! ## The integral quadratic form -/

structure Form (q : Frame) (a b c : ℤ) : Prop where
  aa : q.a*q.c = (a : ℝ)
  bb : q.a*q.d+q.b*q.c = (b : ℝ)
  cc : q.b*q.d = (c : ℝ)

namespace Form

variable {q : Frame} {a b c : ℤ} (hq : Form q a b c)
include hq

lemma det : (delta a b c : ℝ) = -(q.det ^ 2) := by
  unfold delta Frame.det
  push_cast
  rw [← hq.aa,← hq.bb,← hq.cc]
  ring

lemma neg : delta a b c < 0 := by
  have h : (delta a b c : ℝ) < 0 := by rw [hq.det]; exact neg_lt_zero.mpr (sq_pos_of_ne_zero q.nonzero)
  exact_mod_cast h

lemma eval (p : Pair) :
    q.X p.1 p.2 * q.Y p.1 p.2 = (Q a b c p : ℝ) := by
  unfold Frame.X Frame.Y Q
  push_cast
  rw [← hq.aa,← hq.bb,← hq.cc]
  ring

lemma dual_eval (p : Pair) :
    q.inv.X p.1 p.2 * q.inv.Y p.1 p.2 =
      (Q c (-b) a p : ℝ) / (delta a b c : ℝ) := by
  rw [hq.det]
  dsimp only [Frame.inv,Frame.X,Frame.Y,Q]
  push_cast
  rw [← hq.aa,← hq.bb,← hq.cc]
  have hh := q.nonzero
  field_simp
  ring

end Form

lemma K_translate (x y t r : ℝ) (z : ℂ) :
    K x y t ((r:ℂ)+z) = phase ((r:ℂ) * ↑(x*y)) * K x y t z := by
  dsimp only [K,phase]
  simp only [Complex.add_im,Complex.ofReal_im,zero_add]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

lemma K_scale (x y t : ℝ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    K (x/r) (y/r) t ((r:ℂ)^2*z) = K x y t z := by
  have hi : ((r:ℂ)^2*z).im = r^2*z.im := by
    rw [← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  have hu : x/r*Real.exp t+y/r*Real.exp (-t) = (x*Real.exp t+y*Real.exp (-t))/r := by ring
  have hv : x/r*Real.exp t-y/r*Real.exp (-t) = (x*Real.exp t-y*Real.exp (-t))/r := by ring
  dsimp only [K]
  rw [hi,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le,hu,hv]
  have h0 := Complex.ofReal_ne_zero.mpr hr.ne'
  congr 2
  · field_simp
  · push_cast
    field_simp

/-! ## Splitting into residue classes -/

-- The residue representative and the integral quotient parametrise the lattice.
private def ts_class (n : ℕ) [NeZero n] : ZMod n × ℤ ≃ ℤ :=
  Equiv.ofBijective (fun t : ZMod n × ℤ => (t.1.val : ℤ) + (n : ℤ) * t.2) (by
    constructor
    · rintro ⟨u, x⟩ ⟨v, y⟩ e
      change (u.val : ℤ) + (n : ℤ) * x = (v.val : ℤ) + (n : ℤ) * y at e
      have h : u = v := by
        have hu := (ZMod.intCast_eq_iff n ((u.val : ℤ) + (n : ℤ) * x) u).mpr ⟨x, rfl⟩
        have hv := (ZMod.intCast_eq_iff n ((v.val : ℤ) + (n : ℤ) * y) v).mpr ⟨y, rfl⟩
        rw [e] at hu
        exact hu.symm.trans hv
      subst v
      have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      exact Prod.ext rfl (mul_left_cancel₀ hn (add_left_cancel e))
    · intro z
      obtain ⟨x, hx⟩ := (ZMod.intCast_eq_iff n z (z : ZMod n)).mp rfl
      exact ⟨((z : ZMod n), x), hx.symm⟩)

private def ts_pairs (n : ℕ) [NeZero n] : (ZMod n × ZMod n) × Pair ≃ Pair :=
  (Equiv.prodProdProdComm (ZMod n) (ZMod n) ℤ ℤ).trans
    ((ts_class n).prodCongr (ts_class n))

private lemma ts_shift (h : Pair) (m n : ℕ) [NeZero n] (u : ZMod n × ZMod n) (v : Pair) :
    shift h m (ts_pairs n (u, v)) = shift (shift h m (res u)) (m * n) v := by
  change shift h m (shift (res u) n v) = _
  apply Prod.ext <;> simp only [shift, Nat.cast_mul] <;> ring

private lemma ts_phase {q r : ℤ} {n : ℕ} [NeZero n] (s : ℤ)
    (he : (q : ZMod n) = (r : ZMod n)) :
    phase ((s : ℂ) / (n : ℂ) * (q : ℂ)) = phase ((s : ℂ) * (r : ℂ) / (n : ℂ)) := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub r q n).mp he.symm
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have e : (s : ℂ) / (n : ℂ) * (q : ℂ) =
      (s : ℂ) * (r : ℂ) / (n : ℂ) + ((s * t : ℤ) : ℂ) := by
    rw [sub_eq_iff_eq_add.mp ht]
    push_cast
    field_simp <;> ring
  rw [e, phase_add, phase_int, mul_one]

lemma theta_congr (q : Frame) (t : ℝ) {m : ℕ} {h g : Pair}
    (e1 : (h.1 : ZMod m) = (g.1 : ZMod m))
    (e2 : (h.2 : ZMod m) = (g.2 : ZMod m)) (z : ℂ) :
    theta q t m h z = theta q t m g z := by
  obtain ⟨x, hx⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub g.1 h.1 m).mp e1.symm
  obtain ⟨y, hy⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub g.2 h.2 m).mp e2.symm
  let w : Pair := (x, y)
  have hs (v : Pair) : shift h m v = shift g m (w + v) := by
    apply Prod.ext
    · change h.1 + (m : ℤ) * v.1 = g.1 + (m : ℤ) * (x + v.1)
      linear_combination hx
    · change h.2 + (m : ℤ) * v.2 = g.2 + (m : ℤ) * (y + v.2)
      linear_combination hy
  unfold theta
  simp_rw [hs]
  exact (Equiv.addLeft w).tsum_eq (fun v : Pair => q.F t z (shift g m v).1 (shift g m v).2)
lemma theta_neg (q : Frame) (t : ℝ) (m : ℕ) (h : Pair) (z : ℂ) :
    theta q t m (-h) z = -theta q t m h z := by
  let f (v : Pair) := q.F t z (shift h m v).1 (shift h m v).2
  have hn (v : Pair) : shift (-h) m v = -shift h m (-v) := by
    apply Prod.ext <;> simp only [shift, Prod.fst_neg, Prod.snd_neg] <;> ring
  have he (v : Pair) : q.F t z (shift (-h) m v).1 (shift (-h) m v).2 = -f (-v) := by
    unfold f
    rw [hn]
    simp only [Frame.F,Frame.X,Frame.Y,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,mul_neg,← neg_add,K_neg]
  rw [theta, show theta q t m h z = ∑' v, f v from rfl, ← (Equiv.neg Pair).tsum_eq f,← tsum_neg]
  exact tsum_congr he

lemma theta_split {a b c : ℤ} {q : Frame} (hq : Form q a b c) (t : ℝ)
    {m n : ℕ} [NeZero n] (hm : 0 < m) (h : Pair) (s : ℤ) {z : ℂ} (hz : 0 < z.im) :
    theta q t m h ((s : ℂ) / (n : ℂ) + z) =
      ∑ u : ZMod n × ZMod n, phase ((s : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)) *
        theta q t (m * n) (shift h m (res u)) z := by
  let f (v : Pair) := q.F t ((s : ℂ) / (n : ℂ) + z) (shift h m v).1 (shift h m v).2
  have hf : Summable f :=
    theta_summable q t hm h (z := (s : ℂ) / (n : ℂ) + z) (by simpa using hz)
  have hprod : Summable (fun p => f (ts_pairs n p)) := hf.comp_injective (ts_pairs n).injective
  change (∑' v, f v) = _
  rw [← (ts_pairs n).tsum_eq f, hprod.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [theta, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  dsimp only [f,Frame.F]
  rw [ts_shift,show (s:ℂ)/(n:ℂ) = ↑((s:ℝ)/n) by push_cast; rfl, K_translate,hq.eval]
  rw [Complex.ofReal_intCast, Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast]
  apply congrArg (· * _)
  apply ts_phase
  simp only [Q, shift, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul, add_zero]

/-! ## Completing the finite quadratic sum -/

private def tc_corr (a b c k : ℤ) (m : ℕ) (v : Pair) : Pair :=
  ((m : ℤ)*k*(2*c*v.1 - b*v.2), (m : ℤ)*k*(2*a*v.2 - b*v.1))

private lemma tc_square (a b c k : ℤ) (m : ℕ) (v z : Pair) :
    Q a b c (z - tc_corr a b c k m v) =
      Q a b c z - (m : ℤ)*k*delta a b c*dot v z +
        (m : ℤ)^2*k^2*delta a b c*Q c (-b) a v := by
  simp only [tc_corr, Q, delta, dot, Prod.fst_sub, Prod.snd_sub]
  ring

private lemma tc_identity (a b c r s k : ℤ) {m n : ℕ}
    (hdet : r * (n : ℤ) - s * (delta a b c * (m : ℤ)^2 * k) = 1)
    (h v u : Pair) :
    s*(m : ℤ)*Q a b c (shift h m u) + dot v (shift h m u) =
      (m : ℤ)*k*Q c (-b) a v + (n : ℤ)*dot v (r*h.1,r*h.2) +
      s*(m : ℤ)*Q a b c (shift h m u - tc_corr a b c k m v) +
      (m : ℤ)*(n : ℤ)*(r*(dot v u - k*Q c (-b) a v)) := by
  have hs : dot v (shift h m u) = dot v h + (m : ℤ)*dot v u := by
    simp only [dot, shift]
    ring
  have hr : dot v (r*h.1,r*h.2) = r*dot v h := by
    simp only [dot]
    ring
  rw [tc_square, hs, hr]
  linear_combination -(dot v h + (m : ℤ)*dot v u - (m : ℤ)*k*Q c (-b) a v) * hdet

private lemma tc_phase_clear {m n : ℕ} [NeZero n] {D : ℤ}
    (hm : 0 < m) (hd : D ≠ 0) (k s x y q w z j : ℤ)
    (he : s*(m : ℤ)*x + y = (m : ℤ)*k*q + (n : ℤ)*w +
      s*(m : ℤ)*z + (m : ℤ)*(n : ℤ)*j) :
    phase ((s : ℂ)*(x : ℂ)/(n : ℂ) + (y : ℂ)/((m : ℂ)*n)) =
      phase (((D*(m : ℤ)^2*k : ℤ) : ℂ)*(q : ℂ)/((m : ℂ)^2*(D : ℂ)*n) +
        (w : ℂ)/(m : ℂ)) * phase ((s : ℂ)*(z : ℂ)/(n : ℂ)) := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hd' : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  calc
    _ = phase (((s*(m : ℤ)*x + y : ℤ) : ℂ)/((m : ℂ)*n)) := by
      congr 1
      push_cast
      field_simp <;> ring
    _ = phase ((((D*(m : ℤ)^2*k : ℤ) : ℂ)*(q : ℂ)/((m : ℂ)^2*(D : ℂ)*n) +
          (w : ℂ)/(m : ℂ)) + (s : ℂ)*(z : ℂ)/(n : ℂ) + (j : ℂ)) := by
      rw [he]
      congr 1
      push_cast
      field_simp <;> ring
    _ = _ := by rw [phase_add _ (j : ℂ), phase_int, mul_one, phase_add]

private lemma tc_unit (r s D k : ℤ) {m n : ℕ}
    (hdet : r*(n : ℤ) - s*(D*(m : ℤ)^2*k) = 1) :
    IsUnit (m : ZMod n) := by
  have he := congrArg (fun z : ℤ => (z : ZMod n)) hdet
  change ((r*(n : ℤ) - s*(D*(m : ℤ)^2*k) : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n) at he
  push_cast at he
  rw [ZMod.natCast_self, mul_zero, zero_sub] at he
  refine isUnit_iff_exists_inv.mpr ⟨-((s : ZMod n)*D*m*k), ?_⟩
  linear_combination he

private lemma tc_phase_mod (s : ℤ) {n : ℕ} [NeZero n] {x y : ℤ}
    (he : (x : ZMod n) = (y : ZMod n)) :
    phase ((s : ℂ)*(x : ℂ)/(n : ℂ)) = phase ((s : ℂ)*(y : ℂ)/(n : ℂ)) := by
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub y x n).mp he.symm
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hq : (s : ℂ)*(x : ℂ)/(n : ℂ) =
      (s : ℂ)*(y : ℂ)/(n : ℂ) + ((s*j : ℤ) : ℂ) := by
    rw [show x = y + (n : ℤ)*j by linear_combination hj]
    push_cast
    field_simp <;> ring
  rw [hq, phase_add, phase_int, mul_one]

private lemma tc_cast_Q (a b c : ℤ) {x y : Pair} {n : ℕ}
    (h₁ : (x.1 : ZMod n) = (y.1 : ZMod n)) (h₂ : (x.2 : ZMod n) = (y.2 : ZMod n)) :
    (Q a b c x : ZMod n) = (Q a b c y : ZMod n) := by
  unfold Q
  push_cast
  rw [h₁, h₂]

private lemma tc_gauss (a b c s : ℤ) {m n : ℕ} [NeZero n]
    (hu : IsUnit (m : ZMod n)) (h l : Pair) :
    (∑ u : ZMod n × ZMod n,
      phase ((s : ℂ)*(Q a b c (shift h m (res u) - l) : ℂ)/(n : ℂ))) = gauss a b c s n := by
  let e : Equiv.Perm (ZMod n × ZMod n) :=
    (Equiv.prodCongr hu.unit.mulLeft hu.unit.mulLeft).trans
      (Equiv.addLeft ((h.1 : ZMod n) - l.1, (h.2 : ZMod n) - l.2))
  let f (u : ZMod n × ZMod n) := phase ((s : ℂ)*(Q a b c (res u) : ℂ)/(n : ℂ))
  change _ = ∑ u, f u
  rw [← Equiv.sum_comp e f]
  refine Finset.sum_congr rfl fun u _ => ?_
  change phase _ = phase ((s : ℂ)*(Q a b c (res (e u)) : ℂ)/(n : ℂ))
  apply tc_phase_mod
  apply tc_cast_Q
  · have he : (e u).1 = ((h.1 : ZMod n) - l.1) + (↑hu.unit : ZMod n)*u.1 := rfl
    simp only [Prod.fst_sub, shift, res, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val, he, hu.unit_spec]
    ring
  · have he : (e u).2 = ((h.2 : ZMod n) - l.2) + (↑hu.unit : ZMod n)*u.2 := rfl
    simp only [Prod.snd_sub, shift, res, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val, he, hu.unit_spec]
    ring

lemma complete_phase (a b c r s t : ℤ) {m n : ℕ} [NeZero n]
    (hm : 0 < m) (hd : delta a b c ≠ 0) (hdet : r * (n : ℤ) - s*t = 1)
    (ht : delta a b c * (m : ℤ)^2 ∣ t) (h v : Pair) :
    (∑ u : ZMod n × ZMod n, phase ((s : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ) +
      (dot v (shift h m (res u)) : ℂ) / ((m : ℂ)*n))) =
      phase ((t : ℂ) * (Q c (-b) a v : ℂ) / ((m : ℂ)^2 * (delta a b c : ℂ) * n) +
        (dot v (r*h.1,r*h.2) : ℂ) / (m : ℂ)) * gauss a b c s n := by
  obtain ⟨k, rfl⟩ := ht
  have hu := tc_unit r s (delta a b c) k hdet
  rw [← tc_gauss a b c s hu h (tc_corr a b c k m v), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact tc_phase_clear hm hd k s _ _ _ _ _ _ (tc_identity a b c r s k hdet h v (res u))

/-! ## Slash operators with positive lower left entry -/

private lemma th_im (n : ℕ) [NeZero n] (d : ℤ) (τ : ℍ) :
    0 < ((n : ℂ) * ((n : ℂ) * τ + (d : ℂ))).im := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  simpa [Complex.mul_im] using mul_pos hn (mul_pos hn τ.im_pos)

private lemma th_denom (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom γ τ = (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

private lemma th_det (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.prop
  rwa [Matrix.det_fin_two] at h

set_option maxHeartbeats 700000 in
lemma theta_slash_pos {a b c : ℤ} {q : Frame} (hq : Form q a b c) (l : ℝ)
    {m : ℕ} (hm : 0 < m) (h : Pair) (γ : SL(2, ℤ)) {n : ℕ} [NeZero n]
    (hn : γ 1 0 = (n : ℤ)) (τ : ℍ) :
    (thetaF q l m h ∣[(1 : ℤ)] mapGL ℝ γ) τ =
      ((-1) / ((m : ℂ)^2 * n * ↑|q.det|)) *
        ∑ u : ZMod n × ZMod n, phase ((γ 0 0 : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)) *
          dual q l (m*n) (shift h m (res u)) ((n : ℂ) * ((n : ℂ)*τ + (γ 1 1 : ℂ))) := by
  have hnp := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnp.ne'
  have hd0 : (n : ℂ) * τ + (γ 1 1 : ℂ) ≠ 0 := by
    have h := denom_ne_zero (γ : GL (Fin 2) ℝ) τ
    rwa [th_denom, hn, Int.cast_natCast] at h
  have he : ((γ • τ : ℍ) : ℂ) = (γ 0 0 : ℂ) / (n : ℂ) +
      (-1 / ((n : ℂ) * ((n : ℂ) * τ + (γ 1 1 : ℂ)))) := by
    have hdet := th_det γ
    rw [hn] at hdet
    have hdet' : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (n : ℂ) = 1 := by
      exact_mod_cast hdet
    rw [coe_specialLinearGroup_apply, hn]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, Int.cast_natCast,
      Complex.ofReal_natCast]
    apply (div_eq_iff hd0).mpr
    rw [add_mul, div_mul_eq_div_div, div_mul_cancel₀ _ hd0]
    field_simp [hn0]
    linear_combination -hdet'
  have hw := th_im n (γ 1 1) τ
  change (thetaF q l m h ∣[(1 : ℤ)] γ) τ = _
  rw [ModularForm.SL_slash_apply, th_denom, hn, Int.cast_natCast, zpow_neg_one, thetaF,
    he, theta_split hq l hm h (γ 0 0) (reciprocal_im hw), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [theta_reciprocal q l (Nat.mul_pos hm hnp) _ hw, Nat.cast_mul]
  have hs : (↑|q.det| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr q.nonzero)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hd0, hs, hm0, hn0] <;> ring

private lemma dual_fact {a b c : ℤ} {q : Frame} (hq : Form q a b c)
    (l : ℝ) {m n : ℕ} [NeZero n] (hm : 0 < m) (h v : Pair) (τ : ℍ) (t : ℤ) :
    dualTerm q l (m*n) h ((n : ℂ)*((n : ℂ)*τ + ((-t : ℤ) : ℂ))) v =
      phase ((dot v h : ℂ) / ((m : ℂ)*n) +
        -((t:ℂ)*(Q c (-b) a v:ℂ)/((m:ℂ)^2*(delta a b c:ℂ)*n))) *
        K (q.inv.X v.1 v.2 / m) (q.inv.Y v.1 v.2 / m) l τ := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hd0 : (delta a b c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq.neg.ne
  have he : (n:ℂ)*((n:ℂ)*τ + ((-t:ℤ):ℂ)) =
      ((n:ℝ):ℂ)^2 * (↑(-(t:ℝ) / n) + (τ:ℂ)) := by
    push_cast
    field_simp
    ring
  rw [dualTerm,he,Nat.cast_mul,Nat.cast_mul,
    div_mul_eq_div_div (q.inv.X _ _),div_mul_eq_div_div (q.inv.Y _ _),
    K_scale _ _ _ hn,K_translate,← mul_assoc,← phase_add]
  have hx := hq.dual_eval v
  rw [div_mul_div_comm,hx]
  push_cast
  congr 3
  field_simp

private lemma tf_point {a b c r s t : ℤ} {q : Frame} (hq : Form q a b c)
    (l : ℝ) {m n : ℕ} [NeZero n] (hm : 0 < m) (hdet : r*(n : ℤ) - s*t = 1)
    (ht : delta a b c * (m : ℤ)^2 ∣ t) (h v : Pair) (τ : ℍ) :
    (∑ u : ZMod n × ZMod n, phase ((s : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)) *
       dualTerm q l (m*n) (shift h m (res u)) ((n : ℂ)*((n : ℂ)*τ + ((-t : ℤ) : ℂ))) v) =
      gauss a b c s n * dualTerm q l m (r*h.1, r*h.2) τ v := by
  let x := (t:ℂ)*(Q c (-b) a v:ℂ)/((m:ℂ)^2*(delta a b c:ℂ)*n)
  let y := (dot v (r*h.1,r*h.2) : ℂ) / (m : ℂ)
  let K₀ := K (q.inv.X v.1 v.2 / m) (q.inv.Y v.1 v.2 / m) l τ
  calc
    _ = (∑ u : ZMod n × ZMod n,
        phase ((s : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ) +
          (dot v (shift h m (res u)) : ℂ) / ((m : ℂ)*n))) * (phase (-x)*K₀) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [dual_fact hq l hm,phase_add,phase_add]
      dsimp only [x,K₀]
      ring
    _ = _ := by
      rw [complete_phase a b c r s t hm hq.neg.ne hdet ht]
      change phase (x+y)*gauss a b c s n*(phase (-x)*K₀) = gauss a b c s n*(phase y*K₀)
      have hxy : phase (x+y)*phase (-x) = phase y := by rw [← phase_add]; congr 1; ring
      linear_combination (gauss a b c s n*K₀)*hxy

private lemma tf_sum {a b c r s t : ℤ} {q : Frame} (hq : Form q a b c) (l : ℝ) {m n : ℕ} [NeZero n]
    (hm : 0 < m) (hdet : r*(n : ℤ) - s*t = 1)
    (ht : delta a b c * (m : ℤ)^2 ∣ t) (h : Pair) (τ : ℍ) :
    (∑ u : ZMod n × ZMod n, phase ((s : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)) *
       dual q l (m*n) (shift h m (res u)) ((n : ℂ)*((n : ℂ)*τ + ((-t : ℤ) : ℂ)))) =
      gauss a b c s n * dual q l m (r*h.1, r*h.2) τ := by
  let f (u : ZMod n × ZMod n) (v : Pair) :=
    phase ((s : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)) *
      dualTerm q l (m*n) (shift h m (res u)) ((n : ℂ)*((n : ℂ)*τ + ((-t : ℤ) : ℂ))) v
  have hs (u : ZMod n × ZMod n) : Summable (f u) :=
    (dual_summable q l (Nat.mul_pos hm (Nat.pos_of_ne_zero (NeZero.ne n)))
      (shift h m (res u)) (th_im n (-t) τ)).mul_left _
  simp only [dual, ← tsum_mul_left]
  change (∑ u, ∑' v, f u v) = _
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun i _ => hs i)]
  exact tsum_congr fun v => tf_point hq l hm hdet ht h v τ

/-! ## Finite sums at odd primes -/

private def gp_chi (F : Type) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (algebraMap ℤ ℂ)

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private lemma gp_chi_apply (a : F) : gp_chi F a = (quadraticChar F a : ℂ) := by
  rw [gp_chi, MulChar.ringHomComp_apply, eq_intCast]

private lemma gp_chi_square {a : F} (ha : a ≠ 0) : gp_chi F (a ^ 2) = 1 := by
  rw [gp_chi_apply, quadraticChar_sq_one' ha, Int.cast_one]

-- Group by the square of the summation variable. Each fibre has size 1 + χ.
private lemma gp_unary (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    (∑ x : F, ψ (x ^ 2)) = gaussSum (gp_chi F) ψ := by
  calc
    _ = ∑ y : F, ∑ _x ∈ Finset.univ.filter (fun x : F => x ^ 2 = y), ψ y :=
      (Finset.sum_fiberwise' Finset.univ (fun x : F => x ^ 2) (fun y => ψ y)).symm
    _ = ∑ y : F, (gp_chi F y * ψ y + ψ y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have hc := quadraticChar_card_sqrts hF y
      rw [Set.toFinset_ofPred] at hc
      have hcc := congrArg (fun z : ℤ => (z : ℂ)) hc
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_one] at hcc
      rw [Finset.sum_const, nsmul_eq_mul, hcc, add_mul, one_mul, gp_chi_apply]
    _ = _ := by
      simp only [Finset.sum_add_distrib, AddChar.sum_eq_zero_of_ne_one hψ, add_zero, gaussSum]

private lemma gp_scaled (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0) :
    (∑ x : F, ψ (a * x ^ 2)) = gp_chi F a * gaussSum (gp_chi F) ψ := by
  have hχ : (gp_chi F).IsQuadratic := (quadraticChar_isQuadratic F).comp _
  have hs := gaussSum_mulShift_eq (gp_chi F) ψ (Units.mk0 a ha)
  rw [hχ.inv] at hs
  exact (gp_unary hF (ψ.mulShift a) (hψ ha)).trans hs

-- If the first square coefficient vanishes, orthogonality leaves just the y = 0 row.
private lemma gp_binary (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) (a b c : F) (hd : 4 * a * c - b ^ 2 ≠ 0) :
    (∑ y : F, ∑ x : F, ψ (a*x^2 + b*x*y + c*y^2)) =
      (Fintype.card F : ℂ) * gp_chi F (-(4*a*c-b^2)) := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by
      intro h
      exact hd (by simp [h])
    rw [show -(4 * (0 : F) * c - b ^ 2) = b ^ 2 by ring, gp_chi_square hb, mul_one]
    rw [Finset.sum_eq_single (0 : F)]
    · simp [AddChar.map_zero_eq_one]
    · intro y _ hy
      have hh (x : F) : (0 : F)*x^2 + b*x*y + c*y^2 = x*(b*y) + c*y^2 := by ring
      simp only [hh, AddChar.map_add_eq_mul]
      rw [← Finset.sum_mul, AddChar.sum_mulShift _ hψ, if_neg (mul_ne_zero hb hy), Nat.cast_zero, zero_mul]
    · simp
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let s := b / (2 * a)
  let d := c - a * s ^ 2
  have hs : 2 * a * s = b := mul_div_cancel₀ b (mul_ne_zero h2 ha)
  have hdisc : 4*a*c-b^2 = (2 : F)^2 * (a*d) := by
    unfold d
    rw [← hs]
    ring
  have hd' : d ≠ 0 := by
    intro hz
    exact hd (by rw [hdisc, hz, mul_zero, mul_zero])
  have hdiag (x y : F) : a*x^2 + b*x*y + c*y^2 = a*(x+s*y)^2 + d*y^2 := by
    unfold d
    rw [← hs]
    ring
  have hχ : (gp_chi F).IsQuadratic := (quadraticChar_isQuadratic F).comp _
  have hχ₁ : gp_chi F ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (algebraMap ℤ ℂ).injective_int).mpr
      (quadraticChar_ne_one hF)
  calc
    _ = (∑ x : F, ψ (a*x^2)) * (∑ y : F, ψ (d*y^2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.addRight (s*y)) _ _ fun x => ?_
      rw [hdiag, AddChar.map_add_eq_mul] <;> rfl
    _ = (gp_chi F a * gp_chi F d) * gaussSum (gp_chi F) ψ ^ 2 := by
      rw [gp_scaled hF ψ hψ ha, gp_scaled hF ψ hψ hd', pow_two]
      ring
    _ = _ := by
      have he : -(4*a*c-b^2) = (2 : F)^2 * ((-1)*(a*d)) := by rw [hdisc]; ring
      rw [gaussSum_sq hχ₁ hχ hψ, he, map_mul, gp_chi_square h2, map_mul, map_mul]
      ring

end

lemma gauss_prime (a b c t : ℤ) (p : ℕ) [NeZero p] (hp : p.Prime) (ho : Odd p)
    (ht : IsCoprime t (p : ℤ)) (hd : IsCoprime (delta a b c) (p : ℤ)) :
    gauss a b c t p = (p : ℂ) * (jacobiSym (-delta a b c) p : ℂ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact ho.ne_two_of_dvd_nat (dvd_refl p)
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar.mulShift (t : ZMod p)
  have ht' : (t : ZMod p) ≠ 0 := (ZMod.unitOfIsCoprime _ ht).ne_zero
  have hψ : ψ.IsPrimitive :=
    AddChar.IsPrimitive.of_ne_one (ZMod.isPrimitive_stdAddChar p ht')
  have hD : (delta a b c : ZMod p) = 4 * (a : ZMod p) * c - (b : ZMod p)^2 := by
    unfold delta
    push_cast <;> rfl
  have hd' : (delta a b c : ZMod p) ≠ 0 := (ZMod.unitOfIsCoprime _ hd).ne_zero
  rw [hD] at hd'
  have hphase (j : ℤ) : ψ (j : ZMod p) = phase ((t : ℂ) * (j : ℂ) / (p : ℂ)) := by
    change ZMod.stdAddChar ((t : ZMod p) * (j : ZMod p)) = _
    rw [← Int.cast_mul, ZMod.stdAddChar_coe, Int.cast_mul, phase]
    congr 1
    ring
  calc
    _ = ∑ y : ZMod p, ∑ x : ZMod p, ψ ((a : ZMod p)*x^2 + (b : ZMod p)*x*y + (c : ZMod p)*y^2) := by
      rw [gauss, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      have hQ : (Q a b c (res (x,y)) : ZMod p) =
          (a : ZMod p)*x^2 + (b : ZMod p)*x*y + (c : ZMod p)*y^2 := by
        simp only [Q, res, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
          ZMod.natCast_zmod_val]
      rw [← hQ]
      exact (hphase _).symm
    _ = (Fintype.card (ZMod p) : ℂ) * gp_chi (ZMod p) (-(4*(a : ZMod p)*c-(b : ZMod p)^2)) :=
      gp_binary hF ψ hψ a b c hd'
    _ = _ := by
      rw [ZMod.card, gp_chi_apply, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_neg, hD]

/-! ## Lifting by two powers of a prime -/

private def gl_fin (m : ℕ) [NeZero m] : ZMod m ≃ Fin m where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun x := ↑x.val
  left_inv x := ZMod.natCast_zmod_val x
  right_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)

private def gl_join (m n : ℕ) [NeZero m] [NeZero n] :
    ZMod m × ZMod n ≃ ZMod (n * m) :=
  (((gl_fin m).prodCongr (gl_fin n)).trans (Equiv.prodComm _ _)).trans
    (finProdFinEquiv.trans (gl_fin (n * m)).symm)

private lemma gl_join_val {m n : ℕ} [NeZero m] [NeZero n] (x : ZMod m) (y : ZMod n) :
    (gl_join m n (x, y)).val = x.val + m * y.val :=
  ZMod.val_natCast_of_lt (finProdFinEquiv (gl_fin n y, gl_fin m x)).isLt

private lemma gl_split (m n : ℕ) [NeZero m] [NeZero n] (F : Pair → ℂ) :
    (∑ r : ZMod (n * m) × ZMod (n * m), F (res r)) =
      ∑ v : ZMod m × ZMod m, ∑ w : ZMod n × ZMod n, F (shift (res v) m (res w)) := by
  let e := (Equiv.prodProdProdComm (ZMod m) (ZMod m) (ZMod n) (ZMod n)).trans
    ((gl_join m n).prodCongr (gl_join m n))
  symm
  calc
    _ = ∑ z : (ZMod m × ZMod m) × (ZMod n × ZMod n),
          F (shift (res z.1) m (res z.2)) := by
      symm
      rw [Fintype.sum_prod_type]
    _ = _ := by
      refine Fintype.sum_equiv e _ _ ?_
      rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩
      change F (shift (res (x, y)) m (res (u, v))) =
        F (res (gl_join m n (x, u), gl_join m n (y, v)))
      simp only [res, shift, gl_join_val, Nat.cast_add, Nat.cast_mul]

private lemma gl_orth (A : ℤ) (p : ℕ) [NeZero p] :
    (∑ x : ZMod p, phase ((A : ℂ) * x.val / p)) =
      if (p : ℤ) ∣ A then (p : ℂ) else 0 := by
  have h (x : ZMod p) :
      phase ((A : ℂ) * x.val / p) = ZMod.stdAddChar (x * (A : ZMod p)) := by
    rw [show x * (A : ZMod p) = (((x.val : ℤ) * A : ℤ) : ZMod p) by
          rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val],
        ZMod.stdAddChar_coe, phase]
    push_cast
    congr 1
    ring
  simp only [h, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.card, apply_ite Nat.cast, Nat.cast_zero]

private lemma gl_expand (a b c : ℤ) (p n : ℕ) (x y z : Pair) :
    Q a b c (shift (shift x p y) (n*p) z) =
      Q a b c (shift x p y) +
      (↑(n*p) : ℤ) * ((2*a*x.1 + b*x.2)*z.1 + (b*x.1 + 2*c*x.2)*z.2) +
      (↑(p*(n*p)) : ℤ) * ((2*a*y.1 + b*y.2)*z.1 + (b*y.1 + 2*c*y.2)*z.2 +
        (n : ℤ)*Q a b c z) := by
  simp only [Q, shift, Nat.cast_mul]
  ring

private lemma gl_phase (a b c t : ℤ) (p n : ℕ) [NeZero p] [NeZero n] (x y z : Pair) :
    phase ((t : ℂ) * Q a b c (shift (shift x p y) (n*p) z) / ↑(p*(n*p))) =
      phase ((t : ℂ) * Q a b c (shift x p y) / ↑(p*(n*p))) *
        (phase (((t * (2*a*x.1 + b*x.2) : ℤ) : ℂ) * z.1 / p) *
         phase (((t * (b*x.1 + 2*c*x.2) : ℤ) : ℂ) * z.2 / p)) := by
  let k : ℤ := t * ((2*a*y.1 + b*y.2)*z.1 + (b*y.1 + 2*c*y.2)*z.2 + (n : ℤ)*Q a b c z)
  conv_rhs => rw [← phase_add, ← phase_add, ← mul_one (phase _), ← phase_int k, ← phase_add]
  congr 1
  rw [gl_expand]
  dsimp only [k]
  push_cast
  field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne p) : (p : ℂ) ≠ 0), (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)]

private lemma gl_inner (a b c t : ℤ) (p n : ℕ) [NeZero p] [NeZero n] (x y : Pair) :
    (∑ u : ZMod p × ZMod p,
      phase ((t : ℂ) * Q a b c (shift (shift x p y) (n*p) (res u)) / ↑(p*(n*p)))) =
      phase ((t : ℂ) * Q a b c (shift x p y) / ↑(p*(n*p))) *
        ((if (p : ℤ) ∣ t * (2*a*x.1 + b*x.2) then (p : ℂ) else 0) *
         (if (p : ℤ) ∣ t * (b*x.1 + 2*c*x.2) then (p : ℂ) else 0)) := by
  rw [Fintype.sum_prod_type, ← gl_orth, ← gl_orth, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  simpa only [res, Int.cast_natCast] using gl_phase a b c t p n x y (res (u, v))

private lemma gl_vanish (a b c t : ℤ) (p : ℕ) [NeZero p]
    (ht : IsCoprime t (p : ℤ)) (hd : IsCoprime (delta a b c) (p : ℤ))
    (v : ZMod p × ZMod p)
    (h₁ : (p : ℤ) ∣ t * (2*a*(res v).1 + b*(res v).2))
    (h₂ : (p : ℤ) ∣ t * (b*(res v).1 + 2*c*(res v).2)) : v = 0 := by
  have hx := ht.symm.dvd_of_dvd_mul_left h₁
  have hy := ht.symm.dvd_of_dvd_mul_left h₂
  have hz (x : ZMod p) (h : (p : ℤ) ∣ (x.val : ℤ)) : x = 0 := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x.val : ℤ) p).mpr h
  refine Prod.ext (hz v.1 (hd.symm.dvd_of_dvd_mul_left ?_))
    (hz v.2 (hd.symm.dvd_of_dvd_mul_left ?_))
  · change (p : ℤ) ∣ delta a b c * (res v).1
    rw [show delta a b c * (res v).1 =
        2*c * (2*a*(res v).1 + b*(res v).2) - b * (b*(res v).1 + 2*c*(res v).2) by
        unfold delta
        ring]
    exact dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  · change (p : ℤ) ∣ delta a b c * (res v).2
    rw [show delta a b c * (res v).2 =
        2*a * (b*(res v).1 + 2*c*(res v).2) - b * (2*a*(res v).1 + b*(res v).2) by
        unfold delta
        ring]
    exact dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)

lemma gauss_lift (a b c t : ℤ) (p n : ℕ) [NeZero p] [NeZero n] (hp : p.Prime)
    (ho : Odd p) (ht : IsCoprime t (p : ℤ)) (hd : IsCoprime (delta a b c) (p : ℤ)) :
    gauss a b c t (p^2*n) = (p : ℂ)^2 * gauss a b c t n := by
  have he (k l : ℕ) [NeZero k] [NeZero l] (h : k = l) :
      gauss a b c t k = gauss a b c t l := by subst l; rfl
  rw [he (p^2*n) (p*(n*p)) (by ring)]
  unfold gauss
  rw [gl_split (n*p) p (fun x => phase ((t : ℂ) * Q a b c x / ↑(p*(n*p))))]
  rw [gl_split p n (fun x => ∑ u : ZMod p × ZMod p,
    phase ((t : ℂ) * Q a b c (shift x (n*p) (res u)) / ↑(p*(n*p))))]
  rw [Fintype.sum_eq_single (0 : ZMod p × ZMod p)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro w _
    rw [gl_inner, show res (0 : ZMod p × ZMod p) = (0, 0) by simp [res]]
    have hq : (t : ℂ) * Q a b c (shift (0, 0) p (res w)) / ↑(p*(n*p)) =
        (t : ℂ) * Q a b c (res w) / n := by
      simp only [shift, Q, zero_add]
      push_cast
      field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne p) : (p : ℂ) ≠ 0), (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)] <;> ring
    rw [hq]
    simp only [mul_zero, add_zero, dvd_zero, if_true]
    ring
  · intro v hv
    refine Finset.sum_eq_zero ?_
    intro w _
    rw [gl_inner]
    by_cases h₁ : (p : ℤ) ∣ t * (2*a*(res v).1 + b*(res v).2)
    · have h₂ : ¬ (p : ℤ) ∣ t * (b*(res v).1 + 2*c*(res v).2) :=
        fun h => hv (gl_vanish a b c t p ht hd v h₁ h)
      rw [if_neg h₂, mul_zero, mul_zero]
    · rw [if_neg h₁, zero_mul, mul_zero]

/-! ## Coprime moduli -/

-- Multiplication by the complementary modulus gives a bijection on each
-- factor. These representatives make the mixed terms in Q integral phases.
private def gc_join (m n : ℕ) (x : ZMod m × ZMod n) : ZMod (m*n) :=
  (n : ZMod (m*n)) * x.1.val + (m : ZMod (m*n)) * x.2.val

private lemma gc_bij (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) :
    Function.Bijective (gc_join m n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]⟩
  intro u v huv
  apply Prod.ext
  · apply ((ZMod.isUnit_iff_coprime n m).mpr h.symm).mul_left_cancel
    have he := congrArg (ZMod.castHom (dvd_mul_right m n) (ZMod m)) huv
    simpa only [gc_join, map_add, map_mul, map_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, zero_mul, add_zero] using he
  · apply ((ZMod.isUnit_iff_coprime m n).mpr h).mul_left_cancel
    have he := congrArg (ZMod.castHom (dvd_mul_left n m) (ZMod n)) huv
    simpa only [gc_join, map_add, map_mul, map_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, zero_mul, zero_add] using he

private def gc_pair (m n : ℕ) (x : ZMod m × ZMod m) (y : ZMod n × ZMod n) :
    ZMod (m*n) × ZMod (m*n) :=
  (gc_join m n (x.1,y.1), gc_join m n (x.2,y.2))

private lemma gc_phase (a b c t : ℤ) (m n : ℕ) [NeZero m] [NeZero n]
    (x : ZMod m × ZMod m) (y : ZMod n × ZMod n) :
    phase ((t : ℂ) * (Q a b c (res (gc_pair m n x y)) : ℂ) / ((m*n : ℕ) : ℂ)) =
      phase (((t * (n : ℤ) : ℤ) : ℂ) * (Q a b c (res x) : ℂ) / (m : ℂ)) *
      phase (((t * (m : ℤ) : ℤ) : ℂ) * (Q a b c (res y) : ℂ) / (n : ℂ)) := by
  have hzero : (m : ZMod (m*n)) * (n : ZMod (m*n)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  have hdiv : (m : ℤ) * (n : ℤ) ∣ Q a b c (res (gc_pair m n x y)) -
      (n : ℤ)^2 * Q a b c (res x) - (m : ℤ)^2 * Q a b c (res y) := by
    rw [← Nat.cast_mul, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Q, res, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, ZMod.natCast_zmod_val, gc_pair, gc_join]
    linear_combination
      (2*(a : ZMod (m*n))*x.1.val*y.1.val + (b : ZMod (m*n))*
        ((x.1.val : ZMod (m*n))*y.2.val + (x.2.val : ZMod (m*n))*y.1.val) +
        2*(c : ZMod (m*n))*x.2.val*y.2.val) * hzero
  obtain ⟨w,hw⟩ := hdiv
  have hq : Q a b c (res (gc_pair m n x y)) =
      (n : ℤ)^2 * Q a b c (res x) + (m : ℤ)^2 * Q a b c (res y) +
        (m : ℤ) * (n : ℤ) * w := by linear_combination hw
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have he : (t : ℂ) * (Q a b c (res (gc_pair m n x y)) : ℂ) / ((m*n : ℕ) : ℂ) =
      (((t * (n : ℤ) : ℤ) : ℂ) * (Q a b c (res x) : ℂ) / (m : ℂ) +
        ((t * (m : ℤ) : ℤ) : ℂ) * (Q a b c (res y) : ℂ) / (n : ℂ)) +
          ((t*w : ℤ) : ℂ) := by
    rw [hq]
    push_cast
    field_simp
  rw [he, phase_add, phase_int, mul_one, phase_add]

private lemma gc_split (a b c t : ℤ) (m n : ℕ) [NeZero m] [NeZero n]
    (h : m.Coprime n) :
    gauss a b c t (m*n) =
      gauss a b c (t * (n : ℤ)) m * gauss a b c (t * (m : ℤ)) n := by
  let e := Equiv.ofBijective (gc_join m n) (gc_bij m n h)
  let f := (Equiv.prodProdProdComm (ZMod m) (ZMod m) (ZMod n) (ZMod n)).trans
    (Equiv.prodCongr e e)
  let g (x : ZMod m × ZMod m) :=
    phase (((t * (n : ℤ) : ℤ) : ℂ) * (Q a b c (res x) : ℂ) / (m : ℂ))
  let k (y : ZMod n × ZMod n) :=
    phase (((t * (m : ℤ) : ℤ) : ℂ) * (Q a b c (res y) : ℂ) / (n : ℂ))
  calc
    gauss a b c t (m*n) =
        ∑ z : (ZMod m × ZMod m) × (ZMod n × ZMod n), g z.1 * k z.2 := by
      unfold gauss
      symm
      exact Fintype.sum_equiv f _ _ fun z => (gc_phase a b c t m n z.1 z.2).symm
    _ = _ := by
      change _ = (∑ x, g x) * (∑ y, k y)
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]

private lemma gc_congr (a b c t : ℤ) {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) :
    gauss a b c t m = gauss a b c t n := by
  subst n
  rfl

lemma gauss_odd (a b c t : ℤ) (n : ℕ) [NeZero n] (ho : Odd n)
    (ht : IsCoprime t (n : ℤ)) (hd : IsCoprime (delta a b c) (n : ℤ)) :
    gauss a b c t n = (n : ℂ) * (jacobiSym (-delta a b c) n : ℂ) := by
  suffices aux : ∀ k : ℕ, ∀ [NeZero k], ∀ u : ℤ, Odd k →
      IsCoprime u (k : ℤ) → IsCoprime (delta a b c) (k : ℤ) →
      gauss a b c u k = (k : ℂ) * (jacobiSym (-delta a b c) k : ℂ) from
    aux n t ho ht hd
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk u hok hut hdk
    by_cases h1 : k = 1
    · subst k
      rw [gauss, Fintype.sum_subsingleton _ (0,0), jacobiSym.one_right]
      simp [phase, Q, res]
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hpm0 : p*m ≠ 0 := NeZero.ne _
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : NeZero m := ⟨right_ne_zero_of_mul hpm0⟩
    obtain ⟨hop,hom⟩ := Nat.odd_mul.mp hok
    rw [Nat.cast_mul] at hut hdk
    obtain ⟨hutp,hutm⟩ := IsCoprime.mul_right_iff.mp hut
    obtain ⟨hdp,hdm⟩ := IsCoprime.mul_right_iff.mp hdk
    have hm : m < p*m := lt_mul_of_one_lt_left (NeZero.pos m) hp.one_lt
    by_cases hpm : p ∣ m
    · obtain ⟨j,hj⟩ := hpm
      have hj0 : j ≠ 0 := by
        intro he
        apply hpm0
        rw [hj,he,mul_zero,mul_zero]
      letI : NeZero j := ⟨hj0⟩
      have hjm : j < m := by
        rw [hj]
        exact lt_mul_of_one_lt_left (NeZero.pos j) hp.one_lt
      have he : p*m = p^2*j := by rw [hj,sq,mul_assoc]
      rw [hj] at hom
      rw [hj, Nat.cast_mul] at hutm hdm
      have hjac : jacobiSym (-delta a b c) p ^ 2 = 1 :=
        jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.mp hdp.neg_left)
      rw [gc_congr a b c u he, he, gauss_lift a b c u p j hp hop hutp hdp,
        ih j (hjm.trans hm) u (Nat.odd_mul.mp hom).2 hutm.of_mul_right_right
          hdm.of_mul_right_right,
        jacobiSym.mul_right, jacobiSym.pow_right, hjac]
      push_cast
      ring
    · have hcop := hp.coprime_iff_not_dvd.mpr hpm
      rw [gc_split a b c u p m hcop,
        gauss_prime a b c (u * (m : ℤ)) p hp hop
          (hutp.mul_left hcop.symm.isCoprime) hdp,
        ih m hm (u * (p : ℤ)) hom (hutm.mul_left hcop.isCoprime) hdm,
        jacobiSym.mul_right]
      push_cast
      ring

/-! ## The transformation law -/

private lemma tl_S (q : Frame) (l : ℝ)
    {m : ℕ} (hm : 0 < m) (h : Pair) (τ : ℍ) :
    (thetaF q l m h ∣[(1 : ℤ)] ModularGroup.S) τ =
      ((-1) / ((m : ℂ)^2 * ↑|q.det|)) * dual q l m h τ := by
  rw [SlashInvariantForm.slash_S_apply, zpow_neg_one]
  change theta q l m h (-(τ : ℂ))⁻¹ * (τ : ℂ)⁻¹ = _
  rw [show (-(τ : ℂ))⁻¹ = -1 / (τ : ℂ) by rw [inv_neg, neg_div, one_div],
    theta_reciprocal q l hm _ τ.coe_im_pos]
  have h0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = ((-1) * ((m : ℂ)^2 * ↑|q.det|)⁻¹ * dual q l m h τ) *
        ((τ : ℂ) * (τ : ℂ)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ h0, mul_one]

private lemma tl_odd (γ : SL(2, ℤ)) (ht : (2 : ℤ) ∣ γ 1 0) : Odd (γ 1 1).natAbs := by
  by_contra h
  have he : (2 : ℤ) ∣ γ 1 1 := by
    have h' := Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)
    omega
  have bad : (2 : ℤ) ∣ 1 := by
    rw [← th_det γ]
    exact dvd_sub (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_right ht _)
  norm_num at bad

private lemma tl_pos {a b c : ℤ} {q : Frame} (hq : Form q a b c) (l : ℝ)
    {m : ℕ} (hm : 0 < m) (h : Pair) (γ : SL(2, ℤ)) {n : ℕ} [NeZero n]
    (hn : γ 1 1 = (n : ℤ)) (ho : Odd n) (ht : delta a b c * (m : ℤ)^2 ∣ γ 1 0) :
    (thetaF q l m h ∣[(1 : ℤ)] γ) =
      (jacobiSym (-delta a b c) n : ℂ) •
        thetaF q l m (γ 0 0*h.1, γ 0 0*h.2) := by
  have hdet := th_det γ
  rw [hn] at hdet
  have hs : IsCoprime (γ 0 1) (n : ℤ) :=
    ⟨-(γ 1 0), γ 0 0, by linear_combination hdet⟩
  have hc : IsCoprime (delta a b c) (n : ℤ) := by
    obtain ⟨j, hj⟩ := ht
    rw [hj] at hdet
    exact ⟨-(γ 0 1) * (m : ℤ)^2 * j, γ 0 0, by linear_combination hdet⟩
  let S := ModularGroup.S
  have e₁ : (γ * S) 1 0 = (n : ℤ) := by
    simp [S, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hn]
  have e₂ : (γ * S) 1 1 = -(γ 1 0) := by
    simp [S, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have e₃ : (γ * S) 0 0 = γ 0 1 := by
    simp [S, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  suffices hv : ((thetaF q l m h ∣[(1 : ℤ)] γ) ∣[(1 : ℤ)] S) =
      (((jacobiSym (-delta a b c) n : ℂ) • thetaF q l m (γ 0 0*h.1,γ 0 0*h.2)) ∣[(1 : ℤ)] S) by
    have he := congrArg (fun f : ℍ → ℂ => (f ∣[(1 : ℤ)] S⁻¹)) hv
    simpa only [← SlashAction.slash_mul, mul_inv_cancel, mul_inv_cancel_right, SlashAction.slash_one] using he
  rw [← SlashAction.slash_mul, ModularForm.SL_smul_slash]
  funext τ
  change (thetaF q l m h ∣[(1 : ℤ)] mapGL ℝ (γ * S)) τ =
    (jacobiSym (-delta a b c) n : ℂ) *
      (thetaF q l m (γ 0 0*h.1, γ 0 0*h.2) ∣[(1 : ℤ)] ModularGroup.S) τ
  rw [theta_slash_pos hq l hm h _ e₁, e₂, e₃, tf_sum hq l hm hdet ht h τ,
      gauss_odd a b c _ n ho hs hc, tl_S q l hm]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [div_eq_mul_inv, mul_inv]
  generalize dual q l m (γ 0 0*h.1, γ 0 0*h.2) τ = z
  field_simp [hn0] <;> ring

private lemma tl_neg (γ : SL(2, ℤ)) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(1 : ℤ)] (-γ)) τ = - (f ∣[(1 : ℤ)] γ) τ := by
  have he : (-γ) • τ = γ • τ := by
    rw [show -γ = (-1 : SL(2, ℤ))*γ by simp, mul_smul]
    apply UpperHalfPlane.ext
    rw [coe_specialLinearGroup_apply]
    simp
  rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, he, th_denom, th_denom,
    zpow_neg_one, zpow_neg_one]
  change f (γ • τ) * (((-(γ 1 0) : ℤ) : ℂ)*τ + ((-(γ 1 1) : ℤ) : ℂ))⁻¹ = _
  rw [Int.cast_neg, Int.cast_neg, neg_mul, ← neg_add, inv_neg, mul_neg]

lemma theta_law {a b c : ℤ} {q : Frame} (hq : Form q a b c) (l : ℝ)
    {m : ℕ} (hm : 0 < m) (h : ZMod m × ZMod m) (γ : SL(2, ℤ))
    (hg : γ ∈ Gamma0 (4 * (-delta a b c).natAbs * m^2)) (τ : ℍ) :
    (thetaF q l m (res h) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
      (jacobiSym (-delta a b c) (γ 1 1).natAbs : ℂ) *
        thetaF q l m (res ((γ 0 0 : ZMod m)*h.1, (γ 0 0 : ZMod m)*h.2)) τ := by
  haveI : NeZero m := ⟨hm.ne'⟩
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.natAbs_of_nonneg (neg_nonneg.mpr hq.neg.le)] at hg
  obtain ⟨k, hk⟩ := hg
  have ht : delta a b c * (m : ℤ)^2 ∣ γ 1 0 := ⟨-4*k, by rw [hk]; ring⟩
  have ho := tl_odd γ ⟨-2 * delta a b c * (m : ℤ)^2 * k, by rw [hk]; ring⟩
  haveI : NeZero (γ 1 1).natAbs := ⟨by obtain ⟨k, hk⟩ := ho; omega⟩
  let v : Pair := (γ 0 0*(res h).1, γ 0 0*(res h).2)
  have hc : thetaF q l m (res ((γ 0 0 : ZMod m)*h.1, (γ 0 0 : ZMod m)*h.2)) τ =
      thetaF q l m v τ := by
    unfold thetaF
    apply theta_congr <;>
      simp only [v, res, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hc]
  change (thetaF q l m (res h) ∣[(1 : ℤ)] γ) τ = _
  by_cases hp : 0 < γ 1 1
  · rw [tl_pos hq l hm _ γ (Int.natAbs_of_nonneg hp.le).symm ho ht]
    rfl
  · have hn : (-γ) 1 1 = ((γ 1 1).natAbs : ℤ) := by
      change -(γ 1 1) = _
      rw [Int.natCast_natAbs, abs_of_nonpos (le_of_not_gt hp)]
    have hn' : delta a b c * (m : ℤ)^2 ∣ (-γ) 1 0 := dvd_neg.mpr ht
    have hv : ((-γ) 0 0*(res h).1, (-γ) 0 0*(res h).2) = -v := by
      change (-(γ 0 0)*(res h).1, -(γ 0 0)*(res h).2) = _
      simp [v, neg_mul]
    rw [← neg_neg ((thetaF q l m (res h) ∣[(1 : ℤ)] γ) τ),
      ← tl_neg, tl_pos hq l hm _ (-γ) hn ho hn', hv, Pi.smul_apply, smul_eq_mul,
      thetaF, theta_neg, thetaF]
    ring

/-! ## Passing to the limit under both the sum and the integral -/

private lemma ip_tendsto {w : ℍ → ℂ} (hw : Tendsto (fun τ => (w τ).im) atImInfty atTop)
    (x y t : ℝ) : Tendsto (fun τ => K x y t (w τ)) atImInfty (𝓝 0) := by
  by_cases h : x = 0 ∧ y = 0
  · simp [h.1,h.2,K_zero]
  have hr : 0 < (x*Real.exp t)^2 + (y*Real.exp (-t))^2 := by
    rcases not_and_or.mp h with hx|hy
    · exact add_pos_of_pos_of_nonneg
        (sq_pos_of_ne_zero (mul_ne_zero hx (Real.exp_pos _).ne')) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (mul_ne_zero hy (Real.exp_pos _).ne'))
  have he := (tendsto_neg_atTop_atBot.comp (hw.atTop_mul_const hr))
  have hb := (Real.tendsto_exp_atBot.comp he).const_mul 2
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hw.eventually (eventually_gt_atTop (0:ℝ))] with τ hτ
  simp only [Function.comp_apply,← neg_mul]
  exact ip_major x y t (w τ) hτ

private def regular (f : ℝ → ℂ → Pair → ℂ) (T : ℝ) : Prop :=
  (∀ {b : ℝ}, 0 < b → ∃ u : Pair → ℝ, Summable u ∧
    ∀ t ∈ Set.Icc 0 T, ∀ z : ℂ, b ≤ z.im → ∀ p : Pair, ‖f t z p‖ ≤ u p) ∧
    ∀ (z : ℂ) (p : Pair), Continuous (fun t => f t z p)

private lemma reg_cont {f : ℝ → ℂ → Pair → ℂ} {T : ℝ} (hr : regular f T)
    {z : ℂ} (hz : 0 < z.im) :
    ContinuousOn (fun t => ∑' p : Pair, f t z p) (Set.Icc 0 T) := by
  obtain ⟨u,hu,h⟩ := hr.1 hz
  exact continuousOn_tsum (f := fun p t => f t z p) (fun p => (hr.2 z p).continuousOn)
    hu (fun p t ht => h t ht z le_rfl p)

private lemma reg_limit {f : ℝ → ℂ → Pair → ℂ} {T : ℝ} (hT : 0 < T) (hr : regular f T)
    {w : ℍ → ℂ} (hw : Tendsto (fun τ => (w τ).im) atImInfty atTop)
    (hl : ∀ t p, Tendsto (fun τ => f t (w τ) p) atImInfty (𝓝 0)) :
    IsZeroAtImInfty (fun τ => ∫ t in (0:ℝ)..T, ∑' p : Pair, f t (w τ) p) := by
  haveI : atImInfty.IsCountablyGenerated := by unfold atImInfty; infer_instance
  obtain ⟨u,hu,h⟩ := hr.1 (zero_lt_one : (0:ℝ) < 1)
  have he := hw.eventually (eventually_ge_atTop (1:ℝ))
  have hi : Set.uIoc 0 T ⊆ Set.Icc 0 T := by rw [Set.uIoc_of_le hT.le]; exact Set.Ioc_subset_Icc_self
  have ha : Tendsto (fun τ => ∫ t in (0:ℝ)..T, ∑' p : Pair, f t (w τ) p)
      atImInfty (𝓝 (∫ _t in (0:ℝ)..T, (0:ℂ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun τ t => ∑' p : Pair, f t (w τ) p)
      (fun _ => ∑' p, u p) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [he] with τ hτ
      exact ((reg_cont hr (zero_lt_one.trans_le hτ)).mono hi).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [he] with τ hτ
      refine ae_of_all _ fun t ht => ?_
      have hn := h t (hi ht) (w τ) hτ
      have hs : Summable fun p => ‖f t (w τ) p‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn hu
      exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hn hu)
    · refine ae_of_all _ fun t ht => ?_
      have hp : ∀ᶠ τ in atImInfty, ∀ p, ‖f t (w τ) p‖ ≤ u p :=
        he.mono (fun τ hτ => h t (hi ht) (w τ) hτ)
      simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
        (g := fun _ : Pair => (0:ℂ)) (f := fun τ => f t (w τ)) hu (hl t) hp
  rw [intervalIntegral.integral_zero] at ha
  exact ha

private lemma reg_theta (q : Frame) {m : ℕ} (hm : 0 < m) (h : Pair) (T : ℝ) :
    regular (fun t z p => q.F t z (shift h m p).1 (shift h m p).2) T := by
  constructor
  · intro b hb
    obtain ⟨c,M,hc,_,h'⟩ := ip_sample_bound q hm h T hb
    refine ⟨_,(bell_prod hc).mul_left M,?_⟩
    intro t ht z hz p
    have ht' : |t| ≤ T := by rw [abs_of_nonneg ht.1]; exact ht.2
    dsimp only
    rw [← sample_value q t m h z p]
    simpa only [mul_assoc] using h' t ht' z hz p.1 p.2
  · intro z p
    dsimp only [Frame.F,K]
    fun_prop

private lemma reg_dual (q : Frame) {m : ℕ} (hm : 0 < m) (h : Pair) (T : ℝ) :
    regular (fun t z => dualTerm q t m h z) T := by
  constructor
  · intro b hb
    obtain ⟨c,M,hc,_,h'⟩ := ip_dual_bound q hm h T hb
    refine ⟨_,(bell_prod hc).mul_left M,?_⟩
    intro t ht z hz p
    have ht' : |t| ≤ T := by rw [abs_of_nonneg ht.1]; exact ht.2
    simpa only [mul_assoc] using h' t ht' z hz p
  · intro z p
    dsimp only [dualTerm,K]
    fun_prop

def period (q : Frame) (T : ℝ) (m : ℕ) (h : Pair) (τ : ℍ) : ℂ :=
  ∫ t in (0:ℝ)..T, thetaF q t m h τ

lemma period_zero (q : Frame) {T : ℝ} (hT : 0 < T)
    {m : ℕ} (hm : 0 < m) (h : Pair) : IsZeroAtImInfty (period q T m h) := by
  have hw : Tendsto (fun τ : ℍ => (τ : ℂ).im) atImInfty atTop :=
    tendsto_comap
  exact reg_limit hT (reg_theta q hm h T) (w := fun τ => (τ : ℂ)) hw
    (fun t _ => ip_tendsto (w := fun τ => (τ:ℂ)) hw _ _ t)

lemma dual_period_zero (q : Frame) {T : ℝ} (hT : 0 < T)
    {m : ℕ} (hm : 0 < m) (h : Pair) (n : ℕ) [NeZero n] (d : ℤ) :
    IsZeroAtImInfty (fun τ : ℍ => ∫ t in (0:ℝ)..T,
      dual q t m h ((n : ℂ) * ((n : ℂ)*τ + (d : ℂ)))) := by
  let w (τ : ℍ) := (n : ℂ) * ((n : ℂ)*τ + (d : ℂ))
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hw : Tendsto (fun τ => (w τ).im) atImInfty atTop := by
    have hi : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
    simpa [w,Complex.mul_im] using (hi.const_mul_atTop hn).const_mul_atTop hn
  refine reg_limit hT (reg_dual q hm h T) (w := w) hw ?_
  intro t p
  simpa only [mul_zero,dualTerm] using
    (ip_tendsto (w := w) hw (q.inv.X p.1 p.2 / m) (q.inv.Y p.1 p.2 / m) t).const_mul
      (phase ((dot p h : ℂ) / (m:ℂ)))

private lemma rt_zero_sum {ι : Type} [Fintype ι] {f : ι → ℍ → ℂ}
    (h : ∀ i, IsZeroAtImInfty (f i)) :
    IsZeroAtImInfty (fun z => ∑ i, f i z) := by
  have ht := tendsto_finsetSum (f := f) (x := atImInfty) (a := fun _ => (0 : ℂ))
    Finset.univ (fun i _ => h i)
  simpa only [Finset.sum_const_zero] using! ht

private lemma rt_zero_smul (c : ℂ) {f : ℍ → ℂ} (h : IsZeroAtImInfty f) :
    IsZeroAtImInfty (fun z => c * f z) := by
  change Tendsto f atImInfty (𝓝 0) at h
  simpa only [mul_zero] using! h.const_mul c

/-! ## All cusps of the integrated series -/

lemma period_slash (q : Frame) (T : ℝ) (m : ℕ) (h : Pair) (γ : SL(2, ℤ)) (τ : ℍ) :
    (period q T m h ∣[(1 : ℤ)] mapGL ℝ γ) τ =
      ∫ t in (0:ℝ)..T, (thetaF q t m h ∣[(1 : ℤ)] mapGL ℝ γ) τ := by
  change (period q T m h ∣[(1 : ℤ)] γ) τ =
    ∫ t in (0:ℝ)..T, (thetaF q t m h ∣[(1 : ℤ)] γ) τ
  simp only [ModularForm.SL_slash_apply,period,intervalIntegral.integral_mul_const]

lemma period_law {a b c : ℤ} {q : Frame} (hq : Form q a b c) (T : ℝ)
    {m : ℕ} (hm : 0 < m) (h : ZMod m × ZMod m) (γ : SL(2, ℤ))
    (hg : γ ∈ Gamma0 (4 * (-delta a b c).natAbs * m^2)) (τ : ℍ) :
    (period q T m (res h) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
      (jacobiSym (-delta a b c) (γ 1 1).natAbs : ℂ) *
        period q T m (res ((γ 0 0 : ZMod m)*h.1, (γ 0 0 : ZMod m)*h.2)) τ := by
  rw [period_slash, period,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun t _ => theta_law hq t hm h γ hg τ)

lemma period_cusp_pos {a b c : ℤ} {q : Frame} (hq : Form q a b c) {T : ℝ} (hT : 0 < T)
    {m : ℕ} (hm : 0 < m) (h : Pair) (γ : SL(2, ℤ)) (hg : 0 < γ 1 0) :
    IsZeroAtImInfty (period q T m h ∣[(1 : ℤ)] mapGL ℝ γ) := by
  let n := (γ 1 0).toNat
  have hn : 0 < n := by unfold n; omega
  letI : NeZero n := ⟨hn.ne'⟩
  have he : γ 1 0 = (n : ℤ) := (Int.toNat_of_nonneg hg.le).symm
  let R := ZMod n × ZMod n
  let v (u : R) := shift h m (res u)
  let w (τ : ℍ) := (n : ℂ) * ((n : ℂ)*τ + (γ 1 1 : ℂ))
  let c₀ : ℂ := (-1) / ((m : ℂ)^2 * n * ↑|q.det|)
  let d (u : R) := phase ((γ 0 0 : ℂ) * (Q a b c (v u) : ℂ) / (n : ℂ))
  let F (u : R) (τ : ℍ) (t : ℝ) := d u * dual q t (m*n) (v u) (w τ)
  have hi (u : R) (τ : ℍ) : IntervalIntegrable (F u τ) volume 0 T := by
    have hw : 0 < (w τ).im := th_im n (γ 1 1) τ
    have hc : ContinuousOn (F u τ) (Set.Icc 0 T) :=
      continuousOn_const.mul (reg_cont (reg_dual q (mul_pos hm hn) (v u) T) hw)
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hT.le]
  have hz (u : R) : IsZeroAtImInfty (fun τ => ∫ t in (0:ℝ)..T, F u τ t) := by
    simp only [F,intervalIntegral.integral_const_mul]
    exact rt_zero_smul (d u) (dual_period_zero q hT (mul_pos hm hn) (v u) n (γ 1 1))
  have eh : (period q T m h ∣[(1 : ℤ)] mapGL ℝ γ) =
      fun τ => c₀ * ∑ u : R, ∫ t in (0:ℝ)..T, F u τ t := by
    funext τ
    rw [period_slash,← intervalIntegral.integral_finsetSum (f := fun u => F u τ)
      (fun u _ => hi u τ),← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => theta_slash_pos hq t hm h γ he τ)
  rw [eh]
  exact rt_zero_smul c₀ (rt_zero_sum (f := fun u τ => ∫ t in (0:ℝ)..T, F u τ t) hz)

lemma period_cusp {a b c : ℤ} {q : Frame} (hq : Form q a b c) {T : ℝ} (hT : 0 < T)
    {m : ℕ} (hm : 0 < m) (h : Pair) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty (period q T m h ∣[(1 : ℤ)] mapGL ℝ γ) := by
  rcases lt_trichotomy (γ 1 0) 0 with hg | hg | hg
  · have hp : 0 < (-γ) 1 0 := by
      change 0 < -(γ 1 0)
      exact neg_pos.mpr hg
    have h₀ : (mapGL ℝ (-1 : SL(2, ℤ))) 1 0 = 0 := by
      change (((-1 : SL(2, ℤ)) 1 0 : ℤ) : ℝ) = 0
      simp
    have hb := IsZeroAtImInfty.slash 1 h₀ (period_cusp_pos hq hT hm h (-γ) hp)
    rw [← SlashAction.slash_mul, ← map_mul, neg_mul_neg, mul_one] at hb
    exact hb
  · have h₀ : (mapGL ℝ γ) 1 0 = 0 := by
      change ((γ 1 0 : ℤ) : ℝ) = 0
      rw [hg, Int.cast_zero]
    exact IsZeroAtImInfty.slash 1 h₀ (period_zero q hT hm h)
  · exact period_cusp_pos hq hT hm h γ hg

theorem ip_finish : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro a b c A B C D T hd hT h m hm θ he
  have ha : A*C = (a : ℝ) := by simpa using h 1 0
  have hc : B*D = (c : ℝ) := by simpa using h 0 1
  have hb : A*D+B*C = (b : ℝ) := by
    have hs := h 1 1
    norm_num at hs
    linarith
  have hdet : (A*D-B*C)^2 = (b : ℝ)^2 - 4*a*c := by rw [← ha,← hb,← hc]; ring
  have hn : A*D-B*C ≠ 0 := by
    have hd' : 0 < (b : ℝ)^2 - 4*a*c := by exact_mod_cast hd
    rw [← hdet] at hd'
    exact fun h0 => (ne_of_gt hd') (by rw [h0]; norm_num)
  let q : Frame := ⟨A,B,C,D,hn⟩
  have hq : Form q a b c := ⟨ha,hb,hc⟩
  have hθ (u : ZMod m × ZMod m) : θ u = period q T m (res u) := by
    funext τ
    exact he u τ
  dsimp only
  rw [show b^2 - 4*a*c = -delta a b c by unfold delta; ring]
  constructor
  · intro u γ hg τ
    rw [hθ,hθ]
    exact period_law hq T hm u γ hg τ
  · intro u γ
    rw [hθ]
    exact period_cusp hq hT hm _ γ

end

end RealHecke

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := RealHecke.ip_finish
