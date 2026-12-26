import OMAReductions.R_mo_37704_R1

-- Credit: @dywsy21
-- Take u along the chosen axis and g a degree m monomial in the other two
-- coordinates. Testing on u^n g gives the moments M_n of the conjugate density
-- the recurrence (n+m+1) M_{n+1} = n M_{n-1} + c M_n, with c real.
-- For either sign, the recurrence bounds |M_{2n}|² from below by
-- |M_0|² B(m,2n) / B(m,0), where B(m,n) integrates (1-u²)^m u^(2n).
-- Cauchy-Schwarz, with u^n on each side, bounds it above by o(1) B(m,n).
-- The ratio B(m,n) / B(m,2n) is bounded. Thus M_0 and all later moments
-- vanish. Stone-Weierstrass and injectivity on the chart finish the proof.

open MeasureTheory Set Filter Real
open scoped ENNReal Topology
open OMA.S_mo_37704 (sphereChart sphereParam sphereMeasure SmoothOnSphere pX pY pZ)

namespace SphereMoments

noncomputable section

abbrev Chart := ℝ × ℝ
abbrev Space := ℝ × ℝ × ℝ

def X (p : Chart) := sin p.1 * cos p.2
def Y (p : Chart) := sin p.1 * sin p.2
def Z (p : Chart) := cos p.1

lemma unit_sphere (p : Chart) : X p ^ 2 + Y p ^ 2 + Z p ^ 2 = 1 := by
  unfold X Y Z
  linear_combination (sin p.1)^2 * sin_sq_add_cos_sq p.2 + sin_sq_add_cos_sq p.1

lemma measurable_chart : MeasurableSet sphereChart :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma chart_ae : ∀ᵐ p ∂sphereMeasure, p ∈ sphereChart :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurable_chart)

lemma sphere_le : sphereMeasure ≤ volume.restrict sphereChart := by
  unfold sphereMeasure
  refine (withDensity_mono (g := 1) ?_).trans_eq withDensity_one
  filter_upwards [] with p
  simpa using ENNReal.ofReal_le_ofReal (sin_le_one p.1)

instance : IsFiniteMeasure sphereMeasure := by
  have : IsFiniteMeasure (volume.restrict sphereChart) := by
    rw [sphereChart, Measure.volume_eq_prod, ← Measure.prod_restrict]
    infer_instance
  exact isFiniteMeasure_of_le _ sphere_le

lemma ae_angles : ∀ᵐ p ∂sphereMeasure, 0 < sin p.1 ∧ cos p.1 ≠ 0 := by
  have h : ∀ᵐ p : Chart ∂volume, p.1 ≠ π / 2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne _)
  filter_upwards [chart_ae, ae_mono sphere_le (ae_restrict_of_ae h)] with p hp hne
  refine ⟨sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2, fun he => hne ?_⟩
  apply injOn_cos (Ioo_subset_Icc_self hp.1) ⟨by positivity, by linarith [pi_pos]⟩
  rw [he, cos_pi_div_two]

lemma abs_lt_one_of_sq {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hz : z ≠ 0) : |x| < 1 := by
  nlinarith [sq_pos_of_ne_zero hz, sq_nonneg y, sq_abs x, abs_nonneg x]

lemma coord_strict :
    ∀ᵐ p ∂sphereMeasure, |X p| < 1 ∧ |Y p| < 1 ∧ |Z p| < 1 := by
  filter_upwards [ae_angles] with p hp
  refine ⟨abs_lt_one_of_sq (unit_sphere p) hp.2,
    abs_lt_one_of_sq (y := X p) (z := Z p) (by linarith [unit_sphere p]) hp.2,
    abs_lt_one_of_sq (y := 0) (z := sin p.1) ?_ hp.1.ne'⟩
  unfold Z
  linarith [sin_sq_add_cos_sq p.1]

-- Separating the two angular integrals also accounts for the chart density.
lemma factor (f g : ℝ → ℝ) :
    (∫ p, f p.1 * g p.2 ∂sphereMeasure) =
      (∫ t in 0..π, sin t * f t) * ∫ t in -π..π, g t := by
  rw [sphereMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (by filter_upwards [] with p using ENNReal.ofReal_lt_top)]
  rw [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le
    (show -π ≤ π by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, ← setIntegral_prod_mul, ← Measure.volume_eq_prod]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurable_chart] with p hp
  rw [ENNReal.toReal_ofReal (sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).le,
    smul_eq_mul, mul_assoc]

def UniformMoments (u : Chart → ℝ) : Prop :=
  ∀ n : ℕ, (∫ p, u p ^ (2*n) ∂sphereMeasure) = 4 * π / (2 * (n : ℝ) + 1)

lemma transversal_moments (g : ℝ → ℝ)
    (hg : ∀ k : ℕ, (∫ t in -π..π, g t ^ (k + 2)) =
      ((k : ℝ) + 1) / (k + 2) * ∫ t in -π..π, g t ^ k) :
    UniformMoments (fun p => sin p.1 * g p.2) := by
  intro n
  simp_rw [mul_pow, factor (fun t => sin t ^ (2*n)) (fun t => g t ^ (2*n)), ← pow_succ']
  induction n with
  | zero => norm_num; ring
  | succ n ih =>
    rw [Nat.mul_succ, hg, show 2*n+2+1 = 2*n+1+2 by omega, integral_sin_pow]
    simp only [sin_zero, sin_pi, zero_pow (Nat.succ_ne_zero _), zero_mul,
      sub_zero, zero_div, zero_add]
    rw [mul_mul_mul_comm, ih]
    push_cast
    field_simp
    ring

lemma X_moments : UniformMoments X := by
  apply transversal_moments cos
  intro k
  rw [integral_cos_pow]
  simp

lemma Y_moments : UniformMoments Y := by
  apply transversal_moments sin
  intro k
  rw [integral_sin_pow]
  simp

lemma Z_moments : UniformMoments Z := by
  intro n
  have h := factor (fun t => cos t ^ (2*n)) (fun _ => 1)
  have ht := integral_sin_pow_odd_mul_cos_pow (a := 0) (b := π) 0 (2*n)
  simp only [Nat.mul_zero, Nat.zero_add, pow_one, pow_zero, mul_one, cos_pi, cos_zero] at ht
  have hneg : (-1 : ℝ) ^ (2*n+1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  simp only [mul_one, ht, integral_pow, intervalIntegral.integral_const, smul_eq_mul,
    one_pow, hneg] at h
  unfold Z
  rw [h]
  push_cast
  ring

def box : Set Chart := Icc (0 : ℝ) π ×ˢ Icc (-π) π

lemma box_ae : ∀ᵐ p ∂sphereMeasure, p ∈ box := by
  filter_upwards [chart_ae] with p hp using
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩

lemma continuous_mem {E : Type} [NormedAddCommGroup E] {f : Chart → E}
    (hf : Continuous f) (q : ℝ≥0∞) : MemLp f q sphereMeasure := by
  have hK : IsCompact box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (box_ae.mono hC)

lemma continuous_int {E : Type} [NormedAddCommGroup E] {f : Chart → E}
    (hf : Continuous f) : Integrable f sphereMeasure :=
  memLp_one_iff_integrable.mp (continuous_mem hf 1)

-- B m n is the integral of (1-u²)^m u^(2n), for any coordinate u.
def B : ℕ → ℕ → ℝ
  | 0, n => 4 * π / (2 * (n : ℝ) + 1)
  | m+1, n => (2 * (m : ℝ) + 2) / (2 * (n : ℝ) + 2*m + 3) * B m n

lemma B_pos (m n : ℕ) : 0 < B m n := by
  induction m with
  | zero => rw [B]; positivity
  | succ m ih => rw [B]; positivity

lemma B_next (m n : ℕ) :
    B m (n+1) = (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2*m + 3) * B m n := by
  induction m with
  | zero =>
    rw [B, B]
    push_cast
    field_simp
    ring
  | succ m ih =>
    rw [B, B, ih]
    push_cast
    field_simp
    ring

lemma B_integral {u : Chart → ℝ} (hu : Continuous u) (hm : UniformMoments u)
    (m n : ℕ) :
    (∫ p, (1 - u p ^ 2)^m * u p ^ (2*n) ∂sphereMeasure) = B m n := by
  induction m generalizing n with
  | zero => simpa only [pow_zero, one_mul, B] using hm n
  | succ m ih =>
    calc
      _ = ∫ p, ((1 - u p ^ 2)^m * u p^(2*n) -
          (1 - u p ^ 2)^m * u p^(2*(n+1))) ∂sphereMeasure := by
            apply integral_congr_ae
            filter_upwards [] with p
            rw [pow_succ, Nat.mul_succ, pow_add]
            ring
      _ = _ := by
        rw [integral_sub (continuous_int (by fun_prop)) (continuous_int (by fun_prop)),
          ih n, ih (n+1), B_next, B]
        field_simp
        ring

lemma B_double (m n : ℕ) : B m n ≤ 2^(m+1) * B m (2*n) := by
  induction m with
  | zero =>
    rw [B, B]
    push_cast
    field_simp
    nlinarith [pi_pos]
  | succ m ih =>
    rw [B, B]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    have := B_pos m (2*n)
    push_cast
    rw [pow_succ (2 : ℝ) (m+1)]
    field_simp
    linarith

lemma B_two_steps (m n : ℕ) :
    B m (2*(n+1)) ≤ ((2 * (n : ℝ) + 1) / (2 * n + m + 2))^2 * B m (2*n) := by
  rw [Nat.mul_succ, B_next m (2*n+1), B_next m (2*n), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (B_pos _ _).le
  push_cast
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

-- A real recurrence with either sign of the spectral parameter.
-- Consecutive terms have the sign relation needed to discard the cross term.
def Recurs (m : ℕ) (c : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ((n : ℝ) + m + 1) * F (n+1) = n * F (n-1) + c * F n

lemma rec_sign {m : ℕ} {c : ℝ} {F : ℕ → ℝ} (h : Recurs m c F) (n : ℕ) :
    0 ≤ (n : ℝ) * (c * F (n-1) * F n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_sub_cancel]
    apply mul_nonneg (by positivity)
    apply nonneg_of_mul_nonneg_left _ (show 0 < (n : ℝ) + m + 1 by positivity)
    calc
      0 ≤ (n : ℝ) * (c * F (n-1) * F n) + (c * F n)^2 := by positivity
      _ = c * F n * F (n+1) * ((n : ℝ) + m + 1) := by
        linear_combination -(c * F n) * h n

lemma rec_lower {m : ℕ} {c : ℝ} {F : ℕ → ℝ} (h : Recurs m c F) (n : ℕ) :
    ((2 * (n : ℝ) + 1) / (2 * n + m + 2))^2 * F (2*n)^2 ≤ F (2*(n+1))^2 := by
  have hr := h (2*n+1)
  have hs := rec_sign h (2*n+1)
  rw [Nat.add_sub_cancel] at hs hr
  push_cast at hr hs
  rw [Nat.mul_succ, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ((2 * (n : ℝ) + 1) * F (2*n) + c * F (2*n+1))^2 := by
      nlinarith only [hs,
        sq_nonneg (c * F (2*n+1))]
    _ = _ := by rw [← hr]; ring

lemma rec_compare {m : ℕ} {c : ℝ} {F : ℕ → ℝ} (h : Recurs m c F) (n : ℕ) :
    F 0 ^ 2 * B m (2*n) ≤ F (2*n)^2 * B m 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (B_two_steps m n) (sq_nonneg (F 0))
      _ = ((2 * (n : ℝ) + 1) / (2 * n + m + 2))^2 * (F 0 ^ 2 * B m (2*n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (rec_lower h n) (B_pos _ _).le

lemma rec_vanish {m : ℕ} {c : ℝ} {F T : ℕ → ℝ} (h : Recurs m c F)
    (hT : Tendsto T atTop (𝓝 0)) (hpos : ∀ n, 0 ≤ T n)
    (hb : ∀ n, F (2*n)^2 ≤ T n * B m n) (k : ℕ) : F k = 0 := by
  have hz : F 0 = 0 := by
    have hlim := (hT.mul_const ((2 : ℝ)^(m+1) * B m 0))
    rw [zero_mul] at hlim
    have hle : F 0 ^ 2 ≤ 0 := by
      apply ge_of_tendsto' hlim
      intro n
      apply le_of_mul_le_mul_right _ (B_pos m (2*n))
      calc
        _ ≤ _ := rec_compare h n
        _ ≤ _ := mul_le_mul_of_nonneg_right (hb n) (B_pos _ _).le
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (B_double m n) (hpos n)) (B_pos _ _).le
        _ = _ := by ring
    nlinarith
  suffices F k = 0 ∧ F (k-1) = 0 from this.1
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    refine ⟨?_, by simpa using ih.1⟩
    have hmul := h k
    rw [ih.1, ih.2, mul_zero, mul_zero, zero_add] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)

-- Allocate half of the axial power to the density in Cauchy-Schwarz.
def tailMass (w : Chart → ℂ) (u : Chart → ℝ) (n : ℕ) : ℝ :=
  ∫ p, (u p ^ n * ‖w p‖)^2 ∂sphereMeasure

lemma tail_nonneg (w : Chart → ℂ) (u : Chart → ℝ) (n : ℕ) :
    0 ≤ tailMass w u n := integral_nonneg fun _ => sq_nonneg _

lemma tail_zero {w : Chart → ℂ} {u : Chart → ℝ} (hw : MemLp w 2 sphereMeasure)
    (hu : Continuous u) (hl : ∀ᵐ p ∂sphereMeasure, |u p| < 1) :
    Tendsto (tailMass w u) atTop (𝓝 0) := by
  have hbound := hw.norm.integrable_sq
  have hmeas (n : ℕ) : MemLp (fun p => u p ^ n * ‖w p‖) 2 sphereMeasure :=
    hw.norm.mul' (continuous_mem (hu.pow n) ∞)
  unfold tailMass
  rw [← integral_zero Chart ℝ (μ := sphereMeasure)]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hmeas n).integrable_sq.1)
    hbound ?_ ?_
  · intro n
    filter_upwards [hl] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      rw [← sq_abs, abs_pow]
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (abs_nonneg _) hp.le))
  · filter_upwards [hl] with p hp
    simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hp).mul_const ‖w p‖).pow 2

def moment (w : Chart → ℂ) (u g : Chart → ℝ) (k : ℕ) : ℂ :=
  ∫ p, (u p ^ k * g p) • w p ∂sphereMeasure

lemma cauchy_real {a b : Chart → ℝ} (ha : MemLp a 2 sphereMeasure)
    (hb : MemLp b 2 sphereMeasure) :
    (∫ p, ‖a p‖ * ‖b p‖ ∂sphereMeasure)^2 ≤
      (∫ p, a p ^ 2 ∂sphereMeasure) * ∫ p, b p ^ 2 ∂sphereMeasure := by
  have h := integral_mul_norm_le_Lp_mul_Lq (f := a) (g := b) (μ := sphereMeasure)
    Real.HolderConjugate.two_two (by simpa using ha) (by simpa using hb)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at h
  have he := pow_le_pow_left₀ (integral_nonneg fun p => mul_nonneg (abs_nonneg _) (abs_nonneg _)) h 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at he
  simpa only [Real.norm_eq_abs] using he

lemma moment_upper {w : Chart → ℂ} {u g : Chart → ℝ} {m : ℕ}
    (hw : MemLp w 2 sphereMeasure) (hu : Continuous u) (hg : Continuous g)
    (hm : UniformMoments u) (hb : ∀ p, g p ^ 2 ≤ (1 - u p ^ 2)^m) (n : ℕ) :
    ‖moment w u g (2*n)‖^2 ≤ tailMass w u n * B m n := by
  have ha : MemLp (fun p => u p ^ n * ‖w p‖) 2 sphereMeasure :=
    hw.norm.mul' (continuous_mem (hu.pow n) ∞)
  have hbc : Continuous fun p => u p ^ n * g p := by fun_prop
  calc
    _ ≤ (∫ p, ‖u p ^ n * ‖w p‖‖ * ‖u p ^ n * g p‖ ∂sphereMeasure)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      unfold moment
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      apply integral_congr_ae
      filter_upwards [] with p
      simp only [two_mul, pow_add, norm_smul, norm_mul, norm_norm]
      ring
    _ ≤ _ := cauchy_real ha (continuous_mem hbc 2)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (tail_nonneg _ _ _)
      rw [← B_integral hu hm]
      apply integral_mono (continuous_int (hbc.pow 2)) (continuous_int (by fun_prop))
      intro p
      change (u p ^ n * g p)^2 ≤ (1 - u p ^ 2)^m * u p ^ (2*n)
      rw [mul_pow, mul_comm, Nat.mul_comm 2 n, pow_mul]
      exact mul_le_mul_of_nonneg_right (hb p) (sq_nonneg _)

lemma complex_vanish {m : ℕ} {c : ℝ} {F : ℕ → ℂ} {T : ℕ → ℝ}
    (h : ∀ n : ℕ, (((n : ℝ) + m + 1 : ℝ) : ℂ) * F (n+1) =
      ((n : ℝ) : ℂ) * F (n-1) + (c : ℂ) * F n)
    (hT : Tendsto T atTop (𝓝 0)) (hpos : ∀ n, 0 ≤ T n)
    (hb : ∀ n, ‖F (2*n)‖^2 ≤ T n * B m n) (k : ℕ) : F k = 0 := by
  apply Complex.ext
  · change (F k).re = 0
    refine rec_vanish (m := m) (c := c) (F := fun j => (F j).re) ?_ hT hpos ?_ k
    · intro n
      simpa only [Complex.add_re, Complex.re_ofReal_mul] using congrArg Complex.re (h n)
    · intro n
      refine le_trans ?_ (hb n)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  · change (F k).im = 0
    refine rec_vanish (m := m) (c := c) (F := fun j => (F j).im) ?_ hT hpos ?_ k
    · intro n
      simpa only [Complex.add_im, Complex.im_ofReal_mul] using congrArg Complex.im (h n)
    · intro n
      refine le_trans ?_ (hb n)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2

-- Derivatives in the two chart variables, combined along a vector field.
def Along (A D f df : Chart → ℝ) : Prop :=
  ∀ p ∈ sphereChart, ∃ a b : ℝ,
    HasDerivAt (fun t => f (t,p.2)) a p.1 ∧
    HasDerivAt (fun t => f (p.1,t)) b p.2 ∧ A p * a + D p * b = df p

lemma Along.mul {A D f df g dg : Chart → ℝ} (hf : Along A D f df)
    (hg : Along A D g dg) :
    Along A D (fun p => f p * g p) (fun p => df p * g p + f p * dg p) := by
  intro p hp
  obtain ⟨a,b,ha,hb,hab⟩ := hf p hp
  obtain ⟨c,d,hc,hd,hcd⟩ := hg p hp
  refine ⟨_, _, ha.mul hc, hb.mul hd, ?_⟩
  change A p * (a * g p + f p * c) + D p * (b * g p + f p * d) = df p * g p + f p * dg p
  rw [← hab, ← hcd]
  ring

lemma Along.pow {A D f df : Chart → ℝ} (hf : Along A D f df) (n : ℕ) :
    Along A D (fun p => f p ^ n) (fun p => (n : ℝ) * f p ^ (n-1) * df p) := by
  intro p hp
  obtain ⟨a,b,ha,hb,hab⟩ := hf p hp
  refine ⟨_, _, ha.pow n, hb.pow n, ?_⟩
  change A p * ((n : ℝ) * f p ^ (n-1) * a) + D p * (n * f p ^ (n-1) * b) =
    (n : ℝ) * f p ^ (n-1) * df p
  rw [← hab]
  ring

lemma Along.congr {A D f df dg : Chart → ℝ} (hf : Along A D f df)
    (h : ∀ p, df p = dg p) : Along A D f dg := (funext h) ▸ hf

lemma pow_factor (x : ℝ) (n : ℕ) : (n : ℝ) * x ^ (n-1) * x = n * x ^ n := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel, pow_succ, mul_assoc]

lemma Along.transverse {A D u v : Chart → ℝ}
    (hv : Along A D v (fun p => -u p * v p)) (j : ℕ) :
    Along A D (fun p => v p ^ j) (fun p => -(j : ℝ) * u p * v p ^ j) := by
  apply (hv.pow j).congr
  intro p
  linear_combination -(u p) * pow_factor (v p) j

lemma transverse_product {A D u v z : Chart → ℝ}
    (hv : Along A D v (fun p => -u p * v p))
    (hz : Along A D z (fun p => -u p * z p)) (j l : ℕ) :
    Along A D (fun p => v p ^ j * z p ^ l)
      (fun p => -((j+l : ℕ) : ℝ) * u p * (v p ^ j * z p ^ l)) := by
  apply ((hv.transverse j).mul (hz.transverse l)).congr
  intro p
  push_cast
  ring

lemma monomial_along {A D u g : Chart → ℝ} {m : ℕ}
    (hu : Along A D u (fun p => 1 - u p ^ 2))
    (hg : Along A D g (fun p => -(m : ℝ) * u p * g p)) (n : ℕ) :
    Along A D (fun p => u p ^ n * g p)
      (fun p => n * (u p ^ (n-1) * g p) - ((n : ℝ)+m) * (u p ^ (n+1) * g p)) := by
  apply ((hu.pow n).mul hg).congr
  intro p
  rw [pow_succ]
  linear_combination -(u p * g p) * pow_factor (u p) n

lemma along_X {A D df : Chart → ℝ}
    (h : ∀ p ∈ sphereChart, A p * (cos p.1 * cos p.2) +
      (D p * sin p.1) * (-sin p.2) = df p) :
    Along A D X df := by
  intro p hp
  refine ⟨_, _, (hasDerivAt_sin p.1).mul_const (cos p.2),
    (hasDerivAt_cos p.2).const_mul (sin p.1), ?_⟩
  rw [← mul_assoc (D p)]
  exact h p hp

lemma along_Y {A D df : Chart → ℝ}
    (h : ∀ p ∈ sphereChart, A p * (cos p.1 * sin p.2) +
      (D p * sin p.1) * cos p.2 = df p) :
    Along A D Y df := by
  intro p hp
  refine ⟨_, _, (hasDerivAt_sin p.1).mul_const (sin p.2),
    (hasDerivAt_sin p.2).const_mul (sin p.1), ?_⟩
  rw [← mul_assoc (D p)]
  exact h p hp

lemma along_Z {A D df : Chart → ℝ}
    (h : ∀ p ∈ sphereChart, A p * (-sin p.1) = df p) :
    Along A D Z df := by
  intro p hp
  refine ⟨_, _, hasDerivAt_cos p.1, hasDerivAt_const p.2 (cos p.1), ?_⟩
  rw [mul_zero, add_zero]
  exact h p hp

def DirFrame (A D u v z : Chart → ℝ) : Prop :=
  Along A D u (fun p => 1 - u p ^ 2) ∧
  Along A D v (fun p => -u p * v p) ∧ Along A D z (fun p => -u p * z p)

def Ax (p : Chart) := cos p.1 * cos p.2
def Dx (p : Chart) := -(sin p.2 / sin p.1)
def Ay (p : Chart) := cos p.1 * sin p.2
def Dy (p : Chart) := cos p.2 / sin p.1
def Az (p : Chart) := -sin p.1

lemma x_frame : DirFrame Ax Dx X Y Z := by
  have hc (p : Chart) (hp : p ∈ sphereChart) : Dx p * sin p.1 = -sin p.2 := by
    rw [Dx, neg_mul, div_mul_cancel₀ _ (sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne']
  refine ⟨along_X ?_, along_Y ?_, along_Z ?_⟩
  · intro p hp
    rw [hc p hp]
    unfold Ax X
    linear_combination (cos p.2)^2 * sin_sq_add_cos_sq p.1 + sin_sq_add_cos_sq p.2
  · intro p hp
    rw [hc p hp]
    unfold Ax X Y
    linear_combination (sin p.2 * cos p.2) * sin_sq_add_cos_sq p.1
  · intro p _
    unfold Ax X Z
    ring

lemma y_frame : DirFrame Ay Dy Y X Z := by
  have hc (p : Chart) (hp : p ∈ sphereChart) : Dy p * sin p.1 = cos p.2 :=
    div_mul_cancel₀ _ (sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
  refine ⟨along_Y ?_, along_X ?_, along_Z ?_⟩
  · intro p hp
    rw [hc p hp]
    unfold Ay Y
    linear_combination (sin p.2)^2 * sin_sq_add_cos_sq p.1 + sin_sq_add_cos_sq p.2
  · intro p hp
    rw [hc p hp]
    unfold Ay X Y
    linear_combination (sin p.2 * cos p.2) * sin_sq_add_cos_sq p.1
  · intro p _
    unfold Ay Y Z
    ring

lemma z_frame : DirFrame Az 0 Z X Y := by
  refine ⟨along_Z ?_, along_X ?_, along_Y ?_⟩
  · intro p _
    unfold Az Z
    linear_combination sin_sq_add_cos_sq p.1
  · intro p _
    simp only [Az, X, Z, Pi.zero_apply]
    ring
  · intro p _
    simp only [Az, Y, Z, Pi.zero_apply]
    ring

abbrev Operator := (Chart → ℂ) → Chart → ℂ

def Acts (P : Operator) (a : ℝ) (A D u : Chart → ℝ) : Prop :=
  ∀ f df : Chart → ℝ, Along A D f df → ∀ p ∈ sphereChart,
    P (fun q => (f q : ℂ)) p =
      -(Complex.I * (a : ℂ)) * ((df p - u p * f p : ℝ) : ℂ)

lemma x_acts (ħ r : ℝ) : Acts (pX ħ r) (ħ/r) Ax Dx X := by
  intro f df h p hp
  obtain ⟨a,b,ha,hb,he⟩ := h p hp
  rw [pX, ha.ofReal_comp.deriv, hb.ofReal_comp.deriv, ← he]
  unfold Ax Dx X
  push_cast
  ring

lemma y_acts (ħ r : ℝ) : Acts (pY ħ r) (ħ/r) Ay Dy Y := by
  intro f df h p hp
  obtain ⟨a,b,ha,hb,he⟩ := h p hp
  rw [pY, ha.ofReal_comp.deriv, hb.ofReal_comp.deriv, ← he]
  unfold Ay Dy Y
  push_cast
  ring

lemma z_acts (ħ r : ℝ) : Acts (pZ ħ r) (ħ/r) Az 0 Z := by
  intro f df h p hp
  obtain ⟨a,b,ha,_,he⟩ := h p hp
  rw [pZ, ha.ofReal_comp.deriv, ← he, Pi.zero_apply]
  unfold Az Z
  push_cast
  ring

def Deficiency (P : Operator) (w : Chart → ℂ) (s : ℝ) : Prop :=
  ∀ f, SmoothOnSphere f →
    (∫ p, w p * (P f p + (s : ℂ) * Complex.I * f p) ∂sphereMeasure) = 0

lemma integrable_weight {w : Chart → ℂ} {f : Chart → ℝ} (hw : Integrable w sphereMeasure)
    (hf : Continuous f) : Integrable (fun p => f p • w p) sphereMeasure := by
  have hi := hw.smul_of_top_right (φ := f) (continuous_mem hf ∞)
  rw [Pi.smul_def'] at hi
  exact hi

set_option maxHeartbeats 600000 in
lemma moment_rec {A D u g : Chart → ℝ} {m : ℕ} {a s : ℝ} {P : Operator} {w : Chart → ℂ}
    (ha : a ≠ 0) (hw : MemLp w 2 sphereMeasure) (hp : Acts P a A D u)
    (hdef : Deficiency P w s) (hu : Continuous u) (hg : Continuous g)
    (hdu : Along A D u (fun p => 1 - u p ^ 2))
    (hdg : Along A D g (fun p => -(m : ℝ) * u p * g p))
    (hs : ∀ n : ℕ, SmoothOnSphere (fun p => ((u p ^ n * g p : ℝ) : ℂ))) (n : ℕ) :
    (((n : ℝ) + m + 1 : ℝ) : ℂ) * moment w u g (n+1) =
      ((n : ℝ) : ℂ) * moment w u g (n-1) + ((-s/a : ℝ) : ℂ) * moment w u g n := by
  let L (k : ℕ) (p : Chart) := (u p ^ k * g p) • w p
  have hL (k : ℕ) : Integrable (L k) sphereMeasure :=
    integrable_weight (f := fun p => u p ^ k * g p) (hw.integrable (by norm_num)) (by fun_prop)
  let b : ℂ := (((n : ℝ) + m + 1 : ℝ) : ℂ)
  let d : ℂ := ((n : ℝ) : ℂ)
  let c : ℂ := ((-s/a : ℝ) : ℂ)
  have hI : Complex.I * (a : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp ?_).resolve_left hI
  calc
    _ = ∫ p, Complex.I * (a : ℂ) *
        (b * L (n+1) p - (d * L (n-1) p + c * L n p)) ∂sphereMeasure := by
      rw [integral_const_mul, integral_sub ((hL _).const_mul b)
        (((hL _).const_mul d).fun_add ((hL _).const_mul c)),
        integral_add ((hL _).const_mul d) ((hL _).const_mul c)]
      simp only [integral_const_mul]
      rfl
    _ = _ := by
      rw [← hdef _ (hs n)]
      apply integral_congr_ae
      filter_upwards [chart_ae] with p hmem
      rw [hp _ _ (monomial_along hdu hdg n) p hmem]
      simp only [b, d, c, L, Complex.real_smul]
      push_cast
      have ha' := Complex.ofReal_ne_zero.mpr ha
      field_simp
      ring

def Coord (u : Chart → ℝ) : Prop := u = X ∨ u = Y ∨ u = Z

lemma Coord.cont {u : Chart → ℝ} (h : Coord u) : Continuous u := by
  rcases h with rfl | rfl | rfl
  · unfold X
    fun_prop
  · unfold Y
    fun_prop
  · unfold Z
    fun_prop

lemma Coord.uniform {u : Chart → ℝ} (h : Coord u) : UniformMoments u := by
  rcases h with rfl | rfl | rfl
  · exact X_moments
  · exact Y_moments
  · exact Z_moments

lemma Coord.strict {u : Chart → ℝ} (h : Coord u) :
    ∀ᵐ p ∂sphereMeasure, |u p| < 1 := by
  filter_upwards [coord_strict] with p hp
  rcases h with rfl | rfl | rfl
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2

lemma Coord.ambient {u : Chart → ℝ} (h : Coord u) :
    ∃ F : Space → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ p, u p = F (sphereParam p.1 p.2) := by
  rcases h with rfl | rfl | rfl
  · exact ⟨fun t => t.1, by fun_prop, fun _ => rfl⟩
  · exact ⟨fun t => t.2.1, by fun_prop, fun _ => rfl⟩
  · exact ⟨fun t => t.2.2, by fun_prop, fun _ => rfl⟩

lemma smooth_monomial {u v z : Chart → ℝ} (hu : Coord u) (hv : Coord v)
    (hz : Coord z) (n j l : ℕ) :
    SmoothOnSphere (fun p => ((u p ^ n * (v p ^ j * z p ^ l) : ℝ) : ℂ)) := by
  obtain ⟨F,hF,hf⟩ := hu.ambient
  obtain ⟨G,hG,hg⟩ := hv.ambient
  obtain ⟨H,hH,hh⟩ := hz.ambient
  refine ⟨Complex.ofRealCLM ∘ (fun t => F t ^ n * (G t ^ j * H t ^ l)), ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp ((hF.pow n).mul ((hG.pow j).mul (hH.pow l)))
  · intro p _
    simp only [hf p, hg p, hh p, Function.comp_apply, Complex.ofRealCLM_apply]

lemma transverse_bound {u v z : Chart → ℝ} (hs : ∀ p, u p ^ 2 + v p ^ 2 + z p ^ 2 = 1)
    (j l : ℕ) (p : Chart) : (v p ^ j * z p ^ l)^2 ≤ (1 - u p ^ 2)^(j+l) := by
  have hv : v p ^ 2 ≤ 1 - u p ^ 2 := by linarith [hs p, sq_nonneg (z p)]
  have hz : z p ^ 2 ≤ 1 - u p ^ 2 := by linarith [hs p, sq_nonneg (v p)]
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j 2, Nat.mul_comm l 2, pow_mul, pow_mul,
    pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hv _)
    (pow_le_pow_left₀ (sq_nonneg _) hz _) (by positivity)
    (pow_nonneg ((sq_nonneg _).trans hv) _)

lemma axis_moments {A D u v z : Chart → ℝ} {P : Operator} {a s : ℝ} {w : Chart → ℂ}
    (ha : a ≠ 0) (hw : MemLp w 2 sphereMeasure) (hp : Acts P a A D u)
    (hd : Deficiency P w s) (hf : DirFrame A D u v z)
    (hu : Coord u) (hv : Coord v) (hz : Coord z)
    (hs : ∀ p, u p ^ 2 + v p ^ 2 + z p ^ 2 = 1) (n j l : ℕ) :
    (∫ p, (u p ^ n * (v p ^ j * z p ^ l)) • w p ∂sphereMeasure) = 0 := by
  have hg := (hv.cont.pow j).mul (hz.cont.pow l)
  exact complex_vanish
    (moment_rec ha hw hp hd hu.cont hg hf.1 (transverse_product hf.2.1 hf.2.2 j l)
      (fun k => smooth_monomial hu hv hz k j l))
    (tail_zero hw hu.cont hu.strict) (tail_nonneg w u)
    (moment_upper hw hu.cont hg hu.uniform (transverse_bound hs j l)) n

-- Work on the compact cube containing the sphere. Restricting to the chart
-- removes the duplicated meridian and the two poles.
abbrev Cube := ↥(Icc ((-1 : ℝ), -1, -1) ((1 : ℝ), 1, 1) : Set Space)

def point (p : Chart) : Cube := by
  have hx : |X p| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp
    (by linarith [unit_sphere p, sq_nonneg (Y p), sq_nonneg (Z p)])
  have hy : |Y p| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp
    (by linarith [unit_sphere p, sq_nonneg (X p), sq_nonneg (Z p)])
  have hz : |Z p| ≤ 1 := abs_cos_le_one _
  exact ⟨(X p, Y p, Z p), ⟨(abs_le.mp hx).1, (abs_le.mp hy).1, (abs_le.mp hz).1⟩,
    (abs_le.mp hx).2, (abs_le.mp hy).2, (abs_le.mp hz).2⟩

lemma continuous_point : Continuous point := by
  apply continuous_induced_rng.2
  change Continuous (fun p : Chart => (X p, Y p, Z p))
  unfold X Y Z
  fun_prop

lemma point_injective {p q : Chart} (hp : p ∈ sphereChart) (hq : q ∈ box)
    (he : point p = point q) : p = q := by
  have h : (X p, Y p, Z p) = (X q, Y q, Z q) := congrArg Subtype.val he
  obtain ⟨hx,hyz⟩ := Prod.mk.inj h
  obtain ⟨hy,hz⟩ := Prod.mk.inj hyz
  have ht : p.1 = q.1 := injOn_cos (Ioo_subset_Icc_self hp.1) hq.1 hz
  unfold X at hx
  unfold Y at hy
  rw [← ht] at hx hy
  have hn := (sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
  apply Prod.ext ht
  apply sub_eq_zero.mp
  apply (cos_eq_one_iff_of_lt_of_lt (by linarith [hp.2.1, hq.2.2])
    (by linarith [hp.2.2, hq.2.1])).mp
  rw [cos_sub, mul_left_cancel₀ hn hx, mul_left_cancel₀ hn hy,
    ← sq, ← sq, add_comm, sin_sq_add_cos_sq]

def cx : C(Cube, ℝ) := ⟨fun v => v.val.1, by fun_prop⟩
def cy : C(Cube, ℝ) := ⟨fun v => v.val.2.1, by fun_prop⟩
def cz : C(Cube, ℝ) := ⟨fun v => v.val.2.2, by fun_prop⟩

abbrev Functional := C(Cube, ℝ) →L[ℝ] ℂ

set_option maxHeartbeats 600000 in
def testMap {w : Chart → ℂ} (hw : Integrable w sphereMeasure) : Functional := by
  have hi (f : C(Cube, ℝ)) : Integrable (fun p => f (point p) • w p) sphereMeasure :=
    integrable_weight (f := fun p => f (point p)) hw (f.continuous.comp continuous_point)
  let L : C(Cube, ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun f => ∫ p, f (point p) • w p ∂sphereMeasure
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, add_smul, integral_add (hi f) (hi g)]
      map_smul' := by
        intro a f
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_smul, integral_smul] }
  refine L.mkContinuous (∫ p, ‖w p‖ ∂sphereMeasure) ?_
  intro f
  change ‖∫ p, f (point p) • w p ∂sphereMeasure‖ ≤ _
  rw [mul_comm, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hw.norm.const_mul _)
  filter_upwards [] with p
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

def NullTests (L : Functional) (g : C(Cube, ℝ)) : Prop :=
  ∀ i j k : ℕ, L (cx ^ i * (cy ^ j * cz ^ k) * g) = 0

-- Multipliers preserving the zero moments form a separating algebra.
def multipliers (L : Functional) : Subalgebra ℝ C(Cube, ℝ) where
  carrier := {f | ∀ g : C(Cube, ℝ), NullTests L g → NullTests L (f * g)}
  add_mem' := by
    intro f h hf hh g hg i j k
    rw [add_mul, mul_add, map_add, hf g hg i j k, hh g hg i j k, zero_add]
  mul_mem' := by
    intro f h hf hh g hg
    rw [mul_assoc]
    exact hf _ (hh _ hg)
  algebraMap_mem' := by
    intro r g hg i j k
    rw [← Algebra.smul_def, mul_smul_comm, map_smul, hg i j k, smul_zero]

lemma separates (L : Functional) : (multipliers L).SeparatesPoints := by
  have hx : cx ∈ multipliers L := by
    intro g hg i j k
    convert hg (i+1) j k using 2
    ring
  have hy : cy ∈ multipliers L := by
    intro g hg i j k
    convert hg i (j+1) k using 2
    ring
  have hz : cz ∈ multipliers L := by
    intro g hg i j k
    convert hg i j (k+1) using 2
    ring
  intro p q hpq
  by_cases h₁ : cx p = cx q
  · by_cases h₂ : cy p = cy q
    · exact ⟨_, ⟨cz, hz, rfl⟩, fun h₃ => hpq (Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃)))⟩
    · exact ⟨_, ⟨cy, hy, rfl⟩, h₂⟩
  · exact ⟨_, ⟨cx, hx, rfl⟩, h₁⟩

lemma density (L : Functional) (h : NullTests L 1) (f : C(Cube, ℝ)) : L f = 0 := by
  have hsub : (multipliers L : Set C(Cube, ℝ)) ⊆ {g | L g = 0} := by
    intro g hg
    change ∀ v, NullTests L v → NullTests L (g * v) at hg
    simpa using hg 1 h 0 0 0
  have hc : IsClosed {g | L g = 0} := isClosed_eq L.continuous continuous_const
  apply (closure_minimal hsub hc)
  exact ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _
    (separates L) f

lemma ae_zero_of_continuous {w : Chart → ℂ} (hw : Integrable w sphereMeasure)
    (h : ∀ f : C(Cube, ℝ), (∫ p, f (point p) • w p ∂sphereMeasure) = 0) :
    w =ᵐ[sphereMeasure] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hw
  intro K hK
  have hb : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hS : IsCompact (point '' (K ∩ box)) := (hK.inter hb).image continuous_point
  obtain ⟨f, hf, _, _, h01⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ hS
    hS.isClosed.isGδ isClosed_empty (disjoint_empty _)
  have hchar (p : Chart) (hp : p ∈ sphereChart) : f (point p) = 1 ↔ p ∈ K := by
    change point p ∈ f ⁻¹' {1} ↔ _
    rw [← hf]
    constructor
    · rintro ⟨q,⟨hq,hbq⟩,he⟩
      rwa [point_injective hp hbq he.symm]
    · exact fun hk => ⟨p, ⟨hk, Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩, rfl⟩
  let F (n : ℕ) (p : Chart) := f (point p) ^ n • w p
  have hlim : Tendsto (fun n => ∫ p, F n p ∂sphereMeasure) atTop
      (𝓝 (∫ p, K.indicator w p ∂sphereMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => ‖w p‖) ?_ hw.norm ?_ ?_
    · intro n
      exact ((f.continuous.comp continuous_point).pow n).aestronglyMeasurable.smul hw.1
    · intro n
      filter_upwards [] with p
      obtain ⟨h0,h1⟩ := h01 (point p)
      dsimp only [F]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0 h1)
    · filter_upwards [chart_ae] with p hp
      by_cases hpk : p ∈ K
      · simp [F, (hchar p hp).mpr hpk, hpk]
      · obtain ⟨h0,h1⟩ := h01 (point p)
        have hlt := lt_of_le_of_ne h1 (mt (hchar p hp).mp hpk)
        have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt).smul
          (tendsto_const_nhds (x := w p))
        simpa [F, hpk] using ht
  have hzero (n : ℕ) : (∫ p, F n p ∂sphereMeasure) = 0 := by
    simpa only [F, ContinuousMap.pow_apply] using h (f ^ n)
  rw [← integral_indicator hK.measurableSet]
  simp_rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

lemma ae_zero_of_moments {w : Chart → ℂ} (hw : Integrable w sphereMeasure)
    (h : ∀ i j k : ℕ, (∫ p, (X p ^ i * (Y p ^ j * Z p ^ k)) • w p ∂sphereMeasure) = 0) :
    w =ᵐ[sphereMeasure] 0 := by
  apply ae_zero_of_continuous hw
  apply density (testMap hw)
  intro i j k
  rw [mul_one]
  change (∫ p, (cx ^ i * (cy ^ j * cz ^ k)) (point p) • w p ∂sphereMeasure) = 0
  simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply]
  exact h i j k

lemma deficiency_zero {ħ r s : ℝ} (hħ : 0 < ħ) (hr : 0 < r) {P : Operator}
    (hP : P = pX ħ r ∨ P = pY ħ r ∨ P = pZ ħ r)
    {w : Chart → ℂ} (hw : MemLp w 2 sphereMeasure) (hd : Deficiency P w s) :
    w =ᵐ[sphereMeasure] 0 := by
  have ha := (div_pos hħ hr).ne'
  have hx : Coord X := Or.inl rfl
  have hy : Coord Y := Or.inr (Or.inl rfl)
  have hz : Coord Z := Or.inr (Or.inr rfl)
  apply ae_zero_of_moments (hw.integrable (by norm_num))
  intro i j k
  rcases hP with rfl | rfl | rfl
  · exact axis_moments ha hw (x_acts ħ r) hd x_frame hx hy hz unit_sphere i j k
  · have hs (p : Chart) : Y p ^ 2 + X p ^ 2 + Z p ^ 2 = 1 := by
      linarith [unit_sphere p]
    rw [← axis_moments ha hw (y_acts ħ r) hd y_frame hy hx hz hs j i k]
    apply integral_congr_ae
    filter_upwards [] with p
    rw [mul_left_comm]
  · have hs (p : Chart) : Z p ^ 2 + X p ^ 2 + Y p ^ 2 = 1 := by
      linarith [unit_sphere p]
    rw [← axis_moments ha hw (z_acts ħ r) hd z_frame hz hx hy hs k i j]
    apply integral_congr_ae
    filter_upwards [] with p
    rw [← mul_assoc, mul_comm _ (Z p ^ k)]

end

end SphereMoments

open SphereMoments

theorem OMA.solution : OMA.R_mo_37704_R1.H4 := by
  intro ħ r hħ hr P hP ψ hψ
  have aux (s : ℝ) (h : Deficiency P (star ψ) s) : ψ =ᵐ[sphereMeasure] 0 := by
    filter_upwards [deficiency_zero hħ hr hP hψ.star h] with p hp
    change star (ψ p) = 0 at hp
    exact star_eq_zero.mp hp
  constructor
  · intro h
    apply aux 1
    intro f hf
    simpa only [Pi.star_apply, starRingEnd_apply, Complex.ofReal_one, one_mul] using h f hf
  · intro h
    apply aux (-1)
    intro f hf
    simpa only [Pi.star_apply, starRingEnd_apply, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul,
      sub_eq_add_neg] using h f hf
