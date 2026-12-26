import OMAReductions.R_rock_salt_densest_packing_of_two_sphere_sizes_R1

-- Credit: @longvvy

open OMA.S_rock_salt_densest_packing_of_two_sphere_sizes
open MeasureTheory Filter Metric Real
open scoped RealInnerProductSpace Topology ENNReal

noncomputable section

namespace SaltBound

/- The Gaussian parameter is differentiated five times. With u = ‖w‖²/(2t),
the resulting polynomials satisfy Bₙ₊₁ = (2n+3-u) Bₙ + 2u Bₙ'. -/

def mass (t : ℝ) := (√(π / t)) ^ 3

def wave (n : ℕ) (w : E3) (t : ℝ) (v : E3) :=
  (2 * ‖v‖ ^ 2) ^ n * exp (-t * ‖v‖ ^ 2) * cos ⟪w, v⟫

lemma base {t : ℝ} (ht : 0 < t) (w : E3) :
    (∫ v, wave 0 w t v) = mass t * exp (-‖w‖ ^ 2 / (4 * t)) := by
  have h := integral_re (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (t : ℂ).re from ht) Complex.I w)
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (show 0 < (t : ℂ).re from ht)] at h
  have he : ((↑π : ℂ) / t) ^ (↑(Module.finrank ℝ E3) / 2 : ℂ) = ↑(mass t) := by
    rw [← Complex.ofReal_div, show (↑(Module.finrank ℝ E3) / 2 : ℂ) =
      ↑((1 / 2 : ℝ) * ↑(3 : ℕ)) by simp [E3]; ring, ← Complex.ofReal_cpow (by positivity),
      Real.rpow_mul_natCast (by positivity), ← Real.sqrt_eq_rpow]
    rfl
  rw [he, Complex.I_sq, show (-1 : ℂ) * ↑‖w‖ ^ 2 / (4 * ↑t) =
    Complex.ofReal (-‖w‖ ^ 2 / (4 * t)) by push_cast; ring, ← Complex.ofReal_exp] at h
  simp only [RCLike.re_eq_complex_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with v
  rw [← Complex.ofReal_pow]
  simp [wave, Complex.exp_re, -Complex.ofReal_pow]

lemma gauss {t : ℝ} (ht : 0 < t) :
    (∫ v : E3, exp (-t * ‖v‖ ^ 2)) = mass t := by
  simpa [wave] using base ht 0

lemma gauss_int {t : ℝ} (ht : 0 < t) :
    Integrable (fun v : E3 => exp (-t * ‖v‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [gauss ht]
  unfold mass
  positivity

def envelope (n : ℕ) (t : ℝ) (v : E3) := (2 * ‖v‖ ^ 2) ^ n * exp (-t * ‖v‖ ^ 2)

lemma env_int (n : ℕ) {t : ℝ} (ht : 0 < t) : Integrable (envelope n t) := by
  induction n generalizing t with
  | zero => unfold envelope; simpa using gauss_int ht
  | succ n ih =>
    apply ((ih (half_pos ht)).const_mul (4 / t)).mono'
    · unfold envelope
      fun_prop
    filter_upwards with v
    have hh : 2 * ‖v‖ ^ 2 ≤ 4 / t * exp (t / 2 * ‖v‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht]
      linarith [Real.add_one_le_exp (t / 2 * ‖v‖ ^ 2)]
    unfold envelope
    rw [Real.norm_of_nonneg (by positivity), pow_succ]
    calc
      _ ≤ (2 * ‖v‖ ^ 2) ^ n * (4 / t * exp (t / 2 * ‖v‖ ^ 2)) * exp (-t * ‖v‖ ^ 2) := by
        gcongr
      _ = _ := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, show t / 2 * ‖v‖ ^ 2 + -t * ‖v‖ ^ 2 =
          -(t / 2) * ‖v‖ ^ 2 by ring]
        ring

lemma wave_le (n : ℕ) (w : E3) {t a : ℝ} (ha : a ≤ t) (v : E3) :
    ‖wave n w t v‖ ≤ envelope n a v := by
  unfold wave envelope
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans (by gcongr)

lemma wave_int (n : ℕ) (w : E3) {t : ℝ} (ht : 0 < t) : Integrable (wave n w t) := by
  apply (env_int n ht).mono' _ (ae_of_all _ (wave_le n w le_rfl))
  unfold wave
  fun_prop

lemma wave_deriv (n : ℕ) (w : E3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun b => ∫ v, wave n w b v) ((-1 / 2) * ∫ v, wave (n+1) w t v) t := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := wave n w) (F' := fun b v => (-1 / 2) * wave (n+1) w b v)
    (Ioi_mem_nhds (show t / 2 < t by linarith))
    (by filter_upwards with b; unfold wave; fun_prop)
    (wave_int n w ht) ((wave_int (n+1) w ht).const_mul _).aestronglyMeasurable
    (by
      filter_upwards with v
      intro b hb
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
        (wave_le _ _ (le_of_lt hb) v))
    (env_int (n+1) (half_pos ht))
    (by
      filter_upwards with v
      intro b _
      unfold wave
      convert! (((((hasDerivAt_id' b).neg).mul_const (‖v‖ ^ 2)).exp).const_mul
        ((2 * ‖v‖ ^ 2) ^ n)).mul_const (cos ⟪w, v⟫) using 1
      simp only [Pi.neg_apply]
      ring)
  rw [← integral_const_mul]
  exact h.2

lemma mass_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt mass (-3 * mass t / (2*t)) t := by
  have h : HasDerivAt (fun x => √(π / x)) (-(√(π / t)) / (2*t)) t := by
    have hp : 0 < π / t := by positivity
    have hr : HasDerivAt (fun x => π / x) ((0 * t - π * 1) / t ^ 2) t :=
      (hasDerivAt_const t π).div (hasDerivAt_id' t) ht.ne'
    convert! hr.sqrt hp.ne' using 1
    field_simp
    nlinarith [Real.sq_sqrt hp.le, (eq_div_iff ht.ne').mp (Real.sq_sqrt hp.le)]
  unfold mass
  convert! h.fun_pow 3 using 1
  norm_num
  ring

def value (n : ℕ) (p : ℝ → ℝ) (w : E3) (t : ℝ) :=
  mass t / t ^ n * p (‖w‖ ^ 2 / 2 / t) * exp (-(‖w‖ ^ 2 / 2 / t) / 2)

lemma value_deriv {n : ℕ} {p q d : ℝ → ℝ} (w : E3) {t : ℝ} (ht : 0 < t)
    (hd : ∀ u, HasDerivAt p (d u) u)
    (hq : ∀ u, q u = (2 * n + 3 - u) * p u + 2 * u * d u) :
    HasDerivAt (value n p w) ((-1 / 2) * value (n+1) q w t) t := by
  have ht' : HasDerivAt (fun x : ℝ => x ^ n) (n * t ^ n / t) t := by
    convert! (hasDerivAt_id' t).fun_pow n using 1
    cases n with
    | zero => simp
    | succ n => rw [pow_succ]; simp; field_simp
  have ha : HasDerivAt (fun x => mass x / x ^ n)
      (-(2 * n + 3) * (mass t / t ^ n) / (2 * t)) t := by
    convert! (mass_deriv ht).div ht' (by positivity) using 1
    field_simp
    ring
  let u := ‖w‖ ^ 2 / 2 / t
  have hu : HasDerivAt (fun x => ‖w‖ ^ 2 / 2 / x) (-u / t) t := by
    convert! (hasDerivAt_const t (‖w‖ ^ 2 / 2)).div (hasDerivAt_id' t) ht.ne' using 1
    dsimp [u]
    ring
  have hb : HasDerivAt (fun x => p (‖w‖ ^ 2 / 2 / x)) (d u * (-u / t)) t :=
    (hd u).comp t hu
  have hc := (hu.neg.div_const 2).exp
  unfold value
  convert! (ha.fun_mul hb).fun_mul hc using 1
  rw [hq, pow_succ]
  change -1 / 2 * (mass t / (t ^ n * t) * ((2 * n + 3 - u) * p u + 2 * u * d u) *
    exp (-u / 2)) = _
  simp only [Pi.neg_apply, u]
  ring

def Formula (n : ℕ) (p : ℝ → ℝ) : Prop :=
  ∀ (w : E3) (t : ℝ), 0 < t → (∫ v, wave n w t v) = value n p w t

lemma step {n : ℕ} {p : ℝ → ℝ} (h : Formula n p) (d : ℝ → ℝ) {q : ℝ → ℝ}
    (hd : ∀ u, HasDerivAt p (d u) u)
    (hq : ∀ u, q u = (2 * n + 3 - u) * p u + 2 * u * d u) :
    Formula (n+1) q := by
  intro w t ht
  have he : (fun b => ∫ v, wave n w b v) =ᶠ[𝓝 t] value n p w := by
    filter_upwards [lt_mem_nhds ht] with b hb using h w b hb
  have hh := (wave_deriv n w ht).unique
    ((value_deriv (n := n) w ht hd hq).congr_of_eventuallyEq he)
  exact mul_left_cancel₀ (by norm_num : (-1/2 : ℝ) ≠ 0) hh
lemma m0 : Formula 0 (fun _ => 1) := by
  intro w t ht
  rw [base ht]
  unfold value
  simp only [pow_zero, div_one, mul_one]
  congr 2
  ring

lemma m1 : Formula 1 (fun u => 3 - u) := by
  apply step m0 (fun _ => 0)
  · exact fun u => hasDerivAt_const u 1
  · intro u; norm_num

lemma m2 : Formula 2 (fun u => u ^ 2 - 10*u + 15) := by
  apply step m1 (fun _ => -1)
  · intro u
    simpa using (hasDerivAt_id' u).const_sub 3
  · intro u; push_cast; ring

lemma m3 : Formula 3 (fun u => -u ^ 3 + 21*u ^ 2 - 105*u + 105) := by
  apply step m2 (fun u => 2*u - 10)
  · intro u
    have h := hasDerivAt_id' u
    convert! ((h.fun_pow 2).sub (h.const_mul 10)).add_const 15 using 1
    norm_num
  · intro u; push_cast; ring

lemma m4 : Formula 4 (fun u => u ^ 4 - 36*u ^ 3 + 378*u ^ 2 - 1260*u + 945) := by
  apply step m3 (fun u => -3*u ^ 2 + 42*u - 105)
  · intro u
    have h := hasDerivAt_id' u
    convert! ((((h.fun_pow 3).neg.add ((h.fun_pow 2).const_mul 21)).sub
      (h.const_mul 105)).add_const 105) using 1
    norm_num
    ring
  · intro u; push_cast; ring

lemma m5 : Formula 5 (fun u => -u ^ 5 + 55*u ^ 4 - 990*u ^ 3 + 6930*u ^ 2 -
    17325*u + 10395) := by
  apply step m4 (fun u => 4*u ^ 3 - 108*u ^ 2 + 756*u - 1260)
  · intro u
    have h := hasDerivAt_id' u
    convert! (((((h.fun_pow 4).sub ((h.fun_pow 3).const_mul 36)).add
      ((h.fun_pow 2).const_mul 378)).sub (h.const_mul 1260)).add_const 945) using 1
    norm_num
    ring
  · intro u; push_cast; ring


/- Laguerre coefficients in degree order are
   284793/4, 9929, -4137, -282, 1008, 480.
   We use the monomial basis on the frequency side. -/
def spatial (u : ℝ) := (6-u)*(u-17)^2*(4*u^2+8*u+47)

def spectral (u : ℝ) := 50346 + 16754*u - 1071*u^2 + 187*u^3 - 68*u^4 + 4*u^5

lemma spectral_bound {x : ℝ} (hx : 0 ≤ x) :
    50346 ≤ spectral (2*x) * exp (107*x) := by
  have h1 : 200 ≤ spectral (2*x) := by
    rw [show spectral (2*x) =
      (4*(2*x)^3 + 116/5*(2*x)^2 + 4903/25*(2*x) + 48183/125) * (2*x-57/5)^2 +
      6853/125*(2*x) + 784683/3125 by unfold spectral; ring]
    exact le_trans (by norm_num : (200:ℝ) ≤ 784683/3125) (le_add_of_nonneg_left (by positivity))
  have h2 : 50346 - 18000*x ≤ spectral (2*x) := by
    rw [show spectral (2*x) =
      x * (32/25*x^2 + 464/125*x + 9806/625) * (10*x-57)^2 +
      192732/125*x^2 - 10917194/625*x + 50346 by unfold spectral; ring]
    linarith [show 0 ≤ x * (32/25*x^2 + 464/125*x + 9806/625) * (10*x-57)^2 by positivity,
      sq_nonneg x]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (107*x)) (by linarith : 0 ≤ spectral (2*x)))
  nlinarith [mul_le_mul_of_nonneg_right h1 hx]

def weight (v : E3) := spectral (2 * ‖v‖ ^ 2) * exp (-1 * ‖v‖ ^ 2) -
  50346 * exp (-108 * ‖v‖ ^ 2)

lemma weight_pos (v : E3) : 0 ≤ weight v := by
  unfold weight
  apply sub_nonneg.mpr
  have h := mul_le_mul_of_nonneg_right (spectral_bound (sq_nonneg ‖v‖))
    (Real.exp_pos (-108 * ‖v‖ ^ 2)).le
  rw [mul_assoc, ← Real.exp_add, show 107 * ‖v‖ ^ 2 + -108 * ‖v‖ ^ 2 =
    -1 * ‖v‖ ^ 2 by ring] at h
  exact h

def Represents (f : E3 → ℝ) (w : E3) (r : ℝ) : Prop :=
  Integrable (fun v => f v * cos ⟪w, v⟫) ∧ (∫ v, f v * cos ⟪w, v⟫) = r

lemma Represents.mix {w : E3} {f g : E3 → ℝ} {a b : ℝ}
    (h : Represents f w a) (c : ℝ) (k : Represents g w b) :
    Represents (fun v => f v + c * g v) w (a + c*b) := by
  unfold Represents
  simp only [add_mul, mul_assoc]
  exact ⟨h.1.add (k.1.const_mul c), by rw [integral_add h.1 (k.1.const_mul c),
    integral_const_mul, h.2, k.2]⟩

lemma Formula.rep {n : ℕ} {p : ℝ → ℝ} (h : Formula n p) (w : E3) :
    Represents (envelope n 1) w (mass 1 * p (‖w‖ ^ 2 / 2) * exp (-(‖w‖ ^ 2 / 2)/2)) := by
  refine ⟨wave_int n w zero_lt_one, ?_⟩
  simpa only [value, one_pow, div_one, wave, envelope] using h w 1 zero_lt_one

def kernel (w : E3) :=
  mass 1 * spatial (‖w‖ ^ 2 / 2) * exp (-(‖w‖ ^ 2 / 2) / 2) -
  50346 * (mass 108 * exp (-‖w‖ ^ 2 / (4 * 108)))

lemma transform (w : E3) : Represents weight w (kernel w) := by
  have e : Represents (envelope 0 108) w (mass 108 * exp (-‖w‖ ^ 2 / (4 * 108))) :=
    ⟨wave_int 0 w (by norm_num), base (by norm_num) w⟩
  have a : Represents (fun v => 50346 * envelope 0 1 v) w
      (50346 * (mass 1 * 1 * exp (-(‖w‖ ^ 2 / 2)/2))) := by
    have h := m0.rep w
    unfold Represents
    simp only [mul_assoc 50346 (envelope 0 1 _)]
    exact ⟨h.1.const_mul _, by rw [integral_const_mul, h.2]⟩
  have b := (((((a.mix 16754 (m1.rep w)).mix (-1071) (m2.rep w)).mix 187 (m3.rep w)).mix
    (-68) (m4.rep w)).mix 4 (m5.rep w)).mix (-50346) e
  convert! b using 1
  · funext v
    unfold weight spectral envelope
    ring
  · unfold kernel spatial
    ring


/- Finite positive definiteness, obtained directly by integrating the two
squares from cos(a-b). -/
lemma double_integral (s : Finset E3) (f : E3 → E3 → E3 → ℝ)
    (hf : ∀ p q, Integrable (f p q)) :
    Integrable (fun x => ∑ p ∈ s, ∑ q ∈ s, f p q x) ∧
    (∫ x, ∑ p ∈ s, ∑ q ∈ s, f p q x) = ∑ p ∈ s, ∑ q ∈ s, ∫ x, f p q x := by
  have h (p : E3) := integrable_finsetSum s (f := f p) (fun q _ => hf p q)
  refine ⟨integrable_finsetSum s (fun p _ => h p), ?_⟩
  rw [integral_finsetSum s (fun p _ => h p)]
  exact Finset.sum_congr rfl (fun p _ => integral_finsetSum s (fun q _ => hf p q))

lemma pd (s : Finset E3) (a : E3 → E3) :
    0 ≤ ∑ p ∈ s, ∑ q ∈ s, kernel (a p - a q) := by
  have h := double_integral s (fun p q v => weight v * cos ⟪a p - a q, v⟫)
    (fun p q => (transform (a p - a q)).1)
  simp_rw [← fun w => (transform w).2]
  rw [← h.2]
  apply integral_nonneg
  intro v
  change 0 ≤ ∑ p ∈ s, ∑ q ∈ s, weight v * cos ⟪a p - a q, v⟫
  simp only [inner_sub_left, Real.cos_sub, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  have := weight_pos v
  exact mul_nonneg this (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

def overlap (p q : E3) := exp (-‖p - q‖ ^ 2 / 144)

def Separated (s : Finset E3) : Prop := ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 2 ≤ dist p q

lemma point_bound (p q : E3) (hp : p ≠ q → 2 ≤ dist p q) :
    kernel (√3 • p - √3 • q) + 50346 * mass 108 * overlap p q ≤
      if p = q then 81498 * mass 1 else 0 := by
  rw [← smul_sub]
  unfold kernel overlap
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num),
      show -(3 * ‖p-q‖^2) / (4 * 108) = -‖p-q‖^2/144 by ring, ← mul_assoc 50346,
      sub_add_cancel]
  split
  · subst q
    norm_num [spatial]
    linarith
  · rename_i h
    have hu : 6 ≤ 3 * ‖p-q‖^2 / 2 := by
      have hh := hp h
      rw [dist_eq_norm] at hh
      nlinarith
    have hv : spatial (3 * ‖p-q‖^2 / 2) ≤ 0 := by
      unfold spatial
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by unfold mass; positivity) hv) (by positivity)

lemma overlap_bound (s : Finset E3) (hs : Separated s) :
    50346 * mass 108 * (∑ p ∈ s, ∑ q ∈ s, overlap p q) ≤ s.card * (81498 * mass 1) := by
  classical
  have h := Finset.sum_le_sum (s := s) (fun p hp =>
    Finset.sum_le_sum (s := s) (fun q hq => point_bound p q (hs p hp q hq)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hr : (∑ p ∈ s, ∑ q ∈ s, if p = q then 81498 * mass 1 else 0) =
      s.card * (81498 * mass 1) := by
    calc
      _ = ∑ _p ∈ s, 81498 * mass 1 := Finset.sum_congr rfl (fun p hp => by simp [hp])
      _ = _ := by simp
  rw [hr] at h
  exact le_trans (le_add_of_nonneg_left (pd s (fun p => √3 • p))) h

/- Represent the comparison Gaussian by overlaps of translates of a
single positive function. This allows a direct ball estimate. -/
def bump (x : E3) := exp (-(1/72) * ‖x‖ ^ 2)

lemma bump_int : Integrable bump := gauss_int (by norm_num : (0:ℝ) < 1/72)

lemma bump_pos (x : E3) : 0 ≤ bump x := (Real.exp_pos _).le

lemma product_eq (p q x : E3) :
    bump (x-p) * bump (x-q) =
      exp (-(1/36) * ‖x - (1/2 : ℝ) • (p+q)‖ ^ 2) * overlap p q := by
  unfold bump overlap
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, inner_add_right, norm_smul, mul_pow, norm_add_sq_real,
    Real.norm_eq_abs, sq_abs]
  ring

lemma bump_pair (p q : E3) :
    Integrable (fun x => bump (x-p) * bump (x-q)) ∧
    (∫ x, bump (x-p) * bump (x-q)) = mass (1/36) * overlap p q := by
  simp_rw [product_eq]
  have ht : (0:ℝ) < 1/36 := by norm_num
  refine ⟨((gauss_int ht).comp_sub_right _).mul_const _, ?_⟩
  rw [integral_mul_const, integral_sub_right_eq_self
    (fun x : E3 => exp (-(1/36) * ‖x‖ ^ 2)), gauss ht]

def fieldSum (s : Finset E3) (x : E3) := ∑ p ∈ s, bump (x-p)

def cost := mass (1/36) * (81498 * mass 1) / (50346 * mass 108)

lemma cost_pos : 0 < cost := by unfold cost mass; positivity

lemma energy (s : Finset E3) (hs : Separated s) :
    Integrable (fun x => fieldSum s x ^ 2) ∧
      (∫ x, fieldSum s x ^ 2) ≤ s.card * cost := by
  have h := double_integral s (fun p q x => bump (x-p) * bump (x-q))
    (fun p q => (bump_pair p q).1)
  simp only [← Finset.mul_sum, ← Finset.sum_mul, fun p q => (bump_pair p q).2] at h
  unfold fieldSum
  simp only [sq]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have hpos : 0 < 50346 * mass 108 := by unfold mass; positivity
  unfold cost
  rw [← mul_div_assoc, le_div_iff₀ hpos]
  convert! mul_le_mul_of_nonneg_left (overlap_bound s hs)
    (show 0 ≤ mass (1/36) by unfold mass; positivity) using 1 <;> ring

def truncMass (r : ℝ) := ∫ x in ball (0 : E3) r, bump x

lemma trunc_nonneg (r : ℝ) : 0 ≤ truncMass r :=
  integral_nonneg (fun x => bump_pos x)

lemma trunc_limit : Tendsto truncMass atTop (𝓝 (mass (1/72))) := by
  have h := tendsto_setIntegral_of_monotone (s := fun r : ℝ => ball (0 : E3) r)
    (fun _ => measurableSet_ball) (fun _ _ h => ball_subset_ball h) bump_int.integrableOn
  have hu : (⋃ r : ℝ, ball (0 : E3) r) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨dist x 0 + 1, mem_ball.mpr (by linarith)⟩
  rw [hu, setIntegral_univ, show (∫ x, bump x) = mass (1/72) from gauss (by norm_num)] at h
  exact h

lemma translated (p : E3) (r : ℝ) :
    (∫ x in ball p r, bump (x-p)) = truncMass r := by
  unfold truncMass
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_sub_right_eq_self ((ball (0 : E3) r).indicator bump) p]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Set.indicator, mem_ball, dist_eq_norm, sub_zero]

lemma local_mass (s : Finset E3) (r R : ℝ) (hs : ∀ p ∈ s, dist p 0 ≤ R + 1) :
    s.card * truncMass r ≤ ∫ x in ball (0 : E3) (R + 1 + r), fieldSum s x := by
  unfold fieldSum
  rw [integral_finsetSum s (f := fun p x => bump (x-p))
    (fun p _ => (bump_int.comp_sub_right p).integrableOn)]
  calc
    _ = ∑ _p ∈ s, truncMass r := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [← translated p r]
      apply setIntegral_mono_set (bump_int.comp_sub_right p).integrableOn
        (ae_of_all _ fun x => bump_pos (x-p))
      apply ae_of_all
      intro x hx
      have hx' := mem_ball.mp hx
      exact mem_ball.mpr (by linarith [dist_triangle x p 0, hs p hp])

def unitVol := π * 4 / 3

lemma ball_vol (R : ℝ) (hR : 0 ≤ R) :
    volume (ball (0 : E3) R) = ENNReal.ofReal (R ^ 3 * unitVol) := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hR]
  rfl

lemma count (s : Finset E3) (hsep : Separated s) (r R : ℝ) (hr : 0 < r) (hR : 0 < R)
    (hs : ∀ p ∈ s, dist p 0 ≤ R + 1) :
    s.card * truncMass r ^ 2 ≤ ((R + 1 + r) ^ 3 * unitVol) * cost := by
  let B := ball (0 : E3) (R + 1 + r)
  have hB : volume B ≠ ⊤ := by
    unfold B
    rw [ball_vol _ (by positivity)]
    exact ENNReal.ofReal_ne_top
  have hv : volume.real B = (R + 1 + r) ^ 3 * unitVol := by
    unfold B Measure.real
    rw [ball_vol _ (by positivity), ENNReal.toReal_ofReal (by unfold unitVol; positivity)]
  have hi : Integrable (fieldSum s) :=
    integrable_finsetSum s (f := fun p x => bump (x-p)) (fun p _ => bump_int.comp_sub_right p)
  obtain ⟨hi2, hu⟩ := energy s hsep
  let m := truncMass r
  have hm : 0 ≤ m := trunc_nonneg r
  have hc := cost_pos
  have hmono : (∫ x in B, (2*m*cost) * fieldSum s x) ≤
      ∫ x in B, m^2 * fieldSum s x ^ 2 + cost^2 := by
    apply integral_mono ((hi.const_mul _).integrableOn)
      (((hi2.const_mul _).integrableOn).add (integrableOn_const hB))
    intro x
    dsimp
    nlinarith [sq_nonneg (m * fieldSum s x - cost)]
  rw [integral_const_mul, integral_add ((hi2.const_mul _).integrableOn)
    (integrableOn_const hB), integral_const_mul, setIntegral_const, smul_eq_mul, hv] at hmono
  have hlow := mul_le_mul_of_nonneg_left (local_mass s r R hs)
    (show 0 ≤ 2*m*cost by positivity)
  have hhigh := mul_le_mul_of_nonneg_left ((setIntegral_le_integral (s := B) hi2
    (ae_of_all _ (fun x => sq_nonneg (fieldSum s x)))).trans hu) (sq_nonneg m)
  apply le_of_mul_le_mul_right _ hc
  change (s.card : ℝ) * m ^ 2 * cost ≤ _
  have hall := hlow.trans (hmono.trans (add_le_add_left hhigh _))
  change 2*m*cost * (s.card * m) ≤ _ at hall
  linarith only [hall]

def target := (5/3 - √2) * π

lemma coeff : (0.2524 : ℝ) ≤ 5/3 - √2 := by
  have h : √2 < (1.41425 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma target_pos : 0 < target :=
  mul_pos (lt_of_lt_of_le (by norm_num) coeff) Real.pi_pos

lemma mass_sq {t : ℝ} (ht : 0 < t) : mass t ^ 2 = (π / t) ^ 3 := by
  unfold mass
  rw [← pow_mul, mul_comm (3 : ℕ), pow_mul, Real.sq_sqrt (by positivity)]

lemma strict_bound : unitVol * cost < target * mass (1/72) ^ 2 := by
  have hn : (4/3 : ℝ)^2 * 36^3 * 81498^2 <
      (5/3 - √2)^2 * π^3 * (72^6 * 50346^2 / 108^3) := by
    calc
      _ < (0.2524 : ℝ)^2 * 3.14^3 * (72^6 * 50346^2 / 108^3) := by norm_num
      _ ≤ _ := by gcongr <;> first | exact coeff | exact Real.pi_gt_d2.le
  unfold cost
  rw [← mul_div_assoc, div_lt_iff₀ (by unfold mass; positivity)]
  have hpos : 0 < target * mass (1/72) ^ 2 * (50346 * mass 108) := by
    have := target_pos
    unfold mass
    positivity
  apply lt_of_pow_lt_pow_left₀ 2 hpos.le
  simp only [mul_pow, mass_sq (show (0:ℝ) < 1/36 by norm_num),
    mass_sq (show (0:ℝ) < 1 by norm_num), mass_sq (show (0:ℝ) < 1/72 by norm_num),
    mass_sq (show (0:ℝ) < 108 by norm_num)]
  unfold unitVol target
  convert! mul_lt_mul_of_pos_left hn (show 0 < π ^ 8 by positivity) using 1 <;> ring

lemma large_count :
    ∀ᶠ R : ℝ in atTop, ∀ s : Finset E3, Separated s →
      (∀ p ∈ s, dist p 0 ≤ R + 1) → (s.card : ℝ) ≤ target * R ^ 3 := by
  have hm : Tendsto (fun r => target * truncMass r ^ 2) atTop
      (𝓝 (target * mass (1/72) ^ 2)) := (trunc_limit.pow 2).const_mul target
  obtain ⟨r, hr, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hm.eventually_const_lt strict_bound)).exists
  have ht : Tendsto (fun R : ℝ => (1 + (1 + r)/R)^3 * (unitVol * cost))
      atTop (𝓝 (unitVol * cost)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_div_atTop (1+r))).pow 3).mul_const (unitVol * cost)
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually_lt_const h] with R hR hlt
  intro s hsep hs
  have hpos : 0 < truncMass r ^ 2 := by
    have hv : 0 < unitVol * cost := mul_pos (by unfold unitVol; positivity) cost_pos
    exact pos_of_mul_pos_right (hv.trans h) target_pos.le
  apply le_of_mul_le_mul_right _ hpos
  apply (count s hsep r R hr hR hs).trans
  convert! (mul_le_mul_of_nonneg_left hlt.le (show 0 ≤ R ^ 3 by positivity)) using 1
  · field_simp
    ring
  · ring

lemma centers (P : Set (E3 × ℝ)) (hp : IsPacking P) (hp1 : ∀ b ∈ P, b.2 = 1) (R : ℝ) :
    ∃ s : Finset E3, Separated s ∧ (∀ p ∈ s, dist p 0 ≤ R + 1) ∧
      ball (0 : E3) R ∩ (⋃ b ∈ P, closedBall b.1 b.2) ⊆ ⋃ p ∈ s, closedBall p 1 := by
  classical
  let C := {p : E3 | (p, (1:ℝ)) ∈ P ∧ dist p 0 ≤ R + 1}
  have hsep : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 2 ≤ dist p q := by
    intro p hp' q hq' hne
    have hne' : (p,(1:ℝ)) ≠ (q,1) := fun he => hne (congrArg Prod.fst he)
    have hd : (1:ℝ) + 1 ≤ dist p q := hp.2 _ hp'.1 _ hq'.1 hne'
    norm_num at hd
    exact hd
  have ht : TotallyBounded C :=
    (isCompact_closedBall (0 : E3) (R+1)).totallyBounded.subset (fun _ h => mem_closedBall.mpr h.2)
  obtain ⟨t, htC, hfin, hcov⟩ := finite_approx_of_totallyBounded ht 2 (by norm_num)
  have hc : C.Finite := by
    apply hfin.subset
    intro p hp'
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hcov hp')
    obtain ⟨hq', hdist⟩ := Set.mem_iUnion.mp hq
    have he : p = q := by
      by_contra hne
      exact (mem_ball.mp hdist).not_ge (hsep p hp' q (htC hq') hne)
    exact he.symm ▸ hq'
  refine ⟨hc.toFinset, ?_, ?_, ?_⟩
  · exact fun p h q k => hsep p (hc.mem_toFinset.mp h) q (hc.mem_toFinset.mp k)
  · exact fun p h => (hc.mem_toFinset.mp h).2
  · rintro x ⟨hx, hu⟩
    simp only [Set.mem_iUnion] at hu ⊢
    obtain ⟨⟨p,r⟩, hb, hx'⟩ := hu
    have he : r = 1 := hp1 (p,r) hb
    subst r
    refine ⟨p, hc.mem_toFinset.mpr ⟨hb, ?_⟩, hx'⟩
    have hxp : dist x p ≤ 1 := mem_closedBall.mp hx'
    linarith [mem_ball.mp hx, dist_triangle p x 0, dist_comm p x]

lemma volume_fraction {R : ℝ} (hr : 0 < R) (s : Finset E3)
    (hc : (s.card : ℝ) ≤ target * R ^ 3) :
    volume (⋃ p ∈ s, closedBall p 1) / volume (ball (0 : E3) R) ≤
      ENNReal.ofReal target := by
  have hv : 0 < R ^ 3 * unitVol := by unfold unitVol; positivity
  rw [ball_vol R hr.le, ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hv).ne'
    ENNReal.ofReal_ne_top]
  apply (measure_biUnion_finset_le s (fun p => closedBall p 1)).trans
  calc
    _ = ENNReal.ofReal (s.card * unitVol) := by
      simp [EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_mul, unitVol]
    _ ≤ ENNReal.ofReal (target * (R ^ 3 * unitVol)) := by
      rw [← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (by unfold unitVol; positivity))
    _ = _ := ENNReal.ofReal_mul target_pos.le

end SaltBound

end

open SaltBound

theorem OMA.solution : OMA.R_rock_salt_densest_packing_of_two_sphere_sizes_R1.H1 := by
  intro P hp hp1
  unfold density
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ), large_count] with R hr hc
  obtain ⟨s, hs, hR, hcov⟩ := centers P hp hp1 R
  exact (ENNReal.div_le_div_right (measure_mono hcov) _).trans
    (volume_fraction hr s (hc s hs hR))
