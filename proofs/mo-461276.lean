import OMAStatements.S_mo_461276

namespace OMA.S_mo_461276
noncomputable section
open MeasureTheory Filter Set Real
open scoped ArithmeticFunction.Moebius Topology

private lemma logs {x : ℝ} (hx : exp 1 ≤ x) : 1 ≤ log x ∧ 1 ≤ x := by
  exact ⟨(le_log_iff_exp_le ((exp_pos _).trans_le hx)).mpr hx,
    (one_le_exp_iff.mpr zero_le_one).trans hx⟩

private lemma primitive {x y : ℝ} (hx : exp 1 ≤ x) (hxy : x ≤ y) :
    IntegrableOn (fun u => u⁻¹ / (log u)^2) (Ioc x y) ∧
      (∫ u in Ioc x y, u⁻¹ / (log u)^2) ≤ 1 := by
  have hpos : ∀ u ∈ Icc x y, 0 < u ∧ 0 < log u := by
    intro u hu
    exact ⟨(exp_pos _).trans_le (hx.trans hu.1), zero_lt_one.trans_le (logs (hx.trans hu.1)).1⟩
  have hcon : ContinuousOn (fun u => u⁻¹ / (log u)^2) (Icc x y) :=
    (continuousOn_id.inv₀ (fun u hu => (hpos u hu).1.ne')).div
      ((continuousOn_id.log (fun u hu => (hpos u hu).1.ne')).pow 2)
      (fun u hu => pow_ne_zero _ (hpos u hu).2.ne')
  have hi : IntegrableOn (fun u => u⁻¹ / (log u)^2) (Icc x y) := hcon.integrableOn_Icc
  refine ⟨hi.mono_set Ioc_subset_Icc_self, ?_⟩
  rw [← intervalIntegral.integral_of_le hxy]
  have hd : ∀ u ∈ uIcc x y,
      HasDerivAt (fun z => -(log z)⁻¹) (u⁻¹ / (log u)^2) u := by
    rw [uIcc_of_le hxy]
    intro u hu
    simpa [neg_div] using!
      ((hasDerivAt_log (hpos u hu).1.ne').inv (hpos u hu).2.ne').neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr hi)]
  have h1 := inv_le_one_of_one_le₀ (logs hx).1
  have h2 := inv_nonneg.mpr (zero_le_one.trans (logs (hx.trans hxy)).1)
  linarith

private lemma notzero {s : ℂ} (hs : 1 ≤ s.re) : s ≠ 0 := by
  intro he
  norm_num [he] at hs

private lemma weight_deriv {s : ℂ} (hs : 1 ≤ s.re) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (weight s) (-s * (u:ℂ)^(-s-1)) u :=
  hasDerivAt_ofReal_cpow_const hu.ne' (neg_ne_zero.mpr (notzero hs))

private lemma effects {B : ℝ} (hb : 0 ≤ B) {e s : ℂ} (hs : 1 ≤ s.re)
    {u : ℝ} (h : exp 1 ≤ u) (hm : ‖e‖ ≤ B * u / (log u)^2) :
    ‖weight s u * e‖ ≤ B ∧
    ‖deriv (weight s) u * e‖ ≤ (‖s‖ * B) * (u⁻¹ / (log u)^2) := by
  have hu₁ := (logs h).2
  have hl := (logs h).1
  have up : 0 < u := zero_lt_one.trans_le hu₁
  have freq : u ^ (-s).re ≤ u⁻¹ := by
    rw [Complex.neg_re, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu₁ (neg_le_neg hs)
  have slope : u ^ (-s-1).re ≤ (u^2)⁻¹ := by
    rw [Complex.sub_re, Complex.neg_re, Complex.one_re]
    calc
      _ ≤ u ^ (-(2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hu₁ (by linarith)
      _ = _ := by rw [Real.rpow_neg up.le]; norm_num
  constructor
  · rw [norm_mul, weight, Complex.norm_cpow_eq_rpow_re_of_pos up]
    have hml : ‖e‖ ≤ B * u :=
      hm.trans (div_le_self (by positivity) (one_le_pow₀ hl))
    calc
      _ ≤ u⁻¹ * (B * u) := mul_le_mul freq hml (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  · rw [(weight_deriv hs up).deriv, norm_mul, norm_mul, norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos up]
    calc
      _ ≤ ‖s‖ * (u^2)⁻¹ * (B * u / (log u)^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left slope (norm_nonneg _)) hm
          (norm_nonneg _) (by positivity)
      _ = _ := by field_simp

private lemma diff_poly (r : ℕ) {x y : ℝ} (hxy : x ≤ y) (s : ℂ) :
    poly r s y - poly r s x = ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, weight s n * coeff r n := by
  have h := Nat.floor_le_floor hxy
  have he : Finset.Icc 0 ⌊y⌋₊ = Finset.Icc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Icc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊) := by
    simp only [Finset.disjoint_left, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [poly, poly, he, Finset.sum_union hd, add_sub_cancel_left]


private def lead (P : Polynomial ℂ) (u : ℝ) : ℂ := (u : ℂ) * P.eval (log u : ℂ)

private def prim (P : Polynomial ℂ) (s : ℂ) (y : ℝ) : ℂ :=
  ∫ u in (1:ℝ)..y, deriv (weight s) u * lead P u

private def res (r : ℕ) (P : Polynomial ℂ) (s : ℂ) (y : ℝ) : ℂ :=
  poly r s y - weight s y * lead P y + prim P s y

private lemma contd {s : ℂ} (hs : 1 ≤ s.re) :
    ContinuousOn (deriv (weight s)) (Ioi 0) := by
  have hh : ContinuousOn (fun u : ℝ => -s * (u:ℂ)^(-s-1)) (Ioi 0) :=
    continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.cpow_const
      (fun _ hu => Complex.ofReal_mem_slitPlane.mpr hu))
  exact hh.congr (fun _ hu => (weight_deriv hs hu).deriv)

private lemma conti (P : Polynomial ℂ) {s : ℂ} (hs : 1 ≤ s.re) :
    ContinuousOn (fun u => deriv (weight s) u * lead P u) (Ioi 0) := by
  have hlog : ContinuousOn log (Ioi 0) :=
    continuousOn_log.mono (fun _ hu => ne_of_gt hu)
  exact (contd hs).mul (Complex.continuous_ofReal.continuousOn.mul
    (P.continuous.comp_continuousOn (Complex.continuous_ofReal.comp_continuousOn hlog)))

private lemma intg (P : Polynomial ℂ) {s : ℂ} (hs : 1 ≤ s.re)
    {y : ℝ} (hy : 0 < y) :
    IntervalIntegrable (fun u => deriv (weight s) u * lead P u) volume 1 y := by
  apply ContinuousOn.intervalIntegrable
  exact (conti P hs).mono (fun _ hu => (lt_min zero_lt_one hy).trans_le hu.1)

private lemma abel (r : ℕ) (P : Polynomial ℂ) {x B : ℝ}
    (hx : exp 1 ≤ x) (hb : 0 ≤ B)
    (hM : ∀ u : ℝ, x ≤ u → ‖psi r u - lead P u‖ ≤ B * u / (log u)^2)
    {s : ℂ} (hs : 1 ≤ s.re) {y : ℝ} (hy : x ≤ y) :
    ‖res r P s y - res r P s x‖ ≤ (2 + ‖s‖) * B := by
  have hp : 0 < x := (exp_pos _).trans_le hx
  have hdiff : ∀ u ∈ Icc x y, DifferentiableAt ℝ (weight s) u :=
    fun _ hu => (weight_deriv hs (hp.trans_le hu.1)).differentiableAt
  have hint : IntegrableOn (deriv (weight s)) (Icc x y) :=
    ((contd hs).mono (fun _ hu => hp.trans_le hu.1)).integrableOn_Icc
  have hψ : IntegrableOn (fun u => deriv (weight s) u * psi r u) (Ioc x y) :=
    (integrableOn_mul_sum_Icc (coeff r) (m:=0) hp.le hint).mono_set Ioc_subset_Icc_self
  have hL : IntegrableOn (fun u => deriv (weight s) u * lead P u) (Ioc x y) :=
    ((conti P hs).mono (t := Icc x y) (fun _ hu => hp.trans_le hu.1)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hid : res r P s y - res r P s x =
      weight s y * (psi r y - lead P y) - weight s x * (psi r x - lead P x) -
      ∫ u in Ioc x y, deriv (weight s) u * (psi r u - lead P u) := by
    have hz := diff_poly r hy s
    rw [sum_mul_eq_sub_sub_integral_mul (coeff r) hp.le hy hdiff hint] at hz
    have hi : prim P s y - prim P s x = ∫ u in Ioc x y, deriv (weight s) u * lead P u := by
      rw [prim, prim, intervalIntegral.integral_interval_sub_left (intg P hs (hp.trans_le hy))
        (intg P hs hp), intervalIntegral.integral_of_le hy]
    simp_rw [mul_sub]
    rw [integral_sub hψ hL, ← hi]
    unfold res psi
    linear_combination hz
  rw [hid]
  let D := ‖s‖ * B
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hI : ‖∫ u in Ioc x y, deriv (weight s) u * (psi r u - lead P u)‖ ≤ D := by
    obtain ⟨hg,hg'⟩ := primitive hx hy
    apply (norm_integral_le_of_norm_le (hg.const_mul D) ?_).trans
    · rw [MeasureTheory.integral_const_mul]
      exact mul_le_of_le_one_right hD hg'
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (effects hb hs (hx.trans hu.1.le) (hM u hu.1.le)).2
  have hl := (effects hb hs hx (hM _ le_rfl)).1
  have hr := (effects hb hs (hx.trans hy) (hM _ hy)).1
  apply (norm_sub_le ..).trans
  apply (add_le_add ((norm_sub_le ..).trans (add_le_add hr hl)) hI).trans
  dsimp [D]
  exact le_of_eq (by ring)

-- Inside Re(s)>1 multiply the shifted term by q^(s-1) and subtract
-- the unshifted one. On the line the multiplier becomes −1, and
-- division by −2 turns each difference into an average.
private def W (a : ℂ) (q : ℝ) (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | n+1 => fun x => a * W a q f n (q*x) - W a q f n x

private def phase (s : ℂ) (q : ℝ) := Complex.exp ((s-1) * (log q : ℂ))

private lemma scale {q u : ℝ} (hq : 0 < q) (hu : 0 < u) (s : ℂ) :
    phase s q * (q : ℂ) * weight s (q*u) = weight s u := by
  unfold phase weight
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hq hu).ne'), Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr hu.ne'), ← Complex.ofReal_log (mul_pos hq hu).le,
    ← Complex.ofReal_log hu.le, log_mul hq.ne' hu.ne', Complex.ofReal_add]
  have eq : (q : ℂ) = Complex.exp (log q : ℂ) := by rw [← Complex.ofReal_exp, exp_log hq]
  rw [eq, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

private def arg (q u : ℝ) : ℂ := (log u : ℂ) / (log q : ℂ)
private def scaled (q : ℝ) (P : Polynomial ℂ) : Polynomial ℂ :=
  P.comp (Polynomial.C (log q : ℂ) * Polynomial.X)

private lemma arg_add {q u : ℝ} (hq : 1 < q) (hu : 0 < u) :
    arg q (q*u) = arg q u + 1 := by
  have hl : (log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (log_pos hq).ne'
  unfold arg
  rw [log_mul (zero_lt_one.trans hq).ne' hu.ne', Complex.ofReal_add]
  field_simp
  ring

private lemma scale_eval {q : ℝ} (hq : 1 < q) (P : Polynomial ℂ) (u : ℝ) :
    (scaled q P).eval (arg q u) = P.eval (log u : ℂ) := by
  have hl : (log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (log_pos hq).ne'
  simp [scaled,arg,Polynomial.eval_comp]
  congr 1
  field_simp

private def diffP (q : ℝ) (P : Polynomial ℂ) (n : ℕ) : ℂ → ℂ :=
  (fwdDiff (1:ℂ))^[n] (scaled q P).eval

private lemma diffP_next (q : ℝ) (P : Polynomial ℂ) (n : ℕ) (z : ℂ) :
    diffP q P (n+1) z = diffP q P n (z+1) - diffP q P n z := by
  simp only [diffP, Function.iterate_succ_apply', fwdDiff]

private lemma vanish (q : ℝ) {P : Polynomial ℂ} {r : ℕ} (hr : P.natDegree ≤ r) :
    diffP q P (r+1) = 0 := by
  apply Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
  rw [scaled, Polynomial.natDegree_comp]
  have h : (Polynomial.C (log q : ℂ) * Polynomial.X).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans (by simp)
  exact Nat.lt_succ_of_le (by simpa using Nat.mul_le_mul hr h)

-- The rescaled leading term loses one polynomial degree per step.
private lemma endpoint (P : Polynomial ℂ) (s : ℂ) {q : ℝ} (hq : 1 < q)
    (m : ℕ) {u : ℝ} (hu : 0 < u) :
    W (phase s q) q (fun y => weight s y * lead P y) m u =
      weight s u * (u:ℂ) * diffP q P m (arg q u) := by
  induction m generalizing u with
  | zero =>
    change weight s u * lead P u = weight s u * u * (scaled q P).eval (arg q u)
    rw [scale_eval hq, lead, mul_assoc]
  | succ m ih =>
    have hq' := zero_lt_one.trans hq
    simp only [W]
    rw [ih (mul_pos hq' hu), ih hu, arg_add hq hu, diffP_next, Complex.ofReal_mul]
    linear_combination (u:ℂ) * diffP q P m (arg q u + 1) * scale hq' hu s

private lemma prim_deriv (P : Polynomial ℂ) {s : ℂ} (hs : 1 ≤ s.re)
    {q : ℝ} (hq : 1 < q) (m : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (W (phase s q) q (prim P s) m)
      (-s * weight s u * diffP q P m (arg q u)) u := by
  induction m generalizing u with
  | zero =>
    have hc := (conti P hs).continuousAt (Ioi_mem_nhds hu)
    have hd := intervalIntegral.integral_hasDerivAt_right (intg P hs hu)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (conti P hs) u hu) hc
    have he : deriv (weight s) u * lead P u = -s * weight s u * diffP q P 0 (arg q u) := by
      change _ = -s * weight s u * (scaled q P).eval (arg q u)
      rw [(weight_deriv hs hu).deriv, lead, scale_eval hq, weight,
        Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hu.ne'), Complex.cpow_one]
      field_simp [Complex.ofReal_ne_zero.mpr hu.ne']
    rw [← he]
    exact hd
  | succ m ih =>
    have hq' := zero_lt_one.trans hq
    have hy : HasDerivAt (fun z : ℝ => q*z) q u := by
      simpa using (hasDerivAt_id' u).const_mul q
    have hh := (((ih (mul_pos hq' hu)).scomp u hy).const_mul (phase s q)).sub (ih hu)
    rw [Complex.real_smul, arg_add hq hu] at hh
    convert! hh using 1
    rw [diffP_next]
    linear_combination s * diffP q P m (arg q u + 1) * scale hq' hu s

private lemma splitW (q : ℝ) (a : ℂ) (r : ℕ) (P : Polynomial ℂ) (s : ℂ)
    (m : ℕ) (u : ℝ) :
    W a q (res r P s) m u = W a q (poly r s) m u -
      W a q (fun y => weight s y * lead P y) m u + W a q (prim P s) m u := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    simp only [W, ih]
    ring

-- After r+1 shifts the endpoint vanishes and the integrated main
-- term is constant, so it disappears from differences.
private lemma cancel {q : ℝ} (hq : 1 < q) {r : ℕ} {P : Polynomial ℂ}
    (hr : P.natDegree ≤ r) {s : ℂ} (hs : 1 ≤ s.re)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    W (phase s q) q (res r P s) (r+1) u - W (phase s q) q (res r P s) (r+1) v =
      W (phase s q) q (poly r s) (r+1) u - W (phase s q) q (poly r s) (r+1) v := by
  have hd : ∀ y ∈ Ioi (0:ℝ), HasDerivAt (W (phase s q) q (prim P s) (r+1)) 0 y := by
    intro y hy
    simpa only [vanish q hr, Pi.zero_apply, mul_zero] using prim_deriv P hs hq (r+1) hy
  have hm : W (phase s q) q (prim P s) (r+1) u = W (phase s q) q (prim P s) (r+1) v :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hu hv
  rw [splitW, splitW, endpoint P s hq _ hu, endpoint P s hq _ hv, vanish q hr, hm]
  simp

private lemma boundW {q : ℝ} (hq : 1 < q) (a : ℂ) (f : ℝ → ℂ)
    {x D : ℝ} (hx : 0 < x) (h : ∀ y z, x ≤ y → y ≤ z → ‖f z - f y‖ ≤ D)
    (m : ℕ) {y z : ℝ} (hy : x ≤ y) (hz : y ≤ z) :
    ‖W a q f m z - W a q f m y‖ ≤ (‖a‖ + 1)^m * D := by
  induction m generalizing y z with
  | zero => simpa [W] using h y z hy hz
  | succ m ih =>
    have hq' := zero_lt_one.trans hq
    have h₁ := ih (hy.trans (le_mul_of_one_le_left (hx.trans_le hy).le hq.le))
      (mul_le_mul_of_nonneg_left hz hq'.le)
    have h₂ := ih hy hz
    have he : W a q f (m+1) z - W a q f (m+1) y =
        a * (W a q f m (q*z) - W a q f m (q*y)) - (W a q f m z - W a q f m y) := by
      simp only [W]
      ring
    rw [he]
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg a)) h₂).trans
    exact le_of_eq (by ring)

private lemma right {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv base < (s.re : EReal) := by
  obtain ⟨y,hy,hy'⟩ := exists_between hs
  have hm : LSeriesSummable base (y:ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa)
  exact hm.abscissaOfAbsConv_le.trans_lt (by simpa using hy')

private lemma at_infty (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (poly r s) atTop (𝓝 (LSeries (coeff r) s)) := by
  have h0 : coeff r 0 = 0 := by
    induction r with
    | zero => simp [coeff, base]
    | succ r _ => simp [coeff, Function.iterate_succ_apply', LSeries.logMul]
  have hM : LSeriesSummable (coeff r) s := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [coeff, LSeries.absicssaOfAbsConv_logPowMul]
    exact right hs
  have h : HasSum (LSeries.term (coeff r) s) (LSeries (coeff r) s) := hM.LSeriesHasSum
  have hsum := h.tendsto_sum_nat.comp ((tendsto_add_atTop_nat 1).comp
    (tendsto_nat_floor_atTop (α := ℝ)))
  apply hsum.congr'
  filter_upwards with x
  simp only [Function.comp_apply, Nat.range_succ_eq_Icc_zero, poly]
  apply Finset.sum_congr rfl
  intro i _
  rw [LSeries.term_def₀ h0, weight, Complex.ofReal_natCast, mul_comm]

private lemma Aseries (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv r A s = (-1:ℂ)^r * LSeries (coeff r) s := by
  have he : A =ᶠ[𝓝 s] LSeries base := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz).symm
  exact (he.iteratedDeriv_eq r).trans (LSeries_iteratedDeriv r (right hs))

private lemma Wlim {q : ℝ} (hq : 1 < q) (a : ℂ) {f : ℝ → ℂ} {z : ℂ}
    (hf : Tendsto f atTop (𝓝 z)) (m : ℕ) :
    Tendsto (W a q f m) atTop (𝓝 ((a-1)^m * z)) := by
  induction m with
  | zero => simpa [W] using hf
  | succ m ih =>
    have hq' : Tendsto (fun x : ℝ => q*x) atTop atTop :=
      tendsto_id.const_mul_atTop (zero_lt_one.trans hq)
    rw [show (a-1)^(m+1) * z = a * ((a-1)^m * z) - (a-1)^m * z by ring]
    exact ((ih.comp hq').const_mul a).sub ih

private def err (r : ℕ) (q x : ℝ) (s : ℂ) : ℂ :=
  (phase s q - 1)^(r+1) * iteratedDeriv r A s -
    (-1:ℂ)^r * W (phase s q) q (poly r s) (r+1) x

private def bound (r : ℕ) (q B : ℝ) (s : ℂ) : ℝ :=
  (‖phase s q‖+1)^(r+1) * ((2+‖s‖)*B)

private lemma inside {r : ℕ} {P : Polynomial ℂ} (hr : P.natDegree ≤ r)
    {q x B : ℝ} (hq : 1 < q) (hx : exp 1 ≤ x) (hb : 0 ≤ B)
    (hM : ∀ u : ℝ, x ≤ u → ‖psi r u - lead P u‖ ≤ B * u / (log u)^2)
    {s : ℂ} (hs : 1 < s.re) :
    ‖err r q x s‖ ≤ bound r q B s := by
  have hp := (exp_pos _).trans_le hx
  let a := phase s q
  have htail : ∀ y z, x ≤ y → y ≤ z → ‖res r P s z - res r P s y‖ ≤ (2 + ‖s‖) * B :=
    fun y _ hy hz => abel r P (hx.trans hy) hb (fun _ hu => hM _ (hy.trans hu)) hs.le hz
  have he : err r q x s = (-1:ℂ)^r *
      ((a-1)^(r+1) * LSeries (coeff r) s - W a q (poly r s) (r+1) x) := by
    rw [err, Aseries r hs]
    dsimp only [a]
    ring
  rw [he, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  apply le_of_tendsto ((Wlim hq a (at_infty r hs) (r+1)).sub_const
    (W a q (poly r s) (r+1) x)).norm
  filter_upwards [eventually_ge_atTop x] with y hy
  have e := boundW hq a _ hp htail (r+1) le_rfl hy
  rw [cancel hq hr hs.le (hp.trans_le hy) hp] at e
  exact e

private lemma contphase (q : ℝ) (s : ℂ) : ContinuousAt (fun z => phase z q) s :=
  Complex.continuous_exp.continuousAt.comp
    ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)

private lemma contW {s : ℂ} (hs : 1 ≤ s.re) (r m : ℕ) (q x : ℝ) :
    ContinuousAt (fun z => W (phase z q) q (poly r z) m x) s := by
  induction m generalizing x with
  | zero =>
    simp only [W, poly, weight]
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun n _ => ?_
    exact (continuousAt_id.neg.const_cpow (Or.inr (neg_ne_zero.mpr (notzero hs)))).mul
      continuousAt_const
  | succ m ih =>
    exact ((contphase q s).mul (ih (q*x))).sub (ih x)

private lemma bound_line {r : ℕ} {P : Polynomial ℂ} (hr : P.natDegree ≤ r)
    {q x B : ℝ} (hq : 1 < q) (hx : exp 1 ≤ x) (hb : 0 ≤ B)
    (hM : ∀ u : ℝ, x ≤ u → ‖psi r u - lead P u‖ ≤ B * u / (log u)^2)
    {s : ℂ} (hs : s.re = 1) (hs1 : s ≠ 1) :
    ‖err r q x s‖ ≤ bound r q B s := by
  have hz : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
  have ha : AnalyticAt ℂ A s :=
    hz.deriv.neg.div hz (riemannZeta_ne_zero_of_one_le_re hs.ge)
  have hD : ContinuousAt (iteratedDeriv r A) s := by
    rw [iteratedDeriv_eq_iterate]
    exact (ha.iterated_deriv r).continuousAt
  have hl : ContinuousAt (err r q x) s :=
    ((((contphase q s).sub continuousAt_const).pow (r+1)).mul hD).sub
      (continuousAt_const.mul (contW hs.ge r (r+1) q x))
  have hr' : ContinuousAt (bound r q B) s :=
    (((contphase q s).norm.add continuousAt_const).pow (r+1)).mul
      ((continuousAt_const.add continuousAt_id.norm).mul continuousAt_const)
  have hε : Tendsto (fun u : ℝ => s + u) (𝓝[>] 0) (𝓝 s) := by
    have hu : Tendsto (fun u : ℝ => s + (u:ℂ)) (𝓝 0) (𝓝 (s + (↑(0:ℝ):ℂ))) :=
      (continuous_const.add Complex.continuous_ofReal).continuousAt
    simpa using hu.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply le_of_tendsto_of_tendsto (hl.norm.tendsto.comp hε) (hr'.tendsto.comp hε)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  exact inside hr hq hx hb hM (s := s + u) (by simp [hs,hu'])

private lemma Wmean (q : ℝ) (f : ℝ → ℂ) (m : ℕ) (x : ℝ) :
    W (-1) q f m x = (-2:ℂ)^m * mean q f m x := by
  induction m generalizing x with
  | zero => simp [W,mean]
  | succ m ih =>
    simp only [W,mean,ih]
    ring

private lemma estimate {r : ℕ} {P : Polynomial ℂ} (hr : P.natDegree ≤ r)
    {t x B : ℝ} (ht : 0 < t) (hx : exp 1 ≤ x) (hb : 0 ≤ B)
    (hM : ∀ u : ℝ, x ≤ u → ‖psi r u - lead P u‖ ≤ B * u / (log u)^2) :
    let s := 1 + (t : ℂ) * Complex.I
    let q := exp (π/t)
    ‖iteratedDeriv r A s - (-1:ℂ)^r * mean q (poly r s) (r+1) x‖ ≤ (2 + ‖s‖) * B := by
  intro s q
  have hs : s.re = 1 := by simp [s]
  have hne : s ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    simp [s,ht.ne'] at hi
  have hq : 1 < q := one_lt_exp_iff.mpr (by positivity)
  have he : phase s q = -1 := by
    unfold phase q s
    rw [log_exp, add_sub_cancel_left, Complex.ofReal_div]
    rw [show (t:ℂ) * Complex.I * ((π:ℂ)/t) = (π:ℂ) * Complex.I by
      field_simp [Complex.ofReal_ne_zero.mpr ht.ne']]
    exact Complex.exp_pi_mul_I
  have h := bound_line hr hq hx hb hM hs hne
  unfold err bound at h
  rw [he, Wmean, show (-1:ℂ)-1 = -2 by norm_num, norm_neg, norm_one,
    show (1:ℝ)+1=2 by norm_num] at h
  rw [show (-2:ℂ)^(r+1) * iteratedDeriv r A s -
      (-1:ℂ)^r * ((-2:ℂ)^(r+1) * mean q (poly r s) (r+1) x) =
      (-2:ℂ)^(r+1) * (iteratedDeriv r A s -
      (-1:ℂ)^r * mean q (poly r s) (r+1) x) by ring,
      norm_mul, norm_pow, norm_neg, Complex.norm_ofNat] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^(r+1))).mp h

-- Uniform averaging of the sharp cutoff over dilations in [1,2]
-- produces the compactly supported piecewise linear weight.
private lemma smoothstep (r : ℕ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun z => poly r s (y*z)) (Icc 1 2) ∧
    (∫ z in Icc (1:ℝ) 2, poly r s (y*z)) = ramp r s y := by
  let I := Finset.Icc 0 ⌊y * 2⌋₊
  let f : ℕ → ℝ → ℂ := fun n => (Ici ((n:ℝ)/y)).indicator
    (fun _ => weight s n * coeff r n)
  have hi : ∀ n ∈ I, IntegrableOn (f n) (Icc 1 2) := by
    intro n _
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := weight s n * coeff r n)).indicator measurableSet_Ici
  have eq : (fun z => poly r s (y*z)) =ᵐ[volume.restrict (Icc 1 2)]
      fun z => ∑ n ∈ I, f n z := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    have hz' := zero_lt_one.trans_le hz.1
    have hS : Finset.Icc 0 ⌊y*z⌋₊ = I.filter (fun n : ℕ => (n:ℝ)/y ≤ z) := by
      ext i
      simp only [I, Finset.mem_Icc, Finset.mem_filter, div_le_iff₀ hy,
        Nat.le_floor_iff (mul_pos hy hz').le, Nat.le_floor_iff (by positivity : 0 ≤ y*2)]
      rw [mul_comm z y]
      have := mul_le_mul_of_nonneg_left hz.2 hy.le
      exact ⟨fun h => ⟨⟨h.1, h.2.trans this⟩, h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
    simp only [poly, hS, Finset.sum_filter, f, Set.indicator, mem_Ici]
  refine ⟨(integrable_finsetSum _ hi).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, integral_finsetSum I hi, ramp]
  apply Finset.sum_congr rfl
  intro n _
  have hs : Icc (1:ℝ) 2 ∩ Ici ((n:ℝ)/y) = Icc (max 1 ((n:ℝ)/y)) 2 := by
    ext z
    simp only [mem_inter_iff,mem_Icc,mem_Ici,max_le_iff]
    tauto
  dsimp only [f]
  rw [setIntegral_indicator measurableSet_Ici, hs, setIntegral_const, Real.volume_real_Icc,
    eta, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/y)]

private lemma smoothmean (r : ℕ) (s : ℂ) {q : ℝ} (hq : 0 < q) (m : ℕ)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun z => mean q (poly r s) m (x*z)) (Icc 1 2) ∧
      (∫ z in Icc (1:ℝ) 2, mean q (poly r s) m (x*z)) = mean q (ramp r s) m x := by
  induction m generalizing x with
  | zero => exact smoothstep r s hx
  | succ m ih =>
    obtain ⟨h₁,e₁⟩ := ih (mul_pos hq hx)
    obtain ⟨h₂,e₂⟩ := ih hx
    simp only [mean, ← mul_assoc q x]
    exact ⟨(h₁.add h₂).div_const _, by rw [integral_div, integral_add h₁ h₂, e₁, e₂]⟩

private lemma ramp_bound {r : ℕ} {P : Polynomial ℂ} (hr : P.natDegree ≤ r)
    {t x B : ℝ} (ht : 0 < t) (hx : exp 1 ≤ x) (hb : 0 ≤ B)
    (hM : ∀ u : ℝ, x ≤ u → ‖psi r u - lead P u‖ ≤ B * u / (log u)^2) :
    let s := 1 + (t : ℂ) * Complex.I
    let q := exp (π/t)
    ‖iteratedDeriv r A s - (-1:ℂ)^r * mean q (ramp r s) (r+1) x‖ ≤ (2 + ‖s‖) * B := by
  intro s q
  have hp := (exp_pos _).trans_le hx
  obtain ⟨hi,he⟩ := smoothmean r s (show 0 < q from exp_pos _) (r+1) hp
  let D := (2 + ‖s‖) * B
  have hb' : ‖∫ z in Icc (1:ℝ) 2,
      iteratedDeriv r A s - (-1:ℂ)^r * mean q (poly r s) (r+1) (x*z)‖ ≤
      ∫ _z in Icc (1:ℝ) 2, D := by
    apply norm_integral_le_of_norm_le (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := D))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    have hxz : x ≤ x*z := le_mul_of_one_le_right hp.le hz.1
    exact estimate hr ht (hx.trans hxz) hb (fun _ hu => hM _ (hxz.trans hu))
  rw [integral_sub (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := iteratedDeriv r A s))
      (hi.const_mul ((-1:ℂ)^r)), integral_const_mul, he, setIntegral_const,
      setIntegral_const, Real.volume_real_Icc] at hb'
  norm_num [D] at hb'
  exact hb'

end
end OMA.S_mo_461276

open OMA.S_mo_461276 in
theorem OMA.solution : type_of% @OMA.S_mo_461276.main := by
  refine ⟨by unfold eta; fun_prop, ?_, ?_⟩
  · apply HasCompactSupport.intro (K := Set.Icc (-2:ℝ) 2) isCompact_Icc
    intro u hu
    have h : 2 ≤ |u| := le_of_not_ge (fun he => hu (abs_le.mp he))
    exact max_eq_right (sub_nonpos.mpr (h.trans (le_max_right _ _)))
  · intro r P hr x B t hx hb ht hM
    exact ⟨estimate hr ht hx hb hM, ramp_bound hr ht hx hb hM⟩
