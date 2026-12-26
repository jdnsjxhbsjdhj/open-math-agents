import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R1.H1` via
16-fold iterated logarithmic moving average (B-spline smoothing) of `Chebyshev.psi`.

Target:
for all `1772201 ≤ t ≤ Real.exp 40`, `|Chebyshev.psi t - t| ≤ Real.sqrt t`.

Using the monotone averaging operator `(avg h f)(x) = (1 / (2 * h)) * ∫ u in (-h)..h, f (x * exp u)`
iterated 16 times with `h = 1 / (800 * Real.sqrt t)`, we prove unconditionally in this file:
1. The two-sided smoothing sandwich
   `iterAvg 16 h Chebyshev.psi (t * exp (-16 * h)) ≤ Chebyshev.psi t ≤ iterAvg 16 h Chebyshev.psi (t * exp (16 * h))`.
2. Explicit elementary bounds on the smoothing shift error `t * (exp (±16 * h) * (sinh h / h)^16 - 1)`.
3. From Rosser's explicit zero-counting bound `H2` (Theorem 19 of Rosser 1941, valid for `T ≥ 100`),
   finiteness of zeros up to height `3 * 10^12`, unit-interval zero-count upper bounds for `n ≥ 3 * 10^12`,
   absolute summability of the high-zero tail `3 * 10^12 < ρ.im`, and the explicit tail bound
   `|∑'_{3 * 10^12 < ρ.im} zeroTerm 16 h z ρ| ≤ (1 / 1000) * Real.sqrt z`.

This reduces the target cleanly to three standard analytic number theory inputs:
- `H1`: smoothed von Mangoldt explicit formula for the 16-fold logarithmic average of `Chebyshev.psi`,
- `H2`: Rosser (1941, Theorem 19) / Backlund explicit zero-counting estimate for `T ≥ 100`,
- `H3`: oscillatory bound on the low nontrivial zeros (`0 < ρ.im ≤ 3 * 10^12`) across `[1772000, 2.4e17]`,
  following Platt-Trudgian bounded-height RH verification up to `3 * 10^12` and Buthe's method (Math. Comp. 87, 2018).
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1

open MeasureTheory Real

private noncomputable def avg (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp u)

private noncomputable def iterAvg (k : ℕ) (h : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (avg h)^[k] f

private noncomputable def zeroTerm (k : ℕ) (h z : ℝ) (ρ : ℂ) : ℝ :=
  if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im then
    2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
      (((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ k).re
  else 0

/- Part 1: Monotonicity and two-sided sandwich for `iterAvg` -/

private lemma avg_integrable {h x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) :
    IntervalIntegrable (fun u : ℝ => f (x * Real.exp u)) volume (-h) h := by
  have hm : Monotone (fun u : ℝ => f (x * Real.exp u)) := by
    intro a b hab
    apply hf (mul_nonneg hx (Real.exp_pos a).le) (mul_nonneg hx (Real.exp_pos b).le)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hx
  exact hm.intervalIntegrable

private lemma avg_monoOn {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) :
    MonotoneOn (avg h f) (Set.Ici 0) := by
  intro a ha b hb hab
  unfold avg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on (by linarith) (avg_integrable ha hf) (avg_integrable hb hf)
  intro u _
  apply hf (mul_nonneg ha (Real.exp_pos u).le) (mul_nonneg hb (Real.exp_pos u).le)
  exact mul_le_mul_of_nonneg_right hab (Real.exp_pos u).le

private lemma avg_le_self {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) :
    avg h f (x * Real.exp (-h)) ≤ f x := by
  unfold avg
  have hxe : 0 ≤ x * Real.exp (-h) := mul_nonneg hx (Real.exp_pos _).le
  have hint : ∫ u in (-h)..h, f (x * Real.exp (-h) * Real.exp u) ≤ ∫ _u in (-h)..h, f x := by
    apply intervalIntegral.integral_mono_on (by linarith) (avg_integrable hxe hf)
      intervalIntegrable_const
    intro u hu
    have hmul : x * Real.exp (-h) * Real.exp u ≤ x := by
      rw [mul_assoc, ← Real.exp_add]
      have hle : Real.exp (-h + u) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith [hu.2])
      nlinarith [mul_le_mul_of_nonneg_left hle hx]
    exact hf (mul_nonneg hxe (Real.exp_pos u).le) hx hmul
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hlen : h - -h = 2 * h := by ring
  rw [hlen] at hint
  have hpos : (0 : ℝ) < 2 * h := by linarith
  calc
    (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp (-h) * Real.exp u)
      ≤ (1 / (2 * h)) * (2 * h * f x) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = f x := by field_simp [hpos.ne']

private lemma self_le_avg {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) :
    f x ≤ avg h f (x * Real.exp h) := by
  unfold avg
  have hxe : 0 ≤ x * Real.exp h := mul_nonneg hx (Real.exp_pos _).le
  have hint : ∫ _u in (-h)..h, f x ≤ ∫ u in (-h)..h, f (x * Real.exp h * Real.exp u) := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (avg_integrable hxe hf)
    intro u hu
    have hmul : x ≤ x * Real.exp h * Real.exp u := by
      rw [mul_assoc, ← Real.exp_add]
      have hge : 1 ≤ Real.exp (h + u) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith [hu.1])
      nlinarith [mul_le_mul_of_nonneg_left hge hx]
    exact hf hx (mul_nonneg hxe (Real.exp_pos u).le) hmul
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hlen : h - -h = 2 * h := by ring
  rw [hlen] at hint
  have hpos : (0 : ℝ) < 2 * h := by linarith
  calc
    f x = (1 / (2 * h)) * (2 * h * f x) := by field_simp [hpos.ne']
    _ ≤ (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp h * Real.exp u) :=
      mul_le_mul_of_nonneg_left hint (by positivity)

private lemma iterAvg_monoOn (k : ℕ) {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) :
    MonotoneOn (iterAvg k h f) (Set.Ici 0) := by
  induction k with
  | zero => simpa [iterAvg] using hf
  | succ n ih =>
    simpa [iterAvg, Function.iterate_succ_apply'] using avg_monoOn hh ih

private lemma iterAvg_le_self (k : ℕ) {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) :
    iterAvg k h f (x * Real.exp (-(k : ℝ) * h)) ≤ f x := by
  induction k with
  | zero => simp [iterAvg]
  | succ n ih =>
    have hrew : x * Real.exp (-((n + 1 : ℕ) : ℝ) * h) =
        (x * Real.exp (-(n : ℝ) * h)) * Real.exp (-h) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      ring
    rw [hrew, iterAvg, Function.iterate_succ_apply']
    exact (avg_le_self hh (mul_nonneg hx (Real.exp_pos _).le) (iterAvg_monoOn n hh hf)).trans ih

private lemma self_le_iterAvg (k : ℕ) {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) :
    f x ≤ iterAvg k h f (x * Real.exp ((k : ℝ) * h)) := by
  induction k with
  | zero => simp [iterAvg]
  | succ n ih =>
    have hrew : x * Real.exp (((n + 1 : ℕ) : ℝ) * h) =
        (x * Real.exp ((n : ℝ) * h)) * Real.exp h := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      ring
    rw [hrew, iterAvg, Function.iterate_succ_apply']
    exact ih.trans (self_le_avg hh (mul_nonneg hx (Real.exp_pos _).le) (iterAvg_monoOn n hh hf))

/- Part 2: Elementary real and complex hyperbolic / exponential bounds -/

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [le_div_iff₀ h1]
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
  linarith

private lemma cosh_le_one_add_two_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.cosh x ≤ 1 + 2 * x ^ 2 := by
  rw [Real.cosh_eq]
  have he1 : Real.exp x ≤ 1 / (1 - x) := exp_le_inv_one_sub (by linarith)
  have he2 : Real.exp (-x) ≤ 1 / (1 + x) := by
    have hpos : 0 < 1 + x := by linarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp x])
  have hsum : (1 / (1 - x) + 1 / (1 + x)) / 2 = 1 / (1 - x ^ 2) := by
    have h1 : 1 - x ≠ 0 := by linarith
    have h2 : 1 + x ≠ 0 := by linarith
    have h3 : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]
    ring
  have hbd : 1 / (1 - x ^ 2) ≤ 1 + 2 * x ^ 2 := by
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg x, hx2]
  linarith

private lemma one_le_cosh (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

private lemma sinh_div_bounds {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    1 ≤ Real.sinh h / h ∧ Real.sinh h / h ≤ 1 + h ^ 2 := by
  have hint_cosh : ∫ u in (0 : ℝ)..h, Real.cosh u = Real.sinh h := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => Real.hasDerivAt_sinh u) (Real.continuous_cosh.intervalIntegrable 0 h)
    simpa [Real.sinh_zero] using hftc
  have hlow : h ≤ Real.sinh h := by
    rw [← hint_cosh]
    have hm := intervalIntegral.integral_mono_on hh0.le (intervalIntegrable_const (μ := volume))
      (Real.continuous_cosh.intervalIntegrable 0 h) (fun u _ => one_le_cosh u)
    simpa using hm
  have hhigh : Real.sinh h ≤ h + h ^ 3 := by
    rw [← hint_cosh]
    have hcont : Continuous (fun u : ℝ => 1 + 2 * u ^ 2) := by fun_prop
    have hm := intervalIntegral.integral_mono_on hh0.le
      (Real.continuous_cosh.intervalIntegrable (μ := volume) 0 h) (hcont.intervalIntegrable 0 h)
      (fun u hu => cosh_le_one_add_two_sq hu.1 (hu.2.trans hh1))
    have hval : ∫ u in (0 : ℝ)..h, (1 + 2 * u ^ 2) = h + (2 / 3) * h ^ 3 := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt (fun x : ℝ => x + (2 / 3) * x ^ 3) (1 + 2 * u ^ 2) u := by
        intro u _
        have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
        have h2 := (hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ)
        exact (h1.add h2).congr_deriv (by norm_num; ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 h)
      simpa using hftc
    rw [hval] at hm
    have h3 : (0 : ℝ) ≤ h ^ 3 := by positivity
    linarith
  constructor
  · exact (one_le_div hh0).mpr hlow
  · rw [div_le_iff₀ hh0]
    linarith

private lemma norm_sinh_le_cosh (w : ℂ) : ‖Complex.sinh w‖ ≤ Real.cosh w.re := by
  rw [Complex.sinh, Real.cosh_eq]
  have h1 : ‖(Complex.exp w - Complex.exp (-w)) / 2‖ =
      ‖Complex.exp w - Complex.exp (-w)‖ / 2 := by
    rw [norm_div, Complex.norm_ofNat]
  rw [h1]
  have htri : ‖Complex.exp w - Complex.exp (-w)‖ ≤ ‖Complex.exp w‖ + ‖Complex.exp (-w)‖ :=
    norm_sub_le _ _
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at htri
  linarith

private lemma exp_40_le : Real.exp 40 ≤ 236000000000000000 := by
  have h1 : Real.exp 1 ≤ (2.7182818286 : ℝ) := Real.exp_one_lt_d9.le
  have hpow : Real.exp 40 = (Real.exp 1) ^ 40 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hpow]
  calc
    (Real.exp 1) ^ 40 ≤ (2.7182818286 : ℝ) ^ 40 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h1 40
    _ ≤ 236000000000000000 := by norm_num

private lemma pow_sub_ge (q : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (q : ℝ) * u ^ (q - 1) ≤ (u + 1) ^ q - u ^ q := by
  induction q with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have h1 : u ^ (m + 1) ≤ (u + 1) ^ (m + 1) := pow_le_pow_left₀ hu (by linarith) (m + 1)
      have hstep : (u + 1) ^ (m + 2) - u ^ (m + 2) =
          u * ((u + 1) ^ (m + 1) - u ^ (m + 1)) + (u + 1) ^ (m + 1) := by ring
      rw [hstep]
      have h2 := mul_le_mul_of_nonneg_left ih hu
      have h3 : ((m + 1 : ℕ) : ℝ) * u ^ (m + 1) ≤ u * ((u + 1) ^ (m + 1) - u ^ (m + 1)) := by
        calc
          ((m + 1 : ℕ) : ℝ) * u ^ (m + 1) = u * (((m + 1 : ℕ) : ℝ) * u ^ m) := by ring
          _ ≤ u * ((u + 1) ^ (m + 1) - u ^ (m + 1)) := h2
      push_cast at h3 ⊢
      linarith

private lemma inv_pow_le_telescope (q : ℕ) (hq : 1 ≤ q) {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / (m : ℝ) ^ (q + 1) ≤
      (1 / (q : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ) ^ q - 1 / (m : ℝ) ^ q) := by
  set u : ℝ := ((m - 1 : ℕ) : ℝ)
  have hu : 1 ≤ u := by
    have : 1 ≤ m - 1 := by omega
    dsimp [u]
    exact_mod_cast this
  have hu0 : 0 < u := by linarith
  have hm_eq : (m : ℝ) = u + 1 := by
    have : m = (m - 1) + 1 := by omega
    dsimp [u]
    exact_mod_cast this
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [hm_eq]
  have hdiff : (q : ℝ) * u ^ (q - 1) ≤ (u + 1) ^ q - u ^ q := pow_sub_ge q hu0.le
  have hupos : 0 < u + 1 := by linarith
  have hmul : u ^ q * (u + 1) ^ q > 0 := by positivity
  have hsub_eq : 1 / u ^ q - 1 / (u + 1) ^ q = ((u + 1) ^ q - u ^ q) / (u ^ q * (u + 1) ^ q) := by
    field_simp [hu0.ne', hupos.ne']
  rw [hsub_eq]
  have hpow_u : u * u ^ (q - 1) = u ^ q := by
    cases q with
    | zero => omega
    | succ r => simp [pow_succ']
  have h1 : (q : ℝ) / (u * (u + 1) ^ q) ≤ ((u + 1) ^ q - u ^ q) / (u ^ q * (u + 1) ^ q) := by
    rw [div_le_div_iff₀ (by positivity) hmul]
    calc
      (q : ℝ) * (u ^ q * (u + 1) ^ q) = ((q : ℝ) * u ^ (q - 1)) * (u * (u + 1) ^ q) := by
        rw [← hpow_u]; ring
      _ ≤ ((u + 1) ^ q - u ^ q) * (u * (u + 1) ^ q) :=
        mul_le_mul_of_nonneg_right hdiff (by positivity)
  have h2 : (q : ℝ) / (u + 1) ^ (q + 1) ≤ (q : ℝ) / (u * (u + 1) ^ q) := by
    apply div_le_div_of_nonneg_left hq0.le (by positivity)
    calc
      u * (u + 1) ^ q ≤ (u + 1) * (u + 1) ^ q :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (u + 1) ^ (q + 1) := by rw [pow_succ']
  have h3 : (q : ℝ) / (u + 1) ^ (q + 1) ≤ ((u + 1) ^ q - u ^ q) / (u ^ q * (u + 1) ^ q) :=
    h2.trans h1
  calc
    1 / (u + 1) ^ (q + 1) = (1 / (q : ℝ)) * ((q : ℝ) / (u + 1) ^ (q + 1)) := by
      field_simp [hq0.ne']
    _ ≤ (1 / (q : ℝ)) * (((u + 1) ^ q - u ^ q) / (u ^ q * (u + 1) ^ q)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)

private lemma sum_inv_pow_le (q T0 M : ℕ) (hq : 1 ≤ q) (hT0 : 2 ≤ T0) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ (q + 1) ≤
      1 / ((q : ℝ) * ((T0 - 1 : ℕ) : ℝ) ^ q) := by
  let g : ℕ → ℝ := fun k => 1 / ((T0 - 1 + k : ℕ) : ℝ) ^ q
  have hterm : ∀ k ∈ Finset.range M,
      (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ (q + 1) ≤ (1 / (q : ℝ)) * (g k - g (k + 1)) := by
    intro k _
    have hm : 2 ≤ T0 + k := by omega
    have htel := inv_pow_le_telescope q hq hm
    have h1 : T0 + k - 1 = T0 - 1 + k := by omega
    have h2 : T0 - 1 + (k + 1) = T0 + k := by omega
    simpa only [g, h1, h2] using htel
  have hsum : ∑ k ∈ Finset.range M, (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ (q + 1) ≤
      ∑ k ∈ Finset.range M, (1 / (q : ℝ)) * (g k - g (k + 1)) :=
    Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_range_sub' g M] at hsum
  have hgM : 0 ≤ g M := by dsimp [g]; positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    ∑ k ∈ Finset.range M, (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ (q + 1)
      ≤ (1 / (q : ℝ)) * (g 0 - g M) := hsum
    _ ≤ (1 / (q : ℝ)) * g 0 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / ((q : ℝ) * ((T0 - 1 : ℕ) : ℝ) ^ q) := by
      dsimp [g]
      ring

/- Part 3: Zero-counting consequences and high-zero tail bound -/

private noncomputable def countFn (T : ℝ) (ρ : ℂ) : ℝ :=
  if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0

private noncomputable def mainCount (T : ℝ) : ℝ :=
  T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8

private noncomputable def errCount (T : ℝ) : ℝ :=
  0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588

private lemma mainCount_sub_errCount_pos {T : ℝ} (hT : 100 ≤ T) :
    0 < mainCount T - errCount T := by
  have hTpos : 0 < T := by linarith
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h2pi_lt : 2 * Real.pi < 7 := by linarith
  have he_gt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2pi_lt_e2 : 2 * Real.pi < Real.exp 2 := by
    have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) he_gt.le 2]
  have hlog2pi : Real.log (2 * Real.pi) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    exact h2pi_lt_e2
  have he4_lt : Real.exp 4 < 100 := by
    have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc
      (Real.exp 1) ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 4
      _ < 100 := by norm_num
  have hlogT_gt4 : 4 < Real.log T := by
    rw [Real.lt_log_iff_exp_lt hTpos]
    linarith
  have hlog_div : 1 < Real.log (T / (2 * Real.pi)) - 1 := by
    rw [Real.log_div hTpos.ne' (by positivity)]
    linarith
  have hTdiv : T / 7 < T / (2 * Real.pi) :=
    div_lt_div_of_pos_left hTpos (by positivity) h2pi_lt
  have hM : T / 7 < mainCount T := by
    unfold mainCount
    have h1 : T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1) =
        T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) := by ring
    have h2 : T / 7 * 1 < T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1) := by
      nlinarith
    linarith
  have hloglog : Real.log (Real.log T) ≤ Real.log T := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log T by linarith)
    linarith
  have h100_lt_e5 : (100 : ℝ) < Real.exp 5 := by
    have : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h5 : (2.71 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) he_gt.le 5
    norm_num at h5
    linarith
  have hlog100 : Real.log 100 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact h100_lt_e5
  have hlogT_ub : Real.log T ≤ T / 100 + 4 := by
    have hdiv : Real.log (T / 100) ≤ T / 100 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hTpos.ne' (by norm_num)] at hdiv
    linarith
  have hE : errCount T ≤ 0.58 * (T / 100 + 4) + 1.588 := by
    unfold errCount
    linarith
  linarith

private lemma summable_count_of_rosser
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    {T : ℝ} (hT : 100 ≤ T) :
    Summable (countFn T) := by
  by_contra hns
  have hzero : ∑' ρ : ℂ, countFn T ρ = 0 := tsum_eq_zero_of_not_summable hns
  have hb := hros T hT
  rw [hzero, zero_sub, abs_neg] at hb
  have hpos := mainCount_sub_errCount_pos hT
  have hle : mainCount T ≤ |mainCount T| := le_abs_self _
  linarith

private lemma finite_support_count_of_rosser
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    {T : ℝ} (hT : 100 ≤ T) :
    (Function.support (countFn T)).Finite := by
  have hs := summable_count_of_rosser hros hT
  have htend := hs.tendsto_cofinite_zero
  have hev : ∀ᶠ ρ : ℂ in Filter.cofinite, ‖countFn T ρ‖ < 1 :=
    (Metric.tendsto_nhds.mp htend) 1 zero_lt_one |>.mono fun ρ hρ => by
      simpa [Real.dist_eq] using hρ
  have hfin : {ρ : ℂ | ¬ (‖countFn T ρ‖ < 1)}.Finite := Filter.eventually_cofinite.mp hev
  apply hfin.subset
  intro ρ hρ
  simp only [Function.mem_support, ne_eq] at hρ
  show ¬ (‖countFn T ρ‖ < 1)
  push Not
  unfold countFn at hρ ⊢
  split_ifs with hc
  · have hne : (analyticOrderAt riemannZeta ρ).toNat ≠ 0 := by
      intro hz
      exact hρ (by simp [hc, hz])
    have h1 : (1 : ℝ) ≤ ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    rw [Real.norm_of_nonneg (by positivity)]
    exact h1
  · exact (hρ (by simp [hc])).elim

private lemma summable_low_zeroTerm
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    (h z : ℝ) :
    Summable (fun ρ : ℂ => if ρ.im ≤ (3 * 10 ^ 12 : ℝ) then zeroTerm 16 h z ρ else 0) := by
  have hfin := finite_support_count_of_rosser hros (T := 3 * 10 ^ 12) (by norm_num)
  have hsub : (Function.support
      (fun ρ : ℂ => if ρ.im ≤ (3 * 10 ^ 12 : ℝ) then zeroTerm 16 h z ρ else 0)).Finite := by
    apply hfin.subset
    intro ρ hρ
    simp only [Function.mem_support, ne_eq] at hρ ⊢
    unfold zeroTerm at hρ
    unfold countFn
    by_cases hle : ρ.im ≤ (3 * 10 ^ 12 : ℝ)
    · simp only [hle, ↓reduceIte] at hρ
      by_cases hcond : 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im
      · simp only [hcond] at hρ
        have hc : 0 < ρ.im ∧ ρ.im ≤ (3 * 10 ^ 12 : ℝ) := ⟨hcond.2.2, hle⟩
        simp only [hc, and_self, ↓reduceIte]
        intro hz
        exact hρ (by simp [hz])
      · exact (hρ (by simp [hcond])).elim
    · exact (hρ (by simp [hle])).elim
  exact summable_of_ne_finset_zero (s := hsub.toFinset) fun ρ hρ => by
    by_contra hne
    exact hρ (hsub.mem_toFinset.mpr hne)

private lemma mainCount_diff_le {a : ℝ} (ha : 100 ≤ a) :
    mainCount (a + 1) - mainCount a ≤ Real.log (a + 1) / 6 := by
  have ha0 : 0 < a := by linarith
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have h2pi0 : 0 < 2 * Real.pi := by positivity
  have h2pi_gt6 : 6 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hd : ∀ t ∈ Set.uIcc a (a + 1),
      HasDerivAt mainCount (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hdiv0 : t / (2 * Real.pi) ≠ 0 := div_ne_zero ht0.ne' h2pi0.ne'
    have h1 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
      (hasDerivAt_id t).div_const (2 * Real.pi)
    have h2 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi)))
        ((t / (2 * Real.pi))⁻¹ * (1 / (2 * Real.pi))) t :=
      show HasDerivAt (Real.log ∘ fun x : ℝ => x / (2 * Real.pi)) _ t from
        (Real.hasDerivAt_log hdiv0).comp t h1
    have hprod := h1.mul h2
    have hsub := (hprod.sub h1).add (hasDerivAt_const t (7 / 8 : ℝ))
    apply hsub.congr_deriv
    field_simp [ht0.ne', h2pi0.ne']
    ring
  have hcont : ContinuousOn (fun t : ℝ => Real.log (t / (2 * Real.pi)) / (2 * Real.pi))
      (Set.uIcc a (a + 1)) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [← hftc]
  have hm : ∫ t in a..(a + 1), Real.log (t / (2 * Real.pi)) / (2 * Real.pi) ≤
      ∫ _t in a..(a + 1), Real.log (a + 1) / 6 := by
    apply intervalIntegral.integral_mono_on (by linarith) hcont.intervalIntegrable
      intervalIntegrable_const
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlog1 : Real.log (t / (2 * Real.pi)) ≤ Real.log (a + 1) := by
      apply Real.log_le_log (by positivity)
      have h1 : t / (2 * Real.pi) ≤ t := div_le_self ht0.le (by linarith)
      linarith [ht.2]
    have hlog_nn : 0 ≤ Real.log (a + 1) := Real.log_nonneg (by linarith)
    calc
      Real.log (t / (2 * Real.pi)) / (2 * Real.pi)
        ≤ Real.log (a + 1) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hlog1 h2pi0.le
      _ ≤ Real.log (a + 1) / 6 :=
        div_le_div_of_nonneg_left hlog_nn (by norm_num) h2pi_gt6.le
  simpa using hm

private lemma unit_interval_count_le
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    {n : ℕ} (hn : 3 * 10 ^ 12 ≤ n) :
    (∑' ρ : ℂ, if (n : ℝ) < ρ.im ∧ ρ.im ≤ ((n + 1 : ℕ) : ℝ)
        then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) ≤
      60 + 2 * (n : ℝ) / (3 * 10 ^ 12 : ℝ) := by
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by
    have : 100 ≤ n := by omega
    exact_mod_cast this
  have hn1 : (100 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hs1 := summable_count_of_rosser hros hn1
  have hs0 := summable_count_of_rosser hros hn100
  have hdiff_fn : ∀ ρ : ℂ,
      (if (n : ℝ) < ρ.im ∧ ρ.im ≤ ((n + 1 : ℕ) : ℝ)
        then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) =
      countFn ((n + 1 : ℕ) : ℝ) ρ - countFn (n : ℝ) ρ := by
    intro ρ
    unfold countFn
    have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    rw [Nat.cast_add, Nat.cast_one]
    by_cases h1 : (n : ℝ) < ρ.im
    · have hp : 0 < ρ.im := by linarith
      have hnot : ¬ (ρ.im ≤ (n : ℝ)) := not_le.mpr h1
      by_cases h2' : ρ.im ≤ (n : ℝ) + 1
      · simp [h1, h2', hp, hnot]
      · simp [h1, h2', hnot]
    · have hle' : ρ.im ≤ (n : ℝ) := not_lt.mp h1
      have hle2 : ρ.im ≤ (n : ℝ) + 1 := hle'.trans hle
      by_cases hp : 0 < ρ.im
      · simp [h1, hle', hle2, hp]
      · simp [h1, hp]
  simp_rw [hdiff_fn]
  rw [hs1.tsum_sub hs0]
  have hb1 := hros ((n + 1 : ℕ) : ℝ) hn1
  have hb0 := hros (n : ℝ) hn100
  have hu1 : ∑' ρ : ℂ, countFn ((n + 1 : ℕ) : ℝ) ρ ≤
      mainCount ((n + 1 : ℕ) : ℝ) + errCount ((n + 1 : ℕ) : ℝ) := by
    linarith [(abs_lt.mp hb1).2]
  have hl0 : mainCount (n : ℝ) - errCount (n : ℝ) ≤ ∑' ρ : ℂ, countFn (n : ℝ) ρ := by
    linarith [(abs_lt.mp hb0).1]
  have hm_diff : mainCount ((n + 1 : ℕ) : ℝ) - mainCount (n : ℝ) ≤ Real.log ((n : ℝ) + 1) / 6 := by
    simpa [Nat.cast_add, Nat.cast_one] using mainCount_diff_le hn100
  have hlog_mono : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hloglog0 : Real.log (Real.log (n : ℝ)) ≤ Real.log ((n : ℝ) + 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log (n : ℝ) by linarith)
    linarith
  have hloglog1 : Real.log (Real.log ((n : ℝ) + 1)) ≤ Real.log ((n : ℝ) + 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log ((n : ℝ) + 1) by linarith)
    linarith
  have hE0 : errCount (n : ℝ) ≤ 0.58 * Real.log ((n : ℝ) + 1) + 1.588 := by
    unfold errCount
    linarith
  have hE1 : errCount ((n + 1 : ℕ) : ℝ) ≤ 0.58 * Real.log ((n : ℝ) + 1) + 1.588 := by
    unfold errCount
    push_cast
    linarith
  have hT0_lt_e29 : (3 * 10 ^ 12 : ℝ) < Real.exp 29 := by
    have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : Real.exp 29 = (Real.exp 1) ^ 29 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h29 : (2.718 : ℝ) ^ 29 ≤ (Real.exp 1) ^ 29 :=
      pow_le_pow_left₀ (by norm_num) he_gt.le 29
    norm_num at h29
    linarith
  have hlogT0 : Real.log (3 * 10 ^ 12 : ℝ) < 29 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    exact hT0_lt_e29
  have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ 29 + (n : ℝ) / (3 * 10 ^ 12 : ℝ) := by
    have hdiv := Real.log_le_sub_one_of_pos
      (show 0 < ((n : ℝ) + 1) / (3 * 10 ^ 12 : ℝ) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hdiv
    have h1 : ((n : ℝ) + 1) / (3 * 10 ^ 12 : ℝ) - 1 ≤ (n : ℝ) / (3 * 10 ^ 12 : ℝ) := by
      have : (1 : ℝ) / (3 * 10 ^ 12 : ℝ) ≤ 1 := by norm_num
      linarith [show ((n : ℝ) + 1) / (3 * 10 ^ 12 : ℝ) =
        (n : ℝ) / (3 * 10 ^ 12 : ℝ) + 1 / (3 * 10 ^ 12 : ℝ) by ring]
    exact (sub_le_iff_le_add'.mp (hdiv.trans h1)).trans (add_le_add hlogT0.le le_rfl)
  linarith

private lemma zeroTerm_abs_le {h z : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) (hz : 1 ≤ z)
    {ρ : ℂ} (hρ : 0 < ρ.im) :
    |zeroTerm 16 h z ρ| ≤
      2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * z *
        ((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 17 := by
  unfold zeroTerm
  split_ifs with hc
  · have hre0 : 0 < ρ.re := hc.1
    have hre1 : ρ.re < 1 := hc.2.1
    have hz0 : 0 < z := by linarith
    have hre_le : |(((z : ℂ) ^ ρ / ρ) *
        (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re| ≤
        ‖((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖ :=
      Complex.abs_re_le_norm _
    have hz_pow : ‖(z : ℂ) ^ ρ‖ ≤ z := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hz0]
      calc
        z ^ ρ.re ≤ z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz hre1.le
        _ = z := Real.rpow_one z
    have hrho_norm : ρ.im ≤ ‖ρ‖ := by
      have := Complex.abs_im_le_norm ρ
      rwa [abs_of_pos hρ] at this
    have hrho_pos : 0 < ‖ρ‖ := lt_of_lt_of_le hρ hrho_norm
    have hdiv1 : ‖(z : ℂ) ^ ρ / ρ‖ ≤ z / ρ.im := by
      rw [norm_div]
      calc
        ‖(z : ℂ) ^ ρ‖ / ‖ρ‖ ≤ z / ‖ρ‖ := div_le_div_of_nonneg_right hz_pow hrho_pos.le
        _ ≤ z / ρ.im := div_le_div_of_nonneg_left hz0.le hρ hrho_norm
    have hsinh_bd : ‖Complex.sinh ((h : ℂ) * ρ)‖ ≤ (101 / 100 : ℝ) := by
      have h1 := norm_sinh_le_cosh ((h : ℂ) * ρ)
      have hre_eq : ((h : ℂ) * ρ).re = h * ρ.re := by simp
      rw [hre_eq] at h1
      have h2 : Real.cosh (h * ρ.re) ≤ 1 + 2 * (h * ρ.re) ^ 2 :=
        cosh_le_one_add_two_sq (by positivity) (by nlinarith)
      have h3 : (h * ρ.re) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        have hlt : h * ρ.re ≤ 1 / 100 := by nlinarith
        exact pow_le_pow_left₀ (by positivity) hlt 2
      linarith
    have hhrho : h * ρ.im ≤ ‖(h : ℂ) * ρ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
      exact mul_le_mul_of_nonneg_left hrho_norm hh0.le
    have hdiv2 : ‖Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)‖ ≤
        ((101 / 100 : ℝ) / h) / ρ.im := by
      rw [norm_div]
      have hhrho_pos : 0 < ‖(h : ℂ) * ρ‖ := lt_of_lt_of_le (by positivity) hhrho
      calc
        ‖Complex.sinh ((h : ℂ) * ρ)‖ / ‖(h : ℂ) * ρ‖
          ≤ (101 / 100 : ℝ) / ‖(h : ℂ) * ρ‖ :=
            div_le_div_of_nonneg_right hsinh_bd hhrho_pos.le
        _ ≤ (101 / 100 : ℝ) / (h * ρ.im) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hhrho
        _ = ((101 / 100 : ℝ) / h) / ρ.im := by ring
    have hpow16 : ‖(Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖ ≤
        ((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 16 := by
      rw [norm_pow]
      calc
        ‖Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)‖ ^ 16
          ≤ (((101 / 100 : ℝ) / h) / ρ.im) ^ 16 :=
            pow_le_pow_left₀ (norm_nonneg _) hdiv2 16
        _ = ((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 16 := by rw [div_pow]
    have hprod : ‖((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖ ≤
        z * ((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 17 := by
      rw [norm_mul]
      calc
        ‖(z : ℂ) ^ ρ / ρ‖ * ‖(Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖
          ≤ (z / ρ.im) * (((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 16) :=
            mul_le_mul hdiv1 hpow16 (norm_nonneg _) (by positivity)
        _ = z * ((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 17 := by ring
    have hcoeff_nn : 0 ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hcoeff_nn]
    calc
      2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
          |(((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re|
        ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
            (z * ((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 17) :=
          mul_le_mul_of_nonneg_left (hre_le.trans hprod) hcoeff_nn
      _ = 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * z *
            ((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 17 := by ring
  · rw [abs_zero]
    positivity

private lemma high_zero_tail_finset_le
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    {z h : ℝ}
    (hz1 : 1772000 ≤ z) (hz2 : z ≤ 240000000000000000)
    (hh1 : 1 / (801 * Real.sqrt z) ≤ h) (hh2 : h ≤ 1 / (799 * Real.sqrt z))
    (u : Finset ℂ) :
    ∑ ρ ∈ u, (if (3 * 10 ^ 12 : ℝ) < ρ.im then |zeroTerm 16 h z ρ| else 0) ≤
      (1 / 1000 : ℝ) * Real.sqrt z := by
  set T0 : ℕ := 3 * 10 ^ 12
  have hT0r : (T0 : ℝ) = (3 * 10 ^ 12 : ℝ) := by norm_num [T0]
  have hz_pos : 0 < z := by linarith
  have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
  have hsqrt_ge : (1331 : ℝ) ≤ Real.sqrt z := by
    have : (1331 : ℝ) ^ 2 ≤ z := by norm_num; linarith
    exact (Real.le_sqrt (by norm_num) hz_pos.le).mpr this
  have hsqrt_le : Real.sqrt z ≤ 490000000 := by
    have : z ≤ (490000000 : ℝ) ^ 2 := by norm_num; linarith
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, this⟩
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh1
  have hh100 : h ≤ 1 / 100 := by
    calc
      h ≤ 1 / (799 * Real.sqrt z) := hh2
      _ ≤ 1 / (799 * 1331) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ ≤ 1 / 100 := by norm_num
  set u' : Finset ℂ := u.filter (fun ρ => (3 * 10 ^ 12 : ℝ) < ρ.im)
  have hsum_filter :
      ∑ ρ ∈ u, (if (3 * 10 ^ 12 : ℝ) < ρ.im then |zeroTerm 16 h z ρ| else 0) =
      ∑ ρ ∈ u', |zeroTerm 16 h z ρ| := by
    rw [Finset.sum_filter]
  rw [hsum_filter]
  let shell : ℂ → ℕ := fun ρ => Nat.ceil ρ.im - 1 - T0
  set M : ℕ := u'.sup shell + 1
  have hmaps : ∀ ρ ∈ u', shell ρ ∈ Finset.range M := by
    intro ρ hρ
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := shell) hρ)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  set C : ℝ := 2 * z * ((101 / 100 : ℝ) / h) ^ 16
  have hC_nn : 0 ≤ C := by positivity
  have hfiber : ∀ k ∈ Finset.range M,
      ∑ ρ ∈ u'.filter (fun ρ => shell ρ = k), |zeroTerm 16 h z ρ| ≤
        C * (60 + 2 * ((T0 + k : ℕ) : ℝ) / (3 * 10 ^ 12 : ℝ)) / ((T0 + k : ℕ) : ℝ) ^ 17 := by
    intro k _
    set F := u'.filter (fun ρ => shell ρ = k)
    have hmem_int : ∀ ρ ∈ F,
        ((T0 + k : ℕ) : ℝ) < ρ.im ∧ ρ.im ≤ (((T0 + k) + 1 : ℕ) : ℝ) := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      have him : (T0 : ℝ) < ρ.im := by
        rw [hT0r]
        exact (Finset.mem_filter.mp hρ.1).2
      have hceil_gt : T0 < Nat.ceil ρ.im := by
        by_contra hle
        push Not at hle
        have : ρ.im ≤ (T0 : ℝ) := (Nat.le_ceil ρ.im).trans (by exact_mod_cast hle)
        linarith
      have hceil_eq : Nat.ceil ρ.im = T0 + k + 1 := by
        have hk : Nat.ceil ρ.im - 1 - T0 = k := hρ.2
        omega
      have hup : ρ.im ≤ (((T0 + k) + 1 : ℕ) : ℝ) := by
        simpa [hceil_eq] using Nat.le_ceil ρ.im
      have hlo : ((T0 + k : ℕ) : ℝ) < ρ.im := by
        by_contra hle
        push Not at hle
        have : Nat.ceil ρ.im ≤ T0 + k := Nat.ceil_le.mpr hle
        omega
      exact ⟨hlo, hup⟩
    have hsum1 : ∑ ρ ∈ F, |zeroTerm 16 h z ρ| ≤
        ∑ ρ ∈ F, (C / ((T0 + k : ℕ) : ℝ) ^ 17) * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      have hint := hmem_int ρ hρ
      have hT0k_pos : (0 : ℝ) < ((T0 + k : ℕ) : ℝ) := by
        have : 0 < T0 + k := by omega
        exact_mod_cast this
      have him_pos : 0 < ρ.im := lt_trans hT0k_pos hint.1
      have hbd := zeroTerm_abs_le (z := z) hh0 hh100 (by linarith only [hz1]) him_pos
      have hpow_le : ((T0 + k : ℕ) : ℝ) ^ 17 ≤ ρ.im ^ 17 :=
        pow_le_pow_left₀ hT0k_pos.le hint.1.le 17
      calc
        |zeroTerm 16 h z ρ|
          ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * z *
              ((101 / 100 : ℝ) / h) ^ 16 / ρ.im ^ 17 := hbd
        _ ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * z *
              ((101 / 100 : ℝ) / h) ^ 16 / ((T0 + k : ℕ) : ℝ) ^ 17 := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
        _ = (C / ((T0 + k : ℕ) : ℝ) ^ 17) * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
            dsimp [C]; ring
    rw [← Finset.mul_sum] at hsum1
    set ind : ℂ → ℝ := fun ρ =>
      if ((T0 + k : ℕ) : ℝ) < ρ.im ∧ ρ.im ≤ (((T0 + k) + 1 : ℕ) : ℝ)
      then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0
    have hind_sum : Summable ind := by
      have hn100 : (100 : ℝ) ≤ (((T0 + k) + 1 : ℕ) : ℝ) := by
        have : 100 ≤ (T0 + k) + 1 := by omega
        exact_mod_cast this
      have hs := summable_count_of_rosser hros hn100
      apply Summable.of_nonneg_of_le (fun ρ => by dsimp [ind]; split_ifs <;> positivity) _ hs
      intro ρ
      dsimp [ind, countFn]
      split_ifs with h1 h2'
      · exact le_rfl
      · exfalso
        have hpos : (0 : ℝ) < ((T0 + k : ℕ) : ℝ) := by
          have : 0 < T0 + k := by omega
          exact_mod_cast this
        exact h2' ⟨lt_trans hpos h1.1, h1.2⟩
      · positivity
      · exact le_rfl
    have hF_le : ∑ ρ ∈ F, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) ≤ ∑' ρ : ℂ, ind ρ := by
      have heq : ∑ ρ ∈ F, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) = ∑ ρ ∈ F, ind ρ := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        dsimp [ind]
        rw [if_pos (hmem_int ρ hρ)]
      rw [heq]
      exact hind_sum.sum_le_tsum F (fun ρ _ => by dsimp [ind]; split_ifs <;> positivity)
    have hcount_ub := unit_interval_count_le hros (n := T0 + k) (by omega)
    calc
      ∑ ρ ∈ F, |zeroTerm 16 h z ρ|
        ≤ (C / ((T0 + k : ℕ) : ℝ) ^ 17) * ∑ ρ ∈ F, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) :=
          hsum1
      _ ≤ (C / ((T0 + k : ℕ) : ℝ) ^ 17) * (60 + 2 * ((T0 + k : ℕ) : ℝ) / (3 * 10 ^ 12 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hF_le.trans hcount_ub) (by positivity)
      _ = C * (60 + 2 * ((T0 + k : ℕ) : ℝ) / (3 * 10 ^ 12 : ℝ)) / ((T0 + k : ℕ) : ℝ) ^ 17 := by
          ring
  have hsum_shells := Finset.sum_le_sum hfiber
  have hsplit :
      ∑ k ∈ Finset.range M,
        C * (60 + 2 * ((T0 + k : ℕ) : ℝ) / (3 * 10 ^ 12 : ℝ)) / ((T0 + k : ℕ) : ℝ) ^ 17 =
      C * (60 * ∑ k ∈ Finset.range M, (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ 17 +
        (2 / (3 * 10 ^ 12 : ℝ)) * ∑ k ∈ Finset.range M, (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ 16) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hpos : ((T0 + k : ℕ) : ℝ) ≠ 0 := by
      have : 0 < T0 + k := by omega
      exact_mod_cast this.ne'
    field_simp [hpos]
  rw [hsplit] at hsum_shells
  have hs17 := sum_inv_pow_le 16 T0 M (by omega) (by omega)
  have hs16 := sum_inv_pow_le 15 T0 M (by omega) (by omega)
  have hT0m1 : ((T0 - 1 : ℕ) : ℝ) = (2999999999999 : ℝ) := by norm_num [T0]
  have hbracket :
      60 * ∑ k ∈ Finset.range M, (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ 17 +
        (2 / (3 * 10 ^ 12 : ℝ)) * ∑ k ∈ Finset.range M, (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ 16 ≤
      5 / (2999999999999 : ℝ) ^ 16 := by
    have h1 : 60 * ∑ k ∈ Finset.range M, (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ 17 ≤
        60 * (1 / (16 * (2999999999999 : ℝ) ^ 16)) := by
      rw [hT0m1] at hs17
      simpa using mul_le_mul_of_nonneg_left hs17 (by norm_num : (0 : ℝ) ≤ 60)
    have h2' : (2 / (3 * 10 ^ 12 : ℝ)) * ∑ k ∈ Finset.range M, (1 : ℝ) / ((T0 + k : ℕ) : ℝ) ^ 16 ≤
        (2 / (3 * 10 ^ 12 : ℝ)) * (1 / (15 * (2999999999999 : ℝ) ^ 15)) := by
      rw [hT0m1] at hs16
      simpa using mul_le_mul_of_nonneg_left hs16 (by positivity : (0 : ℝ) ≤ 2 / (3 * 10 ^ 12 : ℝ))
    have hnum : 60 * (1 / (16 * (2999999999999 : ℝ) ^ 16)) +
        (2 / (3 * 10 ^ 12 : ℝ)) * (1 / (15 * (2999999999999 : ℝ) ^ 15)) ≤
        5 / (2999999999999 : ℝ) ^ 16 := by norm_num
    linarith
  have h1 : ∑ k ∈ Finset.range M, ∑ ρ ∈ u'.filter (fun ρ => shell ρ = k), |zeroTerm 16 h z ρ| ≤
      C * (5 / (2999999999999 : ℝ) ^ 16) :=
    hsum_shells.trans (mul_le_mul_of_nonneg_left hbracket hC_nn)
  have hinv_h : (101 / 100 : ℝ) / h ≤ (101 / 100 : ℝ) * (801 * Real.sqrt z) := by
    have hle : 1 / h ≤ 801 * Real.sqrt z := by
      rw [div_le_iff₀ hh0]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 801 * Real.sqrt z)).mp hh1
      linarith
    have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 101 / 100)
    linarith [show (101 / 100 : ℝ) / h = (101 / 100 : ℝ) * (1 / h) by ring]
  have hratio : ((101 / 100 : ℝ) / h) / (2999999999999 : ℝ) ≤ 1 / 7 := by
    calc
      ((101 / 100 : ℝ) / h) / (2999999999999 : ℝ)
        ≤ ((101 / 100 : ℝ) * (801 * Real.sqrt z)) / (2999999999999 : ℝ) :=
          div_le_div_of_nonneg_right hinv_h (by norm_num)
      _ ≤ ((101 / 100 : ℝ) * (801 * 490000000)) / (2999999999999 : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          nlinarith
      _ ≤ 1 / 7 := by norm_num
  have hpow_ratio : (((101 / 100 : ℝ) / h) / (2999999999999 : ℝ)) ^ 16 ≤ (1 / 7 : ℝ) ^ 16 :=
    pow_le_pow_left₀ (by positivity) hratio 16
  have hC_rewrite : C * (5 / (2999999999999 : ℝ) ^ 16) =
      10 * z * (((101 / 100 : ℝ) / h) / (2999999999999 : ℝ)) ^ 16 := by
    dsimp [C]
    rw [div_pow]
    ring
  rw [hC_rewrite] at h1
  have hz_eq : z = Real.sqrt z * Real.sqrt z := (Real.mul_self_sqrt hz_pos.le).symm
  calc
    ∑ k ∈ Finset.range M, ∑ ρ ∈ u'.filter (fun ρ => shell ρ = k), |zeroTerm 16 h z ρ|
      ≤ 10 * z * (1 / 7 : ℝ) ^ 16 :=
        h1.trans (mul_le_mul_of_nonneg_left hpow_ratio (by positivity))
    _ = 10 * (Real.sqrt z * Real.sqrt z) * (1 / 7 : ℝ) ^ 16 := by rw [← hz_eq]
    _ = (10 * Real.sqrt z * (1 / 7 : ℝ) ^ 16) * Real.sqrt z := by ring
    _ ≤ (10 * 490000000 * (1 / 7 : ℝ) ^ 16) * Real.sqrt z := by
        apply mul_le_mul_of_nonneg_right _ hsqrt_pos.le
        nlinarith only [hsqrt_le, show (0 : ℝ) ≤ (1 / 7 : ℝ) ^ 16 by positivity]
    _ ≤ (1 / 1000 : ℝ) * Real.sqrt z := by
        apply mul_le_mul_of_nonneg_right _ hsqrt_pos.le
        norm_num

private lemma high_zero_tail_bound
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    {z h : ℝ}
    (hz1 : 1772000 ≤ z) (hz2 : z ≤ 240000000000000000)
    (hh1 : 1 / (801 * Real.sqrt z) ≤ h) (hh2 : h ≤ 1 / (799 * Real.sqrt z)) :
    Summable (fun ρ : ℂ => if (3 * 10 ^ 12 : ℝ) < ρ.im then zeroTerm 16 h z ρ else 0) ∧
    |∑' ρ : ℂ, if (3 * 10 ^ 12 : ℝ) < ρ.im then zeroTerm 16 h z ρ else 0| ≤
      (1 / 1000 : ℝ) * Real.sqrt z := by
  let f : ℂ → ℝ := fun ρ => if (3 * 10 ^ 12 : ℝ) < ρ.im then zeroTerm 16 h z ρ else 0
  let g : ℂ → ℝ := fun ρ => if (3 * 10 ^ 12 : ℝ) < ρ.im then |zeroTerm 16 h z ρ| else 0
  have hg_nn : 0 ≤ g := fun ρ => by dsimp [g]; split_ifs <;> positivity
  have hg_fin : ∀ u : Finset ℂ, ∑ ρ ∈ u, g ρ ≤ (1 / 1000 : ℝ) * Real.sqrt z :=
    high_zero_tail_finset_le hros hz1 hz2 hh1 hh2
  have hg_sum : Summable g := summable_of_sum_le hg_nn hg_fin
  have hf_norm : ∀ ρ : ℂ, ‖f ρ‖ = g ρ := by
    intro ρ
    dsimp [f, g]
    split_ifs <;> simp
  have hf_norm_sum : Summable (fun ρ : ℂ => ‖f ρ‖) := by
    simpa only [hf_norm] using hg_sum
  have hf_sum : Summable f := hf_norm_sum.of_norm
  have htsum_g : ∑' ρ : ℂ, g ρ ≤ (1 / 1000 : ℝ) * Real.sqrt z :=
    Real.tsum_le_of_sum_le hg_nn hg_fin
  have habs : |∑' ρ : ℂ, f ρ| ≤ ∑' ρ : ℂ, g ρ := by
    have h1 := norm_tsum_le_tsum_norm hf_norm_sum
    simpa only [Real.norm_eq_abs, hf_norm] using h1
  exact ⟨hf_sum, habs.trans htsum_g⟩

private lemma full_zero_sum_bound
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    (hlow : ∀ z h : ℝ, 1772000 ≤ z → z ≤ 240000000000000000 →
      1 / (801 * Real.sqrt z) ≤ h → h ≤ 1 / (799 * Real.sqrt z) →
      |∑' ρ : ℂ, if ρ.im ≤ (3 * 10 ^ 12 : ℝ) then zeroTerm 16 h z ρ else 0| ≤
        (97 / 100 : ℝ) * Real.sqrt z)
    {z h : ℝ}
    (hz1 : 1772000 ≤ z) (hz2 : z ≤ 240000000000000000)
    (hh1 : 1 / (801 * Real.sqrt z) ≤ h) (hh2 : h ≤ 1 / (799 * Real.sqrt z)) :
    |∑' ρ : ℂ, zeroTerm 16 h z ρ| ≤ (971 / 1000 : ℝ) * Real.sqrt z := by
  have hlow_sum := summable_low_zeroTerm hros h z
  obtain ⟨hhigh_sum, hhigh_bd⟩ := high_zero_tail_bound hros hz1 hz2 hh1 hh2
  have hlow_bd := hlow z h hz1 hz2 hh1 hh2
  have hsplit_pt : ∀ ρ : ℂ,
      zeroTerm 16 h z ρ =
        (if ρ.im ≤ (3 * 10 ^ 12 : ℝ) then zeroTerm 16 h z ρ else 0) +
        (if (3 * 10 ^ 12 : ℝ) < ρ.im then zeroTerm 16 h z ρ else 0) := by
    intro ρ
    by_cases hle : ρ.im ≤ (3 * 10 ^ 12 : ℝ)
    · simp [hle, not_lt.mpr hle]
    · simp [hle, lt_of_not_ge hle]
  have htsum_eq : ∑' ρ : ℂ, zeroTerm 16 h z ρ =
      (∑' ρ : ℂ, if ρ.im ≤ (3 * 10 ^ 12 : ℝ) then zeroTerm 16 h z ρ else 0) +
      (∑' ρ : ℂ, if (3 * 10 ^ 12 : ℝ) < ρ.im then zeroTerm 16 h z ρ else 0) := by
    rw [← hlow_sum.tsum_add hhigh_sum]
    exact tsum_congr hsplit_pt
  rw [htsum_eq]
  calc
    |(∑' ρ : ℂ, if ρ.im ≤ (3 * 10 ^ 12 : ℝ) then zeroTerm 16 h z ρ else 0) +
      (∑' ρ : ℂ, if (3 * 10 ^ 12 : ℝ) < ρ.im then zeroTerm 16 h z ρ else 0)|
      ≤ |∑' ρ : ℂ, if ρ.im ≤ (3 * 10 ^ 12 : ℝ) then zeroTerm 16 h z ρ else 0| +
        |∑' ρ : ℂ, if (3 * 10 ^ 12 : ℝ) < ρ.im then zeroTerm 16 h z ρ else 0| := abs_add_le _ _
    _ ≤ (97 / 100 : ℝ) * Real.sqrt z + (1 / 1000 : ℝ) * Real.sqrt z := add_le_add hlow_bd hhigh_bd
    _ = (971 / 1000 : ℝ) * Real.sqrt z := by ring

/-- Smoothed von Mangoldt explicit formula for the 16-fold logarithmic average of `Chebyshev.psi`. -/
def H1 : Prop :=
  ∀ z h : ℝ, 1000 ≤ z → 0 < h → h ≤ 1 / 100 →
    |((fun f x => (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp u))^[16] Chebyshev.psi) z -
        z * (Real.sinh h / h) ^ 16 +
      ∑' ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im then
        2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
          (((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re
      else 0| ≤ 3

/-- Rosser (1941, Theorem 19) / Backlund explicit zero-counting bound for `T ≥ 100`. -/
def H2 : Prop :=
  ∀ T : ℝ, 100 ≤ T →
    |(∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)| <
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588

/-- Low-zero oscillatory bound for `0 < ρ.im ≤ 3 * 10^12` on the range needed for `1772201 ≤ t ≤ exp 40`. -/
def H3 : Prop :=
  ∀ z h : ℝ, 1772000 ≤ z → z ≤ 240000000000000000 →
    1 / (801 * Real.sqrt z) ≤ h → h ≤ 1 / (799 * Real.sqrt z) →
    |∑' ρ : ℂ, if ρ.im ≤ (3 * 10 ^ 12 : ℝ) then
      if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im then
        2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
          (((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re
      else 0
    else 0| ≤ (97 / 100 : ℝ) * Real.sqrt z

theorem main : H1 → H2 → H3 → OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1.H1 := by
  intro h1 h2 h3 t ht1 ht2
  have hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T := h2
  have hlow : ∀ z h : ℝ, 1772000 ≤ z → z ≤ 240000000000000000 →
      1 / (801 * Real.sqrt z) ≤ h → h ≤ 1 / (799 * Real.sqrt z) →
      |∑' ρ : ℂ, if ρ.im ≤ (3 * 10 ^ 12 : ℝ) then zeroTerm 16 h z ρ else 0| ≤
        (97 / 100 : ℝ) * Real.sqrt z := h3
  have h1' : ∀ z h : ℝ, 1000 ≤ z → 0 < h → h ≤ 1 / 100 →
      |iterAvg 16 h Chebyshev.psi z - z * (Real.sinh h / h) ^ 16 +
        ∑' ρ : ℂ, zeroTerm 16 h z ρ| ≤ 3 := h1
  have ht_pos : 0 < t := by linarith
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsqrt_ge : (1331 : ℝ) ≤ Real.sqrt t := by
    have : (1331 : ℝ) ^ 2 ≤ t := by norm_num; linarith
    exact (Real.le_sqrt (by norm_num) ht_pos.le).mpr this
  set h : ℝ := 1 / (800 * Real.sqrt t)
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hh_le_small : h ≤ 1 / 1000000 := by
    dsimp [h]
    calc
      1 / (800 * Real.sqrt t) ≤ 1 / (800 * 1331) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ ≤ 1 / 1000000 := by norm_num
  have hh100 : h ≤ 1 / 100 := by linarith
  have h16h_eq : 16 * h = 1 / (50 * Real.sqrt t) := by dsimp [h]; ring
  have h16h_t : 16 * h * t = (1 / 50 : ℝ) * Real.sqrt t := by
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
    rw [h16h_eq]
    calc
      1 / (50 * Real.sqrt t) * t = 1 / (50 * Real.sqrt t) * (Real.sqrt t * Real.sqrt t) := by
        rw [hsq]
      _ = (1 / 50 : ℝ) * Real.sqrt t := by field_simp [hsqrt_pos.ne']
  have h16h_le : 16 * h ≤ 1 / 50000 := by linarith
  have h8h_le : 8 * h ≤ 1 / 100000 := by linarith
  set z_hi : ℝ := t * Real.exp (16 * h)
  set z_lo : ℝ := t * Real.exp (-(16 : ℝ) * h)
  have hexp_hi_ge1 : 1 ≤ Real.exp (16 * h) := Real.one_le_exp (by positivity)
  have hexp_hi_le : Real.exp (16 * h) ≤ 1001 / 1000 := by
    calc
      Real.exp (16 * h) ≤ 1 / (1 - 16 * h) := exp_le_inv_one_sub (by linarith)
      _ ≤ 1 / (1 - 1 / 50000) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ ≤ 1001 / 1000 := by norm_num
  have hexp_lo_ge : 49999 / 50000 ≤ Real.exp (-(16 : ℝ) * h) := by
    have := Real.add_one_le_exp (-(16 : ℝ) * h)
    linarith only [this, h16h_le]
  have hexp_lo_le1 : Real.exp (-(16 : ℝ) * h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hh0])
  have hexp8_hi_le : Real.exp (8 * h) ≤ 10001 / 10000 := by
    calc
      Real.exp (8 * h) ≤ 1 / (1 - 8 * h) := exp_le_inv_one_sub (by linarith only [h8h_le])
      _ ≤ 1 / (1 - 1 / 100000) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [h8h_le])
      _ ≤ 10001 / 10000 := by norm_num
  have hexp8_lo_ge : 9999 / 10000 ≤ Real.exp (-(8 : ℝ) * h) := by
    have := Real.add_one_le_exp (-(8 : ℝ) * h)
    linarith only [this, h8h_le]
  have hsqrt_hi : Real.sqrt z_hi = Real.sqrt t * Real.exp (8 * h) := by
    dsimp [z_hi]
    rw [Real.sqrt_mul ht_pos.le]
    have : Real.exp (16 * h) = (Real.exp (8 * h)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [this, Real.sqrt_sq (Real.exp_pos _).le]
  have hsqrt_lo : Real.sqrt z_lo = Real.sqrt t * Real.exp (-(8 : ℝ) * h) := by
    dsimp [z_lo]
    rw [Real.sqrt_mul ht_pos.le]
    have : Real.exp (-(16 : ℝ) * h) = (Real.exp (-(8 : ℝ) * h)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [this, Real.sqrt_sq (Real.exp_pos _).le]
  have ht2_num : t ≤ 236000000000000000 := ht2.trans exp_40_le
  have hz_hi_lo : 1772000 ≤ z_hi := by
    dsimp [z_hi]
    nlinarith only [ht1, hexp_hi_ge1]
  have hz_hi_hi : z_hi ≤ 240000000000000000 := by
    dsimp [z_hi]
    calc
      t * Real.exp (16 * h) ≤ 236000000000000000 * (1001 / 1000) :=
        mul_le_mul ht2_num hexp_hi_le (Real.exp_pos _).le (by norm_num)
      _ ≤ 240000000000000000 := by norm_num
  have hz_lo_lo : 1772000 ≤ z_lo := by
    dsimp [z_lo]
    calc
      (1772000 : ℝ) ≤ 1772201 * (49999 / 50000) := by norm_num
      _ ≤ t * Real.exp (-(16 : ℝ) * h) :=
        mul_le_mul ht1 hexp_lo_ge (by norm_num) ht_pos.le
  have hz_lo_hi : z_lo ≤ 240000000000000000 := by
    dsimp [z_lo]
    calc
      t * Real.exp (-(16 : ℝ) * h) ≤ t * 1 := mul_le_mul_of_nonneg_left hexp_lo_le1 ht_pos.le
      _ ≤ 240000000000000000 := by linarith only [ht2_num]
  have hh_hi_1 : 1 / (801 * Real.sqrt z_hi) ≤ h := by
    dsimp [h]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [hsqrt_hi]
    have hge1 : 1 ≤ Real.exp (8 * h) := Real.one_le_exp (by positivity)
    nlinarith only [hsqrt_pos, hge1]
  have hh_hi_2 : h ≤ 1 / (799 * Real.sqrt z_hi) := by
    dsimp [h]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [hsqrt_hi]
    nlinarith only [hsqrt_pos, hexp8_hi_le]
  have hh_lo_1 : 1 / (801 * Real.sqrt z_lo) ≤ h := by
    dsimp [h]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [hsqrt_lo]
    nlinarith only [hsqrt_pos, hexp8_lo_ge]
  have hh_lo_2 : h ≤ 1 / (799 * Real.sqrt z_lo) := by
    dsimp [h]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [hsqrt_lo]
    have hle1 : Real.exp (-(8 : ℝ) * h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hh0])
    nlinarith only [hsqrt_pos, hle1]
  have hpsi_mono : MonotoneOn Chebyshev.psi (Set.Ici 0) :=
    Chebyshev.psi_mono.monotoneOn (Set.Ici 0)
  have hsand_hi : Chebyshev.psi t ≤ iterAvg 16 h Chebyshev.psi z_hi := by
    simpa only [z_hi, Nat.cast_ofNat] using self_le_iterAvg 16 hh0 ht_pos.le hpsi_mono
  have hsand_lo : iterAvg 16 h Chebyshev.psi z_lo ≤ Chebyshev.psi t := by
    simpa only [z_lo, Nat.cast_ofNat] using iterAvg_le_self 16 hh0 ht_pos.le hpsi_mono
  have hexp_f_hi := h1' z_hi h (by linarith only [hz_hi_lo]) hh0 hh100
  have hexp_f_lo := h1' z_lo h (by linarith only [hz_lo_lo]) hh0 hh100
  have hzsum_hi := full_zero_sum_bound hros hlow hz_hi_lo hz_hi_hi hh_hi_1 hh_hi_2
  have hzsum_lo := full_zero_sum_bound hros hlow hz_lo_lo hz_lo_hi hh_lo_1 hh_lo_2
  obtain ⟨hsinh_lo, hsinh_hi⟩ := sinh_div_bounds hh0 (by linarith only [hh100])
  have hsinh_pow_lo : 1 ≤ (Real.sinh h / h) ^ 16 := one_le_pow₀ hsinh_lo
  have hsinh_pow_hi : (Real.sinh h / h) ^ 16 ≤ Real.exp (16 * h ^ 2) := by
    have hstep : Real.sinh h / h ≤ Real.exp (h ^ 2) :=
      hsinh_hi.trans (by linarith only [Real.add_one_le_exp (h ^ 2)])
    calc
      (Real.sinh h / h) ^ 16 ≤ (Real.exp (h ^ 2)) ^ 16 :=
        pow_le_pow_left₀ (by linarith only [hsinh_lo]) hstep 16
      _ = Real.exp (16 * h ^ 2) := by rw [← Real.exp_nat_mul]; norm_num
  have hshift_hi : z_hi * (Real.sinh h / h) ^ 16 - t ≤ (21 / 1000 : ℝ) * Real.sqrt t := by
    have hprod : Real.exp (16 * h) * (Real.sinh h / h) ^ 16 ≤ Real.exp (16 * h + 16 * h ^ 2) := by
      calc
        Real.exp (16 * h) * (Real.sinh h / h) ^ 16
          ≤ Real.exp (16 * h) * Real.exp (16 * h ^ 2) :=
            mul_le_mul_of_nonneg_left hsinh_pow_hi (Real.exp_pos _).le
        _ = Real.exp (16 * h + 16 * h ^ 2) := (Real.exp_add _ _).symm
    set u : ℝ := 16 * h + 16 * h ^ 2
    have hu0 : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 / 1000 := by
      dsimp [u]
      nlinarith only [hh0, hh_le_small]
    have hexp_u : Real.exp u - 1 ≤ (101 / 100 : ℝ) * u := by
      have h1'' : Real.exp u ≤ 1 / (1 - u) := exp_le_inv_one_sub (by linarith only [hu_le])
      have h2'' : 1 / (1 - u) - 1 = u / (1 - u) := by
        have hne : 1 - u ≠ 0 := by linarith only [hu_le]
        field_simp [hne]
        ring
      have h3'' : u / (1 - u) ≤ (101 / 100 : ℝ) * u := by
        rw [div_le_iff₀ (by linarith only [hu_le])]
        nlinarith only [hu0, hu_le]
      linarith only [h1'', h2'', h3'']
    have hu_t : u * t ≤ (201 / 10000 : ℝ) * Real.sqrt t := by
      dsimp [u]
      have h1'' : 16 * h ^ 2 * t = h * (16 * h * t) := by ring
      rw [add_mul, h1'', h16h_t]
      nlinarith only [hh_le_small, hsqrt_pos]
    calc
      z_hi * (Real.sinh h / h) ^ 16 - t
        = t * (Real.exp (16 * h) * (Real.sinh h / h) ^ 16 - 1) := by dsimp [z_hi]; ring
      _ ≤ t * (Real.exp u - 1) := mul_le_mul_of_nonneg_left (by linarith only [hprod]) ht_pos.le
      _ ≤ t * ((101 / 100 : ℝ) * u) := mul_le_mul_of_nonneg_left hexp_u ht_pos.le
      _ = (101 / 100 : ℝ) * (u * t) := by ring
      _ ≤ (101 / 100 : ℝ) * ((201 / 10000 : ℝ) * Real.sqrt t) :=
        mul_le_mul_of_nonneg_left hu_t (by norm_num)
      _ ≤ (21 / 1000 : ℝ) * Real.sqrt t := by nlinarith only [hsqrt_pos]
  have hshift_lo : t - z_lo * (Real.sinh h / h) ^ 16 ≤ (21 / 1000 : ℝ) * Real.sqrt t := by
    have h1'' : t * (1 - 16 * h) ≤ z_lo * (Real.sinh h / h) ^ 16 := by
      have he : 1 - 16 * h ≤ Real.exp (-(16 : ℝ) * h) := by
        linarith only [Real.add_one_le_exp (-(16 : ℝ) * h)]
      calc
        t * (1 - 16 * h) ≤ t * Real.exp (-(16 : ℝ) * h) :=
          mul_le_mul_of_nonneg_left he ht_pos.le
        _ = z_lo * 1 := by dsimp [z_lo]; ring
        _ ≤ z_lo * (Real.sinh h / h) ^ 16 :=
          mul_le_mul_of_nonneg_left hsinh_pow_lo (by positivity)
    linarith only [h1'', h16h_t, hsqrt_pos]
  have h3_le : (3 : ℝ) ≤ (3 / 1000 : ℝ) * Real.sqrt t := by linarith only [hsqrt_ge]
  have hsqrt_hi_le : Real.sqrt z_hi ≤ (10001 / 10000 : ℝ) * Real.sqrt t := by
    rw [hsqrt_hi]
    nlinarith only [hsqrt_pos, hexp8_hi_le]
  have hsqrt_lo_le : Real.sqrt z_lo ≤ Real.sqrt t := by
    rw [hsqrt_lo]
    have hle1 : Real.exp (-(8 : ℝ) * h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hh0])
    nlinarith only [hsqrt_pos, hle1]
  rw [abs_le]
  constructor
  · have hstep1 : z_lo * (Real.sinh h / h) ^ 16 - ∑' ρ : ℂ, zeroTerm 16 h z_lo ρ - 3 ≤
        iterAvg 16 h Chebyshev.psi z_lo := by
      linarith only [(abs_le.mp hexp_f_lo).1]
    have hstep2 : ∑' ρ : ℂ, zeroTerm 16 h z_lo ρ ≤ (971 / 1000 : ℝ) * Real.sqrt z_lo :=
      (abs_le.mp hzsum_lo).2
    linarith only [hsand_lo, hstep1, hstep2, hshift_lo, h3_le, hsqrt_lo_le, hsqrt_pos]
  · have hstep1 : iterAvg 16 h Chebyshev.psi z_hi ≤
        z_hi * (Real.sinh h / h) ^ 16 - ∑' ρ : ℂ, zeroTerm 16 h z_hi ρ + 3 := by
      linarith only [(abs_le.mp hexp_f_hi).2]
    have hstep2 : -(∑' ρ : ℂ, zeroTerm 16 h z_hi ρ) ≤ (971 / 1000 : ℝ) * Real.sqrt z_hi := by
      linarith only [(abs_le.mp hzsum_hi).1]
    linarith only [hsand_hi, hstep1, hstep2, hshift_hi, h3_le, hsqrt_hi_le, hsqrt_pos]

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1
