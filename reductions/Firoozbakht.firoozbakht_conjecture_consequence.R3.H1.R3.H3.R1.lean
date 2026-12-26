import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R3
import Mathlib

-- Reduction Firoozbakht.firoozbakht_conjecture_consequence.R3.H1.R3.H3.R1
-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R3.H3`:
for all `t ≥ 1048576`, `t - (1 / 2 : ℝ) * t / (Real.log t) ^ 2 ≤ Chebyshev.psi t`.

We split at `Real.exp 20` and, for `t ≥ Real.exp 20`, prove the stronger explicit bound
`t - 9 * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t` (which implies `(1 / 2) / (Real.log t) ^ 2`
since `9 / Real.log t ≤ 9 / 20 ≤ 1 / 2`) using the 16-fold iterated symmetric logarithmic
moving average `iterAvg 16 h Chebyshev.psi`.

This reduces `R3.H1.R3.H3` unconditionally to four decoupled hypotheses:
- `H1`: finite verified range `1048576 ≤ t ≤ Real.exp 20` for `Chebyshev.theta t`,
- `H2`: Rosser (1941, Theorem 19) / Backlund explicit zero-counting bound for `T ≥ 100`,
- `H3`: smoothed von Mangoldt explicit formula for the 16-fold logarithmic average of `psi`,
- `H4`: explicit zero-location theorem for `riemannZeta` (Platt-Trudgian finite-height RH up to
        `3 * 10^12` with `14 ≤ ρ.im`, and classical zero-free region
        `ρ.re ≤ 1 - 1 / (10 * Real.log ρ.im)` for `3 * 10^12 < ρ.im`).
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R3_H3_R1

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

/- Part 1: Monotonicity and lower smoothing inequality for `iterAvg` -/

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

/- Part 2: Elementary real and complex analytic bounds -/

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

private lemma one_le_sinh_div {h : ℝ} (hh0 : 0 < h) : 1 ≤ Real.sinh h / h := by
  have hint_cosh : ∫ u in (0 : ℝ)..h, Real.cosh u = Real.sinh h := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => Real.hasDerivAt_sinh u) (Real.continuous_cosh.intervalIntegrable 0 h)
    simpa [Real.sinh_zero] using hftc
  have hlow : h ≤ Real.sinh h := by
    rw [← hint_cosh]
    have hm := intervalIntegral.integral_mono_on hh0.le (intervalIntegrable_const (μ := volume))
      (Real.continuous_cosh.intervalIntegrable 0 h) (fun u _ => one_le_cosh u)
    simpa using hm
  exact (one_le_div hh0).mpr hlow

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

private lemma norm_sinh_div_le_exp {h : ℝ} {ρ : ℂ} (hh : 0 < h) (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) :
    ‖Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)‖ ≤ Real.exp h := by
  have hρ0 : ρ ≠ 0 := by
    intro h0
    rw [h0] at hre0
    simp at hre0
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hftc : ∫ u in (-h)..h, Complex.exp ((u : ℂ) * ρ) =
      (Complex.exp ((h : ℂ) * ρ) - Complex.exp (-(h : ℂ) * ρ)) / ρ := by
    have hd : ∀ u ∈ Set.uIcc (-h) h,
        HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * ρ) / ρ) (Complex.exp ((u : ℂ) * ρ)) u := by
      intro u _
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * ρ) (1 * ρ) u := h1.mul_const ρ
      have h3 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * ρ))
          (Complex.exp ((u : ℂ) * ρ) * (1 * ρ)) u := h2.cexp
      have h4 := h3.div_const ρ
      exact h4.congr_deriv (by field_simp [hρ0])
    have hcont : Continuous (fun u : ℝ => Complex.exp ((u : ℂ) * ρ)) := by fun_prop
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (-h) h)
    rw [this, sub_div]
    simp [Complex.ofReal_neg]
  have hrepr : Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ) =
      (1 / ((2 * h : ℝ) : ℂ)) * ∫ u in (-h)..h, Complex.exp ((u : ℂ) * ρ) := by
    rw [hftc, Complex.sinh]
    have hneg : -((h : ℂ) * ρ) = -(h : ℂ) * ρ := by ring
    rw [hneg]
    push_cast
    field_simp [hh0, hρ0]
  rw [hrepr, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbd : ‖∫ u in (-h)..h, Complex.exp ((u : ℂ) * ρ)‖ ≤ (2 * h) * Real.exp h := by
    have hint : ‖∫ u in (-h)..h, Complex.exp ((u : ℂ) * ρ)‖ ≤
        ∫ u in (-h)..h, ‖Complex.exp ((u : ℂ) * ρ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have hle : ∫ u in (-h)..h, ‖Complex.exp ((u : ℂ) * ρ)‖ ≤ ∫ _u in (-h)..h, Real.exp h := by
      have hcont : Continuous (fun u : ℝ => ‖Complex.exp ((u : ℂ) * ρ)‖) := by fun_prop
      apply intervalIntegral.integral_mono_on (by linarith)
        (hcont.intervalIntegrable (-h) h) intervalIntegrable_const
      intro u hu
      rw [Complex.norm_exp]
      have hmul_re : ((u : ℂ) * ρ).re = u * ρ.re := by simp
      rw [hmul_re]
      apply Real.exp_le_exp.mpr
      have hu2 : u ≤ h := hu.2
      nlinarith [hu2, hre0, hre1, hh]
    have hconst : ∫ _u in (-h)..h, Real.exp h = (2 * h) * Real.exp h := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  have h2h : 0 < 2 * h := by positivity
  calc
    (1 / (2 * h)) * ‖∫ u in (-h)..h, Complex.exp ((u : ℂ) * ρ)‖
      ≤ (1 / (2 * h)) * ((2 * h) * Real.exp h) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = Real.exp h := by field_simp [h2h.ne']

private lemma pow_mul_exp_neg_le {k : ℕ} {c w₀ w : ℝ} (hk : 0 < k) (hc : 0 < c) (hw₀ : 0 < w₀)
    (hle : w₀ ≤ w) (hcrit : (k : ℝ) ≤ c * w₀) :
    w ^ k * Real.exp (-c * w) ≤ w₀ ^ k * Real.exp (-c * w₀) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let d : ℝ := c * (w - w₀) / (k : ℝ)
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hc.le (by linarith)) hkR.le
  have hwd : w - w₀ ≤ w₀ * d := by
    dsimp [d]
    have : w₀ * (c * (w - w₀) / (k : ℝ)) = ((c * w₀) / (k : ℝ)) * (w - w₀) := by ring
    rw [this]
    have h1 : 1 ≤ (c * w₀) / (k : ℝ) := (one_le_div hkR).mpr hcrit
    nlinarith
  have hstep : w ≤ w₀ * Real.exp d := by
    have := Real.add_one_le_exp d
    nlinarith
  have hw0 : 0 ≤ w := by linarith
  have hpow : w ^ k ≤ (w₀ * Real.exp d) ^ k := pow_le_pow_left₀ hw0 hstep k
  have hexp_k : (Real.exp d) ^ k = Real.exp (c * (w - w₀)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [d]
    field_simp [hkR.ne']
  have hpow' : w ^ k ≤ w₀ ^ k * Real.exp (c * (w - w₀)) := by
    rw [mul_pow, hexp_k] at hpow
    exact hpow
  calc
    w ^ k * Real.exp (-c * w)
      ≤ (w₀ ^ k * Real.exp (c * (w - w₀))) * Real.exp (-c * w) :=
        mul_le_mul_of_nonneg_right hpow' (Real.exp_pos _).le
    _ = w₀ ^ k * (Real.exp (c * (w - w₀)) * Real.exp (-c * w)) := by ring
    _ = w₀ ^ k * Real.exp (-c * w₀) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma sqrt_eq_mul_exp_neg_half {t : ℝ} (ht : 0 < t) :
    Real.sqrt t = t * Real.exp (-Real.log t / 2) := by
  have h2 : Real.sqrt t = Real.exp (Real.log t / 2) := by
    have hsq : Real.sqrt ((Real.exp (Real.log t / 2)) ^ 2) = Real.exp (Real.log t / 2) :=
      Real.sqrt_sq (Real.exp_pos _).le
    have hpow : (Real.exp (Real.log t / 2)) ^ 2 = t := by
      rw [← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * (Real.log t / 2) = Real.log t := by push_cast; ring
      rw [this, Real.exp_log ht]
    rwa [hpow] at hsq
  calc
    Real.sqrt t = Real.exp (Real.log t / 2) := h2
    _ = Real.exp (Real.log t + -Real.log t / 2) := by congr 1; ring
    _ = Real.exp (Real.log t) * Real.exp (-Real.log t / 2) := Real.exp_add _ _
    _ = t * Real.exp (-Real.log t / 2) := by rw [Real.exp_log ht]

private lemma exp_taylor3_le {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 + t ≤ Real.exp t := fun t _ => by linarith [Real.add_one_le_exp t]
  have h2 : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    intro t ht
    have hmono : MonotoneOn (fun s => Real.exp s - (1 + s + s ^ 2 / 2)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro s hs
        rw [interior_Ici] at hs
        have hd : HasDerivAt (fun u : ℝ => Real.exp u - (1 + u + u ^ 2 / 2))
            (Real.exp s - (1 + s)) s := by
          have ha := Real.hasDerivAt_exp s
          have hb : HasDerivAt (fun u : ℝ => 1 + u + u ^ 2 / 2) (1 + s) s := by
            have hsq := (hasDerivAt_pow 2 s).div_const 2
            have hlin := (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
            exact (hlin.add hsq).congr_deriv (by ring)
          exact ha.sub hb
        rw [hd.deriv]
        linarith [h1 s hs.le]
    have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp at h
    linarith
  have hmono : MonotoneOn (fun s => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro s hs
      rw [interior_Ici] at hs
      have hd : HasDerivAt (fun u : ℝ => Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6))
          (Real.exp s - (1 + s + s ^ 2 / 2)) s := by
        have ha := Real.hasDerivAt_exp s
        have hb : HasDerivAt (fun u : ℝ => 1 + u + u ^ 2 / 2 + u ^ 3 / 6) (1 + s + s ^ 2 / 2) s := by
          have hsq := (hasDerivAt_pow 2 s).div_const 2
          have hcb := (hasDerivAt_pow 3 s).div_const 6
          have hlin := (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
          exact ((hlin.add hsq).add hcb).congr_deriv (by ring)
        exact ha.sub hb
      rw [hd.deriv]
      linarith [h2 s hs.le]
  have h := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp at h
  linarith

private lemma sum_j_add_one_div_pow16_le (M : ℕ) :
    ∑ j ∈ Finset.range M, ((j : ℝ) + 1) / ((2 : ℝ) ^ 16) ^ j ≤ 1001 / 1000 := by
  have hterm : ∀ j ∈ Finset.range M,
      ((j : ℝ) + 1) / ((2 : ℝ) ^ 16) ^ j ≤ ((1 : ℝ) / (2 : ℝ) ^ 15) ^ j := by
    intro j _
    have hlt : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have hltR : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast hlt
    rw [one_div, inv_pow, ← one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : ((2 : ℝ) ^ 16) ^ j = (2 : ℝ) ^ j * ((2 : ℝ) ^ 15) ^ j := by
      rw [← mul_pow]
      congr 1
      norm_num
    rw [hpow]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ 15 by positivity) j]
  have h1 : ∑ j ∈ Finset.range M, ((j : ℝ) + 1) / ((2 : ℝ) ^ 16) ^ j ≤
      ∑ j ∈ Finset.range M, ((1 : ℝ) / (2 : ℝ) ^ 15) ^ j :=
    Finset.sum_le_sum hterm
  have hr : (1 : ℝ) / (2 : ℝ) ^ 15 ≠ 1 := by norm_num
  have hgeom := geom_sum_eq hr M
  have h2 : ∑ j ∈ Finset.range M, ((1 : ℝ) / (2 : ℝ) ^ 15) ^ j ≤
      1 / (1 - (1 : ℝ) / (2 : ℝ) ^ 15) := by
    rw [hgeom]
    have heq : (((1 : ℝ) / (2 : ℝ) ^ 15) ^ M - 1) / ((1 : ℝ) / (2 : ℝ) ^ 15 - 1) =
        (1 - ((1 : ℝ) / (2 : ℝ) ^ 15) ^ M) / (1 - (1 : ℝ) / (2 : ℝ) ^ 15) := by
      have hne1 : (1 : ℝ) / (2 : ℝ) ^ 15 - 1 ≠ 0 := by norm_num
      have hne2 : (1 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ 15 ≠ 0 := by norm_num
      field_simp [hne1, hne2]
      ring
    rw [heq]
    have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / (2 : ℝ) ^ 15) ^ M := by positivity
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  calc
    ∑ j ∈ Finset.range M, ((j : ℝ) + 1) / ((2 : ℝ) ^ 16) ^ j
      ≤ 1 / (1 - (1 : ℝ) / (2 : ℝ) ^ 15) := h1.trans h2
    _ ≤ 1001 / 1000 := by norm_num

/- Numerical exponential and logarithmic constants -/

private lemma log_two_pi_gt : (1837 / 1000 : ℝ) < Real.log (2 * Real.pi) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsplit : Real.exp (1837 / 1000 : ℝ) = Real.exp 1 * Real.exp (837 / 1000 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hexp_frac : Real.exp (837 / 1000 : ℝ) < 231 / 100 := by
    have hb := Real.exp_bound' (x := (837 / 1000 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  rw [hsplit]
  have hpi := Real.pi_gt_d4
  have hepos : 0 < Real.exp (837 / 1000 : ℝ) := Real.exp_pos _
  nlinarith

private lemma log_100_gt : (4605 / 1000 : ℝ) < Real.log 100 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hsplit : Real.exp (4605 / 1000 : ℝ) = (Real.exp 1) ^ 4 * Real.exp (605 / 1000 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  have h4 : (Real.exp 1) ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
  have hf : Real.exp (605 / 1000 : ℝ) ≤ 18315 / 10000 := by
    have hb := Real.exp_bound' (x := (605 / 1000 : ℝ)) (by norm_num) (by norm_num) (n := 7) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  rw [hsplit]
  have h4' : (Real.exp 1) ^ 4 ≤ 54599 / 1000 := by
    linarith [show (2.7182818286 : ℝ) ^ 4 ≤ 54599 / 1000 by norm_num]
  have hp : 0 ≤ (Real.exp 1) ^ 4 := by positivity
  nlinarith

private lemma log_100_lt : Real.log 100 < (4606 / 1000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsplit : Real.exp (4606 / 1000 : ℝ) = (Real.exp 1) ^ 4 * Real.exp (606 / 1000 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  have h4 : (2.7182818283 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
  have hf : (18325 / 10000 : ℝ) ≤ Real.exp (606 / 1000 : ℝ) := by
    have hq : Real.exp (606 / 1000 : ℝ) = (Real.exp (1515 / 10000 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hq]
    have ht := exp_taylor3_le (x := (1515 / 10000 : ℝ)) (by norm_num)
    have ht' : (11635 / 10000 : ℝ) ≤ Real.exp (1515 / 10000 : ℝ) := by
      linarith [show (11635 / 10000 : ℝ) ≤ 1 + (1515 / 10000 : ℝ) + (1515 / 10000 : ℝ) ^ 2 / 2 +
        (1515 / 10000 : ℝ) ^ 3 / 6 by norm_num]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11635 / 10000) ht' 4
    linarith [show (18325 / 10000 : ℝ) ≤ (11635 / 10000 : ℝ) ^ 4 by norm_num]
  rw [hsplit]
  have h4' : (54598 / 1000 : ℝ) ≤ (Real.exp 1) ^ 4 := by
    linarith [show (54598 / 1000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 by norm_num]
  nlinarith

private lemma log_H_bounds :
    (287 / 10 : ℝ) ≤ Real.log (3 * 10 ^ 12) ∧ Real.log (3 * 10 ^ 12) ≤ (288 / 10 : ℝ) := by
  constructor
  · rw [Real.le_log_iff_exp_le (by positivity)]
    have hsplit : Real.exp (287 / 10 : ℝ) = (Real.exp 1) ^ 28 * Real.exp (7 / 10 : ℝ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have h28 : (Real.exp 1) ^ 28 ≤ (2.7182818286 : ℝ) ^ 28 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 28
    have hf : Real.exp (7 / 10 : ℝ) ≤ 2015 / 1000 := by
      have hb := Real.exp_bound' (x := (7 / 10 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at hb
      linarith
    have h28' : (Real.exp 1) ^ 28 ≤ 1446300000000 := by
      linarith [show (2.7182818286 : ℝ) ^ 28 ≤ 1446300000000 by norm_num]
    nlinarith [pow_nonneg (Real.exp_pos 1).le 28]
  · rw [Real.log_le_iff_le_exp (by positivity)]
    have hsplit : Real.exp (288 / 10 : ℝ) = (Real.exp 1) ^ 28 * Real.exp (8 / 10 : ℝ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have h28 : (2.7182818283 : ℝ) ^ 28 ≤ (Real.exp 1) ^ 28 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 28
    have hf : (222 / 100 : ℝ) ≤ Real.exp (8 / 10 : ℝ) := by
      have hsq : Real.exp (8 / 10 : ℝ) = (Real.exp (4 / 10 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [hsq]
      have ht := exp_taylor3_le (x := (4 / 10 : ℝ)) (by norm_num)
      have ht' : (14906 / 10000 : ℝ) ≤ Real.exp (4 / 10 : ℝ) := by
        linarith [show (14906 / 10000 : ℝ) ≤ 1 + (4 / 10 : ℝ) + (4 / 10 : ℝ) ^ 2 / 2 + (4 / 10 : ℝ) ^ 3 / 6 by norm_num]
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 14906 / 10000) ht' 2
      linarith [show (222 / 100 : ℝ) ≤ (14906 / 10000 : ℝ) ^ 2 by norm_num]
    have h28' : (1446200000000 : ℝ) ≤ (Real.exp 1) ^ 28 := by
      linarith [show (1446200000000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 28 by norm_num]
    nlinarith

private lemma log_4H_le : Real.log (4 * (3 * 10 ^ 12)) ≤ 302 / 10 := by
  rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_two_lt_d9, log_H_bounds.2]

private lemma exp_20_gt : (485000000 : ℝ) ≤ Real.exp 20 := by
  rw [show Real.exp 20 = (Real.exp 1) ^ 20 by rw [← Real.exp_nat_mul]; norm_num]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 20
  linarith [show (485000000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 20 by norm_num]

private lemma exp_10_gt : (22026 : ℝ) ≤ Real.exp 10 := by
  rw [show Real.exp 10 = (Real.exp 1) ^ 10 by rw [← Real.exp_nat_mul]; norm_num]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 10
  linarith [show (22026 : ℝ) ≤ (2.7182818283 : ℝ) ^ 10 by norm_num]

private lemma exp_105_gt : (36300 : ℝ) ≤ Real.exp (21 / 2) := by
  have hsplit : Real.exp (21 / 2 : ℝ) = Real.exp 10 * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  have hf : (16481 / 10000 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have hsq : Real.exp (1 / 2 : ℝ) = (Real.exp (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hsq]
    have ht := exp_taylor3_le (x := (1 / 4 : ℝ)) (by norm_num)
    have ht' : (12838 / 10000 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
      linarith [show (12838 / 10000 : ℝ) ≤ 1 + (1 / 4 : ℝ) + (1 / 4 : ℝ) ^ 2 / 2 + (1 / 4 : ℝ) ^ 3 / 6 by norm_num]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12838 / 10000) ht' 2
    linarith [show (16481 / 10000 : ℝ) ≤ (12838 / 10000 : ℝ) ^ 2 by norm_num]
  nlinarith [exp_10_gt]

private lemma exp_15_gt : (3269000 : ℝ) ≤ Real.exp 15 := by
  rw [show Real.exp 15 = (Real.exp 1) ^ 15 by rw [← Real.exp_nat_mul]; norm_num]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 15
  linarith [show (3269000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 15 by norm_num]

private lemma exp_1176_gt : (127802 : ℝ) ≤ Real.exp (1176 / 100 : ℝ) := by
  have hsplit : Real.exp (1176 / 100 : ℝ) = (Real.exp 1) ^ 11 * Real.exp (76 / 100 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  have h11 : (2.7182818283 : ℝ) ^ 11 ≤ (Real.exp 1) ^ 11 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 11
  have hf : (2137 / 1000 : ℝ) ≤ Real.exp (76 / 100 : ℝ) := by
    have hq : Real.exp (76 / 100 : ℝ) = (Real.exp (19 / 100 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hq]
    have ht := exp_taylor3_le (x := (19 / 100 : ℝ)) (by norm_num)
    have ht' : (12091 / 10000 : ℝ) ≤ Real.exp (19 / 100 : ℝ) := by
      linarith [show (12091 / 10000 : ℝ) ≤ 1 + (19 / 100 : ℝ) + (19 / 100 : ℝ) ^ 2 / 2 + (19 / 100 : ℝ) ^ 3 / 6 by norm_num]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12091 / 10000) ht' 4
    linarith [show (2137 / 1000 : ℝ) ≤ (12091 / 10000 : ℝ) ^ 4 by norm_num]
  have h11' : (59874 : ℝ) ≤ (Real.exp 1) ^ 11 := by
    linarith [show (59874 : ℝ) ≤ (2.7182818283 : ℝ) ^ 11 by norm_num]
  nlinarith

private lemma exp_116_lt : Real.exp (116 / 10 : ℝ) ≤ 110400 := by
  have hsplit : Real.exp (116 / 10 : ℝ) = (Real.exp 1) ^ 11 * Real.exp (6 / 10 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  have h11 : (Real.exp 1) ^ 11 ≤ (2.7182818286 : ℝ) ^ 11 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 11
  have hf : Real.exp (6 / 10 : ℝ) ≤ 1823 / 1000 := by
    have hb := Real.exp_bound' (x := (6 / 10 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have h11' : (Real.exp 1) ^ 11 ≤ 59875 := by
    linarith [show (2.7182818286 : ℝ) ^ 11 ≤ 59875 by norm_num]
  nlinarith [pow_nonneg (Real.exp_pos 1).le 11]

private lemma exp_1283_gt : (372600 : ℝ) ≤ Real.exp (1283 / 100 : ℝ) := by
  have hsplit : Real.exp (1283 / 100 : ℝ) = (Real.exp 1) ^ 12 * Real.exp (83 / 100 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  have h12 : (2.7182818283 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 12
  have hf : (2292 / 1000 : ℝ) ≤ Real.exp (83 / 100 : ℝ) := by
    have hq : Real.exp (83 / 100 : ℝ) = (Real.exp (2075 / 10000 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hq]
    have ht := exp_taylor3_le (x := (2075 / 10000 : ℝ)) (by norm_num)
    have ht' : (12305 / 10000 : ℝ) ≤ Real.exp (2075 / 10000 : ℝ) := by
      linarith [show (12305 / 10000 : ℝ) ≤ 1 + (2075 / 10000 : ℝ) + (2075 / 10000 : ℝ) ^ 2 / 2 +
        (2075 / 10000 : ℝ) ^ 3 / 6 by norm_num]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12305 / 10000) ht' 4
    linarith [show (2292 / 1000 : ℝ) ≤ (12305 / 10000 : ℝ) ^ 4 by norm_num]
  have h12' : (162754 : ℝ) ≤ (Real.exp 1) ^ 12 := by
    linarith [show (162754 : ℝ) ≤ (2.7182818283 : ℝ) ^ 12 by norm_num]
  nlinarith

private lemma exp_2591_gt : (2.7182818283 : ℝ) ^ 25 * (248 / 100 : ℝ) ≤ Real.exp (25 + 91 / 100 : ℝ) := by
  rw [Real.exp_add]
  have h25 : (2.7182818283 : ℝ) ^ 25 ≤ Real.exp 25 := by
    rw [show Real.exp 25 = (Real.exp 1) ^ 25 by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 25
  have hf : (248 / 100 : ℝ) ≤ Real.exp (91 / 100 : ℝ) := by
    have hsq : Real.exp (91 / 100 : ℝ) = (Real.exp (91 / 400 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hsq]
    have ht := exp_taylor3_le (x := (91 / 400 : ℝ)) (by norm_num)
    have h1 : (12553 / 10000 : ℝ) ≤ Real.exp (91 / 400 : ℝ) := by
      linarith [show (12553 / 10000 : ℝ) ≤ 1 + (91 / 400 : ℝ) + (91 / 400 : ℝ) ^ 2 / 2 + (91 / 400 : ℝ) ^ 3 / 6 by norm_num]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12553 / 10000) h1 4
    linarith [show (248 / 100 : ℝ) ≤ (12553 / 10000 : ℝ) ^ 4 by norm_num]
  exact mul_le_mul h25 hf (by norm_num) (Real.exp_pos _).le

private lemma exp_3158_gt : (2.7182818283 : ℝ) ^ 31 * (178 / 100 : ℝ) ≤ Real.exp (31 + 58 / 100 : ℝ) := by
  rw [Real.exp_add]
  have h31 : (2.7182818283 : ℝ) ^ 31 ≤ Real.exp 31 := by
    rw [show Real.exp 31 = (Real.exp 1) ^ 31 by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 31
  have hf : (178 / 100 : ℝ) ≤ Real.exp (58 / 100 : ℝ) := by
    have ht := exp_taylor3_le (x := (58 / 100 : ℝ)) (by norm_num)
    linarith [show (178 / 100 : ℝ) ≤ 1 + (58 / 100 : ℝ) + (58 / 100 : ℝ) ^ 2 / 2 + (58 / 100 : ℝ) ^ 3 / 6 by norm_num]
  exact mul_le_mul h31 hf (by norm_num) (Real.exp_pos _).le

private lemma log_10_le : Real.log 10 ≤ 231 / 100 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hsplit : Real.exp (231 / 100 : ℝ) = (Real.exp 1) ^ 2 * Real.exp (31 / 100 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  have h2 : (2.7182818283 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
  have hf : (136 / 100 : ℝ) ≤ Real.exp (31 / 100 : ℝ) := by
    have ht := exp_taylor3_le (x := (31 / 100 : ℝ)) (by norm_num)
    linarith [show (136 / 100 : ℝ) ≤ 1 + (31 / 100 : ℝ) + (31 / 100 : ℝ) ^ 2 / 2 + (31 / 100 : ℝ) ^ 3 / 6 by norm_num]
  nlinarith

private lemma log_30_le : Real.log 30 ≤ 341 / 100 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hsplit : Real.exp (341 / 100 : ℝ) = (Real.exp 1) ^ 3 * Real.exp (41 / 100 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  have h3 : (2.7182818283 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
  have hf : (1505 / 1000 : ℝ) ≤ Real.exp (41 / 100 : ℝ) := by
    have ht := exp_taylor3_le (x := (41 / 100 : ℝ)) (by norm_num)
    linarith [show (1505 / 1000 : ℝ) ≤ 1 + (41 / 100 : ℝ) + (41 / 100 : ℝ) ^ 2 / 2 + (41 / 100 : ℝ) ^ 3 / 6 by norm_num]
  nlinarith

/- Part 3: Rosser zero-counting consequences, Abel summation, and dyadic tail bound -/

private noncomputable def countFn (T : ℝ) (ρ : ℂ) : ℝ :=
  if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0

private noncomputable def mainCount (T : ℝ) : ℝ :=
  T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8

private noncomputable def errCount (T : ℝ) : ℝ :=
  0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588

private lemma mainCount_sub_errCount_pos {T : ℝ} (hT : 100 ≤ T) :
    0 < mainCount T - errCount T := by
  have hTpos : 0 < T := by linarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have h2pi_lt : 2 * Real.pi < 7 := by linarith
  have hlog2pi : Real.log (2 * Real.pi) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h2 : (2.71 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
    nlinarith
  have hlogT_gt4 : 4 < Real.log T := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 100) hT
    linarith [log_100_gt]
  have hlog_div : 1 < Real.log (T / (2 * Real.pi)) - 1 := by
    rw [Real.log_div hTpos.ne' (by positivity)]
    linarith
  have hTdiv : T / 7 < T / (2 * Real.pi) :=
    div_lt_div_of_pos_left hTpos (by positivity) h2pi_lt
  have hM : T / 7 < mainCount T := by
    unfold mainCount
    have h1 : T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1) =
        T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) := by ring
    have h2 : T / 7 * 1 < T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1) := by nlinarith
    linarith
  have hloglog : Real.log (Real.log T) ≤ Real.log T := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log T by linarith)]
  have hlogT_ub : Real.log T ≤ T / 100 + 4 := by
    have hdiv : Real.log (T / 100) ≤ T / 100 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hTpos.ne' (by norm_num)] at hdiv
    linarith [log_100_lt]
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

private lemma riemannZeta_eq_zero_of_order_pos {ρ : ℂ} (_hre0 : 0 < ρ.re) (hre1 : ρ.re < 1)
    (hord : (analyticOrderAt riemannZeta ρ).toNat ≠ 0) : riemannZeta ρ = 0 := by
  by_contra hne
  have hρ1 : ρ ≠ 1 := by
    intro h1; rw [h1] at hre1; simp at hre1
  have hana : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ1
  have h0 : analyticOrderAt riemannZeta ρ = 0 := hana.analyticOrderAt_eq_zero.mpr hne
  rw [h0] at hord
  simp at hord

private lemma errCount_le_linear {T : ℝ} (hT : 100 ≤ T) :
    errCount T ≤ (24 / 100 : ℝ) * Real.log T + (19 / 10 : ℝ) := by
  have hlogT : (46 / 10 : ℝ) ≤ Real.log T := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 100) hT
    linarith [log_100_gt]
  have hlog46 : Real.log (46 / 10 : ℝ) ≤ 153 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsplit : Real.exp (153 / 100 : ℝ) = Real.exp 1 * Real.exp (53 / 100 : ℝ) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    have ht := exp_taylor3_le (x := (53 / 100 : ℝ)) (by norm_num)
    have ht' : (1695 / 1000 : ℝ) ≤ Real.exp (53 / 100 : ℝ) := by
      linarith [show (1695 / 1000 : ℝ) ≤ 1 + (53 / 100 : ℝ) + (53 / 100 : ℝ) ^ 2 / 2 + (53 / 100 : ℝ) ^ 3 / 6 by norm_num]
    have he := Real.exp_one_gt_d9
    nlinarith
  have hll : Real.log (Real.log T) ≤ 53 / 100 + Real.log T / (46 / 10 : ℝ) := by
    have hdiv := Real.log_le_sub_one_of_pos (show 0 < Real.log T / (46 / 10 : ℝ) by positivity)
    rw [Real.log_div (by linarith) (by norm_num)] at hdiv
    linarith
  unfold errCount
  linarith

private lemma count_le_simple
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    {T : ℝ} (hT : 100 ≤ T) :
    ∑' ρ : ℂ, countFn T ρ ≤ (T / (2 * Real.pi)) * (Real.log T - 255 / 100) := by
  have hTpos : 0 < T := by linarith
  have hpi := Real.pi_pos
  have hpi_lt := Real.pi_lt_d4
  have h1 := (abs_lt.mp (hros T hT)).2
  have hE := errCount_le_linear hT
  have hdiv_log : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
    Real.log_div hTpos.ne' (by positivity)
  have h2pi := log_two_pi_gt
  have hM : mainCount T ≤ (T / (2 * Real.pi)) * (Real.log T - 2837 / 1000) + 7 / 8 := by
    unfold mainCount
    rw [hdiv_log]
    have hmul : (T / (2 * Real.pi)) * (Real.log T - Real.log (2 * Real.pi)) - T / (2 * Real.pi) =
        (T / (2 * Real.pi)) * (Real.log T - Real.log (2 * Real.pi) - 1) := by ring
    rw [hmul]
    have hcoeff : Real.log T - Real.log (2 * Real.pi) - 1 ≤ Real.log T - 2837 / 1000 := by linarith
    have := mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ T / (2 * Real.pi))
    linarith
  have hlogT_le : Real.log T ≤ T / 100 + 361 / 100 := by
    have hd := Real.log_le_sub_one_of_pos (show 0 < T / 100 by positivity)
    rw [Real.log_div hTpos.ne' (by norm_num)] at hd
    linarith [log_100_lt]
  have hrem : (24 / 100 : ℝ) * Real.log T + (19 / 10 : ℝ) + 7 / 8 ≤
      (T / (2 * Real.pi)) * (287 / 1000 : ℝ) := by
    have hTdiv : T / (629 / 100 : ℝ) ≤ T / (2 * Real.pi) :=
      div_le_div_of_nonneg_left hTpos.le (by positivity) (by linarith)
    nlinarith
  have hrew : (T / (2 * Real.pi)) * (Real.log T - 2837 / 1000) + (T / (2 * Real.pi)) * (287 / 1000) =
      (T / (2 * Real.pi)) * (Real.log T - 255 / 100) := by ring
  linarith

private lemma count_100_le
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T) :
    ∑' ρ : ℂ, countFn 100 ρ ≤ 33 := by
  have h1 := count_le_simple hros (T := 100) le_rfl
  have hpi := Real.pi_gt_d4
  have hdiv : (100 : ℝ) / (2 * Real.pi) ≤ 100 / (2 * 3.1415 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hlog := log_100_lt
  have hpos : (0 : ℝ) ≤ Real.log 100 - 255 / 100 := by linarith [log_100_gt]
  calc
    ∑' ρ : ℂ, countFn 100 ρ ≤ (100 / (2 * Real.pi)) * (Real.log 100 - 255 / 100) := h1
    _ ≤ (100 / (2 * 3.1415 : ℝ)) * (4606 / 1000 - 255 / 100) :=
        mul_le_mul hdiv (by linarith) hpos (by norm_num)
    _ ≤ 33 := by norm_num

private lemma dyadic_count_le
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    {T : ℝ} (hT : 100 ≤ T) :
    ∑' ρ : ℂ, (if T < ρ.im ∧ ρ.im ≤ 2 * T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) ≤
      (T / (2 * Real.pi)) * Real.log T := by
  have hTpos : 0 < T := by linarith
  have h2T : 100 ≤ 2 * T := by linarith
  have hs1 := summable_count_of_rosser hros hT
  have hs2 := summable_count_of_rosser hros h2T
  have hdiff_eq :
      (fun ρ : ℂ => if T < ρ.im ∧ ρ.im ≤ 2 * T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) =
      fun ρ : ℂ => countFn (2 * T) ρ - countFn T ρ := by
    funext ρ
    unfold countFn
    by_cases h1 : 0 < ρ.im
    · by_cases h2 : ρ.im ≤ T
      · have h3 : ρ.im ≤ 2 * T := by linarith
        simp [h1, h2, h3, not_lt.mpr h2]
      · push Not at h2
        by_cases h3 : ρ.im ≤ 2 * T
        · simp [h1, h2, h3, not_le.mpr h2]
        · simp [h1, h2, h3, not_le.mpr h2]
    · have hnt : ¬ (T < ρ.im) := by linarith
      simp [h1, hnt]
  rw [hdiff_eq, hs2.tsum_sub hs1]
  have hb2 := (abs_lt.mp (hros (2 * T) h2T)).2
  have hb1 := (abs_lt.mp (hros T hT)).1
  have hE1 := errCount_le_linear hT
  have hE2 := errCount_le_linear h2T
  have hlog2T : Real.log (2 * T) = Real.log 2 + Real.log T :=
    Real.log_mul (by norm_num) hTpos.ne'
  have hMdiff : mainCount (2 * T) - mainCount T =
      (T / (2 * Real.pi)) * (Real.log T + 2 * Real.log 2 - Real.log (2 * Real.pi) - 1) := by
    unfold mainCount
    have hl1 : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
      Real.log_div hTpos.ne' (by positivity)
    have hl2 : Real.log (2 * T / (2 * Real.pi)) = Real.log 2 + Real.log T - Real.log (2 * Real.pi) := by
      rw [Real.log_div (by positivity) (by positivity), hlog2T]
    rw [hl1, hl2]
    ring
  have hconst_neg : 2 * Real.log 2 - Real.log (2 * Real.pi) - 1 ≤ -(145 / 100 : ℝ) := by
    linarith [Real.log_two_lt_d9, log_two_pi_gt]
  have hM_le : mainCount (2 * T) - mainCount T ≤
      (T / (2 * Real.pi)) * Real.log T - (T / (2 * Real.pi)) * (145 / 100 : ℝ) := by
    rw [hMdiff]
    have hmul := mul_le_mul_of_nonneg_left hconst_neg (by positivity : 0 ≤ T / (2 * Real.pi))
    linarith
  have hlogT_le : Real.log T ≤ T / 100 + 361 / 100 := by
    have hd := Real.log_le_sub_one_of_pos (show 0 < T / 100 by positivity)
    rw [Real.log_div hTpos.ne' (by norm_num)] at hd
    linarith [log_100_lt]
  have hpi_lt := Real.pi_lt_d4
  have hTdiv : T / (629 / 100 : ℝ) ≤ T / (2 * Real.pi) :=
    div_le_div_of_nonneg_left hTpos.le (by positivity) (by linarith)
  have hEsum : errCount (2 * T) + errCount T ≤ (T / (2 * Real.pi)) * (145 / 100 : ℝ) := by
    have h2l := Real.log_two_lt_d9
    rw [hlog2T] at hE2
    nlinarith
  linarith

private lemma abel_inv_sum_le
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    {a b : ℝ} (ha : 100 ≤ a) (hab : a ≤ b) (F : Finset ℂ)
    (hF : ∀ ρ ∈ F, a < ρ.im ∧ ρ.im ≤ b) :
    ∑ ρ ∈ F, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ≤
      (Real.log b - 255 / 100) / (2 * Real.pi) - (∑' ρ : ℂ, countFn a ρ) / a +
        ((Real.log b) ^ 2 - (Real.log a) ^ 2) / (4 * Real.pi) -
        (255 / 100 : ℝ) * (Real.log b - Real.log a) / (2 * Real.pi) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hint_each : ∀ ρ ∈ F,
      IntervalIntegrable (fun t : ℝ => if ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / t ^ 2 else 0)
        volume a b := by
    intro ρ hρ
    obtain ⟨hlo, hhi⟩ := hF ρ hρ
    set m : ℝ := ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
    have hi1 : IntervalIntegrable (fun t : ℝ => if ρ.im ≤ t then m / t ^ 2 else 0) volume a ρ.im := by
      have hae : Set.EqOn (fun t : ℝ => if ρ.im ≤ t then m / t ^ 2 else 0) (fun _ => 0) (Set.Ico a ρ.im) := by
        intro t ht; simp [not_le.mpr ht.2]
      rw [intervalIntegrable_iff_integrableOn_Ico_of_le hlo.le]
      exact (integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun hae.symm measurableSet_Ico
    have hi2 : IntervalIntegrable (fun t : ℝ => if ρ.im ≤ t then m / t ^ 2 else 0) volume ρ.im b := by
      have hcont : ContinuousOn (fun t : ℝ => m / t ^ 2) (Set.uIcc ρ.im b) := by
        intro t ht
        rw [Set.uIcc_of_le hhi] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt
      have hae : Set.EqOn (fun t : ℝ => if ρ.im ≤ t then m / t ^ 2 else 0) (fun t : ℝ => m / t ^ 2) (Set.uIcc ρ.im b) := by
        intro t ht
        rw [Set.uIcc_of_le hhi] at ht
        simp [ht.1]
      exact (hcont.intervalIntegrable).congr (hae.symm.mono Set.uIoc_subset_uIcc)
    exact hi1.trans hi2
  have hterm_eq : ∀ ρ ∈ F,
      ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im =
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / b +
          ∫ t in a..b, (if ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / t ^ 2 else 0) := by
    intro ρ hρ
    obtain ⟨hlo, hhi⟩ := hF ρ hρ
    set m : ℝ := ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
    have hi1 : IntervalIntegrable (fun t : ℝ => if ρ.im ≤ t then m / t ^ 2 else 0) volume a ρ.im := by
      have hae : Set.EqOn (fun t : ℝ => if ρ.im ≤ t then m / t ^ 2 else 0) (fun _ => 0) (Set.Ico a ρ.im) := by
        intro t ht; simp [not_le.mpr ht.2]
      rw [intervalIntegrable_iff_integrableOn_Ico_of_le hlo.le]
      exact (integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun hae.symm measurableSet_Ico
    have hi2 : IntervalIntegrable (fun t : ℝ => if ρ.im ≤ t then m / t ^ 2 else 0) volume ρ.im b := by
      have hcont : ContinuousOn (fun t : ℝ => m / t ^ 2) (Set.uIcc ρ.im b) := by
        intro t ht
        rw [Set.uIcc_of_le hhi] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt
      have hae : Set.EqOn (fun t : ℝ => if ρ.im ≤ t then m / t ^ 2 else 0) (fun t : ℝ => m / t ^ 2) (Set.uIcc ρ.im b) := by
        intro t ht
        rw [Set.uIcc_of_le hhi] at ht
        simp [ht.1]
      exact (hcont.intervalIntegrable).congr (hae.symm.mono Set.uIoc_subset_uIcc)
    have hsplit : ∫ t in a..b, (if ρ.im ≤ t then m / t ^ 2 else 0) =
        (∫ t in a..ρ.im, (if ρ.im ≤ t then m / t ^ 2 else 0)) +
        (∫ t in ρ.im..b, (if ρ.im ≤ t then m / t ^ 2 else 0)) :=
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hleft : ∫ t in a..ρ.im, (if ρ.im ≤ t then m / t ^ 2 else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hlo.le]
      rw [← MeasureTheory.integral_Ico_eq_integral_Ioc]
      have hae : Set.EqOn (fun t : ℝ => if ρ.im ≤ t then m / t ^ 2 else 0) (fun _ => 0) (Set.Ico a ρ.im) := by
        intro t ht; simp [not_le.mpr ht.2]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico hae]
      simp
    have hright : ∫ t in ρ.im..b, (if ρ.im ≤ t then m / t ^ 2 else 0) = m / ρ.im - m / b := by
      have hae : Set.EqOn (fun t : ℝ => if ρ.im ≤ t then m / t ^ 2 else 0) (fun t : ℝ => m / t ^ 2) (Set.uIcc ρ.im b) := by
        intro t ht
        rw [Set.uIcc_of_le hhi] at ht
        simp [ht.1]
      rw [intervalIntegral.integral_congr hae]
      have hd : ∀ t ∈ Set.uIcc ρ.im b, HasDerivAt (fun x : ℝ => -m / x) (m / t ^ 2) t := by
        intro t ht
        rw [Set.uIcc_of_le hhi] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have h1 := (hasDerivAt_inv ht0).const_mul (-m)
        refine h1.congr_deriv ?_
        field_simp [ht0]
      have hcont : ContinuousOn (fun t : ℝ => m / t ^ 2) (Set.uIcc ρ.im b) := by
        intro t ht
        rw [Set.uIcc_of_le hhi] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
      rw [hftc]
      ring
    rw [hsplit, hleft, zero_add, hright]
    ring
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [← intervalIntegral.integral_finsetSum hint_each]
  have hF_count : ∀ t : ℝ, a ≤ t →
      ∑ ρ ∈ F, (if ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) ≤
        (∑' ρ : ℂ, countFn t ρ) - (∑' ρ : ℂ, countFn a ρ) := by
    intro t ht
    have hst := summable_count_of_rosser hros (ha.trans ht)
    have hsa := summable_count_of_rosser hros ha
    rw [← hst.tsum_sub hsa]
    have hnn : ∀ ρ : ℂ, 0 ≤ countFn t ρ - countFn a ρ := by
      intro ρ
      unfold countFn
      by_cases h1 : 0 < ρ.im
      · by_cases h2 : ρ.im ≤ a
        · have h3 : ρ.im ≤ t := h2.trans ht
          simp [h1, h2, h3]
        · by_cases h3 : ρ.im ≤ t
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
      · simp [h1]
    have hle_pt : ∀ ρ ∈ F,
        (if ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) ≤
          countFn t ρ - countFn a ρ := by
      intro ρ hρ
      obtain ⟨hlo, _⟩ := hF ρ hρ
      have hpos : 0 < ρ.im := lt_trans ha0 hlo
      unfold countFn
      by_cases hle : ρ.im ≤ t
      · simp [hpos, hle, not_le.mpr hlo]
      · simp [hpos, hle, not_le.mpr hlo]
    exact (Finset.sum_le_sum hle_pt).trans ((hst.sub hsa).sum_le_tsum F (fun ρ _ => hnn ρ))
  have htop : (∑ ρ ∈ F, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) / b ≤
      ((∑' ρ : ℂ, countFn b ρ) - (∑' ρ : ℂ, countFn a ρ)) / b := by
    have h1 := hF_count b hab
    have heq : ∑ ρ ∈ F, (if ρ.im ≤ b then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) =
        ∑ ρ ∈ F, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [if_pos (hF ρ hρ).2]
    rw [heq] at h1
    exact div_le_div_of_nonneg_right h1 hb0.le
  have htop2 : (∑' ρ : ℂ, countFn b ρ) / b ≤ (Real.log b - 255 / 100) / (2 * Real.pi) := by
    have hcb := count_le_simple hros (ha.trans hab)
    rw [div_le_iff₀ hb0]
    have : (Real.log b - 255 / 100) / (2 * Real.pi) * b =
        (b / (2 * Real.pi)) * (Real.log b - 255 / 100) := by ring
    linarith
  set Na : ℝ := ∑' ρ : ℂ, countFn a ρ
  have hrhs_cont : ContinuousOn (fun t : ℝ => (Real.log t - 255 / 100) / (2 * Real.pi * t) - Na / t ^ 2)
      (Set.uIcc a b) := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hden : 2 * Real.pi * t ≠ 0 := by positivity
    have hsq : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    apply ContinuousAt.continuousWithinAt
    exact (((Real.continuousAt_log ht0).sub continuousAt_const).div
      (continuousAt_const.mul continuousAt_id) hden).sub
      (continuousAt_const.div (continuousAt_id.pow 2) hsq)
  have hint_sum : IntervalIntegrable
      (fun t : ℝ => ∑ ρ ∈ F, if ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / t ^ 2 else 0)
      volume a b := by
    have hgen : ∀ S : Finset ℂ, (∀ ρ ∈ S, IntervalIntegrable
        (fun t : ℝ => if ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / t ^ 2 else 0)
        volume a b) →
        IntervalIntegrable
          (fun t : ℝ => ∑ ρ ∈ S, if ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / t ^ 2 else 0)
          volume a b := by
      intro S
      refine Finset.induction_on S ?_ ?_
      · intro _; simp [intervalIntegrable_const]
      · intro ρ S hρ ih hS
        have h1 := hS ρ (Finset.mem_insert_self ρ S)
        have h2 := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
        simpa [Finset.sum_insert hρ] using h1.add h2
    exact hgen F hint_each
  have hint_le :
      ∫ t in a..b, (∑ ρ ∈ F, if ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / t ^ 2 else 0) ≤
      ∫ t in a..b, ((Real.log t - 255 / 100) / (2 * Real.pi * t) - Na / t ^ 2) := by
    apply intervalIntegral.integral_mono_on hab hint_sum hrhs_cont.intervalIntegrable
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hsum_div :
        (∑ ρ ∈ F, if ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / t ^ 2 else 0) =
        (∑ ρ ∈ F, if ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) / t ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro ρ _
      split_ifs <;> simp
    rw [hsum_div]
    have hc1 := hF_count t ht.1
    have hc2 := count_le_simple hros (ha.trans ht.1)
    have hnum : (∑ ρ ∈ F, if ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) ≤
        (t / (2 * Real.pi)) * (Real.log t - 255 / 100) - Na := by linarith
    calc
      (∑ ρ ∈ F, if ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) / t ^ 2
        ≤ ((t / (2 * Real.pi)) * (Real.log t - 255 / 100) - Na) / t ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (Real.log t - 255 / 100) / (2 * Real.pi * t) - Na / t ^ 2 := by
          field_simp [ht0.ne', hpi0.ne']
  have hint_val :
      ∫ t in a..b, ((Real.log t - 255 / 100) / (2 * Real.pi * t) - Na / t ^ 2) =
      ((Real.log b) ^ 2 / (4 * Real.pi) - (255 / 100 : ℝ) * Real.log b / (2 * Real.pi) + Na / b) -
      ((Real.log a) ^ 2 / (4 * Real.pi) - (255 / 100 : ℝ) * Real.log a / (2 * Real.pi) + Na / a) := by
    have hd : ∀ t ∈ Set.uIcc a b,
        HasDerivAt
          (fun x : ℝ => (Real.log x) ^ 2 / (4 * Real.pi) -
            (255 / 100 : ℝ) * Real.log x / (2 * Real.pi) + Na / x)
          ((Real.log t - 255 / 100) / (2 * Real.pi * t) - Na / t ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hl := Real.hasDerivAt_log ht0
      have h1 := ((hl.pow 2).div_const (4 * Real.pi))
      have h2 := ((hl.const_mul (255 / 100 : ℝ)).div_const (2 * Real.pi))
      have h3 := (hasDerivAt_inv ht0).const_mul Na
      have h3' : HasDerivAt (fun x : ℝ => Na / x) (Na * -(t ^ 2)⁻¹) t := by
        simpa [div_eq_mul_inv] using h3
      refine ((h1.sub h2).add h3').congr_deriv ?_
      field_simp [ht0, hpi0.ne']
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hrhs_cont.intervalIntegrable
  rw [hint_val] at hint_le
  have hsub_div : ((∑' ρ : ℂ, countFn b ρ) - Na) / b = (∑' ρ : ℂ, countFn b ρ) / b - Na / b :=
    sub_div _ _ _
  rw [hsub_div] at htop
  have halg :
      (Real.log b - 255 / 100) / (2 * Real.pi) - Na / b +
        (((Real.log b) ^ 2 / (4 * Real.pi) - (255 / 100 : ℝ) * Real.log b / (2 * Real.pi) + Na / b) -
         ((Real.log a) ^ 2 / (4 * Real.pi) - (255 / 100 : ℝ) * Real.log a / (2 * Real.pi) + Na / a)) =
      (Real.log b - 255 / 100) / (2 * Real.pi) - Na / a +
        ((Real.log b) ^ 2 - (Real.log a) ^ 2) / (4 * Real.pi) -
        (255 / 100 : ℝ) * (Real.log b - Real.log a) / (2 * Real.pi) := by ring
  linarith

private lemma tail_inv17_sum_le
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    {A : ℝ} (hA : 100 ≤ A) (F : Finset ℂ) (hF : ∀ ρ ∈ F, A < ρ.im) :
    ∑ ρ ∈ F, 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17 ≤
      (1 / 3 : ℝ) * Real.log A / A ^ 16 := by
  have hApos : 0 < A := by linarith
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log A := Real.log_le_log (by norm_num) (by linarith)
  let shell : ℂ → ℕ := fun ρ => Nat.log 2 (Nat.ceil (ρ.im / A) - 1)
  set M : ℕ := F.sup shell + 1
  have hmaps : ∀ ρ ∈ F, shell ρ ∈ Finset.range M := fun ρ hρ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := shell) hρ))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ j ∈ Finset.range M,
      ∑ ρ ∈ F.filter (fun ρ => shell ρ = j),
        2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17 ≤
      (Real.log A / (Real.pi * A ^ 16)) * (((j : ℝ) + 1) / ((2 : ℝ) ^ 16) ^ j) := by
    intro j _
    set S := F.filter (fun ρ => shell ρ = j)
    set Tj : ℝ := A * (2 : ℝ) ^ j
    have hTj_ge : 100 ≤ Tj := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      dsimp [Tj]; nlinarith
    have hTj_pos : 0 < Tj := by linarith
    have hmem_int : ∀ ρ ∈ S, Tj < ρ.im ∧ ρ.im ≤ 2 * Tj := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      have hgt : 1 < ρ.im / A := (one_lt_div hApos).mpr (hF ρ hρ.1)
      have hceil_ge2 : 2 ≤ Nat.ceil (ρ.im / A) := by
        have hgt1 : 1 < Nat.ceil (ρ.im / A) := by
          by_contra hle
          push Not at hle
          have : ρ.im / A ≤ 1 := (Nat.le_ceil _).trans (by exact_mod_cast hle)
          linarith
        omega
      set m := Nat.ceil (ρ.im / A)
      have hm1_pos : m - 1 ≠ 0 := by omega
      have hsh : Nat.log 2 (m - 1) = j := hρ.2
      have hpow_le : 2 ^ j ≤ m - 1 := by
        rw [← hsh]
        exact Nat.pow_log_le_self 2 hm1_pos
      have hpow_lt : m - 1 < 2 ^ (j + 1) := by
        rw [← hsh]
        exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m - 1)
      have hceil_lt : ((m - 1 : ℕ) : ℝ) < ρ.im / A := by
        by_contra hle
        push Not at hle
        have : m ≤ m - 1 := Nat.ceil_le.mpr hle
        omega
      have hceil_le : ρ.im / A ≤ (m : ℝ) := Nat.le_ceil _
      have hloR : (2 : ℝ) ^ j < ρ.im / A := lt_of_le_of_lt (by exact_mod_cast hpow_le) hceil_lt
      have hhiR : ρ.im / A ≤ (2 : ℝ) ^ (j + 1) := by
        have hm_le : m ≤ 2 ^ (j + 1) := by omega
        exact hceil_le.trans (by exact_mod_cast hm_le)
      constructor
      · dsimp [Tj]; rw [lt_div_iff₀ hApos] at hloR; linarith
      · rw [div_le_iff₀ hApos] at hhiR
        have : (2 : ℝ) ^ (j + 1) * A = 2 * Tj := by dsimp [Tj]; rw [pow_succ]; ring
        linarith
    have hsum1 : ∑ ρ ∈ S, 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17 ≤
        (2 / Tj ^ 17) * ∑ ρ ∈ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ρ hρ
      have hlo := (hmem_int ρ hρ).1
      have hpow : Tj ^ 17 ≤ ρ.im ^ 17 := pow_le_pow_left₀ hTj_pos.le hlo.le 17
      calc
        2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17
          ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / Tj ^ 17 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = (2 / Tj ^ 17) * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by ring
    set ind : ℂ → ℝ := fun ρ =>
      if Tj < ρ.im ∧ ρ.im ≤ 2 * Tj then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0
    have hind_sum : Summable ind := by
      have hs := summable_count_of_rosser hros (by linarith : 100 ≤ 2 * Tj)
      apply Summable.of_nonneg_of_le (fun ρ => by dsimp [ind]; split_ifs <;> positivity) _ hs
      intro ρ
      dsimp [ind, countFn]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 ⟨lt_trans hTj_pos h1.1, h1.2⟩
      · positivity
      · exact le_rfl
    have hS_le : ∑ ρ ∈ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) ≤ ∑' ρ : ℂ, ind ρ := by
      have heq : ∑ ρ ∈ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) = ∑ ρ ∈ S, ind ρ :=
        Finset.sum_congr rfl fun ρ hρ => by dsimp [ind]; rw [if_pos (hmem_int ρ hρ)]
      rw [heq]
      exact hind_sum.sum_le_tsum S (fun ρ _ => by dsimp [ind]; split_ifs <;> positivity)
    have hdy := dyadic_count_le hros hTj_ge
    have hlogTj : Real.log Tj ≤ ((j : ℝ) + 1) * Real.log A := by
      dsimp [Tj]
      rw [Real.log_mul hApos.ne' (by positivity), Real.log_pow]
      have hlog2 : Real.log 2 ≤ Real.log A := Real.log_le_log (by norm_num) (by linarith)
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hpi0 : 0 < Real.pi := Real.pi_pos
    calc
      ∑ ρ ∈ S, 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17
        ≤ (2 / Tj ^ 17) * ((Tj / (2 * Real.pi)) * Real.log Tj) :=
          hsum1.trans (mul_le_mul_of_nonneg_left (hS_le.trans hdy) (by positivity))
      _ = Real.log Tj / (Real.pi * Tj ^ 16) := by
          field_simp [hTj_pos.ne', hpi0.ne']
      _ ≤ (((j : ℝ) + 1) * Real.log A) / (Real.pi * Tj ^ 16) :=
          div_le_div_of_nonneg_right hlogTj (by positivity)
      _ = (Real.log A / (Real.pi * A ^ 16)) * (((j : ℝ) + 1) / ((2 : ℝ) ^ 16) ^ j) := by
          dsimp [Tj]
          rw [mul_pow, ← pow_mul, mul_comm j 16, pow_mul]
          field_simp [hApos.ne', hpi0.ne']
  have hsum := Finset.sum_le_sum hfiber
  rw [← Finset.mul_sum] at hsum
  have hg := sum_j_add_one_div_pow16_le M
  have hpi := Real.pi_gt_d4
  have hcoef : (1001 / 1000 : ℝ) / Real.pi ≤ 1 / 3 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  calc
    ∑ j ∈ Finset.range M, ∑ ρ ∈ F.filter (fun ρ => shell ρ = j),
        2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17
      ≤ (Real.log A / (Real.pi * A ^ 16)) * (1001 / 1000) :=
        hsum.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    _ = ((1001 / 1000 : ℝ) / Real.pi) * (Real.log A / A ^ 16) := by ring
    _ ≤ (1 / 3 : ℝ) * (Real.log A / A ^ 16) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = (1 / 3 : ℝ) * Real.log A / A ^ 16 := by ring

/- Part 4: Pointwise zeroTerm bounds and summability -/

private lemma zeroTerm_boundA {h z : ℝ} (hh : 0 < h) (hz : 1 ≤ z) (ρ : ℂ) :
    |zeroTerm 16 h z ρ| ≤
      if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im then
        2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (z ^ ρ.re / ρ.im) * Real.exp (16 * h)
      else 0 := by
  unfold zeroTerm
  split_ifs with hcond
  · rcases hcond with ⟨hre0, hre1, him0⟩
    have hz0 : 0 < z := by linarith
    have hnorm_z : ‖(z : ℂ) ^ ρ‖ = z ^ ρ.re := Complex.norm_cpow_eq_rpow_re_of_pos hz0 ρ
    have hnorm_ρ : ρ.im ≤ ‖ρ‖ := by
      have := Complex.abs_im_le_norm ρ
      rwa [abs_of_pos him0] at this
    have hdiv1 : ‖(z : ℂ) ^ ρ / ρ‖ ≤ z ^ ρ.re / ρ.im := by
      rw [norm_div, hnorm_z]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hz0.le _) him0 hnorm_ρ
    have hks := norm_sinh_div_le_exp hh hre0 hre1
    have hpow16 : ‖(Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖ ≤ Real.exp (16 * h) := by
      rw [norm_pow]
      calc
        ‖Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)‖ ^ 16
          ≤ (Real.exp h) ^ 16 := pow_le_pow_left₀ (norm_nonneg _) hks 16
        _ = Real.exp (16 * h) := by rw [← Real.exp_nat_mul]; norm_num
    have hre_le := Complex.abs_re_le_norm (((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16)
    have hprod : ‖((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖ ≤
        (z ^ ρ.re / ρ.im) * Real.exp (16 * h) := by
      rw [norm_mul]
      exact mul_le_mul hdiv1 hpow16 (norm_nonneg _) (by positivity)
    have hc_nn : 0 ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hc_nn]
    calc
      2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
          |(((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re|
        ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ((z ^ ρ.re / ρ.im) * Real.exp (16 * h)) :=
          mul_le_mul_of_nonneg_left (hre_le.trans hprod) hc_nn
      _ = 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (z ^ ρ.re / ρ.im) * Real.exp (16 * h) := by ring
  · rw [abs_zero]

private lemma zeroTerm_boundB {h z : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 50) (hz : 1 ≤ z) (ρ : ℂ) :
    |zeroTerm 16 h z ρ| ≤
      if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im then
        (2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17) *
          z ^ ρ.re * ((1001 / 1000 : ℝ) / h) ^ 16
      else 0 := by
  unfold zeroTerm
  split_ifs with hcond
  · rcases hcond with ⟨hre0, hre1, him0⟩
    have hz0 : 0 < z := by linarith
    have hnorm_z : ‖(z : ℂ) ^ ρ‖ = z ^ ρ.re := Complex.norm_cpow_eq_rpow_re_of_pos hz0 ρ
    have hnorm_ρ : ρ.im ≤ ‖ρ‖ := by
      have := Complex.abs_im_le_norm ρ
      rwa [abs_of_pos him0] at this
    have hdiv1 : ‖(z : ℂ) ^ ρ / ρ‖ ≤ z ^ ρ.re / ρ.im := by
      rw [norm_div, hnorm_z]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hz0.le _) him0 hnorm_ρ
    have hhrho_re0 : 0 ≤ ((h : ℂ) * ρ).re := by simp; nlinarith
    have hhrho_re1 : ((h : ℂ) * ρ).re ≤ h := by simp; nlinarith
    have hcosh : Real.cosh ((h : ℂ) * ρ).re ≤ 1001 / 1000 := by
      have h1 := cosh_le_one_add_two_sq hhrho_re0 (by linarith)
      nlinarith
    have hsinh : ‖Complex.sinh ((h : ℂ) * ρ)‖ ≤ 1001 / 1000 :=
      (norm_sinh_le_cosh _).trans hcosh
    have hhrho_norm : h * ρ.im ≤ ‖(h : ℂ) * ρ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
      exact mul_le_mul_of_nonneg_left hnorm_ρ hh.le
    have hdiv2 : ‖Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)‖ ≤ ((1001 / 1000 : ℝ) / h) / ρ.im := by
      rw [norm_div]
      calc
        ‖Complex.sinh ((h : ℂ) * ρ)‖ / ‖(h : ℂ) * ρ‖
          ≤ (1001 / 1000 : ℝ) / ‖(h : ℂ) * ρ‖ := div_le_div_of_nonneg_right hsinh (norm_nonneg _)
        _ ≤ (1001 / 1000 : ℝ) / (h * ρ.im) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hhrho_norm
        _ = ((1001 / 1000 : ℝ) / h) / ρ.im := by ring
    have hpow16 : ‖(Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖ ≤
        ((1001 / 1000 : ℝ) / h) ^ 16 / ρ.im ^ 16 := by
      rw [norm_pow]
      calc
        ‖Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)‖ ^ 16
          ≤ (((1001 / 1000 : ℝ) / h) / ρ.im) ^ 16 := pow_le_pow_left₀ (norm_nonneg _) hdiv2 16
        _ = ((1001 / 1000 : ℝ) / h) ^ 16 / ρ.im ^ 16 := by rw [div_pow]
    have hre_le := Complex.abs_re_le_norm (((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16)
    have hprod : ‖((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖ ≤
        (z ^ ρ.re / ρ.im ^ 17) * ((1001 / 1000 : ℝ) / h) ^ 16 := by
      rw [norm_mul]
      calc
        ‖(z : ℂ) ^ ρ / ρ‖ * ‖(Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16‖
          ≤ (z ^ ρ.re / ρ.im) * (((1001 / 1000 : ℝ) / h) ^ 16 / ρ.im ^ 16) :=
            mul_le_mul hdiv1 hpow16 (norm_nonneg _) (by positivity)
        _ = (z ^ ρ.re / ρ.im ^ 17) * ((1001 / 1000 : ℝ) / h) ^ 16 := by ring
    have hc_nn : 0 ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hc_nn]
    calc
      2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
          |(((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re|
        ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
            ((z ^ ρ.re / ρ.im ^ 17) * ((1001 / 1000 : ℝ) / h) ^ 16) :=
          mul_le_mul_of_nonneg_left (hre_le.trans hprod) hc_nn
      _ = (2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17) *
            z ^ ρ.re * ((1001 / 1000 : ℝ) / h) ^ 16 := by ring
  · rw [abs_zero]

private lemma tsum_zeroTerm_le_of_finset_bound {h z B : ℝ}
    (hB : ∀ F : Finset ℂ, ∑ ρ ∈ F, |zeroTerm 16 h z ρ| ≤ B) :
    |∑' ρ : ℂ, zeroTerm 16 h z ρ| ≤ B := by
  have hsum_abs : Summable (fun ρ : ℂ => |zeroTerm 16 h z ρ|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) hB
  have hnorm_sum : Summable (fun ρ : ℂ => ‖zeroTerm 16 h z ρ‖) := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  have habs : |∑' ρ : ℂ, zeroTerm 16 h z ρ| ≤ ∑' ρ : ℂ, |zeroTerm 16 h z ρ| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
  exact habs.trans (Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) hB)

/- Part 5: Helper bounds for finite sums of `|zeroTerm 16 h z ρ|` on intervals -/

private lemma finset_rh_small_le
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    (hrh : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ 3 * 10 ^ 12 →
      ρ.re = 1 / 2 ∧ 14 ≤ ρ.im)
    {h z A : ℝ} (hh : 0 < h) (hz : 1 ≤ z) (hA1 : 100 ≤ A) (hA2 : A ≤ 3 * 10 ^ 12)
    (F : Finset ℂ) (hF : ∀ ρ ∈ F, ρ.im ≤ A) :
    ∑ ρ ∈ F, |zeroTerm 16 h z ρ| ≤
      2 * Real.sqrt z * Real.exp (16 * h) *
        (33 * (1 / 14 - 1 / 100 : ℝ) +
          (Real.log A - 255 / 100) / (2 * Real.pi) +
          ((Real.log A) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
          (255 / 100 : ℝ) * (Real.log A - Real.log 100) / (2 * Real.pi)) := by
  set F1 := F.filter (fun ρ => ρ.im ≤ 100)
  set F2 := F.filter (fun ρ => 100 < ρ.im)
  have hsplit : ∑ ρ ∈ F, |zeroTerm 16 h z ρ| =
      (∑ ρ ∈ F1, |zeroTerm 16 h z ρ|) + (∑ ρ ∈ F2, |zeroTerm 16 h z ρ|) := by
    have := (Finset.sum_filter_add_sum_filter_not F (fun ρ => ρ.im ≤ 100) (fun ρ => |zeroTerm 16 h z ρ|)).symm
    simpa only [F1, F2, not_le] using this
  rw [hsplit]
  have hterm_rh : ∀ ρ ∈ F,
      |zeroTerm 16 h z ρ| ≤
        2 * Real.sqrt z * Real.exp (16 * h) *
          (if 0 < ρ.im then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im else 0) := by
    intro ρ hρ
    have hbd := zeroTerm_boundA hh hz ρ
    by_cases hcond : 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im
    · rw [if_pos hcond] at hbd
      rw [if_pos hcond.2.2]
      by_cases hord : (analyticOrderAt riemannZeta ρ).toNat = 0
      · rw [hord] at hbd ⊢; simp at hbd ⊢; exact hbd
      · have hζ := riemannZeta_eq_zero_of_order_pos hcond.1 hcond.2.1 hord
        have hre := (hrh ρ hζ hcond.1 hcond.2.1 hcond.2.2 ((hF ρ hρ).trans hA2)).1
        rw [hre, ← Real.sqrt_eq_rpow] at hbd
        linarith [show 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (Real.sqrt z / ρ.im) * Real.exp (16 * h) =
          2 * Real.sqrt z * Real.exp (16 * h) * (((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im) by ring]
    · rw [if_neg hcond] at hbd
      have hnn : 0 ≤ 2 * Real.sqrt z * Real.exp (16 * h) *
          (if 0 < ρ.im then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im else 0) := by
        split_ifs <;> positivity
      linarith
  have hF1 : ∑ ρ ∈ F1, |zeroTerm 16 h z ρ| ≤
      2 * Real.sqrt z * Real.exp (16 * h) * ((∑' ρ : ℂ, countFn 100 ρ) / 14) := by
    have h1 : ∑ ρ ∈ F1, |zeroTerm 16 h z ρ| ≤
        ∑ ρ ∈ F1, (2 * Real.sqrt z * Real.exp (16 * h) / 14) * countFn 100 ρ := by
      apply Finset.sum_le_sum
      intro ρ hρ
      have hmem := Finset.mem_filter.mp hρ
      have hbd := zeroTerm_boundA hh hz ρ
      by_cases hcond : 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im
      · rw [if_pos hcond] at hbd
        by_cases hord : (analyticOrderAt riemannZeta ρ).toNat = 0
        · rw [hord] at hbd; simp at hbd
          rw [hbd, abs_zero]
          unfold countFn; split_ifs <;> positivity
        · have hζ := riemannZeta_eq_zero_of_order_pos hcond.1 hcond.2.1 hord
          obtain ⟨hre, h14⟩ := hrh ρ hζ hcond.1 hcond.2.1 hcond.2.2 ((hF ρ hmem.1).trans hA2)
          rw [hre, ← Real.sqrt_eq_rpow] at hbd
          have hcf : countFn 100 ρ = ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
            unfold countFn; rw [if_pos ⟨hcond.2.2, hmem.2⟩]
          rw [hcf]
          have hdiv : Real.sqrt z / ρ.im ≤ Real.sqrt z / 14 :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg z) (by norm_num) h14
          have hmul : 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (Real.sqrt z / ρ.im) * Real.exp (16 * h) ≤
              2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (Real.sqrt z / 14) * Real.exp (16 * h) := by
            have : 0 ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hdiv this, Real.exp_pos (16 * h)]
          linarith [show 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (Real.sqrt z / 14) * Real.exp (16 * h) =
            (2 * Real.sqrt z * Real.exp (16 * h) / 14) * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) by ring]
      · rw [if_neg hcond] at hbd
        have hnn : 0 ≤ (2 * Real.sqrt z * Real.exp (16 * h) / 14) * countFn 100 ρ := by
          unfold countFn; split_ifs <;> positivity
        linarith
    rw [← Finset.mul_sum] at h1
    have hs100 := summable_count_of_rosser hros (T := 100) le_rfl
    have hle_tsum : ∑ ρ ∈ F1, countFn 100 ρ ≤ ∑' ρ : ℂ, countFn 100 ρ :=
      hs100.sum_le_tsum F1 (fun ρ _ => by unfold countFn; split_ifs <;> positivity)
    calc
      ∑ ρ ∈ F1, |zeroTerm 16 h z ρ|
        ≤ (2 * Real.sqrt z * Real.exp (16 * h) / 14) * ∑' ρ : ℂ, countFn 100 ρ :=
          h1.trans (mul_le_mul_of_nonneg_left hle_tsum (by positivity))
      _ = 2 * Real.sqrt z * Real.exp (16 * h) * ((∑' ρ : ℂ, countFn 100 ρ) / 14) := by ring
  have hF2_mem : ∀ ρ ∈ F2, 100 < ρ.im ∧ ρ.im ≤ A := fun ρ hρ =>
    ⟨(Finset.mem_filter.mp hρ).2, hF ρ (Finset.mem_filter.mp hρ).1⟩
  have hF2 : ∑ ρ ∈ F2, |zeroTerm 16 h z ρ| ≤
      2 * Real.sqrt z * Real.exp (16 * h) *
        ((Real.log A - 255 / 100) / (2 * Real.pi) - (∑' ρ : ℂ, countFn 100 ρ) / 100 +
          ((Real.log A) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
          (255 / 100 : ℝ) * (Real.log A - Real.log 100) / (2 * Real.pi)) := by
    have h1 : ∑ ρ ∈ F2, |zeroTerm 16 h z ρ| ≤
        ∑ ρ ∈ F2, 2 * Real.sqrt z * Real.exp (16 * h) *
          (((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      have hpos : 0 < ρ.im := by linarith [(hF2_mem ρ hρ).1]
      have := hterm_rh ρ (Finset.mem_filter.mp hρ).1
      rwa [if_pos hpos] at this
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (abel_inv_sum_le hros le_rfl hA1 F2 hF2_mem) (by positivity))
  have hc100 := count_100_le hros
  have hcomb : (∑' ρ : ℂ, countFn 100 ρ) / 14 - (∑' ρ : ℂ, countFn 100 ρ) / 100 ≤
      33 * (1 / 14 - 1 / 100 : ℝ) := by
    have : (∑' ρ : ℂ, countFn 100 ρ) / 14 - (∑' ρ : ℂ, countFn 100 ρ) / 100 =
        (∑' ρ : ℂ, countFn 100 ρ) * (1 / 14 - 1 / 100 : ℝ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hc100 (by norm_num)
  have hfac_nn : 0 ≤ 2 * Real.sqrt z * Real.exp (16 * h) := by positivity
  nlinarith

private lemma finset_rh_H_le
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    (hrh : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ 3 * 10 ^ 12 →
      ρ.re = 1 / 2 ∧ 14 ≤ ρ.im)
    {h z t : ℝ} (hh : 0 < h) (hz : 1 ≤ z) (hzt : z ≤ t)
    (hexp16h : Real.exp (16 * h) ≤ 1001 / 1000)
    (F : Finset ℂ) (hF : ∀ ρ ∈ F, ρ.im ≤ 3 * 10 ^ 12) :
    ∑ ρ ∈ F, |zeroTerm 16 h z ρ| ≤ t * (150 * Real.exp (-Real.log t / 2)) := by
  have ht_pos : 0 < t := by linarith
  have hraw := finset_rh_small_le hros hrh hh hz (A := 3 * 10 ^ 12) (by norm_num) le_rfl F hF
  have hlogH := log_H_bounds
  have hpi := Real.pi_gt_d4
  have h1' : (Real.log (3 * 10 ^ 12) - 255 / 100) / (2 * Real.pi) ≤
      (288 / 10 - 255 / 100 : ℝ) / (2 * 3.1415 : ℝ) := by
    calc
      (Real.log (3 * 10 ^ 12) - 255 / 100) / (2 * Real.pi)
        ≤ (288 / 10 - 255 / 100 : ℝ) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right (by linarith [hlogH.2]) (by positivity)
      _ ≤ (288 / 10 - 255 / 100 : ℝ) / (2 * 3.1415 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h2' : ((Real.log (3 * 10 ^ 12)) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) ≤
      (288 / 10 : ℝ) ^ 2 / (4 * 3.1415 : ℝ) := by
    have hsq : (Real.log (3 * 10 ^ 12)) ^ 2 ≤ (288 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hlogH.2 2
    calc
      ((Real.log (3 * 10 ^ 12)) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi)
        ≤ (288 / 10 : ℝ) ^ 2 / (4 * Real.pi) :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Real.log 100)]) (by positivity)
      _ ≤ (288 / 10 : ℝ) ^ 2 / (4 * 3.1415 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h3' : 0 ≤ (255 / 100 : ℝ) * (Real.log (3 * 10 ^ 12) - Real.log 100) / (2 * Real.pi) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.log_le_log (by norm_num) (by norm_num)))) (by positivity)
  have hbr : 33 * (1 / 14 - 1 / 100 : ℝ) +
      (Real.log (3 * 10 ^ 12) - 255 / 100) / (2 * Real.pi) +
      ((Real.log (3 * 10 ^ 12)) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
      (255 / 100 : ℝ) * (Real.log (3 * 10 ^ 12) - Real.log 100) / (2 * Real.pi) ≤ 74 := by
    have hnum : 33 * (1 / 14 - 1 / 100 : ℝ) + (288 / 10 - 255 / 100 : ℝ) / (2 * 3.1415 : ℝ) +
        (288 / 10 : ℝ) ^ 2 / (4 * 3.1415 : ℝ) ≤ 74 := by norm_num
    linarith
  have hbr_nn : 0 ≤ 33 * (1 / 14 - 1 / 100 : ℝ) +
      (Real.log (3 * 10 ^ 12) - 255 / 100) / (2 * Real.pi) +
      ((Real.log (3 * 10 ^ 12)) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
      (255 / 100 : ℝ) * (Real.log (3 * 10 ^ 12) - Real.log 100) / (2 * Real.pi) := by
    have hnn_sum : 0 ≤ ∑ ρ ∈ F, |zeroTerm 16 h z ρ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_contra hlt
    push Not at hlt
    have hz_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr (by linarith)
    have : 2 * Real.sqrt z * Real.exp (16 * h) * (33 * (1 / 14 - 1 / 100 : ℝ) +
        (Real.log (3 * 10 ^ 12) - 255 / 100) / (2 * Real.pi) +
        ((Real.log (3 * 10 ^ 12)) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
        (255 / 100 : ℝ) * (Real.log (3 * 10 ^ 12) - Real.log 100) / (2 * Real.pi)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hlt
    linarith
  have hsqrt_le : Real.sqrt z ≤ Real.sqrt t := Real.sqrt_le_sqrt hzt
  calc
    ∑ ρ ∈ F, |zeroTerm 16 h z ρ|
      ≤ 2 * Real.sqrt t * (1001 / 1000 : ℝ) * 74 := by
        have hf1 := mul_le_mul hsqrt_le hexp16h (Real.exp_pos _).le (Real.sqrt_nonneg t)
        have hf2 : 2 * Real.sqrt z * Real.exp (16 * h) ≤ 2 * Real.sqrt t * (1001 / 1000 : ℝ) := by linarith
        exact hraw.trans (mul_le_mul hf2 hbr hbr_nn (by positivity))
    _ ≤ t * (150 * Real.exp (-Real.log t / 2)) := by
        rw [sqrt_eq_mul_exp_neg_half ht_pos]
        have : 0 ≤ t * Real.exp (-Real.log t / 2) := by positivity
        nlinarith

private lemma finset_tail_boundB_le
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    {h z A β : ℝ} (hh : 0 < h) (hh1 : h ≤ 1 / 50) (hz : 1 ≤ z) (hA : 100 ≤ A)
    (F : Finset ℂ) (hF : ∀ ρ ∈ F, A < ρ.im)
    (hβ : ∀ ρ ∈ F, 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → (analyticOrderAt riemannZeta ρ).toNat ≠ 0 → ρ.re ≤ β) :
    ∑ ρ ∈ F, |zeroTerm 16 h z ρ| ≤
      z ^ β * ((1 / 3 : ℝ) * Real.log A / A ^ 16) * ((1001 / 1000 : ℝ) / h) ^ 16 := by
  have h1 : ∑ ρ ∈ F, |zeroTerm 16 h z ρ| ≤
      ∑ ρ ∈ F, (2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17) *
        z ^ β * ((1001 / 1000 : ℝ) / h) ^ 16 := by
    apply Finset.sum_le_sum
    intro ρ hρ
    have hbd := zeroTerm_boundB hh hh1 hz ρ
    by_cases hcond : 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im
    · rw [if_pos hcond] at hbd
      by_cases hord : (analyticOrderAt riemannZeta ρ).toNat = 0
      · rw [hord] at hbd ⊢; simp at hbd ⊢; exact hbd
      · have hle := hβ ρ hρ hcond.1 hcond.2.1 hcond.2.2 hord
        have hzle : z ^ ρ.re ≤ z ^ β := Real.rpow_le_rpow_of_exponent_le hz hle
        have hstep : (2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17) *
            z ^ ρ.re * ((1001 / 1000 : ℝ) / h) ^ 16 ≤
            (2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17) *
            z ^ β * ((1001 / 1000 : ℝ) / h) ^ 16 := by
          have ha : 0 ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17 := by
            have := hcond.2.2; positivity
          have hb : 0 ≤ ((1001 / 1000 : ℝ) / h) ^ 16 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzle ha) hb
        exact hbd.trans hstep
    · rw [if_neg hcond] at hbd
      have hpos : 0 < ρ.im := lt_of_lt_of_le (by linarith) (hF ρ hρ).le
      have hnn : 0 ≤ (2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17) *
          z ^ β * ((1001 / 1000 : ℝ) / h) ^ 16 := by
        have := Real.rpow_nonneg (show 0 ≤ z by linarith) β
        positivity
      linarith
  have hfac : ∑ ρ ∈ F, (2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17) *
        z ^ β * ((1001 / 1000 : ℝ) / h) ^ 16 =
      (∑ ρ ∈ F, 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ^ 17) *
        (z ^ β * ((1001 / 1000 : ℝ) / h) ^ 16) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ρ _; ring
  rw [hfac] at h1
  have htail := tail_inv17_sum_le hros hA F hF
  have hrhs_nn : 0 ≤ z ^ β * ((1001 / 1000 : ℝ) / h) ^ 16 := by
    have := Real.rpow_nonneg (show 0 ≤ z by linarith) β
    positivity
  calc
    ∑ ρ ∈ F, |zeroTerm 16 h z ρ|
      ≤ ((1 / 3 : ℝ) * Real.log A / A ^ 16) * (z ^ β * ((1001 / 1000 : ℝ) / h) ^ 16) :=
        h1.trans (mul_le_mul_of_nonneg_right htail hrhs_nn)
    _ = z ^ β * ((1 / 3 : ℝ) * Real.log A / A ^ 16) * ((1001 / 1000 : ℝ) / h) ^ 16 := by ring

private lemma finset_mid_boundA_le
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    (hzfr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 3 * 10 ^ 12 < ρ.im →
      ρ.re ≤ 1 - 1 / (10 * Real.log ρ.im))
    {h z T : ℝ} (hh : 0 < h) (hz : 1 ≤ z) (hT : 3 * 10 ^ 12 ≤ T)
    (F : Finset ℂ) (hF : ∀ ρ ∈ F, 3 * 10 ^ 12 < ρ.im ∧ ρ.im ≤ T) :
    ∑ ρ ∈ F, |zeroTerm 16 h z ρ| ≤
      2 * z ^ (1 - 1 / (10 * Real.log T)) * Real.exp (16 * h) *
        (Real.log T / (2 * Real.pi) + (Real.log T) ^ 2 / (4 * Real.pi)) := by
  have hH100 : (100 : ℝ) ≤ 3 * 10 ^ 12 := by norm_num
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have h1 : ∑ ρ ∈ F, |zeroTerm 16 h z ρ| ≤
      ∑ ρ ∈ F, (2 * z ^ (1 - 1 / (10 * Real.log T)) * Real.exp (16 * h)) *
        (((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im) := by
    apply Finset.sum_le_sum
    intro ρ hρ
    have hbd := zeroTerm_boundA hh hz ρ
    obtain ⟨hlo, hhi⟩ := hF ρ hρ
    have hpos : 0 < ρ.im := by linarith
    by_cases hcond : 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im
    · rw [if_pos hcond] at hbd
      by_cases hord : (analyticOrderAt riemannZeta ρ).toNat = 0
      · rw [hord] at hbd ⊢; simp at hbd ⊢; exact hbd
      · have hζ := riemannZeta_eq_zero_of_order_pos hcond.1 hcond.2.1 hord
        have hre1 := hzfr ρ hζ hcond.1 hcond.2.1 hlo
        have hlog_le : Real.log ρ.im ≤ Real.log T := Real.log_le_log hpos hhi
        have hlog_pos : 0 < Real.log ρ.im := Real.log_pos (by linarith)
        have hinv : 1 / (10 * Real.log T) ≤ 1 / (10 * Real.log ρ.im) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        have hre2 : ρ.re ≤ 1 - 1 / (10 * Real.log T) := by linarith
        have hzle : z ^ ρ.re ≤ z ^ (1 - 1 / (10 * Real.log T)) :=
          Real.rpow_le_rpow_of_exponent_le hz hre2
        have hstep : 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (z ^ ρ.re / ρ.im) * Real.exp (16 * h) ≤
            (2 * z ^ (1 - 1 / (10 * Real.log T)) * Real.exp (16 * h)) *
              (((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im) := by
          have hd : z ^ ρ.re / ρ.im ≤ z ^ (1 - 1 / (10 * Real.log T)) / ρ.im :=
            div_le_div_of_nonneg_right hzle hpos.le
          have hm : 0 ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by positivity
          have he : 0 ≤ Real.exp (16 * h) := (Real.exp_pos _).le
          calc
            2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (z ^ ρ.re / ρ.im) * Real.exp (16 * h)
              ≤ 2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * (z ^ (1 - 1 / (10 * Real.log T)) / ρ.im) * Real.exp (16 * h) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hm) he
            _ = (2 * z ^ (1 - 1 / (10 * Real.log T)) * Real.exp (16 * h)) *
                  (((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im) := by ring
        exact hbd.trans hstep
    · rw [if_neg hcond] at hbd
      have hnn : 0 ≤ (2 * z ^ (1 - 1 / (10 * Real.log T)) * Real.exp (16 * h)) *
          (((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im) := by
        have := Real.rpow_nonneg (show 0 ≤ z by linarith) (1 - 1 / (10 * Real.log T))
        positivity
      linarith
  rw [← Finset.mul_sum] at h1
  have hab := abel_inv_sum_le hros hH100 hT F hF
  have hNH_nn : 0 ≤ (∑' ρ : ℂ, countFn (3 * 10 ^ 12) ρ) / (3 * 10 ^ 12) :=
    div_nonneg (tsum_nonneg fun ρ => by unfold countFn; split_ifs <;> positivity) (by positivity)
  have hlog_ge : Real.log (3 * 10 ^ 12) ≤ Real.log T := Real.log_le_log (by positivity) hT
  have hab2 : ∑ ρ ∈ F, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im ≤
      Real.log T / (2 * Real.pi) + (Real.log T) ^ 2 / (4 * Real.pi) := by
    have h1' : (Real.log T - 255 / 100) / (2 * Real.pi) ≤ Real.log T / (2 * Real.pi) := by
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2' : ((Real.log T) ^ 2 - (Real.log (3 * 10 ^ 12)) ^ 2) / (4 * Real.pi) ≤
        (Real.log T) ^ 2 / (4 * Real.pi) := by
      apply div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Real.log (3 * 10 ^ 12))]) (by positivity)
    have h3' : 0 ≤ (255 / 100 : ℝ) * (Real.log T - Real.log (3 * 10 ^ 12)) / (2 * Real.pi) := by
      apply div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
    linarith
  have hfac_nn : 0 ≤ 2 * z ^ (1 - 1 / (10 * Real.log T)) * Real.exp (16 * h) := by
    have := Real.rpow_nonneg (show 0 ≤ z by linarith) (1 - 1 / (10 * Real.log T))
    positivity
  exact h1.trans (mul_le_mul_of_nonneg_left hab2 hfac_nn)

private lemma psi_lower_from_zero_bound
    (h1 : ∀ z h : ℝ, 1000 ≤ z → 0 < h → h ≤ 1 / 100 →
      |iterAvg 16 h Chebyshev.psi z - z * (Real.sinh h / h) ^ 16 +
        ∑' ρ : ℂ, zeroTerm 16 h z ρ| ≤ 3)
    {t h : ℝ} (ht : Real.exp 20 ≤ t) (hh0 : 0 < h) (hh1 : h ≤ 1 / 100)
    (hzsum : |∑' ρ : ℂ, zeroTerm 16 h (t * Real.exp (-(16 : ℝ) * h)) ρ| ≤
      t * (9 / (Real.log t) ^ 3 - 16 * h) - 3) :
    t - 9 * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t := by
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 20) ht
  have ht_big : (485000000 : ℝ) ≤ t := exp_20_gt.trans ht
  set z : ℝ := t * Real.exp (-(16 : ℝ) * h)
  have hexp_ge : 1 - 16 * h ≤ Real.exp (-(16 : ℝ) * h) := by
    linarith [Real.add_one_le_exp (-(16 : ℝ) * h)]
  have hz1000 : 1000 ≤ z := by
    dsimp [z]
    nlinarith
  have hsand : iterAvg 16 h Chebyshev.psi z ≤ Chebyshev.psi t := by
    have hm : MonotoneOn Chebyshev.psi (Set.Ici 0) := Chebyshev.psi_mono.monotoneOn (Set.Ici 0)
    simpa only [z, Nat.cast_ofNat] using iterAvg_le_self 16 hh0 ht_pos.le hm
  have hexp_f := (abs_le.mp (h1 z h hz1000 hh0 hh1)).1
  have hsinh_ge : 1 ≤ (Real.sinh h / h) ^ 16 := one_le_pow₀ (one_le_sinh_div hh0)
  have hz_pos : 0 < z := by linarith
  have hmain : t * (1 - 16 * h) ≤ z * (Real.sinh h / h) ^ 16 := by
    calc
      t * (1 - 16 * h) ≤ t * Real.exp (-(16 : ℝ) * h) :=
        mul_le_mul_of_nonneg_left hexp_ge ht_pos.le
      _ = z * 1 := by dsimp [z]; ring
      _ ≤ z * (Real.sinh h / h) ^ 16 := mul_le_mul_of_nonneg_left hsinh_ge hz_pos.le
  have hzs_hi : ∑' ρ : ℂ, zeroTerm 16 h z ρ ≤ t * (9 / (Real.log t) ^ 3 - 16 * h) - 3 :=
    (abs_le.mp hzsum).2
  have halg : t - 9 * t / (Real.log t) ^ 3 = t * (1 - 16 * h) - (t * (9 / (Real.log t) ^ 3 - 16 * h) - 3) - 3 := by
    ring
  linarith

private lemma z_le_t {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    t * Real.exp (-(16 : ℝ) * h) ≤ t := by
  have hle : Real.exp (-(16 : ℝ) * h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith

private lemma three_div_t_le {t : ℝ} (ht : Real.exp 20 ≤ t) :
    3 ≤ (1 / 1000 : ℝ) * t / (Real.log t) ^ 3 := by
  set u := Real.log t
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 20) ht
  have hu : 20 ≤ u := (Real.le_log_iff_exp_le ht_pos).mpr ht
  have hu3 : u ^ 3 * Real.exp (-u) ≤ 20 ^ 3 * Real.exp (-20) := by
    simpa using pow_mul_exp_neg_le (k := 3) (c := 1) (by decide) one_pos (by norm_num) hu (by norm_num)
  have htexp : Real.exp (-u) = 1 / t := by
    rw [Real.exp_neg, Real.exp_log ht_pos, one_div]
  rw [htexp] at hu3
  have hexp20 : Real.exp (-20) ≤ 1 / 485000000 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) exp_20_gt
  have h1 : u ^ 3 / t ≤ 8000 / 485000000 := by
    have : u ^ 3 * (1 / t) = u ^ 3 / t := by ring
    rw [← this]
    calc
      u ^ 3 * (1 / t) ≤ 20 ^ 3 * Real.exp (-20) := hu3
      _ ≤ 20 ^ 3 * (1 / 485000000) := mul_le_mul_of_nonneg_left hexp20 (by positivity)
      _ = 8000 / 485000000 := by norm_num
  have hlog3_pos : 0 < u ^ 3 := by positivity
  rw [le_div_iff₀ hlog3_pos]
  rw [div_le_iff₀ ht_pos] at h1
  nlinarith

/- Part 6: Three regimes for `t ≥ exp 20` -/

private lemma regime_P1_finset
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    (hrh : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ 3 * 10 ^ 12 →
      ρ.re = 1 / 2 ∧ 14 ≤ ρ.im)
    {t : ℝ} (ht : Real.exp 20 ≤ t) (hu30 : Real.log t ≤ 30) (F : Finset ℂ) :
    let u := Real.log t
    let h := 1 / (12 * u ^ 3)
    let A1 := (23 / 20 : ℝ) / h
    ∑ ρ ∈ F, |zeroTerm 16 h (t * Real.exp (-(16 : ℝ) * h)) ρ| ≤
      t * (Real.exp (-u / 2) *
        (2 * (1001 / 1000 : ℝ) *
          (33 * (1 / 14 - 1 / 100 : ℝ) +
            (Real.log A1 - 255 / 100) / (2 * Real.pi) +
            ((Real.log A1) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
            (255 / 100 : ℝ) * (Real.log A1 - Real.log 100) / (2 * Real.pi)) +
          (1 / 3 : ℝ) * Real.log A1 * (1001 / 1150 : ℝ) ^ 16) +
        (1 / 3 : ℝ) * (288 / 10 : ℝ) * ((1001 / 1000 : ℝ) * (12 * 30 ^ 3) / (3 * 10 ^ 12)) ^ 16) := by
  intro u h A1
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 20) ht
  have hu20 : 20 ≤ u := (Real.le_log_iff_exp_le ht_pos).mpr ht
  have hu_pos : 0 < u := by linarith
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ 1 / 96000 := by
    dsimp [h]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : (20 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu20 3
    linarith
  have hh50 : h ≤ 1 / 50 := by linarith
  set z : ℝ := t * Real.exp (-(16 : ℝ) * h)
  have hz_le : z ≤ t := z_le_t ht_pos.le hh0
  have hz1 : 1 ≤ z := by
    have htbig : (485000000 : ℝ) ≤ t := exp_20_gt.trans ht
    have he : 1 - 16 * h ≤ Real.exp (-(16 : ℝ) * h) := by linarith [Real.add_one_le_exp (-(16 : ℝ) * h)]
    dsimp [z]; nlinarith
  have hA1_eq : A1 = (69 / 5 : ℝ) * u ^ 3 := by dsimp [A1, h]; field_simp [hu_pos.ne']; ring
  have hA1_100 : 100 ≤ A1 := by
    rw [hA1_eq]
    have : (20 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu20 3
    linarith
  have hA1_le_H : A1 ≤ 3 * 10 ^ 12 := by
    rw [hA1_eq]
    have : u ^ 3 ≤ (30 : ℝ) ^ 3 := pow_le_pow_left₀ hu_pos.le hu30 3
    linarith
  have hA1_pos : 0 < A1 := by linarith
  have hsqrt_le : Real.sqrt z ≤ Real.sqrt t := Real.sqrt_le_sqrt hz_le
  have hsqrt_eq : Real.sqrt t = t * Real.exp (-u / 2) := sqrt_eq_mul_exp_neg_half ht_pos
  have hexp16h : Real.exp (16 * h) ≤ 1001 / 1000 := by
    have h1' := exp_le_inv_one_sub (x := 16 * h) (by linarith)
    have h2' : 1 / (1 - 16 * h) ≤ 1 / (1 - 16 / 96000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith [h1', h2', show (1 : ℝ) / (1 - 16 / 96000 : ℝ) ≤ 1001 / 1000 by norm_num]
  set Fa := F.filter (fun ρ => ρ.im ≤ A1)
  set Fb := F.filter (fun ρ => A1 < ρ.im ∧ ρ.im ≤ 3 * 10 ^ 12)
  set Fc := F.filter (fun ρ => 3 * 10 ^ 12 < ρ.im)
  have hsplit1 : ∑ ρ ∈ F, |zeroTerm 16 h z ρ| =
      (∑ ρ ∈ Fa, |zeroTerm 16 h z ρ|) + (∑ ρ ∈ F.filter (fun ρ => ¬ ρ.im ≤ A1), |zeroTerm 16 h z ρ|) :=
    (Finset.sum_filter_add_sum_filter_not F _ _).symm
  have hsplit2 : ∑ ρ ∈ F.filter (fun ρ => ¬ ρ.im ≤ A1), |zeroTerm 16 h z ρ| =
      (∑ ρ ∈ Fb, |zeroTerm 16 h z ρ|) + (∑ ρ ∈ Fc, |zeroTerm 16 h z ρ|) := by
    have hsub := (Finset.sum_filter_add_sum_filter_not (F.filter (fun ρ => ¬ ρ.im ≤ A1))
      (fun ρ => ρ.im ≤ 3 * 10 ^ 12) (fun ρ => |zeroTerm 16 h z ρ|)).symm
    rw [hsub]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext ρ; simp [Fb, not_le, and_assoc]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext ρ; simp [Fc, not_le]
      intro _ hgt; linarith
  rw [hsplit1, hsplit2]
  have ha_bd := finset_rh_small_le hros hrh hh0 hz1 hA1_100 hA1_le_H Fa (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
  have ha_bd' : ∑ ρ ∈ Fa, |zeroTerm 16 h z ρ| ≤
      t * Real.exp (-u / 2) * (2 * (1001 / 1000 : ℝ) *
        (33 * (1 / 14 - 1 / 100 : ℝ) +
          (Real.log A1 - 255 / 100) / (2 * Real.pi) +
          ((Real.log A1) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
          (255 / 100 : ℝ) * (Real.log A1 - Real.log 100) / (2 * Real.pi))) := by
    have hbr_nn : 0 ≤ 33 * (1 / 14 - 1 / 100 : ℝ) +
        (Real.log A1 - 255 / 100) / (2 * Real.pi) +
        ((Real.log A1) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
        (255 / 100 : ℝ) * (Real.log A1 - Real.log 100) / (2 * Real.pi) := by
      have hlog100_le : Real.log 100 ≤ Real.log A1 := Real.log_le_log (by norm_num) hA1_100
      have h1' : 0 ≤ (Real.log A1 - 255 / 100) / (2 * Real.pi) :=
        div_nonneg (by linarith [log_100_gt]) (by positivity)
      have h2' : 0 ≤ ((Real.log A1) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
          (255 / 100 : ℝ) * (Real.log A1 - Real.log 100) / (2 * Real.pi) := by
        have : ((Real.log A1) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
            (255 / 100 : ℝ) * (Real.log A1 - Real.log 100) / (2 * Real.pi) =
            (Real.log A1 - Real.log 100) * (Real.log A1 + Real.log 100 - 51 / 10) / (4 * Real.pi) := by ring
        rw [this]
        apply div_nonneg (mul_nonneg (by linarith) (by linarith [log_100_gt])) (by positivity)
      linarith
    have hfac : 2 * Real.sqrt z * Real.exp (16 * h) ≤ t * Real.exp (-u / 2) * (2 * (1001 / 1000 : ℝ)) := by
      rw [← hsqrt_eq]
      have h1' := mul_le_mul hsqrt_le hexp16h (Real.exp_pos _).le (Real.sqrt_nonneg t)
      linarith
    have := mul_le_mul_of_nonneg_right hfac hbr_nn
    linarith
  have hb_bd : ∑ ρ ∈ Fb, |zeroTerm 16 h z ρ| ≤
      t * Real.exp (-u / 2) * ((1 / 3 : ℝ) * Real.log A1 * (1001 / 1150 : ℝ) ^ 16) := by
    have hraw := finset_tail_boundB_le hros hh0 hh50 hz1 hA1_100 Fb
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2.1)
      (fun ρ hρ hre0 hre1 him0 hord => by
        have hζ := riemannZeta_eq_zero_of_order_pos hre0 hre1 hord
        exact (hrh ρ hζ hre0 hre1 him0 (Finset.mem_filter.mp hρ).2.2).1.le)
    rw [← Real.sqrt_eq_rpow] at hraw
    have hratio : ((1001 / 1000 : ℝ) / h) / A1 = 1001 / 1150 := by
      dsimp [A1]; field_simp [hh0.ne']; norm_num
    have hrew : ((1 / 3 : ℝ) * Real.log A1 / A1 ^ 16) * ((1001 / 1000 : ℝ) / h) ^ 16 =
        (1 / 3 : ℝ) * Real.log A1 * (1001 / 1150 : ℝ) ^ 16 := by
      rw [← hratio, div_pow]; ring
    calc
      ∑ ρ ∈ Fb, |zeroTerm 16 h z ρ|
        ≤ Real.sqrt z * ((1 / 3 : ℝ) * Real.log A1 * (1001 / 1150 : ℝ) ^ 16) := by
          rw [mul_assoc, hrew] at hraw; exact hraw
      _ ≤ Real.sqrt t * ((1 / 3 : ℝ) * Real.log A1 * (1001 / 1150 : ℝ) ^ 16) :=
          mul_le_mul_of_nonneg_right hsqrt_le (by have := Real.log_pos (by linarith : 1 < A1); positivity)
      _ = t * Real.exp (-u / 2) * ((1 / 3 : ℝ) * Real.log A1 * (1001 / 1150 : ℝ) ^ 16) := by rw [hsqrt_eq]
  have hc_bd : ∑ ρ ∈ Fc, |zeroTerm 16 h z ρ| ≤
      t * ((1 / 3 : ℝ) * (288 / 10 : ℝ) * ((1001 / 1000 : ℝ) * (12 * 30 ^ 3) / (3 * 10 ^ 12)) ^ 16) := by
    have hraw := finset_tail_boundB_le hros hh0 hh50 hz1 (A := 3 * 10 ^ 12) (β := 1) (by norm_num) Fc
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
      (fun _ _ _ hre1 _ _ => hre1.le)
    rw [Real.rpow_one] at hraw
    have hratio : ((1001 / 1000 : ℝ) / h) / (3 * 10 ^ 12) ≤ (1001 / 1000 : ℝ) * (12 * 30 ^ 3) / (3 * 10 ^ 12) := by
      have h1' : 1 / h ≤ 12 * 30 ^ 3 := by
        dsimp [h]
        rw [one_div_one_div]
        have : u ^ 3 ≤ (30 : ℝ) ^ 3 := pow_le_pow_left₀ hu_pos.le hu30 3
        linarith
      have h2' : (1001 / 1000 : ℝ) / h = (1001 / 1000 : ℝ) * (1 / h) := by ring
      rw [h2']
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by norm_num)) (by positivity)
    have hpow : (((1001 / 1000 : ℝ) / h) / (3 * 10 ^ 12)) ^ 16 ≤
        ((1001 / 1000 : ℝ) * (12 * 30 ^ 3) / (3 * 10 ^ 12)) ^ 16 :=
      pow_le_pow_left₀ (by positivity) hratio 16
    have hlogH := log_H_bounds.2
    have hrew : ((1 / 3 : ℝ) * Real.log (3 * 10 ^ 12) / (3 * 10 ^ 12) ^ 16) * ((1001 / 1000 : ℝ) / h) ^ 16 =
        (1 / 3 : ℝ) * Real.log (3 * 10 ^ 12) * (((1001 / 1000 : ℝ) / h) / (3 * 10 ^ 12)) ^ 16 := by
      rw [div_pow]; ring
    rw [mul_assoc, hrew] at hraw
    calc
      ∑ ρ ∈ Fc, |zeroTerm 16 h z ρ|
        ≤ z * ((1 / 3 : ℝ) * Real.log (3 * 10 ^ 12) * (((1001 / 1000 : ℝ) / h) / (3 * 10 ^ 12)) ^ 16) := hraw
      _ ≤ t * ((1 / 3 : ℝ) * (288 / 10 : ℝ) * ((1001 / 1000 : ℝ) * (12 * 30 ^ 3) / (3 * 10 ^ 12)) ^ 16) := by
          have h1' : (1 / 3 : ℝ) * Real.log (3 * 10 ^ 12) ≤ (1 / 3 : ℝ) * (288 / 10 : ℝ) := by linarith
          have hlogH_nn : 0 ≤ Real.log (3 * 10 ^ 12) := Real.log_nonneg (by norm_num)
          exact mul_le_mul hz_le (mul_le_mul h1' hpow (by positivity) (by positivity))
            (by positivity) ht_pos.le
  linarith

private lemma regime_P1
    (h1 : ∀ z h : ℝ, 1000 ≤ z → 0 < h → h ≤ 1 / 100 →
      |iterAvg 16 h Chebyshev.psi z - z * (Real.sinh h / h) ^ 16 +
        ∑' ρ : ℂ, zeroTerm 16 h z ρ| ≤ 3)
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    (hrh : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ 3 * 10 ^ 12 →
      ρ.re = 1 / 2 ∧ 14 ≤ ρ.im)
    {t : ℝ} (ht : Real.exp 20 ≤ t) (hu30 : Real.log t ≤ 30) :
    t - 9 * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t := by
  set u := Real.log t
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 20) ht
  have hu20 : 20 ≤ u := (Real.le_log_iff_exp_le ht_pos).mpr ht
  have hu_pos : 0 < u := by linarith
  set h : ℝ := 1 / (12 * u ^ 3)
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hh100 : h ≤ 1 / 100 := by
    dsimp [h]
    have h20 : (20 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu20 3
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set A1 : ℝ := (23 / 20 : ℝ) / h
  have hA1_eq : A1 = (69 / 5 : ℝ) * u ^ 3 := by dsimp [A1, h]; field_simp [hu_pos.ne']; ring
  have hA1_100 : 100 ≤ A1 := by
    rw [hA1_eq]
    have : (20 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu20 3
    linarith
  have hA1_pos : 0 < A1 := by linarith
  apply psi_lower_from_zero_bound h1 ht hh0 hh100
  have h3 := three_div_t_le ht
  have h16h : 16 * h = (4 / 3 : ℝ) / u ^ 3 := by dsimp [h]; ring
  have hrem_goal : t * ((766 / 100 : ℝ) / u ^ 3) ≤ t * (9 / u ^ 3 - 16 * h) - 3 := by
    rw [h16h]
    have h3' : 3 ≤ (1 / 1000 : ℝ) * (t / u ^ 3) := by
      have : (1 / 1000 : ℝ) * t / u ^ 3 = (1 / 1000 : ℝ) * (t / u ^ 3) := by ring
      linarith
    have hrew1 : t * (9 / u ^ 3 - (4 / 3 : ℝ) / u ^ 3) = (23 / 3 : ℝ) * (t / u ^ 3) := by ring
    have hrew2 : t * ((766 / 100 : ℝ) / u ^ 3) = (766 / 100 : ℝ) * (t / u ^ 3) := by ring
    rw [hrew1, hrew2]
    have hpos : 0 ≤ t / u ^ 3 := by positivity
    nlinarith
  refine (tsum_zeroTerm_le_of_finset_bound (regime_P1_finset hros hrh ht hu30)).trans (le_trans ?_ hrem_goal)
  apply mul_le_mul_of_nonneg_left _ ht_pos.le
  have hpi_gt := Real.pi_gt_d4
  have hlog100 := log_100_gt
  have htail_c : (1 / 3 : ℝ) * (288 / 10 : ℝ) * ((1001 / 1000 : ℝ) * (12 * 30 ^ 3) / (3 * 10 ^ 12)) ^ 16 ≤
      (1 / 1000 : ℝ) / u ^ 3 := by
    have hnum : (1 / 3 : ℝ) * (288 / 10 : ℝ) * ((1001 / 1000 : ℝ) * (12 * 30 ^ 3) / (3 * 10 ^ 12)) ^ 16 ≤
        (1 / 1000 : ℝ) / (30 : ℝ) ^ 3 := by norm_num
    have hdiv : (1 / 1000 : ℝ) / (30 : ℝ) ^ 3 ≤ (1 / 1000 : ℝ) / u ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hu_pos.le hu30 3)
    exact hnum.trans hdiv
  have hquad_mono : ∀ L : ℝ, Real.log A1 ≤ L →
      (Real.log A1 - 255 / 100) / (2 * Real.pi) +
        ((Real.log A1) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) ≤
      (L - 255 / 100) / (2 * 3.1415 : ℝ) +
        (L ^ 2 - (4605 / 1000 : ℝ) ^ 2) / (4 * 3.1415 : ℝ) := by
    intro L hL
    have hlogA1_ge : 4605 / 1000 ≤ Real.log A1 := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 100) hA1_100
      linarith
    have h1' : (Real.log A1 - 255 / 100) / (2 * Real.pi) ≤ (L - 255 / 100) / (2 * 3.1415 : ℝ) := by
      calc
        (Real.log A1 - 255 / 100) / (2 * Real.pi) ≤ (L - 255 / 100) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (L - 255 / 100) / (2 * 3.1415 : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    have h2' : ((Real.log A1) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) ≤
        (L ^ 2 - (4605 / 1000 : ℝ) ^ 2) / (4 * 3.1415 : ℝ) := by
      have hnum : (Real.log A1) ^ 2 - (Real.log 100) ^ 2 ≤ L ^ 2 - (4605 / 1000 : ℝ) ^ 2 := by
        have hsq1 : (Real.log A1) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) hL 2
        have hsq2 : (4605 / 1000 : ℝ) ^ 2 ≤ (Real.log 100) ^ 2 := pow_le_pow_left₀ (by norm_num) hlog100.le 2
        linarith
      have hnn : 0 ≤ L ^ 2 - (4605 / 1000 : ℝ) ^ 2 := by nlinarith
      calc
        ((Real.log A1) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi)
          ≤ (L ^ 2 - (4605 / 1000 : ℝ) ^ 2) / (4 * Real.pi) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (L ^ 2 - (4605 / 1000 : ℝ) ^ 2) / (4 * 3.1415 : ℝ) :=
            div_le_div_of_nonneg_left hnn (by positivity) (by linarith)
    linarith
  have hlogA1_lb : 116 / 10 ≤ Real.log A1 := by
    rw [Real.le_log_iff_exp_le hA1_pos]
    have hA1_lb : 110400 ≤ A1 := by
      rw [hA1_eq]
      have : (20 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu20 3
      linarith
    exact exp_116_lt.trans hA1_lb
  have hsub_lb : (255 / 100 : ℝ) * (116 / 10 - 4606 / 1000) / (2 * 3.1416 : ℝ) ≤
      (255 / 100 : ℝ) * (Real.log A1 - Real.log 100) / (2 * Real.pi) := by
    have hpi_lt := Real.pi_lt_d4
    have hnum : (255 / 100 : ℝ) * (116 / 10 - 4606 / 1000) ≤
        (255 / 100 : ℝ) * (Real.log A1 - Real.log 100) := by linarith [log_100_lt]
    calc
      (255 / 100 : ℝ) * (116 / 10 - 4606 / 1000) / (2 * 3.1416 : ℝ)
        ≤ (255 / 100 : ℝ) * (116 / 10 - 4606 / 1000) / (2 * Real.pi) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ ≤ (255 / 100 : ℝ) * (Real.log A1 - Real.log 100) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
  rcases le_total u 21 with hu21 | hu21
  · have hlogA1_ub : Real.log A1 ≤ 1176 / 100 := by
      rw [Real.log_le_iff_le_exp hA1_pos]
      have hA1_ub : A1 ≤ 127802 := by
        rw [hA1_eq]
        have : u ^ 3 ≤ (21 : ℝ) ^ 3 := pow_le_pow_left₀ hu_pos.le hu21 3
        linarith
      exact hA1_ub.trans exp_1176_gt
    have hinner :
        2 * (1001 / 1000 : ℝ) *
          (33 * (1 / 14 - 1 / 100 : ℝ) +
            (Real.log A1 - 255 / 100) / (2 * Real.pi) +
            ((Real.log A1) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
            (255 / 100 : ℝ) * (Real.log A1 - Real.log 100) / (2 * Real.pi)) +
          (1 / 3 : ℝ) * Real.log A1 * (1001 / 1150 : ℝ) ^ 16 ≤ 206 / 10 := by
      have hq := hquad_mono (1176 / 100) hlogA1_ub
      have hpow_c : (1 / 3 : ℝ) * Real.log A1 * (1001 / 1150 : ℝ) ^ 16 ≤
          (1 / 3 : ℝ) * (1176 / 100) * (1001 / 1150 : ℝ) ^ 16 := by
        have : (0 : ℝ) ≤ (1001 / 1150 : ℝ) ^ 16 := by positivity
        nlinarith
      have hnum : 2 * (1001 / 1000 : ℝ) *
          (33 * (1 / 14 - 1 / 100 : ℝ) +
            (1176 / 100 - 255 / 100 : ℝ) / (2 * 3.1415 : ℝ) +
            ((1176 / 100 : ℝ) ^ 2 - (4605 / 1000 : ℝ) ^ 2) / (4 * 3.1415 : ℝ) -
            (255 / 100 : ℝ) * (116 / 10 - 4606 / 1000 : ℝ) / (2 * 3.1416 : ℝ)) +
          (1 / 3 : ℝ) * (1176 / 100 : ℝ) * (1001 / 1150 : ℝ) ^ 16 ≤ 206 / 10 := by norm_num
      linarith
    have hu3_exp : u ^ 3 * Real.exp (-u / 2) ≤ 8000 / 22026 := by
      have hdec := pow_mul_exp_neg_le (k := 3) (c := 1 / 2) (w₀ := 20) (w := u)
        (by decide) (by norm_num) (by norm_num) hu20 (by norm_num)
      have hrew1 : -(1 / 2 : ℝ) * u = -u / 2 := by ring
      have hrew2 : -(1 / 2 : ℝ) * 20 = -10 := by ring
      rw [hrew1, hrew2] at hdec
      have hexp10 : Real.exp (-10) ≤ 1 / 22026 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) exp_10_gt
      calc
        u ^ 3 * Real.exp (-u / 2) ≤ 20 ^ 3 * Real.exp (-10) := hdec
        _ ≤ 20 ^ 3 * (1 / 22026) := mul_le_mul_of_nonneg_left hexp10 (by positivity)
        _ = 8000 / 22026 := by norm_num
    have hmain_term : Real.exp (-u / 2) * (206 / 10 : ℝ) ≤ (765 / 100 : ℝ) / u ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have : Real.exp (-u / 2) * (206 / 10 : ℝ) * u ^ 3 = (206 / 10 : ℝ) * (u ^ 3 * Real.exp (-u / 2)) := by ring
      rw [this]
      have hnum : (206 / 10 : ℝ) * (8000 / 22026 : ℝ) ≤ 765 / 100 := by norm_num
      nlinarith
    have hstep1 := (mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le).trans hmain_term
    have hcomb : (765 / 100 : ℝ) / u ^ 3 + (1 / 1000 : ℝ) / u ^ 3 ≤ (766 / 100 : ℝ) / u ^ 3 := by
      have : (0 : ℝ) ≤ 1 / u ^ 3 := by positivity
      linarith [show (765 / 100 : ℝ) / u ^ 3 + (1 / 1000 : ℝ) / u ^ 3 = (7651 / 1000 : ℝ) * (1 / u ^ 3) by ring,
        show (766 / 100 : ℝ) / u ^ 3 = (766 / 100 : ℝ) * (1 / u ^ 3) by ring]
    change Real.exp (-u / 2) * (2 * (1001 / 1000 : ℝ) *
        (33 * (1 / 14 - 1 / 100 : ℝ) +
          (Real.log A1 - 255 / 100) / (2 * Real.pi) +
          ((Real.log A1) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
          (255 / 100 : ℝ) * (Real.log A1 - Real.log 100) / (2 * Real.pi)) +
        (1 / 3 : ℝ) * Real.log A1 * (1001 / 1150 : ℝ) ^ 16) +
      (1 / 3 : ℝ) * (288 / 10 : ℝ) * ((1001 / 1000 : ℝ) * (12 * 30 ^ 3) / (3 * 10 ^ 12)) ^ 16 ≤
      (766 / 100 : ℝ) / u ^ 3
    linarith
  · have hlogA1_ub : Real.log A1 ≤ 1283 / 100 := by
      rw [Real.log_le_iff_le_exp hA1_pos]
      have hA1_ub : A1 ≤ 372600 := by
        rw [hA1_eq]
        have : u ^ 3 ≤ (30 : ℝ) ^ 3 := pow_le_pow_left₀ hu_pos.le hu30 3
        linarith
      exact hA1_ub.trans exp_1283_gt
    have hinner :
        2 * (1001 / 1000 : ℝ) *
          (33 * (1 / 14 - 1 / 100 : ℝ) +
            (Real.log A1 - 255 / 100) / (2 * Real.pi) +
            ((Real.log A1) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
            (255 / 100 : ℝ) * (Real.log A1 - Real.log 100) / (2 * Real.pi)) +
          (1 / 3 : ℝ) * Real.log A1 * (1001 / 1150 : ℝ) ^ 16 ≤ 26 := by
      have hq := hquad_mono (1283 / 100) hlogA1_ub
      have hpow_c : (1 / 3 : ℝ) * Real.log A1 * (1001 / 1150 : ℝ) ^ 16 ≤
          (1 / 3 : ℝ) * (1283 / 100) * (1001 / 1150 : ℝ) ^ 16 := by
        have : (0 : ℝ) ≤ (1001 / 1150 : ℝ) ^ 16 := by positivity
        nlinarith
      have hnum : 2 * (1001 / 1000 : ℝ) *
          (33 * (1 / 14 - 1 / 100 : ℝ) +
            (1283 / 100 - 255 / 100 : ℝ) / (2 * 3.1415 : ℝ) +
            ((1283 / 100 : ℝ) ^ 2 - (4605 / 1000 : ℝ) ^ 2) / (4 * 3.1415 : ℝ) -
            (255 / 100 : ℝ) * (116 / 10 - 4606 / 1000 : ℝ) / (2 * 3.1416 : ℝ)) +
          (1 / 3 : ℝ) * (1283 / 100 : ℝ) * (1001 / 1150 : ℝ) ^ 16 ≤ 26 := by norm_num
      linarith
    have hu3_exp : u ^ 3 * Real.exp (-u / 2) ≤ 21 ^ 3 / 36300 := by
      have hdec := pow_mul_exp_neg_le (k := 3) (c := 1 / 2) (w₀ := 21) (w := u)
        (by decide) (by norm_num) (by norm_num) hu21 (by norm_num)
      have hrew1 : -(1 / 2 : ℝ) * u = -u / 2 := by ring
      have hrew2 : -(1 / 2 : ℝ) * 21 = -(21 / 2) := by ring
      rw [hrew1, hrew2] at hdec
      have hexp105 : Real.exp (-(21 / 2 : ℝ)) ≤ 1 / 36300 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) exp_105_gt
      calc
        u ^ 3 * Real.exp (-u / 2) ≤ 21 ^ 3 * Real.exp (-(21 / 2 : ℝ)) := hdec
        _ ≤ 21 ^ 3 * (1 / 36300) := mul_le_mul_of_nonneg_left hexp105 (by positivity)
        _ = 21 ^ 3 / 36300 := by ring
    have hmain_term : Real.exp (-u / 2) * 26 ≤ (765 / 100 : ℝ) / u ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have : Real.exp (-u / 2) * 26 * u ^ 3 = 26 * (u ^ 3 * Real.exp (-u / 2)) := by ring
      rw [this]
      have hnum : (26 : ℝ) * ((21 : ℝ) ^ 3 / 36300) ≤ 765 / 100 := by norm_num
      nlinarith
    have hstep1 := (mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le).trans hmain_term
    have hcomb : (765 / 100 : ℝ) / u ^ 3 + (1 / 1000 : ℝ) / u ^ 3 ≤ (766 / 100 : ℝ) / u ^ 3 := by
      have : (0 : ℝ) ≤ 1 / u ^ 3 := by positivity
      linarith [show (765 / 100 : ℝ) / u ^ 3 + (1 / 1000 : ℝ) / u ^ 3 = (7651 / 1000 : ℝ) * (1 / u ^ 3) by ring,
        show (766 / 100 : ℝ) / u ^ 3 = (766 / 100 : ℝ) * (1 / u ^ 3) by ring]
    change Real.exp (-u / 2) * (2 * (1001 / 1000 : ℝ) *
        (33 * (1 / 14 - 1 / 100 : ℝ) +
          (Real.log A1 - 255 / 100) / (2 * Real.pi) +
          ((Real.log A1) ^ 2 - (Real.log 100) ^ 2) / (4 * Real.pi) -
          (255 / 100 : ℝ) * (Real.log A1 - Real.log 100) / (2 * Real.pi)) +
        (1 / 3 : ℝ) * Real.log A1 * (1001 / 1150 : ℝ) ^ 16) +
      (1 / 3 : ℝ) * (288 / 10 : ℝ) * ((1001 / 1000 : ℝ) * (12 * 30 ^ 3) / (3 * 10 ^ 12)) ^ 16 ≤
      (766 / 100 : ℝ) / u ^ 3
    linarith

private lemma regime_P2_finset
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    (hrh : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ 3 * 10 ^ 12 →
      ρ.re = 1 / 2 ∧ 14 ≤ ρ.im)
    (hzfr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 3 * 10 ^ 12 < ρ.im →
      ρ.re ≤ 1 - 1 / (10 * Real.log ρ.im))
    {t : ℝ} (ht : Real.exp 20 ≤ t) (hu30 : 30 ≤ Real.log t) (F : Finset ℂ) :
    let u := Real.log t
    let h := 7 / (16 * u ^ 3)
    ∑ ρ ∈ F, |zeroTerm 16 h (t * Real.exp (-(16 : ℝ) * h)) ρ| ≤
      t * (150 * Real.exp (-u / 2) +
        (1 / 3 : ℝ) * (288 / 10 : ℝ) * (((1001 / 1000 : ℝ) / (h * (3 * 10 ^ 12))) ^ 16) * Real.exp (-u / 302) +
        (1 / 3 : ℝ) * (302 / 10 : ℝ) * (((1001 / 1000 : ℝ) / (4 * h * (3 * 10 ^ 12))) ^ 16)) := by
  intro u h
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 20) ht
  have hu_pos : 0 < u := by linarith
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ 7 / (16 * 30 ^ 3) := by
    dsimp [h]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : (30 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu30 3
    linarith
  have hh50 : h ≤ 1 / 50 := by linarith
  set z : ℝ := t * Real.exp (-(16 : ℝ) * h)
  have hz_le : z ≤ t := z_le_t ht_pos.le hh0
  have hz1 : 1 ≤ z := by
    have htbig : (485000000 : ℝ) ≤ t := exp_20_gt.trans ht
    have he : 1 - 16 * h ≤ Real.exp (-(16 : ℝ) * h) := by linarith [Real.add_one_le_exp (-(16 : ℝ) * h)]
    dsimp [z]; nlinarith
  have hexp16h : Real.exp (16 * h) ≤ 1001 / 1000 := by
    have h1' := exp_le_inv_one_sub (x := 16 * h) (by linarith)
    have h2' : 1 / (1 - 16 * h) ≤ 1 / (1 - 16 * (7 / (16 * 30 ^ 3)) : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith [h1', h2', show (1 : ℝ) / (1 - 16 * (7 / (16 * 30 ^ 3)) : ℝ) ≤ 1001 / 1000 by norm_num]
  set Fa := F.filter (fun ρ => ρ.im ≤ 3 * 10 ^ 12)
  set Fb := F.filter (fun ρ => 3 * 10 ^ 12 < ρ.im ∧ ρ.im ≤ 4 * (3 * 10 ^ 12))
  set Fc := F.filter (fun ρ => 4 * (3 * 10 ^ 12) < ρ.im)
  have hsplit1 : ∑ ρ ∈ F, |zeroTerm 16 h z ρ| =
      (∑ ρ ∈ Fa, |zeroTerm 16 h z ρ|) + (∑ ρ ∈ F.filter (fun ρ => ¬ ρ.im ≤ 3 * 10 ^ 12), |zeroTerm 16 h z ρ|) :=
    (Finset.sum_filter_add_sum_filter_not F _ _).symm
  have hsplit2 : ∑ ρ ∈ F.filter (fun ρ => ¬ ρ.im ≤ 3 * 10 ^ 12), |zeroTerm 16 h z ρ| =
      (∑ ρ ∈ Fb, |zeroTerm 16 h z ρ|) + (∑ ρ ∈ Fc, |zeroTerm 16 h z ρ|) := by
    have hsub := (Finset.sum_filter_add_sum_filter_not (F.filter (fun ρ => ¬ ρ.im ≤ 3 * 10 ^ 12))
      (fun ρ => ρ.im ≤ 4 * (3 * 10 ^ 12)) (fun ρ => |zeroTerm 16 h z ρ|)).symm
    rw [hsub]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext ρ; simp [Fb, not_le, and_assoc]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext ρ; simp [Fc, not_le]
      intro _ hgt; linarith
  rw [hsplit1, hsplit2]
  have ha_bd := finset_rh_H_le hros hrh hh0 hz1 hz_le hexp16h Fa (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
  have hb_bd : ∑ ρ ∈ Fb, |zeroTerm 16 h z ρ| ≤
      t * ((1 / 3 : ℝ) * (288 / 10 : ℝ) * (((1001 / 1000 : ℝ) / (h * (3 * 10 ^ 12))) ^ 16) * Real.exp (-u / 302)) := by
    have hraw := finset_tail_boundB_le hros hh0 hh50 hz1 (A := 3 * 10 ^ 12) (β := 1 - 1 / 302) (by norm_num) Fb
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2.1)
      (fun ρ hρ hre0 hre1 him0 hord => by
        have hζ := riemannZeta_eq_zero_of_order_pos hre0 hre1 hord
        obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hρ).2
        have h1' := hzfr ρ hζ hre0 hre1 hlo
        have hlog_le : Real.log ρ.im ≤ 302 / 10 :=
          (Real.log_le_log (by linarith) hhi).trans log_4H_le
        have hlog_pos : 0 < Real.log ρ.im := Real.log_pos (by linarith)
        have hinv : (1 : ℝ) / 302 ≤ 1 / (10 * Real.log ρ.im) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        linarith)
    have hz_pow : z ^ (1 - 1 / 302 : ℝ) ≤ t * Real.exp (-u / 302) := by
      have h1' : z ^ (1 - 1 / 302 : ℝ) ≤ t ^ (1 - 1 / 302 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hz_le (by norm_num)
      have h2' : t ^ (1 - 1 / 302 : ℝ) = t * Real.exp (-u / 302) := by
        rw [Real.rpow_def_of_pos ht_pos]
        have : Real.log t * (1 - 1 / 302 : ℝ) = u + -u / 302 := by dsimp [u]; ring
        rw [this, Real.exp_add, Real.exp_log ht_pos]
      linarith
    have hrew : ((1 / 3 : ℝ) * Real.log (3 * 10 ^ 12) / (3 * 10 ^ 12) ^ 16) * ((1001 / 1000 : ℝ) / h) ^ 16 =
        (1 / 3 : ℝ) * Real.log (3 * 10 ^ 12) * ((1001 / 1000 : ℝ) / (h * (3 * 10 ^ 12))) ^ 16 := by
      rw [div_pow, div_pow, mul_pow]; field_simp [hh0.ne']
    rw [mul_assoc, hrew] at hraw
    have hlogH_le : (1 / 3 : ℝ) * Real.log (3 * 10 ^ 12) ≤ (1 / 3 : ℝ) * (288 / 10 : ℝ) := by
      linarith [log_H_bounds.2]
    have hlogH_nn : 0 ≤ Real.log (3 * 10 ^ 12) := Real.log_nonneg (by norm_num)
    calc
      ∑ ρ ∈ Fb, |zeroTerm 16 h z ρ|
        ≤ (t * Real.exp (-u / 302)) * ((1 / 3 : ℝ) * (288 / 10 : ℝ) * ((1001 / 1000 : ℝ) / (h * (3 * 10 ^ 12))) ^ 16) :=
          hraw.trans (mul_le_mul hz_pow (mul_le_mul_of_nonneg_right hlogH_le (by positivity))
            (by positivity) (by positivity))
      _ = t * ((1 / 3 : ℝ) * (288 / 10 : ℝ) * (((1001 / 1000 : ℝ) / (h * (3 * 10 ^ 12))) ^ 16) * Real.exp (-u / 302)) := by ring
  have hc_bd : ∑ ρ ∈ Fc, |zeroTerm 16 h z ρ| ≤
      t * ((1 / 3 : ℝ) * (302 / 10 : ℝ) * (((1001 / 1000 : ℝ) / (4 * h * (3 * 10 ^ 12))) ^ 16)) := by
    have hraw := finset_tail_boundB_le hros hh0 hh50 hz1 (A := 4 * (3 * 10 ^ 12)) (β := 1) (by norm_num) Fc
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
      (fun _ _ _ hre1 _ _ => hre1.le)
    rw [Real.rpow_one] at hraw
    have hrew : ((1 / 3 : ℝ) * Real.log (4 * (3 * 10 ^ 12)) / (4 * (3 * 10 ^ 12)) ^ 16) * ((1001 / 1000 : ℝ) / h) ^ 16 =
        (1 / 3 : ℝ) * Real.log (4 * (3 * 10 ^ 12)) * ((1001 / 1000 : ℝ) / (4 * h * (3 * 10 ^ 12))) ^ 16 := by
      rw [div_pow, div_pow, mul_pow, mul_pow]
      field_simp [hh0.ne']
    rw [mul_assoc, hrew] at hraw
    have hlog4H_nn : 0 ≤ Real.log (4 * (3 * 10 ^ 12)) := Real.log_nonneg (by norm_num)
    exact hraw.trans (mul_le_mul hz_le (mul_le_mul_of_nonneg_right (by linarith [log_4H_le]) (by positivity))
      (by positivity) ht_pos.le)
  linarith

private lemma regime_P2
    (h1 : ∀ z h : ℝ, 1000 ≤ z → 0 < h → h ≤ 1 / 100 →
      |iterAvg 16 h Chebyshev.psi z - z * (Real.sinh h / h) ^ 16 +
        ∑' ρ : ℂ, zeroTerm 16 h z ρ| ≤ 3)
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    (hrh : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ 3 * 10 ^ 12 →
      ρ.re = 1 / 2 ∧ 14 ≤ ρ.im)
    (hzfr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 3 * 10 ^ 12 < ρ.im →
      ρ.re ≤ 1 - 1 / (10 * Real.log ρ.im))
    {t : ℝ} (ht : Real.exp 20 ≤ t) (hu30 : 30 ≤ Real.log t) (hu9300 : Real.log t ≤ 9300) :
    t - 9 * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t := by
  set u := Real.log t
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 20) ht
  have hu_pos : 0 < u := by linarith
  set h : ℝ := 7 / (16 * u ^ 3)
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hh100 : h ≤ 1 / 100 := by
    dsimp [h]
    have h30 : (30 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu30 3
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  apply psi_lower_from_zero_bound h1 ht hh0 hh100
  have h3 := three_div_t_le ht
  have h16h : 16 * h = 7 / u ^ 3 := by dsimp [h]; ring
  have hrem_goal : t * ((1999 / 1000 : ℝ) / u ^ 3) ≤ t * (9 / u ^ 3 - 16 * h) - 3 := by
    rw [h16h]
    have h3' : 3 ≤ (1 / 1000 : ℝ) * (t / u ^ 3) := by
      have : (1 / 1000 : ℝ) * t / u ^ 3 = (1 / 1000 : ℝ) * (t / u ^ 3) := by ring
      linarith
    have h1' : t * (9 / u ^ 3 - 7 / u ^ 3) = 2 * (t / u ^ 3) := by ring
    have h2' : t * ((1999 / 1000 : ℝ) / u ^ 3) = (1999 / 1000 : ℝ) * (t / u ^ 3) := by ring
    rw [h1', h2']; linarith
  refine (tsum_zeroTerm_le_of_finset_bound (regime_P2_finset hros hrh hzfr ht hu30)).trans (le_trans ?_ hrem_goal)
  apply mul_le_mul_of_nonneg_left _ ht_pos.le
  have hterm_b : (1 / 3 : ℝ) * (288 / 10 : ℝ) * (((1001 / 1000 : ℝ) / (h * (3 * 10 ^ 12))) ^ 16) * Real.exp (-u / 302) ≤
      (1 / 100 : ℝ) / u ^ 3 := by
    have hratio : (1001 / 1000 : ℝ) / (h * (3 * 10 ^ 12)) = ((1001 / 1000 : ℝ) * 16 / (7 * (3 * 10 ^ 12))) * u ^ 3 := by
      dsimp [h]; field_simp [hu_pos.ne']
    rw [hratio, mul_pow, ← pow_mul, le_div_iff₀ (by positivity)]
    have hrew : (1 / 3 : ℝ) * (288 / 10 : ℝ) * (((1001 / 1000 : ℝ) * 16 / (7 * (3 * 10 ^ 12))) ^ 16 * u ^ (3 * 16)) *
        Real.exp (-u / 302) * u ^ 3 =
        ((1 / 3 : ℝ) * (288 / 10 : ℝ) * ((1001 / 1000 : ℝ) * 16 / (7 * (3 * 10 ^ 12))) ^ 16) *
        (u ^ 51 * Real.exp (-u / 302)) := by ring
    rw [hrew]
    have hinc : u ^ 51 * Real.exp (-u / 302) ≤ (9300 : ℝ) ^ 51 * Real.exp (-(9300 : ℝ) / 302) := by
      have hmono : MonotoneOn (fun x : ℝ => x ^ 51 * Real.exp (-x / 302)) (Set.Icc 0 9300) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 9300)
        · fun_prop
        · fun_prop
        · intro x hx
          rw [interior_Icc] at hx
          have hd : HasDerivAt (fun s : ℝ => s ^ 51 * Real.exp (-s / 302))
              (x ^ 50 * Real.exp (-x / 302) * (51 - x / 302)) x := by
            have h1' := hasDerivAt_pow 51 x
            have h2' : HasDerivAt (fun s : ℝ => Real.exp (-s / 302)) (Real.exp (-x / 302) * (-(1 / 302))) x := by
              have hlin : HasDerivAt (fun s : ℝ => -s / 302) (-(1 / 302)) x := by
                simpa [neg_div] using ((hasDerivAt_id x).neg.div_const (302 : ℝ))
              exact hlin.exp
            exact (h1'.mul h2').congr_deriv (by ring)
          rw [hd.deriv]
          have hx0 : 0 ≤ x ^ 50 := pow_nonneg hx.1.le 50
          have he : 0 ≤ Real.exp (-x / 302) := (Real.exp_pos _).le
          have hlin : 0 ≤ 51 - x / 302 := by linarith [hx.2]
          exact mul_nonneg (mul_nonneg hx0 he) hlin
      exact hmono ⟨hu_pos.le, hu9300⟩ ⟨by norm_num, le_rfl⟩ hu9300
    have hexp30 : Real.exp (-(9300 : ℝ) / 302) ≤ 1 / (27 / 10 : ℝ) ^ 30 := by
      rw [show -(9300 : ℝ) / 302 = -((9300 : ℝ) / 302) by ring, Real.exp_neg, one_div]
      apply inv_anti₀ (by positivity)
      have h30 : (27 / 10 : ℝ) ^ 30 ≤ Real.exp 30 := by
        rw [show Real.exp 30 = (Real.exp 1) ^ 30 by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 30
      exact h30.trans (Real.exp_le_exp.mpr (by norm_num))
    have hbase : ((1001 / 1000 : ℝ) * 16 / (7 * (3 * 10 ^ 12))) * (9300 : ℝ) ^ 3 ≤ 62 / 100 := by norm_num
    have hpow16 : (((1001 / 1000 : ℝ) * 16 / (7 * (3 * 10 ^ 12))) * (9300 : ℝ) ^ 3) ^ 16 ≤ (62 / 100 : ℝ) ^ 16 :=
      pow_le_pow_left₀ (by positivity) hbase 16
    have hgrp : ((1001 / 1000 : ℝ) * 16 / (7 * (3 * 10 ^ 12))) ^ 16 * (9300 : ℝ) ^ 51 =
        (((1001 / 1000 : ℝ) * 16 / (7 * (3 * 10 ^ 12))) * (9300 : ℝ) ^ 3) ^ 16 * (9300 : ℝ) ^ 3 := by ring
    calc
      ((1 / 3 : ℝ) * (288 / 10 : ℝ) * ((1001 / 1000 : ℝ) * 16 / (7 * (3 * 10 ^ 12))) ^ 16) *
          (u ^ 51 * Real.exp (-u / 302))
        ≤ ((1 / 3 : ℝ) * (288 / 10 : ℝ) * ((1001 / 1000 : ℝ) * 16 / (7 * (3 * 10 ^ 12))) ^ 16) *
            ((9300 : ℝ) ^ 51 * (1 / (27 / 10 : ℝ) ^ 30)) :=
          mul_le_mul_of_nonneg_left (hinc.trans (mul_le_mul_of_nonneg_left hexp30 (by positivity))) (by positivity)
      _ = ((1 / 3 : ℝ) * (288 / 10 : ℝ)) *
            ((((1001 / 1000 : ℝ) * 16 / (7 * (3 * 10 ^ 12))) * (9300 : ℝ) ^ 3) ^ 16 * (9300 : ℝ) ^ 3) *
            (1 / (27 / 10 : ℝ) ^ 30) := by rw [← hgrp]; ring
      _ ≤ ((1 / 3 : ℝ) * (288 / 10 : ℝ)) * ((62 / 100 : ℝ) ^ 16 * (9300 : ℝ) ^ 3) * (1 / (27 / 10 : ℝ) ^ 30) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow16 (by positivity)) (by norm_num))
            (by positivity)
      _ ≤ 1 / 100 := by norm_num
  rcases le_total u 40 with hu40 | hu40
  · have hterm_a : 150 * Real.exp (-u / 2) ≤ (13 / 10 : ℝ) / u ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have hdec := pow_mul_exp_neg_le (k := 3) (c := 1 / 2) (w₀ := 30) (w := u)
        (by decide) (by norm_num) (by norm_num) hu30 (by norm_num)
      have hrew1 : -(1 / 2 : ℝ) * u = -u / 2 := by ring
      have hrew2 : -(1 / 2 : ℝ) * 30 = -15 := by ring
      rw [hrew1, hrew2] at hdec
      have hexp15 : Real.exp (-15) ≤ 1 / 3269000 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) exp_15_gt
      have h1' : 150 * Real.exp (-u / 2) * u ^ 3 = 150 * (u ^ 3 * Real.exp (-u / 2)) := by ring
      rw [h1']
      calc
        150 * (u ^ 3 * Real.exp (-u / 2)) ≤ 150 * (30 ^ 3 * (1 / 3269000)) :=
          mul_le_mul_of_nonneg_left (hdec.trans (mul_le_mul_of_nonneg_left hexp15 (by positivity))) (by norm_num)
        _ ≤ 13 / 10 := by norm_num
    have hterm_c : (1 / 3 : ℝ) * (302 / 10 : ℝ) * (((1001 / 1000 : ℝ) / (4 * h * (3 * 10 ^ 12))) ^ 16) ≤
        (1 / 100 : ℝ) / u ^ 3 := by
      have hratio : (1001 / 1000 : ℝ) / (4 * h * (3 * 10 ^ 12)) = ((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) * u ^ 3 := by
        dsimp [h]; field_simp [hu_pos.ne']; ring
      rw [hratio, mul_pow, ← pow_mul, le_div_iff₀ (by positivity)]
      have hpow51 : u ^ (3 * 16) * u ^ 3 ≤ (40 : ℝ) ^ 51 := by
        have : u ^ (3 * 16) * u ^ 3 = u ^ 51 := by ring
        rw [this]
        exact pow_le_pow_left₀ hu_pos.le hu40 51
      have hbase : ((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) * (40 : ℝ) ^ 3 ≤ 1 / 10 ^ 6 := by norm_num
      have hpow16 : (((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) * (40 : ℝ) ^ 3) ^ 16 ≤ (1 / 10 ^ 6 : ℝ) ^ 16 :=
        pow_le_pow_left₀ (by positivity) hbase 16
      have hgrp : ((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) ^ 16 * (40 : ℝ) ^ 51 =
          (((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) * (40 : ℝ) ^ 3) ^ 16 * (40 : ℝ) ^ 3 := by ring
      have hrew : (1 / 3 : ℝ) * (302 / 10 : ℝ) * (((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) ^ 16 * u ^ (3 * 16)) * u ^ 3 =
          ((1 / 3 : ℝ) * (302 / 10 : ℝ) * ((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) ^ 16) * (u ^ (3 * 16) * u ^ 3) := by ring
      rw [hrew]
      calc
        ((1 / 3 : ℝ) * (302 / 10 : ℝ) * ((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) ^ 16) * (u ^ (3 * 16) * u ^ 3)
          ≤ ((1 / 3 : ℝ) * (302 / 10 : ℝ) * ((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) ^ 16) * (40 : ℝ) ^ 51 :=
            mul_le_mul_of_nonneg_left hpow51 (by positivity)
        _ = ((1 / 3 : ℝ) * (302 / 10 : ℝ)) *
              ((((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) * (40 : ℝ) ^ 3) ^ 16 * (40 : ℝ) ^ 3) := by rw [← hgrp]; ring
        _ ≤ ((1 / 3 : ℝ) * (302 / 10 : ℝ)) * ((1 / 10 ^ 6 : ℝ) ^ 16 * (40 : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow16 (by positivity)) (by norm_num)
        _ ≤ 1 / 100 := by norm_num
    have hsum_coef : (13 / 10 : ℝ) / u ^ 3 + (1 / 100 : ℝ) / u ^ 3 + (1 / 100 : ℝ) / u ^ 3 ≤
        (1999 / 1000 : ℝ) / u ^ 3 := by
      have : (0 : ℝ) ≤ 1 / u ^ 3 := by positivity
      linarith [show (13 / 10 : ℝ) / u ^ 3 + (1 / 100 : ℝ) / u ^ 3 + (1 / 100 : ℝ) / u ^ 3 =
        (132 / 100 : ℝ) * (1 / u ^ 3) by ring,
        show (1999 / 1000 : ℝ) / u ^ 3 = (1999 / 1000 : ℝ) * (1 / u ^ 3) by ring]
    linarith
  · have hterm_a : 150 * Real.exp (-u / 2) ≤ (1 / 10 : ℝ) / u ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have hdec := pow_mul_exp_neg_le (k := 3) (c := 1 / 2) (w₀ := 40) (w := u)
        (by decide) (by norm_num) (by norm_num) hu40 (by norm_num)
      have hrew1 : -(1 / 2 : ℝ) * u = -u / 2 := by ring
      have hrew2 : -(1 / 2 : ℝ) * 40 = -20 := by ring
      rw [hrew1, hrew2] at hdec
      have hexp20 : Real.exp (-20) ≤ 1 / 485000000 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) exp_20_gt
      have h1' : 150 * Real.exp (-u / 2) * u ^ 3 = 150 * (u ^ 3 * Real.exp (-u / 2)) := by ring
      rw [h1']
      calc
        150 * (u ^ 3 * Real.exp (-u / 2)) ≤ 150 * (40 ^ 3 * (1 / 485000000)) :=
          mul_le_mul_of_nonneg_left (hdec.trans (mul_le_mul_of_nonneg_left hexp20 (by positivity))) (by norm_num)
        _ ≤ 1 / 10 := by norm_num
    have hterm_c : (1 / 3 : ℝ) * (302 / 10 : ℝ) * (((1001 / 1000 : ℝ) / (4 * h * (3 * 10 ^ 12))) ^ 16) ≤
        (9 / 10 : ℝ) / u ^ 3 := by
      have hratio : (1001 / 1000 : ℝ) / (4 * h * (3 * 10 ^ 12)) = ((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) * u ^ 3 := by
        dsimp [h]; field_simp [hu_pos.ne']; ring
      rw [hratio, mul_pow, ← pow_mul, le_div_iff₀ (by positivity)]
      have hpow51 : u ^ (3 * 16) * u ^ 3 ≤ (9300 : ℝ) ^ 51 := by
        have : u ^ (3 * 16) * u ^ 3 = u ^ 51 := by ring
        rw [this]
        exact pow_le_pow_left₀ hu_pos.le hu9300 51
      have hbase : ((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) * (9300 : ℝ) ^ 3 ≤ 154 / 1000 := by norm_num
      have hpow16 : (((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) * (9300 : ℝ) ^ 3) ^ 16 ≤ (154 / 1000 : ℝ) ^ 16 :=
        pow_le_pow_left₀ (by positivity) hbase 16
      have hgrp : ((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) ^ 16 * (9300 : ℝ) ^ 51 =
          (((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) * (9300 : ℝ) ^ 3) ^ 16 * (9300 : ℝ) ^ 3 := by ring
      have hrew : (1 / 3 : ℝ) * (302 / 10 : ℝ) * (((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) ^ 16 * u ^ (3 * 16)) * u ^ 3 =
          ((1 / 3 : ℝ) * (302 / 10 : ℝ) * ((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) ^ 16) * (u ^ (3 * 16) * u ^ 3) := by ring
      rw [hrew]
      calc
        ((1 / 3 : ℝ) * (302 / 10 : ℝ) * ((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) ^ 16) * (u ^ (3 * 16) * u ^ 3)
          ≤ ((1 / 3 : ℝ) * (302 / 10 : ℝ) * ((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) ^ 16) * (9300 : ℝ) ^ 51 :=
            mul_le_mul_of_nonneg_left hpow51 (by positivity)
        _ = ((1 / 3 : ℝ) * (302 / 10 : ℝ)) *
              ((((1001 / 1000 : ℝ) * 4 / (7 * (3 * 10 ^ 12))) * (9300 : ℝ) ^ 3) ^ 16 * (9300 : ℝ) ^ 3) := by rw [← hgrp]; ring
        _ ≤ ((1 / 3 : ℝ) * (302 / 10 : ℝ)) * ((154 / 1000 : ℝ) ^ 16 * (9300 : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow16 (by positivity)) (by norm_num)
        _ ≤ 9 / 10 := by norm_num
    have hsum_coef : (1 / 10 : ℝ) / u ^ 3 + (1 / 100 : ℝ) / u ^ 3 + (9 / 10 : ℝ) / u ^ 3 ≤
        (1999 / 1000 : ℝ) / u ^ 3 := by
      have : (0 : ℝ) ≤ 1 / u ^ 3 := by positivity
      linarith [show (1 / 10 : ℝ) / u ^ 3 + (1 / 100 : ℝ) / u ^ 3 + (9 / 10 : ℝ) / u ^ 3 =
        (101 / 100 : ℝ) * (1 / u ^ 3) by ring,
        show (1999 / 1000 : ℝ) / u ^ 3 = (1999 / 1000 : ℝ) * (1 / u ^ 3) by ring]
    linarith

private lemma regime_P3_hb
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    (hzfr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 3 * 10 ^ 12 < ρ.im →
      ρ.re ≤ 1 - 1 / (10 * Real.log ρ.im))
    {t z h w T : ℝ} (ht_pos : 0 < t) (hh0 : 0 < h) (hz1 : 1 ≤ z) (hz_le : z ≤ t)
    (hexp16h : Real.exp (16 * h) ≤ 1001 / 1000)
    (hu_eq : Real.log t = 10 * w ^ 2) (hw_ge : (3049 / 100 : ℝ) ≤ w)
    (hT_ge_H : (3 * 10 ^ 12 : ℝ) ≤ T) (hlogT_le : Real.log T ≤ (965 / 1000 : ℝ) * w)
    (Fb : Finset ℂ) (hFb : ∀ ρ ∈ Fb, 3 * 10 ^ 12 < ρ.im ∧ ρ.im ≤ T) :
    ∑ ρ ∈ Fb, |zeroTerm 16 h z ρ| ≤
      t * ((201 / 1000 : ℝ) * w ^ 2 * Real.exp (-(1036 / 1000 : ℝ) * w)) := by
  have hw_pos : 0 < w := by linarith
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hraw := finset_mid_boundA_le hros hzfr hh0 hz1 hT_ge_H Fb hFb
  have hz_pow : z ^ (1 - 1 / (10 * Real.log T)) ≤ t * Real.exp (-(1036 / 1000 : ℝ) * w) := by
    have hexp_pos : 0 ≤ 1 - 1 / (10 * Real.log T) := by
      have h1_le : 1 ≤ Real.log T :=
        (Real.le_log_iff_exp_le hT_pos).mpr (by linarith [Real.exp_one_lt_d9, hT_ge_H])
      have : 1 / (10 * Real.log T) ≤ 1 / 10 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    have h1' : z ^ (1 - 1 / (10 * Real.log T)) ≤ t ^ (1 - 1 / (10 * Real.log T)) :=
      Real.rpow_le_rpow (by linarith) hz_le hexp_pos
    have h2' : t ^ (1 - 1 / (10 * Real.log T)) = t * Real.exp (-Real.log t / (10 * Real.log T)) := by
      rw [Real.rpow_def_of_pos ht_pos]
      have : Real.log t * (1 - 1 / (10 * Real.log T)) = Real.log t + -Real.log t / (10 * Real.log T) := by ring
      rw [this, Real.exp_add, Real.exp_log ht_pos]
    have h3' : -Real.log t / (10 * Real.log T) ≤ -(1036 / 1000 : ℝ) * w := by
      rw [hu_eq]
      have hdiv : (1036 / 1000 : ℝ) * w ≤ (10 * w ^ 2) / (10 * Real.log T) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hlogT_le, hw_pos]
      linarith [show -(10 * w ^ 2) / (10 * Real.log T) = -((10 * w ^ 2) / (10 * Real.log T)) by ring]
    calc
      z ^ (1 - 1 / (10 * Real.log T)) ≤ t * Real.exp (-Real.log t / (10 * Real.log T)) := by linarith
      _ ≤ t * Real.exp (-(1036 / 1000 : ℝ) * w) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3') ht_pos.le
  have hbr : Real.log T / (2 * Real.pi) + (Real.log T) ^ 2 / (4 * Real.pi) ≤ (1 / 10 : ℝ) * w ^ 2 := by
    have hpi := Real.pi_gt_d4
    have h1' : Real.log T / (2 * Real.pi) ≤ ((965 / 1000 : ℝ) * w) / (2 * 3.1415 : ℝ) := by
      calc
        Real.log T / (2 * Real.pi) ≤ ((965 / 1000 : ℝ) * w) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hlogT_le (by positivity)
        _ ≤ ((965 / 1000 : ℝ) * w) / (2 * 3.1415 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2' : (Real.log T) ^ 2 / (4 * Real.pi) ≤ ((965 / 1000 : ℝ) * w) ^ 2 / (4 * 3.1415 : ℝ) := by
      have hsq := pow_le_pow_left₀ hlogT_pos.le hlogT_le 2
      calc
        (Real.log T) ^ 2 / (4 * Real.pi) ≤ ((965 / 1000 : ℝ) * w) ^ 2 / (4 * Real.pi) :=
          div_le_div_of_nonneg_right hsq (by positivity)
        _ ≤ ((965 / 1000 : ℝ) * w) ^ 2 / (4 * 3.1415 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hlin : ((965 / 1000 : ℝ) * w) / (2 * 3.1415 : ℝ) + ((965 / 1000 : ℝ) * w) ^ 2 / (4 * 3.1415 : ℝ) ≤
        (1 / 10 : ℝ) * w ^ 2 := by
      have hrew : ((965 / 1000 : ℝ) * w) / (2 * 3.1415 : ℝ) + ((965 / 1000 : ℝ) * w) ^ 2 / (4 * 3.1415 : ℝ) =
          ((965 / 1000 : ℝ) / (2 * 3.1415 : ℝ)) * w + (((965 / 1000 : ℝ) ^ 2) / (4 * 3.1415 : ℝ)) * w ^ 2 := by ring
      rw [hrew]
      have hc1 : (965 / 1000 : ℝ) / (2 * 3.1415 : ℝ) ≤ 1 / 5 := by norm_num
      have hc2 : ((965 / 1000 : ℝ) ^ 2) / (4 * 3.1415 : ℝ) ≤ 8 / 100 := by norm_num
      have hw_sq : 30 * w ≤ w ^ 2 := by nlinarith
      have ht1 : ((965 / 1000 : ℝ) / (2 * 3.1415 : ℝ)) * w ≤ (1 / 5 : ℝ) * w :=
        mul_le_mul_of_nonneg_right hc1 hw_pos.le
      have ht2 : (((965 / 1000 : ℝ) ^ 2) / (4 * 3.1415 : ℝ)) * w ^ 2 ≤ (8 / 100 : ℝ) * w ^ 2 :=
        mul_le_mul_of_nonneg_right hc2 (sq_nonneg w)
      linarith
    linarith
  calc
    ∑ ρ ∈ Fb, |zeroTerm 16 h z ρ|
      ≤ 2 * (t * Real.exp (-(1036 / 1000 : ℝ) * w)) * (1001 / 1000 : ℝ) * ((1 / 10 : ℝ) * w ^ 2) := by
        have hf1 := mul_le_mul hz_pow hexp16h (Real.exp_pos _).le (by positivity)
        have hf2 : 2 * z ^ (1 - 1 / (10 * Real.log T)) * Real.exp (16 * h) ≤
            2 * (t * Real.exp (-(1036 / 1000 : ℝ) * w)) * (1001 / 1000 : ℝ) := by linarith
        exact hraw.trans (mul_le_mul hf2 hbr (by positivity) (by positivity))
    _ ≤ t * ((201 / 1000 : ℝ) * w ^ 2 * Real.exp (-(1036 / 1000 : ℝ) * w)) := by
        have : 0 ≤ t * w ^ 2 * Real.exp (-(1036 / 1000 : ℝ) * w) := by positivity
        nlinarith

private lemma regime_P3_hc
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    (hzfr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 3 * 10 ^ 12 < ρ.im →
      ρ.re ≤ 1 - 1 / (10 * Real.log ρ.im))
    {t z h w T : ℝ} (ht_pos : 0 < t) (hh0 : 0 < h) (hh50 : h ≤ 1 / 50) (hz1 : 1 ≤ z) (hz_le : z ≤ t)
    (hu9300 : 9300 ≤ Real.log t) (hu_eq : Real.log t = 10 * w ^ 2) (hw_ge : (3049 / 100 : ℝ) ≤ w)
    (hT_def : T = 2 / h) (hT_ge_H : (3 * 10 ^ 12 : ℝ) ≤ T)
    (hlogT_le : Real.log T ≤ (965 / 1000 : ℝ) * w)
    (hlogTu_le : Real.log (T * Real.log t) ≤ (127 / 100 : ℝ) * w)
    (Fc : Finset ℂ) (hFc : ∀ ρ ∈ Fc, T < ρ.im ∧ ρ.im ≤ T * Real.log t) :
    ∑ ρ ∈ Fc, |zeroTerm 16 h z ρ| ≤
      t * ((1 / 3 : ℝ) * w * ((1001 / 2000 : ℝ) ^ 16) * Real.exp (-(787 / 1000 : ℝ) * w)) := by
  have hw_pos : 0 < w := by linarith
  have hT_pos : 0 < T := by linarith
  have hT100 : 100 ≤ T := by linarith
  have hlogTu_pos : 0 < Real.log (T * Real.log t) := Real.log_pos (by nlinarith)
  have hraw := finset_tail_boundB_le hros hh0 hh50 hz1 hT100 (β := 1 - 1 / (10 * Real.log (T * Real.log t))) Fc
    (fun ρ hρ => (hFc ρ hρ).1)
    (fun ρ hρ hre0 hre1 him0 hord => by
      have hζ := riemannZeta_eq_zero_of_order_pos hre0 hre1 hord
      obtain ⟨hlo, hhi⟩ := hFc ρ hρ
      have h1' := hzfr ρ hζ hre0 hre1 (lt_of_le_of_lt hT_ge_H hlo)
      have hlog_le : Real.log ρ.im ≤ Real.log (T * Real.log t) := Real.log_le_log him0 hhi
      have hlog_pos : 0 < Real.log ρ.im := Real.log_pos (by linarith)
      have hinv : 1 / (10 * Real.log (T * Real.log t)) ≤ 1 / (10 * Real.log ρ.im) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith)
  have hz_pow : z ^ (1 - 1 / (10 * Real.log (T * Real.log t))) ≤ t * Real.exp (-(787 / 1000 : ℝ) * w) := by
    have hexp_pos : 0 ≤ 1 - 1 / (10 * Real.log (T * Real.log t)) := by
      have h1_le : 1 ≤ Real.log (T * Real.log t) :=
        (Real.le_log_iff_exp_le (by positivity)).mpr (by nlinarith [Real.exp_one_lt_d9, hT_ge_H])
      have : 1 / (10 * Real.log (T * Real.log t)) ≤ 1 / 10 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    have h1' : z ^ (1 - 1 / (10 * Real.log (T * Real.log t))) ≤ t ^ (1 - 1 / (10 * Real.log (T * Real.log t))) :=
      Real.rpow_le_rpow (by linarith) hz_le hexp_pos
    have h2' : t ^ (1 - 1 / (10 * Real.log (T * Real.log t))) = t * Real.exp (-Real.log t / (10 * Real.log (T * Real.log t))) := by
      rw [Real.rpow_def_of_pos ht_pos]
      have : Real.log t * (1 - 1 / (10 * Real.log (T * Real.log t))) =
          Real.log t + -Real.log t / (10 * Real.log (T * Real.log t)) := by ring
      rw [this, Real.exp_add, Real.exp_log ht_pos]
    have h3' : -Real.log t / (10 * Real.log (T * Real.log t)) ≤ -(787 / 1000 : ℝ) * w := by
      have hdiv : (787 / 1000 : ℝ) * w ≤ Real.log t / (10 * Real.log (T * Real.log t)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hlogTu_le, hw_pos, hu_eq]
      linarith [show -Real.log t / (10 * Real.log (T * Real.log t)) =
        -(Real.log t / (10 * Real.log (T * Real.log t))) by ring]
    calc
      z ^ (1 - 1 / (10 * Real.log (T * Real.log t))) ≤ t * Real.exp (-Real.log t / (10 * Real.log (T * Real.log t))) := by linarith
      _ ≤ t * Real.exp (-(787 / 1000 : ℝ) * w) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3') ht_pos.le
  have hratio : ((1001 / 1000 : ℝ) / h) / T = 1001 / 2000 := by
    rw [hT_def]; field_simp [hh0.ne']; norm_num
  have hrew : ((1 / 3 : ℝ) * Real.log T / T ^ 16) * ((1001 / 1000 : ℝ) / h) ^ 16 =
      (1 / 3 : ℝ) * Real.log T * (1001 / 2000 : ℝ) ^ 16 := by
    rw [← hratio, div_pow]; ring
  rw [mul_assoc, hrew] at hraw
  have hlogT_w : Real.log T ≤ w := by linarith
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  calc
    ∑ ρ ∈ Fc, |zeroTerm 16 h z ρ|
      ≤ (t * Real.exp (-(787 / 1000 : ℝ) * w)) * ((1 / 3 : ℝ) * w * (1001 / 2000 : ℝ) ^ 16) :=
        hraw.trans (mul_le_mul hz_pow (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (by positivity) (by positivity))
    _ = t * ((1 / 3 : ℝ) * w * ((1001 / 2000 : ℝ) ^ 16) * Real.exp (-(787 / 1000 : ℝ) * w)) := by ring

private lemma regime_P3_finset
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    (hrh : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ 3 * 10 ^ 12 →
      ρ.re = 1 / 2 ∧ 14 ≤ ρ.im)
    (hzfr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 3 * 10 ^ 12 < ρ.im →
      ρ.re ≤ 1 - 1 / (10 * Real.log ρ.im))
    {t : ℝ} (ht : Real.exp 20 ≤ t) (hu9300 : 9300 ≤ Real.log t) (F : Finset ℂ) :
    let u := Real.log t
    let w := Real.sqrt (u / 10)
    let h := (1 / 16 : ℝ) * Real.exp (-(17 / 20 : ℝ) * w)
    ∑ ρ ∈ F, |zeroTerm 16 h (t * Real.exp (-(16 : ℝ) * h)) ρ| ≤
      t * (150 * Real.exp (-u / 2) +
        (201 / 1000 : ℝ) * w ^ 2 * Real.exp (-(1036 / 1000 : ℝ) * w) +
        (1 / 3 : ℝ) * w * ((1001 / 2000 : ℝ) ^ 16) * Real.exp (-(787 / 1000 : ℝ) * w) +
        (1 / 3 : ℝ) * ((127 / 100 : ℝ) * w) * ((1001 / (2000 * u)) ^ 16)) := by
  intro u w h
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 20) ht
  have hu_pos : 0 < u := by linarith
  have hw2 : w ^ 2 = u / 10 := Real.sq_sqrt (by positivity)
  have hu_eq : u = 10 * w ^ 2 := by linarith
  have hw_ge : (3049 / 100 : ℝ) ≤ w := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [show (3049 / 100 : ℝ) ^ 2 ≤ 9300 / 10 by norm_num]
  have hw_pos : 0 < w := by linarith
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hexp_hw_le : Real.exp (-(17 / 20 : ℝ) * w) ≤ 1 / (2.7182818283 : ℝ) ^ 25 := by
    rw [show -(17 / 20 : ℝ) * w = -((17 / 20 : ℝ) * w) by ring, Real.exp_neg, one_div]
    apply inv_anti₀ (by positivity)
    have h25 : (2.7182818283 : ℝ) ^ 25 ≤ Real.exp 25 := by
      rw [show Real.exp 25 = (Real.exp 1) ^ 25 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 25
    exact h25.trans (Real.exp_le_exp.mpr (by linarith))
  have hh_small : h ≤ 1 / 1000000 := by
    dsimp [h]
    calc
      (1 / 16 : ℝ) * Real.exp (-(17 / 20 : ℝ) * w) ≤ (1 / 16 : ℝ) * (1 / (2.7182818283 : ℝ) ^ 25) :=
        mul_le_mul_of_nonneg_left hexp_hw_le (by norm_num)
      _ ≤ 1 / 1000000 := by norm_num
  have hh50 : h ≤ 1 / 50 := by linarith
  set z : ℝ := t * Real.exp (-(16 : ℝ) * h)
  have hz_le : z ≤ t := z_le_t ht_pos.le hh0
  have hz1 : 1 ≤ z := by
    have htbig : (485000000 : ℝ) ≤ t := exp_20_gt.trans ht
    have he : 1 - 16 * h ≤ Real.exp (-(16 : ℝ) * h) := by linarith [Real.add_one_le_exp (-(16 : ℝ) * h)]
    dsimp [z]; nlinarith
  have hexp16h : Real.exp (16 * h) ≤ 1001 / 1000 := by
    have h1' := exp_le_inv_one_sub (x := 16 * h) (by linarith)
    have h2' : 1 / (1 - 16 * h) ≤ 1 / (1 - 16 / 1000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith [h1', h2', show (1 : ℝ) / (1 - 16 / 1000000 : ℝ) ≤ 1001 / 1000 by norm_num]
  set T : ℝ := 2 / h
  have hT_eq : T = 32 * Real.exp ((17 / 20 : ℝ) * w) := by
    dsimp [T, h]
    rw [show -(17 / 20 : ℝ) * w = -((17 / 20 : ℝ) * w) by ring, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne']
    ring
  have hT_ge_H : (3 * 10 ^ 12 : ℝ) ≤ T := by
    rw [hT_eq]
    have hle : (2.7182818283 : ℝ) ^ 25 * (248 / 100 : ℝ) ≤ Real.exp ((17 / 20 : ℝ) * w) :=
      exp_2591_gt.trans (Real.exp_le_exp.mpr (by linarith))
    have hnum : (3 * 10 ^ 12 : ℝ) ≤ 32 * ((2.7182818283 : ℝ) ^ 25 * (248 / 100 : ℝ)) := by norm_num
    nlinarith
  have hT_pos : 0 < T := by linarith
  have hlogT_eq : Real.log T = 5 * Real.log 2 + (17 / 20 : ℝ) * w := by
    rw [hT_eq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have hlogT_le : Real.log T ≤ (965 / 1000 : ℝ) * w := by
    rw [hlogT_eq]
    have h2 := Real.log_two_lt_d9
    nlinarith
  have hlogTu_le : Real.log (T * u) ≤ (127 / 100 : ℝ) * w := by
    rw [Real.log_mul hT_pos.ne' hu_pos.ne', hu_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    have hlogw : Real.log w ≤ 242 / 100 + w / 30 := by
      have hdiv := Real.log_le_sub_one_of_pos (show 0 < w / 30 by positivity)
      rw [Real.log_div hw_pos.ne' (by norm_num)] at hdiv
      linarith [log_30_le]
    linarith [log_10_le]
  have hlogTu_pos : 0 < Real.log (T * u) := Real.log_pos (by nlinarith)
  set Fa := F.filter (fun ρ => ρ.im ≤ 3 * 10 ^ 12)
  set Fb := F.filter (fun ρ => 3 * 10 ^ 12 < ρ.im ∧ ρ.im ≤ T)
  set Fc := F.filter (fun ρ => T < ρ.im ∧ ρ.im ≤ T * u)
  set Fd := F.filter (fun ρ => T * u < ρ.im)
  have hsplit1 : ∑ ρ ∈ F, |zeroTerm 16 h z ρ| =
      (∑ ρ ∈ Fa, |zeroTerm 16 h z ρ|) + (∑ ρ ∈ F.filter (fun ρ => ¬ ρ.im ≤ 3 * 10 ^ 12), |zeroTerm 16 h z ρ|) :=
    (Finset.sum_filter_add_sum_filter_not F _ _).symm
  have hsplit2 : ∑ ρ ∈ F.filter (fun ρ => ¬ ρ.im ≤ 3 * 10 ^ 12), |zeroTerm 16 h z ρ| =
      (∑ ρ ∈ Fb, |zeroTerm 16 h z ρ|) + (∑ ρ ∈ F.filter (fun ρ => ¬ ρ.im ≤ T), |zeroTerm 16 h z ρ|) := by
    have hsub := (Finset.sum_filter_add_sum_filter_not (F.filter (fun ρ => ¬ ρ.im ≤ 3 * 10 ^ 12))
      (fun ρ => ρ.im ≤ T) (fun ρ => |zeroTerm 16 h z ρ|)).symm
    rw [hsub]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext ρ; simp [Fb, not_le, and_assoc]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext ρ; simp [not_le]
      intro _ hgt; linarith
  have hsplit3 : ∑ ρ ∈ F.filter (fun ρ => ¬ ρ.im ≤ T), |zeroTerm 16 h z ρ| =
      (∑ ρ ∈ Fc, |zeroTerm 16 h z ρ|) + (∑ ρ ∈ Fd, |zeroTerm 16 h z ρ|) := by
    have hsub := (Finset.sum_filter_add_sum_filter_not (F.filter (fun ρ => ¬ ρ.im ≤ T))
      (fun ρ => ρ.im ≤ T * u) (fun ρ => |zeroTerm 16 h z ρ|)).symm
    rw [hsub]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext ρ; simp [Fc, not_le, and_assoc]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext ρ; simp [Fd, not_le]
      intro _ hgt; nlinarith
  rw [hsplit1, hsplit2, hsplit3]
  have ha_bd := finset_rh_H_le hros hrh hh0 hz1 hz_le hexp16h Fa (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
  have hb_bd := regime_P3_hb hros hzfr ht_pos hh0 hz1 hz_le hexp16h hu_eq hw_ge hT_ge_H hlogT_le Fb
    (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
  have hc_bd := regime_P3_hc hros hzfr ht_pos hh0 hh50 hz1 hz_le hu9300 hu_eq hw_ge rfl hT_ge_H hlogT_le hlogTu_le Fc
    (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
  have hd_bd : ∑ ρ ∈ Fd, |zeroTerm 16 h z ρ| ≤
      t * ((1 / 3 : ℝ) * ((127 / 100 : ℝ) * w) * ((1001 / (2000 * u)) ^ 16)) := by
    have hraw := finset_tail_boundB_le hros hh0 hh50 hz1 (A := T * u) (β := 1) (by nlinarith) Fd
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
      (fun _ _ _ hre1 _ _ => hre1.le)
    rw [Real.rpow_one] at hraw
    have hratio : ((1001 / 1000 : ℝ) / h) / (T * u) = 1001 / (2000 * u) := by
      dsimp [T]; field_simp [hh0.ne', hu_pos.ne']; ring
    have hrew : ((1 / 3 : ℝ) * Real.log (T * u) / (T * u) ^ 16) * ((1001 / 1000 : ℝ) / h) ^ 16 =
        (1 / 3 : ℝ) * Real.log (T * u) * (1001 / (2000 * u)) ^ 16 := by
      rw [← hratio, div_pow]; ring
    rw [mul_assoc, hrew] at hraw
    exact hraw.trans (mul_le_mul hz_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (by positivity) ht_pos.le)
  linarith

private lemma regime_P3
    (h1 : ∀ z h : ℝ, 1000 ≤ z → 0 < h → h ≤ 1 / 100 →
      |iterAvg 16 h Chebyshev.psi z - z * (Real.sinh h / h) ^ 16 +
        ∑' ρ : ℂ, zeroTerm 16 h z ρ| ≤ 3)
    (hros : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T)
    (hrh : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ 3 * 10 ^ 12 →
      ρ.re = 1 / 2 ∧ 14 ≤ ρ.im)
    (hzfr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 3 * 10 ^ 12 < ρ.im →
      ρ.re ≤ 1 - 1 / (10 * Real.log ρ.im))
    {t : ℝ} (ht : Real.exp 20 ≤ t) (hu9300 : 9300 ≤ Real.log t) :
    t - 9 * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t := by
  set u := Real.log t
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 20) ht
  have hu_pos : 0 < u := by linarith
  set w : ℝ := Real.sqrt (u / 10)
  have hw2 : w ^ 2 = u / 10 := Real.sq_sqrt (by positivity)
  have hu_eq : u = 10 * w ^ 2 := by linarith
  have hw_ge : (3049 / 100 : ℝ) ≤ w := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [show (3049 / 100 : ℝ) ^ 2 ≤ 9300 / 10 by norm_num]
  have hw_pos : 0 < w := by linarith
  set h : ℝ := (1 / 16 : ℝ) * Real.exp (-(17 / 20 : ℝ) * w)
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hh100 : h ≤ 1 / 100 := by
    dsimp [h]
    have hle : Real.exp (-(17 / 20 : ℝ) * w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h25 : Real.exp (-(17 / 20 : ℝ) * w) ≤ 1 / (2.7182818283 : ℝ) ^ 25 := by
      rw [show -(17 / 20 : ℝ) * w = -((17 / 20 : ℝ) * w) by ring, Real.exp_neg, one_div]
      apply inv_anti₀ (by positivity)
      have h1' : (2.7182818283 : ℝ) ^ 25 ≤ Real.exp 25 := by
        rw [show Real.exp 25 = (Real.exp 1) ^ 25 by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 25
      exact h1'.trans (Real.exp_le_exp.mpr (by linarith))
    calc
      (1 / 16 : ℝ) * Real.exp (-(17 / 20 : ℝ) * w) ≤ (1 / 16 : ℝ) * (1 / (2.7182818283 : ℝ) ^ 25) :=
        mul_le_mul_of_nonneg_left h25 (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  apply psi_lower_from_zero_bound h1 ht hh0 hh100
  have h3 := three_div_t_le ht
  have h16h_eq : 16 * h = Real.exp (-(17 / 20 : ℝ) * w) := by dsimp [h]; ring
  have hshift_bd : 16 * h ≤ (46 / 10 : ℝ) / u ^ 3 := by
    rw [h16h_eq, hu_eq, le_div_iff₀ (by positivity)]
    have hrew : Real.exp (-(17 / 20 : ℝ) * w) * (10 * w ^ 2) ^ 3 =
        1000 * (w ^ 6 * Real.exp (-(17 / 20 : ℝ) * w)) := by ring
    rw [hrew]
    have hdec := pow_mul_exp_neg_le (k := 6) (c := 17 / 20) (w₀ := 3049 / 100) (w := w)
      (by decide) (by norm_num) (by norm_num) hw_ge (by norm_num)
    have hexp259 : Real.exp (-(17 / 20 : ℝ) * (3049 / 100)) ≤ 1 / ((2.7182818283 : ℝ) ^ 25 * (248 / 100)) := by
      rw [show -(17 / 20 : ℝ) * (3049 / 100) = -((17 / 20 : ℝ) * (3049 / 100)) by ring, Real.exp_neg, one_div]
      apply inv_anti₀ (by positivity)
      exact exp_2591_gt.trans (Real.exp_le_exp.mpr (by norm_num))
    calc
      1000 * (w ^ 6 * Real.exp (-(17 / 20 : ℝ) * w))
        ≤ 1000 * ((3049 / 100 : ℝ) ^ 6 * (1 / ((2.7182818283 : ℝ) ^ 25 * (248 / 100)))) :=
          mul_le_mul_of_nonneg_left (hdec.trans (mul_le_mul_of_nonneg_left hexp259 (by positivity))) (by norm_num)
      _ ≤ 46 / 10 := by norm_num
  have hrem_goal : t * ((439 / 100 : ℝ) / u ^ 3) ≤ t * (9 / u ^ 3 - 16 * h) - 3 := by
    have h3' : 3 ≤ (1 / 1000 : ℝ) * (t / u ^ 3) := by
      have : (1 / 1000 : ℝ) * t / u ^ 3 = (1 / 1000 : ℝ) * (t / u ^ 3) := by ring
      linarith
    have h1' : t * ((44 / 10 : ℝ) / u ^ 3) ≤ t * (9 / u ^ 3 - 16 * h) := by
      apply mul_le_mul_of_nonneg_left _ ht_pos.le
      have : (9 : ℝ) / u ^ 3 - (46 / 10 : ℝ) / u ^ 3 = (44 / 10 : ℝ) / u ^ 3 := by ring
      linarith
    have h2' : t * ((439 / 100 : ℝ) / u ^ 3) = (439 / 100 : ℝ) * (t / u ^ 3) := by ring
    have h4' : t * ((44 / 10 : ℝ) / u ^ 3) = (44 / 10 : ℝ) * (t / u ^ 3) := by ring
    rw [h2']; rw [h4'] at h1'
    have : 0 ≤ t / u ^ 3 := by positivity
    nlinarith
  refine (tsum_zeroTerm_le_of_finset_bound (regime_P3_finset hros hrh hzfr ht hu9300)).trans (le_trans ?_ hrem_goal)
  apply mul_le_mul_of_nonneg_left _ ht_pos.le
  have ht1 : 150 * Real.exp (-u / 2) ≤ (1 / 100 : ℝ) / u ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have hdec60 := pow_mul_exp_neg_le (k := 3) (c := 1 / 2) (w₀ := 60) (w := u)
      (by decide) (by norm_num) (by norm_num) (by linarith) (by norm_num)
    have hrew3 : -(1 / 2 : ℝ) * u = -u / 2 := by ring
    have hrew4 : -(1 / 2 : ℝ) * 60 = -30 := by ring
    rw [hrew3, hrew4] at hdec60
    have hexp30 : Real.exp (-30) ≤ 1 / (2.7182818283 : ℝ) ^ 30 := by
      rw [Real.exp_neg, one_div]
      apply inv_anti₀ (by positivity)
      rw [show Real.exp 30 = (Real.exp 1) ^ 30 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 30
    have h1' : 150 * Real.exp (-u / 2) * u ^ 3 = 150 * (u ^ 3 * Real.exp (-u / 2)) := by ring
    rw [h1']
    calc
      150 * (u ^ 3 * Real.exp (-u / 2)) ≤ 150 * (60 ^ 3 * (1 / (2.7182818283 : ℝ) ^ 30)) :=
        mul_le_mul_of_nonneg_left (hdec60.trans (mul_le_mul_of_nonneg_left hexp30 (by positivity))) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have ht2 : (201 / 1000 : ℝ) * w ^ 2 * Real.exp (-(1036 / 1000 : ℝ) * w) ≤ 3 / u ^ 3 := by
    rw [hu_eq, le_div_iff₀ (by positivity)]
    have hrew : (201 / 1000 : ℝ) * w ^ 2 * Real.exp (-(1036 / 1000 : ℝ) * w) * (10 * w ^ 2) ^ 3 =
        201 * (w ^ 8 * Real.exp (-(1036 / 1000 : ℝ) * w)) := by ring
    rw [hrew]
    have hdec := pow_mul_exp_neg_le (k := 8) (c := 1036 / 1000) (w₀ := 3049 / 100) (w := w)
      (by decide) (by norm_num) (by norm_num) hw_ge (by norm_num)
    have hexp315 : Real.exp (-(1036 / 1000 : ℝ) * (3049 / 100)) ≤ 1 / ((2.7182818283 : ℝ) ^ 31 * (178 / 100)) := by
      rw [show -(1036 / 1000 : ℝ) * (3049 / 100) = -((1036 / 1000 : ℝ) * (3049 / 100)) by ring, Real.exp_neg, one_div]
      apply inv_anti₀ (by positivity)
      exact exp_3158_gt.trans (Real.exp_le_exp.mpr (by norm_num))
    calc
      201 * (w ^ 8 * Real.exp (-(1036 / 1000 : ℝ) * w))
        ≤ 201 * ((3049 / 100 : ℝ) ^ 8 * (1 / ((2.7182818283 : ℝ) ^ 31 * (178 / 100)))) :=
          mul_le_mul_of_nonneg_left (hdec.trans (mul_le_mul_of_nonneg_left hexp315 (by positivity))) (by norm_num)
      _ ≤ 3 := by norm_num
  have ht3 : (1 / 3 : ℝ) * w * ((1001 / 2000 : ℝ) ^ 16) * Real.exp (-(787 / 1000 : ℝ) * w) ≤ (1 / 10 : ℝ) / u ^ 3 := by
    rw [hu_eq, le_div_iff₀ (by positivity)]
    have hrew : (1 / 3 : ℝ) * w * ((1001 / 2000 : ℝ) ^ 16) * Real.exp (-(787 / 1000 : ℝ) * w) * (10 * w ^ 2) ^ 3 =
        ((1000 / 3 : ℝ) * (1001 / 2000 : ℝ) ^ 16) * (w ^ 7 * Real.exp (-(787 / 1000 : ℝ) * w)) := by ring
    rw [hrew]
    have hdec := pow_mul_exp_neg_le (k := 7) (c := 787 / 1000) (w₀ := 3049 / 100) (w := w)
      (by decide) (by norm_num) (by norm_num) hw_ge (by norm_num)
    have hexp23 : Real.exp (-(787 / 1000 : ℝ) * (3049 / 100)) ≤ 1 / (2.7182818283 : ℝ) ^ 23 := by
      rw [show -(787 / 1000 : ℝ) * (3049 / 100) = -((787 / 1000 : ℝ) * (3049 / 100)) by ring, Real.exp_neg, one_div]
      apply inv_anti₀ (by positivity)
      have h23 : (2.7182818283 : ℝ) ^ 23 ≤ Real.exp 23 := by
        rw [show Real.exp 23 = (Real.exp 1) ^ 23 by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 23
      exact h23.trans (Real.exp_le_exp.mpr (by norm_num))
    calc
      ((1000 / 3 : ℝ) * (1001 / 2000 : ℝ) ^ 16) * (w ^ 7 * Real.exp (-(787 / 1000 : ℝ) * w))
        ≤ ((1000 / 3 : ℝ) * (1001 / 2000 : ℝ) ^ 16) * ((3049 / 100 : ℝ) ^ 7 * (1 / (2.7182818283 : ℝ) ^ 23)) :=
          mul_le_mul_of_nonneg_left (hdec.trans (mul_le_mul_of_nonneg_left hexp23 (by positivity))) (by positivity)
      _ ≤ 1 / 10 := by norm_num
  have ht4 : (1 / 3 : ℝ) * ((127 / 100 : ℝ) * w) * ((1001 / (2000 * u)) ^ 16) ≤ (1 / 100 : ℝ) / u ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have hw_le_u : w ≤ u := by nlinarith [hw_ge]
    have hpow_le : (1001 / (2000 * u)) ^ 16 * u ^ 4 ≤ (1 / 2000 : ℝ) ^ 16 * (1001 ^ 16) / (9300 : ℝ) ^ 12 := by
      have h1' : (1001 / (2000 * u)) ^ 16 * u ^ 4 = ((1 / 2000 : ℝ) ^ 16 * 1001 ^ 16) / u ^ 12 := by
        rw [div_pow, mul_pow]
        field_simp [hu_pos.ne']
      rw [h1']
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by norm_num) hu9300 12)
    calc
      (1 / 3 : ℝ) * ((127 / 100 : ℝ) * w) * ((1001 / (2000 * u)) ^ 16) * u ^ 3
        ≤ (1 / 3 : ℝ) * ((127 / 100 : ℝ) * u) * ((1001 / (2000 * u)) ^ 16) * u ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_le_u (by norm_num)) (by norm_num))
              (by positivity))
            (by positivity)
      _ = ((1 / 3 : ℝ) * (127 / 100 : ℝ)) * ((1001 / (2000 * u)) ^ 16 * u ^ 4) := by ring
      _ ≤ ((1 / 3 : ℝ) * (127 / 100 : ℝ)) * ((1 / 2000 : ℝ) ^ 16 * 1001 ^ 16 / (9300 : ℝ) ^ 12) :=
          mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hcomb : (1 / 100 : ℝ) / u ^ 3 + 3 / u ^ 3 + (1 / 10 : ℝ) / u ^ 3 + (1 / 100 : ℝ) / u ^ 3 ≤
      (439 / 100 : ℝ) / u ^ 3 := by
    have : (0 : ℝ) ≤ 1 / u ^ 3 := by positivity
    linarith [show (1 / 100 : ℝ) / u ^ 3 + 3 / u ^ 3 + (1 / 10 : ℝ) / u ^ 3 + (1 / 100 : ℝ) / u ^ 3 =
      (312 / 100 : ℝ) * (1 / u ^ 3) by ring,
      show (439 / 100 : ℝ) / u ^ 3 = (439 / 100 : ℝ) * (1 / u ^ 3) by ring]
  linarith

/- Part 7: Public hypotheses and main theorem -/

/-- Finite verified lower bound on `Chebyshev.theta` over `1048576 ≤ t ≤ Real.exp 20`. -/
def H1 : Prop :=
  ∀ t : ℝ, 1048576 ≤ t → t ≤ Real.exp 20 →
    t - (1 / 2 : ℝ) * t / (Real.log t) ^ 2 ≤ Chebyshev.theta t

/-- Rosser (1941, Theorem 19) / Backlund explicit zero-counting bound for `T ≥ 100`. -/
def H2 : Prop :=
  ∀ T : ℝ, 100 ≤ T →
    |(∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)| <
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588

/-- Smoothed von Mangoldt explicit formula for the 16-fold logarithmic average of `Chebyshev.psi`. -/
def H3 : Prop :=
  ∀ z h : ℝ, 1000 ≤ z → 0 < h → h ≤ 1 / 100 →
    |((fun f x => (1 / (2 * h)) * ∫ u in (-h)..h, f (x * Real.exp u))^[16] Chebyshev.psi) z -
        z * (Real.sinh h / h) ^ 16 +
      ∑' ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im then
        2 * ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
          (((z : ℂ) ^ ρ / ρ) * (Complex.sinh ((h : ℂ) * ρ) / ((h : ℂ) * ρ)) ^ 16).re
      else 0| ≤ 3

/-- Explicit zero-location theorem: finite-height RH up to `3 * 10^12` and classical zero-free region above. -/
def H4 : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im →
    (ρ.im ≤ 3 * 10 ^ 12 → ρ.re = 1 / 2 ∧ 14 ≤ ρ.im) ∧
    (3 * 10 ^ 12 < ρ.im → ρ.re ≤ 1 - 1 / (10 * Real.log ρ.im))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R3.H3 := by
  intro h1 h2 h3 h4 t ht
  rcases le_total t (Real.exp 20) with hle20 | hge20
  · exact (h1 t ht hle20).trans (Chebyshev.theta_le_psi t)
  · have h3' : ∀ z h : ℝ, 1000 ≤ z → 0 < h → h ≤ 1 / 100 →
        |iterAvg 16 h Chebyshev.psi z - z * (Real.sinh h / h) ^ 16 +
          ∑' ρ : ℂ, zeroTerm 16 h z ρ| ≤ 3 := h3
    have h2' : ∀ T : ℝ, 100 ≤ T → |∑' ρ : ℂ, countFn T ρ - mainCount T| < errCount T := h2
    have hrh : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im →
        ρ.im ≤ 3 * 10 ^ 12 → ρ.re = 1 / 2 ∧ 14 ≤ ρ.im :=
      fun ρ hz hre0 hre1 him0 himle => (h4 ρ hz hre0 hre1 him0).1 himle
    have hzfr : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        3 * 10 ^ 12 < ρ.im → ρ.re ≤ 1 - 1 / (10 * Real.log ρ.im) :=
      fun ρ hz hre0 hre1 himgt => (h4 ρ hz hre0 hre1 (by linarith)).2 himgt
    have hpsi3 : t - 9 * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t := by
      rcases le_total (Real.log t) 30 with hu30 | hu30
      · exact regime_P1 h3' h2' hrh hge20 hu30
      · rcases le_total (Real.log t) 9300 with hu9300 | hu9300
        · exact regime_P2 h3' h2' hrh hzfr hge20 hu30 hu9300
        · exact regime_P3 h3' h2' hrh hzfr hge20 hu9300
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 20) hge20
    have hlog20 : (20 : ℝ) ≤ Real.log t := (Real.le_log_iff_exp_le ht_pos).mpr hge20
    have hlog_pos : 0 < Real.log t := by linarith
    have hcmp : 9 * t / (Real.log t) ^ 3 ≤ (1 / 2 : ℝ) * t / (Real.log t) ^ 2 := by
      have hratio : 9 / Real.log t ≤ (1 / 2 : ℝ) := by
        rw [div_le_iff₀ hlog_pos]
        linarith
      have hfac : 9 * t / (Real.log t) ^ 3 = (9 / Real.log t) * (t / (Real.log t) ^ 2) := by
        field_simp [hlog_pos.ne']
      have hfac2 : (1 / 2 : ℝ) * t / (Real.log t) ^ 2 = (1 / 2 : ℝ) * (t / (Real.log t) ^ 2) := by
        ring
      rw [hfac, hfac2]
      exact mul_le_mul_of_nonneg_right hratio (by positivity)
    linarith

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R3_H3_R1
