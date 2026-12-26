import OMAStatements.S_wpc_lang_trotter_conjecture
import Mathlib

/-!
# Fixed traces from a single Laplace transform

Credit: @jangsa

The arithmetic input uses the local factors and envelope idea of
@rautej1 in wpc-lang-trotter-conjecture.R2
(https://github.com/lefttosolve2/open-math-agents/pull/272573).
Here a one-step bound suffices for the narrower interval
D n * (1 ± 1/n). A cofinal trace witness handles the zero case.

The open analytic step is a mean-square estimate over integer scales
on dyadic prefixes. At any fixed relative precision the estimate gives
a good integer sample in each sufficiently large dilated interval.
Monotonicity then gives the transform limit at every real scale.

For each good place with the given trace put u = √p, where p is its residue
size. The analytic input concerns exp(-u/t), with no sharp cutoff. Rescaling
t gives all moments of the measure putting mass (2 log t / t) exp(-u/t)
at exp(-u/t) in the unit interval. Polynomial approximation then allows
continuous tests. Two continuous ramps recover the inclusive cutoff at
exp(-1), with no hypothesis on the mass of any particular atom.

This is the polynomial proof of the Hardy–Littlewood–Karamata Tauberian
theorem for this normalization. The argument derives local finiteness from
a positive transform limit, so the conventions for tsum and ncard on
divergent sums and infinite sets cannot hide an exceptional case.
-/

namespace OMA.R_wpc_lang_trotter_conjecture_R3

open Filter MeasureTheory
open scoped Topology Polynomial

/-- Rescale the same transform at t/(k+1). A positive limit forces
summability eventually, even for an arbitrary index type. -/
theorem rescaled_moments {ι : Type*} (u : ι → ℝ) {C : ℝ} (hc : 0 < C)
    (h : Tendsto (fun t : ℝ => (2 * Real.log t / t) * ∑' i, Real.exp (-u i / t))
      atTop (𝓝 C)) (k : ℕ) :
    (∀ᶠ t : ℝ in atTop, Summable fun i => Real.exp (-u i / t) ^ (k+1)) ∧
    Tendsto (fun t : ℝ => (2 * Real.log t / t) * ∑' i, Real.exp (-u i / t) ^ (k+1))
      atTop (𝓝 (C / (k+1 : ℝ))) := by
  let d : ℝ := k+1
  have hd : 0 < d := by unfold d; positivity
  have ht : Tendsto (fun t : ℝ => t / d) atTop atTop := tendsto_id.atTop_div_const hd
  have hs := h.comp ht
  have e (t : ℝ) (i : ι) : Real.exp (-u i / t) ^ (k+1) = Real.exp (-u i / (t/d)) := by
    rw [← Real.exp_nat_mul, div_div_eq_mul_div]
    push_cast
    unfold d
    ring_nf
  constructor
  · filter_upwards [hs.eventually_ne hc.ne'] with t hne
    simp only [e]
    by_contra hn
    exact hne (by simp [tsum_eq_zero_of_not_summable hn])
  have hl := (tendsto_const_nhds (x := Real.log d)).div_atTop
    (Real.tendsto_log_atTop.comp ht)
  have hl' := ((tendsto_const_nhds (x := (1:ℝ))).add hl).div_const d
  have hl'' := hs.mul hl'
  rw [add_zero, ← mul_div_assoc, mul_one] at hl''
  refine hl''.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually (eventually_gt_atTop (1:ℝ))]
    with t ht0 htd
  have heq : Real.log t = Real.log (t/d) + Real.log d := by
    rw [Real.log_div ht0.ne' hd.ne', sub_add_cancel]
  have hn := (Real.log_pos htd).ne'
  simp only [Function.comp_apply, e, heq]
  field_simp

/-- Integrate any polynomial against the weighted empirical measure. -/
theorem polynomial_test {ι : Type*} (z : ℝ → ι → ℝ) (w : ℝ → ℝ) (C : ℝ)
    (hm : ∀ k : ℕ, (∀ᶠ t : ℝ in atTop, Summable fun i => z t i ^ (k+1)) ∧
      Tendsto (fun t => w t * ∑' i, z t i ^ (k+1)) atTop (𝓝 (C / (k+1 : ℝ))))
    (P : ℝ[X]) :
    (∀ᶠ t in atTop, Summable fun i => z t i * P.eval (z t i)) ∧
    Tendsto (fun t => w t * ∑' i, z t i * P.eval (z t i))
      atTop (𝓝 (C * ∫ x in (0:ℝ)..1, P.eval x)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [Polynomial.eval_add]
    rw [intervalIntegral.integral_add (P.continuous.intervalIntegrable ..)
      (Q.continuous.intervalIntegrable ..), mul_add C]
    constructor
    · filter_upwards [hp.1, hq.1] with t ht hu
      simp_rw [mul_add]
      exact ht.add hu
    · refine (hp.2.add hq.2).congr' ?_
      filter_upwards [hp.1, hq.1] with t ht hu
      simp_rw [mul_add]
      rw [ht.tsum_add hu, mul_add]
  | monomial k a =>
    obtain ⟨hs,hl⟩ := hm k
    have e (x : ℝ) : x * (a * x^k) = a * x^(k+1) := by ring
    simp only [Polynomial.eval_monomial, e]
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, show C * (a * (1 / (k+1:ℝ))) = a * (C / (k+1:ℝ)) by ring]
    refine ⟨hs.mono (fun _ h => h.mul_left a), (hl.const_mul a).congr' ?_⟩
    filter_upwards [hs] with t ht
    rw [ht.tsum_mul_left]
    ring

/-- Uniform approximation with inequalities in both directions. -/
theorem polynomial_brackets (f : ℝ → ℝ) (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ P Q : ℝ[X], (∀ x ∈ Set.Icc (0:ℝ) 1, P.eval x ≤ f x ∧ f x ≤ Q.eval x) ∧
      (∫ x in (0:ℝ)..1, f x) - ε ≤ (∫ x in (0:ℝ)..1, P.eval x) ∧
      (∫ x in (0:ℝ)..1, Q.eval x) ≤ (∫ x in (0:ℝ)..1, f x) + ε := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn (ε / 2)
    (by positivity)
  let P := p - Polynomial.C (ε / 2)
  let Q := p + Polynomial.C (ε / 2)
  have b (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      f x - ε ≤ P.eval x ∧ P.eval x ≤ f x ∧ f x ≤ Q.eval x ∧ Q.eval x ≤ f x + ε := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (hp x hx)
    simp only [P, Q, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_add]
    constructor
    · linarith
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨P,Q,fun x hx => ⟨(b x hx).2.1,(b x hx).2.2.1⟩, ?_, ?_⟩
  · have le := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hf.sub (continuous_const (y := ε))).intervalIntegrable ..)
      (P.continuous.intervalIntegrable ..) (fun x hx => (b x hx).1)
    simp only [Pi.sub_apply] at le
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul] at le
    exact le
  · have le := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (Q.continuous.intervalIntegrable ..)
      ((hf.add (continuous_const (y := ε))).intervalIntegrable ..)
      (fun x hx => (b x hx).2.2.2)
    simp only [Pi.add_apply] at le
    rw [intervalIntegral.integral_add (hf.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul] at le
    exact le

/-- A continuous test that vanishes up to a and equals 1/x from b onwards. -/
theorem continuous_ramp {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ x * f x ∧ x * f x ≤ 1 ∧
        (x ≤ a → x * f x = 0) ∧ (b ≤ x → x * f x = 1)) ∧
      -Real.log b ≤ (∫ x in (0:ℝ)..1, f x) ∧ (∫ x in (0:ℝ)..1, f x) ≤ -Real.log a := by
  let g := fun x : ℝ => min 1 (max 0 ((x-a)/(b-a)))
  let f := fun x : ℝ => g x / max a x
  have hm (x : ℝ) : 0 < max a x := ha.trans_le (le_max_left ..)
  have hc : Continuous f := by
    unfold f
    exact (show Continuous g by unfold g; fun_prop).div (by fun_prop) (fun x => (hm x).ne')
  have h0 (x : ℝ) : 0 ≤ g x :=
    le_min zero_le_one (le_max_left ..)
  have h1 (x : ℝ) : g x ≤ 1 := min_le_left ..
  have hf (x : ℝ) : 0 ≤ f x := div_nonneg (h0 x) (hm x).le
  have lo (x : ℝ) (hx : x ≤ a) : f x = 0 := by
    have h : (x-a)/(b-a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
      (sub_nonneg.mpr hab.le)
    simp [f,g,max_eq_left h]
  have hi (x : ℝ) (hx : b ≤ x) : f x = 1/x := by
    have h := (le_div_iff₀ (sub_pos.mpr hab)).mpr
      (show 1 * (b-a) ≤ x-a by linarith)
    have hl : 1 ≤ max 0 ((x-a)/(b-a)) := h.trans (le_max_right ..)
    simp only [f,g,min_eq_left hl,max_eq_right (hab.le.trans hx)]
  refine ⟨f,hc,?_,?_,?_⟩
  · intro x hx
    refine ⟨mul_nonneg hx (hf x), ?_, fun hx => by rw [lo x hx,mul_zero], fun h => ?_⟩
    · rw [show f x = _ from rfl, ← mul_div_assoc, div_le_iff₀ (hm x), one_mul]
      exact (mul_le_of_le_one_right hx (h1 x)).trans (le_max_right ..)
    · rw [hi x h, mul_one_div, div_self ((ha.trans hab).trans_le h).ne']
  · have hsub := intervalIntegral.integral_mono_interval (μ := volume)
      (ha.trans hab).le hb le_rfl (Filter.Eventually.of_forall hf)
      (hc.intervalIntegrable 0 1)
    have heq : (∫ x in b..(1:ℝ), f x) = -Real.log b := by
      rw [intervalIntegral.integral_congr (g := fun x : ℝ => x⁻¹) (by
        intro x hx
        rw [Set.uIcc_of_le hb] at hx
        rw [hi x hx.1, one_div]), integral_inv_of_pos (ha.trans hab) zero_lt_one,
        one_div, Real.log_inv]
    exact heq ▸ hsub
  · have ha1 := hab.le.trans hb
    have hlo : (∫ x in (0:ℝ)..a, f x) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (by
        intro x hx
        rw [Set.uIcc_of_le ha.le] at hx
        exact lo x hx.2)]
      simp
    have inv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ha1]
      exact continuousOn_id.inv₀ (fun x hx => (ha.trans_le hx.1).ne')
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a 1), hlo, zero_add]
    have hsub := intervalIntegral.integral_mono_on ha1 (hc.intervalIntegrable a 1) inv
      (fun x hx => by
        change g x / max a x ≤ x⁻¹
        rw [max_eq_right hx.1, ← one_div]
        exact div_le_div_of_nonneg_right (h1 x) (ha.le.trans hx.1))
    rw [integral_inv_of_pos ha zero_lt_one, one_div, Real.log_inv] at hsub
    exact hsub

/-- Simultaneous polynomial bounds at the jump. The endpoint is counted. -/
theorem cutoff_polynomials {C l r : ℝ} (hc : 0 < C) (hl : l < C) (hr : C < r) :
    ∃ P Q : ℝ[X], (∀ x ∈ Set.Icc (0:ℝ) 1,
      x * P.eval x ≤ (if Real.exp (-1) ≤ x then 1 else 0) ∧
      (if Real.exp (-1) ≤ x then 1 else 0) ≤ x * Q.eval x) ∧
      l < C * (∫ x in (0:ℝ)..1, P.eval x) ∧
      C * (∫ x in (0:ℝ)..1, Q.eval x) < r := by
  have low : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), l < C * (1 - e - e) := by
    have H : Tendsto (fun e : ℝ => C * (1-e-e)) (𝓝[>] 0) (𝓝 C) := by
      simpa using (show Continuous (fun e : ℝ => C * (1-e-e)) by fun_prop).continuousWithinAt
        (s := Set.Ioi 0) (x := 0) |>.tendsto
    exact H.eventually_const_lt hl
  have high : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), C * (1 + e + e) < r := by
    have H : Tendsto (fun e : ℝ => C * (1+e+e)) (𝓝[>] 0) (𝓝 C) := by
      simpa using (show Continuous (fun e : ℝ => C * (1+e+e)) by fun_prop).continuousWithinAt
        (s := Set.Ioi 0) (x := 0) |>.tendsto
    exact H.eventually_lt_const hr
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨e,⟨he,hlt⟩,h₁,h₂⟩ := (he.and (low.and high)).exists
  obtain ⟨f,hf,fh,fl,_⟩ := continuous_ramp (Real.exp_pos (-1))
    (Real.exp_lt_exp.mpr (show (-1:ℝ) < -1+e by linarith))
    (Real.exp_le_one_iff.mpr (by linarith))
  obtain ⟨g,hg,gh,_,gu⟩ := continuous_ramp (Real.exp_pos (-1-e))
    (Real.exp_lt_exp.mpr (show -1-e < (-1:ℝ) by linarith))
    (Real.exp_le_one_iff.mpr (by norm_num))
  obtain ⟨P,_,hp,hp',_⟩ := polynomial_brackets f hf he
  obtain ⟨_,Q,hq,_,hq'⟩ := polynomial_brackets g hg he
  rw [Real.log_exp] at fl gu
  refine ⟨P,Q,?_,h₁.trans_le (mul_le_mul_of_nonneg_left (by linarith) hc.le),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) hc.le) h₂⟩
  intro x hx
  have F := fh x hx.1
  have G := gh x hx.1
  refine ⟨(mul_le_mul_of_nonneg_left (hp x hx).1 hx.1).trans ?_,
    le_trans ?_ (mul_le_mul_of_nonneg_left (hq x hx).2 hx.1)⟩
  · split
    · exact F.2.1
    · exact (F.2.2.1 (by order)).le
  · split
    · exact (G.2.2.2 (by assumption)).ge
    · exact G.1

/-- A sharp counting asymptotic from one Laplace asymptotic.
The atoms can have repetitions. -/
theorem laplace_count {ι : Type*} (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    {C : ℝ} (hc : 0 < C)
    (h : Tendsto (fun t : ℝ => (2 * Real.log t / t) * ∑' i, Real.exp (-u i / t))
      atTop (𝓝 C)) :
    Tendsto (fun t : ℝ => (2 * Real.log t / t) * ({i | u i ≤ t}.ncard : ℝ))
      atTop (𝓝 C) := by
  classical
  let z (t : ℝ) (i : ι) := Real.exp (-u i / t)
  let w (t : ℝ) := 2 * Real.log t / t
  have both (l r : ℝ) (hl : l < C) (hr : C < r) :
      ∀ᶠ t : ℝ in atTop, l < w t * ({i | u i ≤ t}.ncard : ℝ) ∧
        w t * ({i | u i ≤ t}.ncard : ℝ) < r := by
    obtain ⟨P,Q,hbox,hP,hQ⟩ := cutoff_polynomials hc hl hr
    have hm := rescaled_moments u hc h
    obtain ⟨ps,pl⟩ := polynomial_test z w C hm P
    obtain ⟨qs,ql⟩ := polynomial_test z w C hm Q
    filter_upwards [eventually_gt_atTop (1:ℝ), ps, qs, pl.eventually_const_lt hP,
      ql.eventually_lt_const hQ, (hm 0).1] with t ht hp hq h₁ h₂ hs
    have hpos : 0 < t := zero_lt_one.trans ht
    have hw : 0 ≤ w t := div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ht.le)) hpos.le
    have iff' (i : ι) : Real.exp (-1) ≤ z t i ↔ u i ≤ t := by
      rw [show z t i = Real.exp (-u i / t) by rfl, Real.exp_le_exp, le_div_iff₀ hpos]
      constructor <;> intro hi <;> linarith
    have hz : Summable (z t) := by simpa [z] using hs
    have fin : {i | u i ≤ t}.Finite := by
      have aux := hz.tendsto_cofinite_zero.eventually_lt_const (Real.exp_pos (-1))
      simpa only [eventually_iff, mem_cofinite, Set.compl_ofPred, not_lt, iff'] using aux
    let f (i : ι) : ℝ := if u i ≤ t then 1 else 0
    have hzero (i : ι) (hi : i ∉ fin.toFinset) : f i = 0 := by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
      exact if_neg hi
    have fs : Summable f := summable_of_ne_finset_zero hzero
    have feq : (∑' i, f i) = ({i | u i ≤ t}.ncard : ℝ) := by
      rw [tsum_eq_sum hzero, Set.ncard_eq_toFinset_card _ fin,
        Finset.sum_congr (f := f) rfl (g := fun _ => (1:ℝ)) (fun i hi => if_pos (show u i ≤ t from fin.mem_toFinset.mp hi))]
      simp
    have cmp (i : ι) : z t i * P.eval (z t i) ≤ f i ∧ f i ≤ z t i * Q.eval (z t i) := by
      have m : z t i ∈ Set.Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hu i)) hpos.le)⟩
      simpa only [iff' i, f] using hbox _ m
    rw [← feq]
    exact ⟨h₁.trans_le (mul_le_mul_of_nonneg_left (hp.tsum_le_tsum (fun i => (cmp i).1) fs) hw),
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (fs.tsum_le_tsum (fun i => (cmp i).2) hq) hw) h₂⟩
  exact tendsto_order.mpr ⟨fun l hl => (both _ _ hl (lt_add_one C)).mono fun _ hx => hx.1,
    fun r hr => (both _ _ hc hr).mono fun _ hx => hx.2⟩

/-- Small mean-square errors on dyadic prefixes, measured against a different
finite-level approximation for each tolerance, give a good integer sample
in every sufficiently large dilate of [a,b) for 0 < a < b. -/
theorem dyadic_samples {B D : ℕ → ℝ} {C : ℝ}
    (hd : Tendsto D atTop (𝓝 C))
    (h : ∃ᶠ n : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      (∑ m ∈ Finset.Ico (1:ℕ) (2^j), (B m - D n)^2) ≤ (2:ℝ)^j / n)
    {a b ε : ℝ} (ha : 0 < a) (hb : a < b) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∃ m : ℕ, a*t ≤ (m:ℝ) ∧ (m:ℝ) < b*t ∧ |B m - C| < ε := by
  have hb0 := ha.trans hb
  let q := (ε/2)^2
  have hq : 0 < q := by unfold q; positivity
  have hw : 0 < (b-a)/2 := by linarith
  obtain ⟨n, hn, hn'⟩ := (h.and_eventually
    ((Metric.tendsto_nhds.mp hd (ε/2) (by positivity)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*b / ((b-a)/2*q)))))).exists
  rw [Real.dist_eq] at hn'
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hn
  have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn'.2
  have ht₁ : Tendsto (fun t : ℝ => b*t) atTop atTop :=
    tendsto_id.const_mul_atTop hb0
  filter_upwards [ht₁.eventually (eventually_ge_atTop ((2:ℝ)^J)),
    (tendsto_id.const_mul_atTop hw).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℝ)] with t ht ht' ht0
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans ht)
    (by norm_num : (1:ℝ) < 2)
  have hj : J ≤ k+1 := by
    by_contra! lt
    exact hk'.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) lt.le).trans ht)
  let I := Finset.Ico ⌈a*t⌉₊ ⌈b*t⌉₊
  have mem (m : ℕ) (hm : m ∈ I) : a*t ≤ (m:ℝ) ∧ (m:ℝ) < b*t := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hm
    exact ⟨Nat.ceil_le.mp h₁, lt_of_not_ge fun le => h₂.not_ge (Nat.ceil_le.mpr le)⟩
  have sub : I ⊆ Finset.Ico (1:ℕ) (2^(k+1)) := by
    intro m hm
    refine Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt ?_, ?_⟩
    · exact_mod_cast (mul_pos ha ht0).trans_le (mem m hm).1
    exact_mod_cast (mem m hm).2.trans hk'
  have num : (b-a)/2*t ≤ (I.card : ℝ) := by
    have hce := Nat.ceil_mono (mul_le_mul_of_nonneg_right hb.le ht0.le)
    unfold I
    rw [Nat.card_Ico, Nat.cast_sub hce]
    change 1 ≤ (b-a)/2*t at ht'
    linarith [Nat.le_ceil (b*t), Nat.ceil_lt_add_one (mul_nonneg ha.le ht0.le)]
  by_contra! bad
  have sq (m : ℕ) (hm : m ∈ I) : q ≤ (B m - D n)^2 := by
    have h₀ := bad m (mem m hm).1 (mem m hm).2
    have h₁ : ε/2 ≤ |B m - D n| := by
      linarith [abs_sub_le (B m) (D n) C, hn'.1]
    unfold q
    rw [← sq_abs (B m - D n)]
    exact pow_le_pow_left₀ (by positivity) h₁ _
  have hi := (Finset.sum_le_sum sq).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans (hJ _ hj))
  rw [Finset.sum_const, nsmul_eq_mul] at hi
  have ho := (div_lt_iff₀ (mul_pos hw hq)).mp hn'.2
  have hfinal : (2:ℝ)^(k+1) < (b-a)/2*t*q*n := by
    rw [pow_succ]
    nlinarith only [mul_lt_mul_of_pos_right ho ht0, hk]
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right num hq.le).trans hi))
    ((div_lt_iff₀ hn0).mpr hfinal)

/-- Monotonicity of the unnormalized quantity fills all gaps, including
between consecutive integer scales. -/
theorem from_samples (B : ℝ → ℝ) {C : ℝ} (hc : 0 < C)
    (h : ∀ ⦃a b ε : ℝ⦄, 0 < a → a < b → 0 < ε →
      ∀ᶠ t : ℝ in atTop, ∃ m : ℕ, a*t ≤ (m:ℝ) ∧ (m:ℝ) < b*t ∧ |B m - C| < ε)
    (hmono : ∀ x y : ℝ, 1 ≤ x → x ≤ y → x * B x ≤ y * B y) :
    Tendsto B atTop (𝓝 C) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hl hc)
    have hs0 : 0 < s := (le_max_right l 0).trans_lt hs
    obtain ⟨a,ha,ha'⟩ := exists_between ((div_lt_one hs0).mpr hs)
    have ha0 := (div_nonneg (le_max_right l 0) hs0.le).trans_lt ha
    have hla := (le_max_left l 0).trans_lt ((div_lt_iff₀ hs0).mp ha)
    filter_upwards [h ha0 ha' (sub_pos.mpr hs'),
      (tendsto_id.const_mul_atTop ha0).eventually (eventually_ge_atTop 1),
      eventually_gt_atTop (0:ℝ)] with t ht hat ht0
    obtain ⟨m,hm,hm',hm''⟩ := ht
    have hm1 : 1 ≤ (m:ℝ) := le_trans hat hm
    rw [one_mul] at hm'
    have hsB : s < B m := by linarith [(abs_lt.mp hm'').1]
    apply lt_of_mul_lt_mul_left _ ht0.le
    calc
      t*l < t*(a*s) := mul_lt_mul_of_pos_left hla ht0
      _ = (a*t)*s := by ring
      _ ≤ (m:ℝ)*s := mul_le_mul_of_nonneg_right hm hs0.le
      _ < (m:ℝ)*B m := mul_lt_mul_of_pos_left hsB (zero_lt_one.trans_le hm1)
      _ ≤ t*B t := hmono _ _ hm1 hm'.le
  · intro r hr
    obtain ⟨s,hs,hs'⟩ := exists_between hr
    have hs0 := hc.trans hs
    obtain ⟨b,hb,hb'⟩ := exists_between ((one_lt_div hs0).mpr hs')
    filter_upwards [h zero_lt_one hb (sub_pos.mpr hs), eventually_ge_atTop (1:ℝ)] with t ht ht1
    obtain ⟨m,hm,hm',hm''⟩ := ht
    rw [one_mul] at hm
    have ht0 := zero_lt_one.trans_le ht1
    have hsB : B m < s := by linarith [(abs_lt.mp hm'').2]
    apply lt_of_mul_lt_mul_left _ ht0.le
    calc
      t*B t ≤ (m:ℝ)*B m := hmono _ _ ht1 hm
      _ ≤ (m:ℝ)*s := mul_le_mul_of_nonneg_left hsB.le (Nat.cast_nonneg _)
      _ < b*t*s := mul_lt_mul_of_pos_right hm' hs0
      _ = t*(b*s) := by ring
      _ < t*r := mul_lt_mul_of_pos_left ((lt_div_iff₀ hs0).mp hb') ht0

/-- A single family of mean-square bounds for a smooth kernel suffices.
No summability or local finiteness assumptions are necessary. -/
theorem dyadic_laplace {ι : Type*} (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    {C : ℝ} (hc : 0 < C) {D : ℕ → ℝ} (hd : Tendsto D atTop (𝓝 C))
    (h : ∃ᶠ n : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      (∑ m ∈ Finset.Ico (1:ℕ) (2^j), (2 * Real.log m / m *
        (∑' i, Real.exp (-u i / m)) - D n)^2) ≤ (2:ℝ)^j / n) :
    Tendsto (fun t : ℝ => (2 * Real.log t / t) * ({i | u i ≤ t}.ncard : ℝ))
      atTop (𝓝 C) := by
  let z (t : ℝ) (i : ι) := Real.exp (-u i / t)
  let B (t : ℝ) := 2 * Real.log t / t * ∑' i, z t i
  have sample := @dyadic_samples (fun m => B m) D C hd h
  have pos (t : ℝ) (i : ι) : 0 ≤ z t i := (Real.exp_pos _).le
  have mono (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (i : ι) : z x i ≤ z y i := by
    unfold z
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (hu i) hx hxy
  have sm (x : ℝ) (hx : 0 < x) : Summable (z x) := by
    obtain ⟨t,⟨m,hm,_,hm'⟩,ht⟩ := ((sample zero_lt_one (by norm_num : (1:ℝ) < 2) hc).and
      (eventually_ge_atTop x)).exists
    rw [one_mul] at hm
    apply Summable.of_nonneg_of_le (pos x) (mono _ _ hx (ht.trans hm))
    by_contra hn
    have eq : B m = 0 := by simp [B, tsum_eq_zero_of_not_summable hn]
    rw [eq, zero_sub, abs_neg, abs_of_pos hc] at hm'
    exact lt_irrefl _ hm'
  apply laplace_count u hu hc
  apply from_samples B hc (@sample)
  intro x y hx hxy
  have hx0 := zero_lt_one.trans_le hx
  have hy0 := hx0.trans_le hxy
  have eq (t : ℝ) (ht : 0 < t) : t * B t = 2 * Real.log t * ∑' i, z t i := by
    unfold B
    field_simp
  rw [eq _ hx0, eq _ hy0]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.log_le_log hx0 hxy) (by norm_num))
    ((sm _ hx0).tsum_le_tsum (mono _ _ hx0 hxy) (sm _ hy0)) (tsum_nonneg (pos x))
    (mul_nonneg (by norm_num) (Real.log_nonneg (hx.trans hxy)))

/-- The adjacent-level estimate gives explicit tail bounds without any
division by a density. This also handles a trace obstruction. -/
theorem density_envelopes (D : ℕ → ℝ) (h0 : ∀ n, 0 ≤ D n)
    (h : ∀ᶠ n : ℕ in atTop, (n:ℝ) * (n+2) * |D (n+1) - D n| ≤ D n) :
    ∃ C : ℝ, 0 ≤ C ∧ Tendsto D atTop (𝓝 C) ∧
      ∀ᶠ n : ℕ in atTop, D n * (1 - 1/(n:ℝ)) ≤ C ∧ C ≤ D n * (1 + 1/(n:ℝ)) := by
  let U (n : ℕ) := D n * (1 + 1/(n:ℝ))
  let L (n : ℕ) := D n * (1 - 1/(n:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 1))
  have mono : MonotoneOn L {n | N ≤ n} := by
    apply monotoneOn_nat_Ici_of_le_succ
    intro n hn
    obtain ⟨hn',hn1⟩ := hN n hn
    have hp : (0:ℝ) < n := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one hn1
    have step : (n:ℝ)^2 * (D n - D (n+1)) ≤ D n := by
      refine le_trans ?_ hn'
      apply (mul_le_mul_of_nonneg_left _ (sq_nonneg (n:ℝ))).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))
      simpa only [neg_sub] using neg_le_abs (D (n+1) - D n)
    unfold L
    push_cast
    field_simp
    linarith
  have anti : AntitoneOn U {n | N ≤ n} := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro n hn
    obtain ⟨hn',hn1⟩ := hN n hn
    have hp : (0:ℝ) < n := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one hn1
    have step := (mul_le_mul_of_nonneg_left (le_abs_self (D (n+1)-D n))
      (by positivity : (0:ℝ) ≤ n * ((n:ℝ)+2))).trans hn'
    unfold U
    push_cast
    field_simp
    linarith
  have ha : Antitone (fun n => U (n+N)) :=
    fun i j hij => anti (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.add_le_add_right hij _)
  have hb : BddBelow (Set.range (fun n => U (n+N))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact mul_nonneg (h0 _) (by positivity)
  let C := ⨅ n, U (n+N)
  have hU : Tendsto U atTop (𝓝 C) :=
    (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciInf ha hb)
  have hfrac := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hD : Tendsto D atTop (𝓝 C) := by
    have h' := hU.div (tendsto_const_nhds (x := (1:ℝ)) |>.add hfrac)
      (by norm_num : (1:ℝ) + 0 ≠ 0)
    rw [add_zero,div_one] at h'
    exact h'.congr fun n => mul_div_cancel_right₀ _ (by positivity)
  have hL : Tendsto L atTop (𝓝 C) := by
    simpa only [sub_zero,mul_one] using hD.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub hfrac)
  refine ⟨C, ge_of_tendsto hD (Eventually.of_forall h0), hD, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  constructor
  · apply ge_of_tendsto hL
    filter_upwards [eventually_ge_atTop n] with m hm
    exact mono hn (hn.trans hm) hm
  · apply le_of_tendsto hU
    filter_upwards [eventually_ge_atTop n] with m hm
    exact anti hn (hn.trans hm) hm

/-- Put the atoms at the square roots of the sizes. Subtype membership
accounts for the goodness and trace conditions exactly once. -/
theorem size_count {α : Type*} (S : Set α) (p : α → ℝ) {C : ℝ}
    (h : Tendsto (fun t : ℝ => (2 * Real.log t / t) *
      ({i : S | Real.sqrt (p i) ≤ t}.ncard : ℝ)) atTop (𝓝 C)) :
    Tendsto (fun x : ℝ => ({v ∈ S | p v ≤ x}.ncard : ℝ) * Real.log x / Real.sqrt x)
      atTop (𝓝 C) := by
  refine (h.comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have eq : (Subtype.val '' {i : S | Real.sqrt (p i) ≤ Real.sqrt x}) =
      {v ∈ S | p v ≤ x} := by
    ext v
    simp [Real.sqrt_le_sqrt_iff hx, and_comm]
  simp only [Function.comp_apply, ← eq, Set.ncard_image_of_injective _ Subtype.val_injective,
    Real.log_sqrt hx]
  ring

/-- The finite case needs no estimate for the transform. -/
theorem finite_sizes {α : Type*} (S : Set α) (p : α → ℝ) (h : S.Finite) :
    Tendsto (fun x : ℝ => ({v ∈ S | p v ≤ x}.ncard : ℝ) * Real.log x / Real.sqrt x)
      atTop (𝓝 0) := by
  have lim : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero
  obtain ⟨M,hM⟩ := (h.image p).bddAbove
  have ht := lim.const_mul (S.ncard : ℝ)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop M] with x hx
  have eq : {v ∈ S | p v ≤ x} = S :=
    Set.ext fun v => ⟨fun h₁ => h₁.1, fun hv => ⟨hv, (hM (Set.mem_image_of_mem p hv)).trans hx⟩⟩
  rw [eq, mul_div_assoc]

open OMA.S_wpc_lang_trotter_conjecture

/-- A trace witness in a finite Galois image gives a positive density. -/
theorem visible {E : WeierstrassCurve ℚ} {m : ℕ} (hm : m ≠ 0)
    (c : torsion E m ≃+ (Fin 2 → ZMod m)) (r : ℤ)
    (h : ∃ M ∈ galoisImage c, M.trace = (r : ZMod m)) :
    0 < (2 / Real.pi) * traceDensity c r := by
  have : NeZero m := ⟨hm⟩
  have h₁ : 0 < {M ∈ galoisImage c | M.trace = (r : ZMod m)}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr h
  obtain ⟨M,hM,_⟩ := h
  have h₂ : 0 < (galoisImage c).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨M,hM⟩
  unfold traceDensity
  dsimp only
  positivity

/-- Local input. Choose torsion coordinates once for each curve.
It suffices to control consecutive factorial levels for each fixed trace.
The bound allows the factor p²/(p²−1) when p = n+1 is prime and divides r,
and the smaller correction in the other residue classes. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∃ c : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
      ∀ r : ℤ, ∀ᶠ n : ℕ in atTop,
        (n:ℝ) * (n+2) * |traceDensity (c (n+1)) r - traceDensity (c n) r| ≤
          traceDensity (c n) r

/-- Only a trace witness is needed from Frobenius compatibility, at
arbitrarily large levels and only in the case of infinitely many places. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, (goodPlacesWithTrace E r).Infinite →
      ∃ᶠ n : ℕ in atTop, ∀ c : torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
        ∃ M ∈ galoisImage c, M.trace = (r : ZMod n.factorial)

/-- A mean-square bound for one smooth transform, with an error budget 1/n
per integer scale. Each fixed level can have its own dyadic threshold.
There is no count with a sharp prime cutoff or limiting constant here. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, ∃ᶠ n : ℕ in atTop, ∀ c : torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
      0 < traceDensity c r → ∀ᶠ j : ℕ in atTop,
        (∑ m ∈ Finset.Ico (1:ℕ) (2^j),
          (2 * Real.log m / m *
            (∑' v : goodPlacesWithTrace E r, Real.exp (-Real.sqrt (residueSize v) / m))
              - (2 / Real.pi) * traceDensity c r)^2) ≤ (2:ℝ)^j / n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wpc_lang_trotter_conjecture.main := by
  intro hlocal hfrob hmean E _ hj r
  obtain ⟨c,hs⟩ := hlocal E hj
  let D (n : ℕ) := traceDensity (c n) r
  have h0 (n : ℕ) : 0 ≤ D n := by
    unfold D traceDensity
    dsimp only
    positivity
  obtain ⟨L,hL,hl,henv⟩ := density_envelopes D h0 (hs r)
  let C := (2 / Real.pi) * L
  have hπ : 0 < 2 / Real.pi := by positivity
  have hC : 0 ≤ C := mul_nonneg hπ.le hL
  have hd : Tendsto (fun n => (2 / Real.pi) * D n) atTop (𝓝 C) := hl.const_mul _
  have fin : C = 0 → (goodPlacesWithTrace E r).Finite := by
    intro hz
    by_contra hinf
    obtain ⟨n,hn,⟨hlo,_⟩,hn1⟩ := ((hfrob E hj r hinf).and_eventually
      (henv.and (eventually_gt_atTop 1))).exists
    have hp := visible (Nat.factorial_ne_zero n) (c n) r (hn (c n))
    have hp' : 0 < D n := pos_of_mul_pos_right hp hπ.le
    have hn' : (1:ℝ) < n := by exact_mod_cast hn1
    have hL' := (mul_pos hp' (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hn')).mpr hn'))).trans_le hlo
    exact (mul_pos hπ hL').ne' hz
  refine ⟨c,C,hC,hd,?_,fin⟩
  rcases hL.eq_or_lt with he | hp
  · have hz : C = 0 := by simp [C, ← he]
    rw [hz]
    exact finite_sizes _ (fun v => (residueSize v : ℝ)) (fin hz)
  apply size_count (goodPlacesWithTrace E r) (fun v => (residueSize v : ℝ))
  apply dyadic_laplace _ (fun _ => Real.sqrt_nonneg _) (mul_pos hπ hp) hd
  exact ((hmean E hj r).and_eventually (hl.eventually_const_lt hp)).mono
    fun n hn => hn.1 (c n) hn.2

end OMA.R_wpc_lang_trotter_conjecture_R3
