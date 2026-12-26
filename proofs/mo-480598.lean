import OMAStatements.S_mo_480598
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

open OMA.S_mo_480598 Filter Set
open scoped Topology
noncomputable section
namespace Hyper

def c (s : ℝ) (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.range n, ((1 / s + (k : ℝ)) * (1 - 1 / s + (k : ℝ)))) /
    ((n.factorial : ℝ) ^ 2)

lemma c0 (s : ℝ) : c s 0 = 1 := by simp [c]

lemma recC (s : ℝ) (n : ℕ) :
    c s (n+1) * (n+1 : ℝ)^2 =
    c s n * ((1/s + n) * (1 - 1/s + n)) := by
  unfold c
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

variable {s x : ℝ}

lemma bounds (hs : 1 < s) (n : ℕ) : 0 < c s n ∧ c s n ≤ 1 := by
  have a : 0 < 1/s := by
    have : 0 < s := by linarith
    positivity
  have b : 1/s < 1 := (div_lt_one (by linarith : 0 < s)).mpr hs
  induction n with
  | zero => simp [c0]
  | succ n ih =>
    have p : 0 < (n+1 : ℝ)^2 := by positivity
    constructor
    · apply (mul_pos_iff_of_pos_right p).mp
      rw [recC]
      have := ih.1
      have : 0 < 1 - 1/s := by linarith
      positivity
    · apply (mul_le_mul_iff_left₀ p).mp
      rw [recC]
      have : 0 < 1 - 1/s := by linarith
      apply mul_le_mul ih.2 _ (by positivity) zero_le_one
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

def series (b : ℕ → ℝ) (x : ℝ) := ∑' n, b n * x^n
def ds (b : ℕ → ℝ) (n : ℕ) (x : ℝ) := b n * (n * x^(n-1))

lemma smooth {b : ℕ → ℝ} (hb : ∀ n : ℕ, ‖b n‖ ≤ n + (1 : ℝ))
    (hx : ‖x‖ < 1) :
    HasSum (fun n => b n * x^n) (series b x) ∧
    HasDerivAt (series b) (∑' n, ds b n x) x ∧ Summable (fun n => ds b n x) := by
  have geom {r : ℝ} (hr : ‖r‖ < 1) := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have sm : Summable (fun n => b n * x^n) := by
    refine Summable.of_norm_bounded ((geom (r := ‖x‖) (by simpa using hx)).add
      (summable_geometric_of_norm_lt_one (x := ‖x‖) (by simpa using hx))) ?_
    intro n
    rw [norm_mul, norm_pow]
    simp only [pow_one]
    exact (mul_le_mul_of_nonneg_right (hb n) (pow_nonneg (norm_nonneg x) n)).trans (le_of_eq (by ring))
  obtain ⟨r, hr, hr1⟩ := exists_between hx
  have rp : 0 < r := (norm_nonneg x).trans_lt hr
  have rn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg rp.le]
  have su := ((summable_pow_mul_geometric_of_norm_lt_one 2 rn).add (geom rn)).div_const r
  have h : ∀ n : ℕ, ∀ y ∈ Ioo (-r) r, ‖ds b n y‖ ≤
      ((n : ℝ)^2 * r^n + (n : ℝ)^1 * r^n) / r := by
    intro n y hy
    have yr : ‖y‖ ≤ r := by rw [Real.norm_eq_abs]; exact (abs_lt.mpr hy).le
    rw [ds, norm_mul, norm_mul, norm_pow, Real.norm_natCast, le_div_iff₀ rp]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (hb n)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) yr (n-1))
        (Nat.cast_nonneg n)) (by positivity) (by positivity)) rp.le) ?_
    cases n with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, pow_succ r]; push_cast; exact le_of_eq (by ring)
  have xm : x ∈ Ioo (-r) r := abs_lt.mp (by rwa [← Real.norm_eq_abs])
  refine ⟨sm.hasSum, hasDerivAt_tsum_of_isPreconnected
    (g := fun n y => b n * y^n) (g' := ds b) su isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => by simpa [ds] using ((hasDerivAt_id' y).pow n).const_mul (b n)) h xm sm xm,
    Summable.of_norm_bounded su (fun n => h n x xm)⟩

def d (s : ℝ) (n : ℕ) := (n : ℝ) * c s n
def H (s x : ℝ) := (1-x) * series (d s) x
def q (s : ℝ) := 1/s * (1-1/s)

lemma basic (hs : 1 < s) (hx : ‖x‖ < 1) :
    HasSum (fun n => c s n * x^n) (hyp2F1 s x) ∧
    HasDerivAt (hyp2F1 s) (deriv (hyp2F1 s) x) x ∧
    H s x = x*(1-x)*deriv (hyp2F1 s) x ∧
    HasDerivAt (H s) (q s * hyp2F1 s x) x := by
  have bc (n : ℕ) : ‖c s n‖ ≤ n + (1 : ℝ) := by
    rw [Real.norm_of_nonneg (bounds hs n).1.le]
    exact (bounds hs n).2.trans (by simp)
  have bd (n : ℕ) : ‖d s n‖ ≤ n + (1 : ℝ) := by
    rw [d, norm_mul, Real.norm_natCast, Real.norm_of_nonneg (bounds hs n).1.le]
    exact (mul_le_mul_of_nonneg_left (bounds hs n).2 (Nat.cast_nonneg n)).trans (by simp)
  obtain ⟨cf, df, sf⟩ := smooth bc hx
  obtain ⟨cg, dg, sg⟩ := smooth bd hx
  let G := series (d s)
  let D := ∑' n, ds (d s) n x
  have de : deriv (hyp2F1 s) x = ∑' n, ds (c s) n x := df.deriv
  have ge : G x = x * deriv (hyp2F1 s) x := by
    rw [de]
    apply cg.unique
    refine (sf.hasSum.mul_left x).congr_fun ?_
    intro n
    cases n with
    | zero => simp [ds, d]
    | succ n => simp only [ds, d, Nat.succ_sub_one, pow_succ]; ring
  have eq : D = G x + x * D + q s * hyp2F1 s x := by
    have sh : HasSum (fun n => ds (d s) (n+1) x) D := by
      rw [hasSum_nat_add_iff (f := fun n => ds (d s) n x)]
      simpa [ds, D] using sg.hasSum
    apply sh.unique
    refine ((cg.add (sg.hasSum.mul_left x)).add (cf.mul_left (q s))).congr_fun ?_
    intro n
    simp only [ds, d, Nat.add_sub_cancel]
    push_cast
    have ex : (n : ℝ) * x^(n-1) * x = n * x^n := by
      cases n <;> simp [pow_succ, mul_assoc]
    unfold q
    linear_combination x^n * recC s n - (n : ℝ) * c s n * ex
  refine ⟨cf, df.differentiableAt.hasDerivAt, ?_, ?_⟩
  · change (1-x) * G x = _
    rw [ge]
    ring
  · convert! ((hasDerivAt_id' x).const_sub 1).mul dg using 1
    change q s * series (c s) x = -1 * G x + (1-x) * D
    change D = G x + x * D + q s * series (c s) x at eq
    linarith

abbrev I := Ioo (0 : ℝ) 1
lemma small (hx : x ∈ I) : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx.1.le]; exact hx.2

lemma dual (hx : x ∈ I) : 1-x ∈ I := ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩

lemma initial (s : ℝ) : hyp2F1 s 0 = 1 ∧ H s 0 = 0 := by
  have z (b : ℕ → ℝ) : series b 0 = b 0 := by
    unfold series
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
    simp
  change series (c s) 0 = 1 ∧ (1-(0:ℝ)) * series (d s) 0 = 0
  simp [z, c0, d]

lemma second (hs : 1 < s) (hx : x ∈ I) :
    x*(1-x)*deriv (deriv (hyp2F1 s)) x + (1-2*x)*deriv (hyp2F1 s) x -
    q s * hyp2F1 s x = 0 := by
  have e : H s =ᶠ[𝓝 x] fun y => y*(1-y)*deriv (hyp2F1 s) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (basic hs (small hy)).2.2.1
  have dh := (basic hs (small hx)).2.2.2
  have dx := hasDerivAt_id' x
  have dp := dx.mul (dx.const_sub 1)
  have p : x*(1-x) ≠ 0 := mul_ne_zero hx.1.ne' (dual hx).1.ne'
  have dd : DifferentiableAt ℝ (deriv (hyp2F1 s)) x := by
    apply (dh.differentiableAt.div dp.differentiableAt p).congr_of_eventuallyEq
    filter_upwards [e, isOpen_Ioo.mem_nhds hx] with y ey hy
    change deriv (hyp2F1 s) y = H s y / (y * (1-y))
    rw [ey, mul_div_cancel_left₀ _ (mul_ne_zero hy.1.ne' (dual hy).1.ne')]
  have h := (dp.mul dd.hasDerivAt).unique (dh.congr_of_eventuallyEq e.symm)
  dsimp at h
  linarith

lemma lower (hs : 1 < s) (hx : x ∈ I) : 1 ≤ hyp2F1 s x := by
  have sm := (basic hs (small hx)).1
  have l := sm.summable.le_tsum 0 (fun n _ => mul_nonneg (bounds hs n).1.le
    (pow_nonneg hx.1.le n))
  simpa [c0, sm.tsum_eq] using l

lemma pos (hs : 1 < s) (hx : x ∈ I) : 0 < hyp2F1 s x :=
  zero_lt_one.trans_le (lower hs hx)

lemma mono (hs : 1 < s) : StrictMonoOn (hyp2F1 s) I := by
  intro x hx y hy h
  have sm := (basic hs (small hy)).1
  unfold hyp2F1
  exact Summable.tsum_lt_tsum_of_nonneg (i := 1)
    (fun n => mul_nonneg (bounds hs n).1.le (pow_nonneg hx.1.le _))
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le h.le n) (bounds hs n).1.le)
    (by simpa [c] using mul_lt_mul_of_pos_left h (bounds hs 1).1) sm.summable

lemma mpos (hs : 1 < s) (hx : x ∈ I) : 0 < multiplier s x :=
  div_pos (pos hs hx) (pos hs (dual hx))

lemma recip (s x : ℝ) : multiplier s (1-x) = (multiplier s x)⁻¹ := by
  simp [multiplier, sub_sub_cancel]

lemma half (hs : 1 < s) : multiplier s (1/2) = 1 := by
  unfold multiplier
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, div_self (pos hs (by constructor <;> norm_num : (1:ℝ)/2 ∈ I)).ne']

lemma strict (hs : 1 < s) : StrictMonoOn (multiplier s) I := by
  intro x hx y hy h
  exact lt_trans (div_lt_div_of_pos_right (mono hs hx hy h) (pos hs (dual hx)))
    (div_lt_div_of_pos_left (pos hs hy) (pos hs (dual hy))
      (mono hs (dual hy) (dual hx) (by linarith)))

lemma constant {f : ℝ → ℝ} (hd : ∀ t ∈ I, HasDerivAt f 0 t)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : f x = f y :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx hy

lemma atZero {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (hd : ∀ t ∈ I, HasDerivAt f 0 t) (hx : x ∈ I) : f x = f 0 := by
  have cont : ContinuousOn f (Icc 0 x) := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · exact h ▸ hc.continuousWithinAt
    exact (hd t ⟨h, ht.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hx.1 cont
    (fun t ht => hd t ⟨ht.1, ht.2.trans hx.2⟩)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hx.1.ne'))

lemma wr (hs : 1 < s) : ∃ W : ℝ, ∀ x ∈ I,
    x * (1-x) * (deriv (hyp2F1 s) x * hyp2F1 s (1-x) +
      hyp2F1 s x * deriv (hyp2F1 s) (1-x)) = W := by
  let f := hyp2F1 s
  let w := fun t => H s t * f (1-t) + f t * H s (1-t)
  have dw : ∀ t ∈ I, HasDerivAt w 0 t := by
    intro t ht
    obtain ⟨_, a, b, e⟩ := basic hs (small ht)
    obtain ⟨_, u, v, k⟩ := basic hs (small (dual ht))
    have r := (hasDerivAt_id' t).const_sub 1
    convert! (e.mul (u.comp t r)).add (a.mul (k.comp t r)) using 1
    simp only [Function.comp_apply, b, v]
    ring
  refine ⟨w (1/2), fun t ht => ?_⟩
  rw [← constant dw ht (by constructor <;> norm_num : (1:ℝ)/2 ∈ I)]
  unfold w f
  rw [(basic hs (small ht)).2.2.1, (basic hs (small (dual ht))).2.2.1]
  ring

def p (t : ℝ) := t*(1-t)/(1+t)
def r (t : ℝ) := (1-t)/(1+t)^3

lemma pp (ht : x ∈ I) : 0 < p x :=
  div_pos (mul_pos ht.1 (dual ht).1) (add_pos zero_lt_one ht.1)

def pairODE (f h : ℝ → ℝ) : Prop :=
  ContinuousAt f 0 ∧ ContinuousAt h 0 ∧ f 0 = 1 ∧ h 0 = 0 ∧
  ∀ t ∈ I, HasDerivAt f (h t / p t) t ∧ HasDerivAt h (r t * f t) t

lemma uniq {f g h k : ℝ → ℝ} (a : pairODE f h) (b : pairODE g k)
    (gp : ∀ t ∈ I, 0 < g t) (hx : x ∈ I) : f x = g x := by
  obtain ⟨cf, ch, ef, eh, da⟩ := a
  obtain ⟨cg, ck, eg, ek, db⟩ := b
  have det : ∀ t ∈ I, h t * g t - f t * k t = 0 := by
    intro t ht
    have e := atZero ((ch.mul cg).sub (cf.mul ck)) (fun y hy => by
      obtain ⟨df, dh⟩ := da y hy
      obtain ⟨dg, dk⟩ := db y hy
      convert! (dh.mul dg).sub (df.mul dk) using 1
      ring) ht
    simpa [eh, ek] using e
  have e := atZero (cf.div cg (by rw [eg]; norm_num)) (fun y hy => by
    convert! (da y hy).1.div (db y hy).1 (gp y hy).ne' using 1
    rw [show h y / p y * g y - f y * (k y / p y) =
      (h y * g y - f y * k y) / p y by ring, det y hy]
    simp) hx
  exact (div_eq_one_iff_eq (gp x hx).ne').mp (by simpa [ef, eg] using e)

def z (t : ℝ) := 4*t/(1+t)^2

lemma zi (ht : x ∈ I) : z x ∈ I := by
  have := ht.1
  unfold z
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos (dual ht).1])⟩

lemma si (ht : x ∈ I) : x^2 ∈ I :=
  ⟨pow_pos ht.1 _, pow_lt_one₀ ht.1.le ht.2 (by decide)⟩

abbrev F := hyp2F1 2
abbrev J := H 2

lemma leftODE : pairODE (fun t => F (z t)) (fun t => J (z t)) := by
  obtain ⟨_, a, _, b⟩ := basic (s := 2) (x := 0) (by norm_num) (by simp)
  have z0 : z 0 = 0 := by norm_num [z]
  have cz : ContinuousAt z 0 := by unfold z; fun_prop (disch := norm_num)
  refine ⟨ContinuousAt.comp (f := z) (g := F) (by rw [z0]; exact a.continuousAt) cz,
    ContinuousAt.comp (f := z) (g := J) (by rw [z0]; exact b.continuousAt) cz,
    by simp only [z0]; exact (initial 2).1, by simp only [z0]; exact (initial 2).2, ?_⟩
  intro t ht
  have tp := ht.1
  have tm := (dual ht).1
  have idt := hasDerivAt_id' t
  have dz : HasDerivAt z (4*(1-t)/(1+t)^3) t := by
    convert! (idt.const_mul 4).div ((idt.const_add 1).pow 2) (by simp only [Pi.pow_apply]; positivity) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  obtain ⟨_, df, ef, dh⟩ := basic (s := 2) (by norm_num) (small (zi ht))
  constructor
  · convert! df.comp t dz using 1
    unfold J
    simp only [ef]
    rw [div_eq_iff (pp ht).ne']
    unfold z p
    field_simp
    ring
  · convert! dh.comp t dz using 1
    simp only [q, r, F]
    field_simp
    ring

lemma rightODE : pairODE (fun t => (1+t)*F (t^2))
    (fun t => p t * F (t^2) + 2 * J (t^2) / (1+t)) := by
  obtain ⟨_, a, _, b⟩ := basic (s := 2) (x := 0) (by norm_num) (by simp)
  have cf : ContinuousAt (fun t : ℝ => F (t^2)) 0 :=
    ContinuousAt.comp (f := fun t => t^2) (g := F) (by simpa using a.continuousAt)
      (by fun_prop)
  have ch : ContinuousAt (fun t : ℝ => J (t^2)) 0 :=
    ContinuousAt.comp (f := fun t => t^2) (g := J) (by simpa using b.continuousAt)
      (by fun_prop)
  refine ⟨(continuousAt_const.add (continuousAt_id' 0)).mul cf, ?_,
    by simp [F, (initial 2).1], by simp [p, J, (initial 2).2], ?_⟩
  · have cp : ContinuousAt p 0 := by unfold p; fun_prop (disch := norm_num)
    exact (cp.mul cf).add ((continuousAt_const.mul ch).div
      (continuousAt_const.add (continuousAt_id' 0)) (by norm_num))
  intro t ht
  have tp := ht.1
  have idt := hasDerivAt_id' t
  have dl := idt.const_add 1
  have dn : 1+t ≠ 0 := by positivity
  have dp : HasDerivAt p ((1-2*t-t^2)/(1+t)^2) t := by
    convert! (idt.mul (idt.const_sub 1)).div dl dn using 1
    simp only [Pi.mul_apply]
    ring
  have dsq : HasDerivAt (fun y : ℝ => y^2) (2*t) t := by
    convert! idt.pow 2 using 1
    norm_num
  obtain ⟨_, df, ef, dh⟩ := basic (s := 2) (by norm_num) (small (si ht))
  constructor
  · convert! dl.mul (df.comp (h := fun y : ℝ => y^2) t dsq) using 1
    simp only [Function.comp_apply, J, F, ef]
    rw [div_eq_iff (pp ht).ne']
    unfold p
    field_simp
    ring
  · convert! (dp.mul (df.comp (h := fun y : ℝ => y^2) t dsq)).add (((dh.comp (h := fun y : ℝ => y^2) t dsq).const_mul 2).div dl dn) using 1
    simp only [Function.comp_apply, F, ef, r, p, q]
    field_simp
    ring

lemma transform (ht : x ∈ I) : F (z x) = (1+x)*F (x^2) :=
  uniq leftODE rightODE (fun t h => mul_pos (add_pos zero_lt_one h.1)
    (pos (by norm_num) (si h))) ht

lemma complement (ht : x ∈ I) : F (1-x^2) = 2/(1+x)*F (1-z x) := by
  have hp := ht.1
  have hm := (dual ht).1
  let y := (1-x)/(1+x)
  have hy : y ∈ I := ⟨by unfold y; positivity,
    (div_lt_one (by positivity : 0 < 1+x)).mpr (by linarith)⟩
  have e : 1+y = 2/(1+x) := by unfold y; field_simp; ring
  have a : z y = 1-x^2 := by rw [z, e]; unfold y; field_simp; ring
  have b : y^2 = 1-z x := by unfold y z; field_simp; ring
  rw [← a, transform hy, b, e]

lemma double (ht : x ∈ I) : multiplier 2 (z x) = 2 * multiplier 2 (x^2) := by
  change F (z x) / F (1-z x) = 2 * (F (x^2) / F (1-x^2))
  rw [transform ht, complement ht]
  have := ht.1
  have : F (1-z x) ≠ 0 := (pos (by norm_num) (dual (zi ht))).ne'
  field_simp

lemma special :
    multiplier 2 ((Real.sqrt 2 - 1)^2) = (Real.sqrt 2)⁻¹ ∧
    multiplier 2 ((Real.sqrt 2 - 1)^4) = 1/2 := by
  let t := Real.sqrt 2 - 1
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h := Real.sqrt_nonneg (2:ℝ)
  have ht : t ∈ I := by unfold t; constructor <;> nlinarith
  have a : z t = 1-t^2 := by
    rw [z, div_eq_iff (by have := ht.1; positivity)]
    unfold t
    linear_combination (Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 2) * e
  have b : z (t^2) = 1/2 := by
    rw [z, div_eq_iff (by positivity)]
    unfold t
    ring_nf
    nlinarith [congrArg (fun y : ℝ => y^2) e, congrArg (fun y : ℝ => Real.sqrt 2 * y) e]
  have u := double ht
  rw [a, recip] at u
  have v := double (si ht)
  rw [b, half (by norm_num), ← pow_mul] at v
  constructor
  · have mp := mpos (s := 2) (by norm_num) (si ht)
    have sp : 0 < Real.sqrt 2 := by positivity
    have hu := inv_mul_cancel₀ mp.ne'
    rw [u] at hu
    change multiplier 2 (t^2) = _
    rw [← one_div, eq_div_iff sp.ne']
    nlinarith [show (multiplier 2 (t^2) * Real.sqrt 2)^2 = 1 by
      rw [mul_pow, e]; nlinarith, mul_pos mp sp]
  · change multiplier 2 (t^4) = _
    linarith

def A (w : ℝ × ℝ) (n : ℕ) := (agmStep^[n] w).1
def B (w : ℝ × ℝ) (n : ℕ) := (agmStep^[n] w).2

lemma stepA (w : ℝ × ℝ) (n : ℕ) : A w (n+1) = (A w n + B w n)/2 := by
  simp only [A, B, Function.iterate_succ_apply', agmStep]

lemma stepB (w : ℝ × ℝ) (n : ℕ) : B w (n+1) = Real.sqrt (A w n * B w n) := by
  simp only [A, B, Function.iterate_succ_apply', agmStep]

def conv (w : ℝ × ℝ) := ∃ M : ℝ, 0 < M ∧
  Tendsto (A w) atTop (𝓝 M) ∧ Tendsto (B w) atTop (𝓝 M)

lemma means {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < Real.sqrt (a*b) ∧ Real.sqrt (a*b) ≤ (a+b)/2 := by
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt (mul_pos ha hb).le, sq_nonneg (a-b)]

lemma ordered {w : ℝ × ℝ} (hb : 0 < w.2) (ho : w.2 ≤ w.1) (n : ℕ) :
    0 < B w n ∧ B w n ≤ A w n := by
  induction n with
  | zero => exact ⟨hb, ho⟩
  | succ n ih =>
    rw [stepA, stepB]
    exact means (ih.1.trans_le ih.2) ih.1

lemma converges {w : ℝ × ℝ} (hb : 0 < w.2) (ho : w.2 ≤ w.1) : conv w := by
  have ma : Antitone (A w) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [stepA]
    linarith [(ordered hb ho n).2]
  have mb : Monotone (B w) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [stepB]
    obtain ⟨h, e⟩ := ordered hb ho n
    have := Real.sq_sqrt (mul_pos (h.trans_le e) h).le
    nlinarith [mul_le_mul_of_nonneg_right e h.le, Real.sqrt_nonneg (A w n * B w n)]
  have low : ∀ n, w.2 ≤ A w n :=
    fun n => (mb (Nat.zero_le n)).trans (ordered hb ho n).2
  have bd : BddBelow (range (A w)) := ⟨w.2, by rintro _ ⟨n, rfl⟩; exact low n⟩
  let M := ⨅ n, A w n
  have lim : Tendsto (A w) atTop (𝓝 M) := tendsto_atTop_ciInf ma bd
  refine ⟨M, hb.trans_le (le_ciInf low), lim, ?_⟩
  have sh := (tendsto_add_atTop_iff_nat 1).mpr lim
  have e : B w = fun n => 2 * A w (n+1) - A w n := by
    funext n
    rw [stepA]
    ring
  rw [e]
  simpa only [show 2*M-M = M by ring] using (sh.const_mul 2).sub lim

lemma general (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : conv (a,b) := by
  obtain ⟨h, e⟩ := means ha hb
  obtain ⟨M, hm, u, v⟩ := converges (w := agmStep (a,b)) h e
  refine ⟨M, hm, (tendsto_add_atTop_iff_nat 1).mp ?_, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  · simp only [A, Function.iterate_succ_apply]
    exact u
  · simp only [B, Function.iterate_succ_apply]
    exact v

def E (a b : ℝ) := F (1 - (b/a)^2) / a

lemma invariant {a b : ℝ} (hb : 0 < b) (ho : b ≤ a) :
    E ((a+b)/2) (Real.sqrt (a*b)) = E a b := by
  have ha := hb.trans_le ho
  rcases ho.eq_or_lt with h|h
  · subst b
    rw [← sq, Real.sqrt_sq ha.le, show (a+a)/2 = a by ring]
  have hi : b/a ∈ I := ⟨div_pos hb ha, (div_lt_one ha).mpr h⟩
  have e : (Real.sqrt (a*b) / ((a+b)/2))^2 = z (b/a) := by
    rw [div_pow, Real.sq_sqrt (mul_pos ha hb).le, z]
    field_simp
    ring
  unfold E
  rw [e, complement hi]
  field_simp

lemma limitE {w : ℝ × ℝ} (hb : 0 < w.2) (ho : w.2 ≤ w.1)
    {M : ℝ} (h : Tendsto (A w) atTop (𝓝 M)) : E w.1 w.2 = M⁻¹ := by
  obtain ⟨L, hl, l, k⟩ := converges hb ho
  have eq := tendsto_nhds_unique h l
  subst M
  have constE : ∀ n : ℕ, E (A w n) (B w n) = E w.1 w.2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [stepA, stepB, invariant (ordered hb ho n).1 (ordered hb ho n).2, ih]
  have lim : Tendsto (fun n => 1 - (B w n / A w n)^2) atTop (𝓝 0) := by
    simpa [div_self hl.ne'] using
      (tendsto_const_nhds (x := (1:ℝ))).sub ((k.div l hl.ne').pow 2)
  have fc : ContinuousAt F 0 :=
    (basic (s := 2) (x := 0) (by norm_num) (by simp)).2.1.continuousAt
  have t : Tendsto (fun n => E (A w n) (B w n)) atTop (𝓝 (F 0 / L)) :=
    (fc.tendsto.comp lim).div l hl.ne'
  simp only [constE, F, (initial 2).1, one_div] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

lemma agm (hx : x ∈ I) {M : ℝ}
    (t : Tendsto (A (1, Real.sqrt (1-x))) atTop (𝓝 M)) : F x = M⁻¹ := by
  have a := (dual hx).1
  have b : Real.sqrt (1-x) ≤ 1 := by
    nlinarith [Real.sq_sqrt a.le, hx.1]
  simpa [E, Real.sq_sqrt a.le] using limitE (w := (1, Real.sqrt (1-x)))
    (Real.sqrt_pos.mpr a) b t

end Hyper

open Hyper

theorem OMA.solution : type_of% @OMA.S_mo_480598.main := by
  refine ⟨?_, ?_, general, ?_, fun _ ht => double ht, special⟩
  · rw [Real.sin_pi_div_six, Real.sin_pi_div_four, Real.sin_pi_div_three, Real.sin_pi_div_two]
    norm_num [div_pow, Real.sq_sqrt]
  · intro s hs
    refine ⟨fun x hx => ⟨lower hs hx, mpos hs hx, recip s x⟩, half hs, strict hs,
      ?_, fun _ hx => second hs hx, wr hs⟩
    intro x hx y hy eq
    have e : (x-y)*(x-(1-y)) = 0 := by linarith
    rcases mul_eq_zero.mp e with h|h
    · exact Or.inl (congrArg (multiplier s) (sub_eq_zero.mp h))
    · right
      rw [sub_eq_zero.mp h, recip]
  · intro x hx M N u v
    have a := agm hx u
    have b : F (1-x) = N⁻¹ := by
      apply agm (dual hx)
      rw [sub_sub_cancel]
      exact v
    refine ⟨a, ?_⟩
    change F x / F (1-x) = _
    rw [a, b, inv_div_inv]
