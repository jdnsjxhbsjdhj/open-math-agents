import OMAReductions.R_mo_454107_R1
import Mathlib

-- Credit: @longvvy

namespace OMA.P_mo_454107_R1_H2

open MeasureTheory Real Polynomial Filter

private noncomputable def lag (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)

private noncomputable def herm : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 => 2 * Polynomial.X * herm k - Polynomial.derivative (herm k)

private lemma herm_deriv (k : ℕ) :
    Polynomial.derivative (herm (k + 1)) = 2 * ((k + 1 : ℕ) : Polynomial ℝ) * herm k := by
  induction k with
  | zero =>
    simp [herm]
  | succ k ih =>
    change Polynomial.derivative (2 * Polynomial.X * herm (k + 1) - Polynomial.derivative (herm (k + 1))) = _
    rw [map_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, Polynomial.derivative_X, zero_mul, zero_add, mul_one, ih]
    have hrec : herm (k + 1) = 2 * Polynomial.X * herm k - Polynomial.derivative (herm k) := rfl
    simp only [Polynomial.derivative_mul, Polynomial.derivative_ofNat, Polynomial.derivative_natCast,
      zero_mul, mul_zero, zero_add, add_zero]
    have hcast : ((k + 1 + 1 : ℕ) : Polynomial ℝ) = ((k + 1 : ℕ) : Polynomial ℝ) + 1 := by
      push_cast; ring
    rw [hcast, hrec]
    ring

private lemma abs_pow_mul_exp_neg_sq_le (n : ℕ) (y : ℝ) :
    |y ^ n * Real.exp (-y ^ 2)| ≤ (1 + (Nat.factorial n : ℝ) * (2 : ℝ) ^ n) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
  have hexp_pos : 0 < Real.exp (-y ^ 2) := Real.exp_pos _
  have h1 : |y| ^ n ≤ 1 + (y ^ 2) ^ n := by
    by_cases hy : |y| ≤ 1
    · have : |y| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
      have : 0 ≤ (y ^ 2) ^ n := by positivity
      linarith
    · push Not at hy
      have hsq : |y| ≤ y ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hy.le (abs_nonneg y)
        rw [mul_one, ← sq, sq_abs] at h
        exact h
      have hpow : |y| ^ n ≤ (y ^ 2) ^ n := pow_le_pow_left₀ (abs_nonneg y) hsq n
      linarith
  have h2 : (y ^ 2) ^ n ≤ (Nat.factorial n : ℝ) * (2 : ℝ) ^ n * Real.exp (y ^ 2 / 2) := by
    have hfac := Real.pow_div_factorial_le_exp (y ^ 2 / 2) (by positivity) n
    have hpos : (0 : ℝ) < (Nat.factorial n : ℝ) * (2 : ℝ) ^ n := by positivity
    have hrew : (y ^ 2 / 2) ^ n / (Nat.factorial n : ℝ) =
        (y ^ 2) ^ n / ((Nat.factorial n : ℝ) * (2 : ℝ) ^ n) := by
      rw [div_pow, div_div, mul_comm ((2 : ℝ) ^ n)]
    rw [hrew, div_le_iff₀ hpos] at hfac
    linarith
  have h3 : 1 ≤ Real.exp (y ^ 2 / 2) := Real.one_le_exp (by positivity)
  have h4 : |y| ^ n ≤ (1 + (Nat.factorial n : ℝ) * (2 : ℝ) ^ n) * Real.exp (y ^ 2 / 2) := by
    nlinarith
  rw [abs_mul, abs_pow, abs_of_pos hexp_pos]
  have hmul := mul_le_mul_of_nonneg_right h4 hexp_pos.le
  refine hmul.trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma integrable_pow_mul_exp_neg_sq (n : ℕ) :
    Integrable (fun y : ℝ => y ^ n * Real.exp (-y ^ 2)) := by
  have hg : Integrable (fun y : ℝ => (1 + (Nat.factorial n : ℝ) * (2 : ℝ) ^ n) *
      Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hg.mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · simpa [Real.norm_eq_abs] using abs_pow_mul_exp_neg_sq_le n y

private lemma integrable_poly_mul_exp_neg_sq (p : Polynomial ℝ) :
    Integrable (fun y : ℝ => p.eval y * Real.exp (-y ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hrew : (fun y : ℝ => (p + q).eval y * Real.exp (-y ^ 2)) =
        fun y => p.eval y * Real.exp (-y ^ 2) + q.eval y * Real.exp (-y ^ 2) := by
      ext y; simp [add_mul]
    rw [hrew]
    exact ihp.add ihq
  | monomial n a =>
    have hrew : (fun y : ℝ => (Polynomial.monomial n a).eval y * Real.exp (-y ^ 2)) =
        fun y => a * (y ^ n * Real.exp (-y ^ 2)) := by
      ext y; simp [Polynomial.eval_monomial, mul_assoc]
    rw [hrew]
    exact (integrable_pow_mul_exp_neg_sq n).const_mul a

private lemma tendsto_exp_neg_half_sq_atTop :
    Tendsto (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2)) atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have h1 : Tendsto (fun y : ℝ => -(1 / 2 : ℝ) * y) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) tendsto_id
  refine tendsto_atBot_mono' atTop ?_ h1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  nlinarith

private lemma tendsto_exp_neg_half_sq_atBot :
    Tendsto (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2)) atBot (nhds 0) := by
  have h := tendsto_exp_neg_half_sq_atTop.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def, neg_sq] using h

private lemma tendsto_pow_mul_exp_neg_sq_atTop (n : ℕ) :
    Tendsto (fun y : ℝ => y ^ n * Real.exp (-y ^ 2)) atTop (nhds 0) := by
  refine squeeze_zero_norm (fun y => ?_) (by
    simpa using tendsto_exp_neg_half_sq_atTop.const_mul (1 + (Nat.factorial n : ℝ) * (2 : ℝ) ^ n))
  simpa [Real.norm_eq_abs] using abs_pow_mul_exp_neg_sq_le n y

private lemma tendsto_pow_mul_exp_neg_sq_atBot (n : ℕ) :
    Tendsto (fun y : ℝ => y ^ n * Real.exp (-y ^ 2)) atBot (nhds 0) := by
  refine squeeze_zero_norm (fun y => ?_) (by
    simpa using tendsto_exp_neg_half_sq_atBot.const_mul (1 + (Nat.factorial n : ℝ) * (2 : ℝ) ^ n))
  simpa [Real.norm_eq_abs] using abs_pow_mul_exp_neg_sq_le n y

private lemma tendsto_poly_mul_exp_neg_sq_atTop (p : Polynomial ℝ) :
    Tendsto (fun y : ℝ => p.eval y * Real.exp (-y ^ 2)) atTop (nhds 0) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hrew : (fun y : ℝ => (p + q).eval y * Real.exp (-y ^ 2)) =
        fun y => p.eval y * Real.exp (-y ^ 2) + q.eval y * Real.exp (-y ^ 2) := by
      ext y; simp [add_mul]
    rw [hrew]
    simpa using ihp.add ihq
  | monomial n a =>
    have hrew : (fun y : ℝ => (Polynomial.monomial n a).eval y * Real.exp (-y ^ 2)) =
        fun y => a * (y ^ n * Real.exp (-y ^ 2)) := by
      ext y; simp [Polynomial.eval_monomial, mul_assoc]
    rw [hrew]
    simpa using (tendsto_pow_mul_exp_neg_sq_atTop n).const_mul a

private lemma tendsto_poly_mul_exp_neg_sq_atBot (p : Polynomial ℝ) :
    Tendsto (fun y : ℝ => p.eval y * Real.exp (-y ^ 2)) atBot (nhds 0) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hrew : (fun y : ℝ => (p + q).eval y * Real.exp (-y ^ 2)) =
        fun y => p.eval y * Real.exp (-y ^ 2) + q.eval y * Real.exp (-y ^ 2) := by
      ext y; simp [add_mul]
    rw [hrew]
    simpa using ihp.add ihq
  | monomial n a =>
    have hrew : (fun y : ℝ => (Polynomial.monomial n a).eval y * Real.exp (-y ^ 2)) =
        fun y => a * (y ^ n * Real.exp (-y ^ 2)) := by
      ext y; simp [Polynomial.eval_monomial, mul_assoc]
    rw [hrew]
    simpa using (tendsto_pow_mul_exp_neg_sq_atBot n).const_mul a

private lemma integral_poly_ibp (p q : Polynomial ℝ) :
    ∫ y : ℝ, ((2 * Polynomial.X * p - Polynomial.derivative p).eval y) * q.eval y * Real.exp (-y ^ 2) =
    ∫ y : ℝ, p.eval y * (Polynomial.derivative q).eval y * Real.exp (-y ^ 2) := by
  have hderiv : ∀ y : ℝ, HasDerivAt (fun t : ℝ => (p * q).eval t * Real.exp (-t ^ 2))
      (((Polynomial.derivative (p * q) - 2 * Polynomial.X * (p * q)).eval y) * Real.exp (-y ^ 2)) y := by
    intro y
    have hpq : HasDerivAt (fun t : ℝ => (p * q).eval t) ((Polynomial.derivative (p * q)).eval y) y :=
      (p * q).hasDerivAt y
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (Real.exp (-y ^ 2) * (-2 * y)) y := by
      have hsq : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * y) y := by
        have h := (hasDerivAt_pow 2 y).const_mul (-1 : ℝ)
        have hfn : (fun t : ℝ => -t ^ 2) = fun t : ℝ => -1 * t ^ 2 := by ext t; ring
        have hval : (-2 * y : ℝ) = -1 * ((2 : ℕ) * y ^ (2 - 1)) := by norm_num
        rw [hfn, hval]
        exact h
      exact hsq.exp
    have hmul := hpq.mul hexp
    have hval : (Polynomial.derivative (p * q)).eval y * Real.exp (-y ^ 2) +
        (p * q).eval y * (Real.exp (-y ^ 2) * (-2 * y)) =
        ((Polynomial.derivative (p * q) - 2 * Polynomial.X * (p * q)).eval y) * Real.exp (-y ^ 2) := by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      ring
    rwa [hval] at hmul
  have hint : Integrable (fun y : ℝ =>
      ((Polynomial.derivative (p * q) - 2 * Polynomial.X * (p * q)).eval y) * Real.exp (-y ^ 2)) :=
    integrable_poly_mul_exp_neg_sq _
  have hzero : ∫ y : ℝ,
      ((Polynomial.derivative (p * q) - 2 * Polynomial.X * (p * q)).eval y) * Real.exp (-y ^ 2) = 0 := by
    have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint
      (tendsto_poly_mul_exp_neg_sq_atBot (p * q)) (tendsto_poly_mul_exp_neg_sq_atTop (p * q))
    simpa using h
  have hsplit : (fun y : ℝ =>
      ((Polynomial.derivative (p * q) - 2 * Polynomial.X * (p * q)).eval y) * Real.exp (-y ^ 2)) =
      fun y => p.eval y * (Polynomial.derivative q).eval y * Real.exp (-y ^ 2) -
        ((2 * Polynomial.X * p - Polynomial.derivative p).eval y) * q.eval y * Real.exp (-y ^ 2) := by
    ext y
    simp only [Polynomial.derivative_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring
  rw [hsplit] at hzero
  have hint1 : Integrable (fun y : ℝ => p.eval y * (Polynomial.derivative q).eval y * Real.exp (-y ^ 2)) := by
    simpa [Polynomial.eval_mul] using integrable_poly_mul_exp_neg_sq (p * Polynomial.derivative q)
  have hint2 : Integrable (fun y : ℝ =>
      ((2 * Polynomial.X * p - Polynomial.derivative p).eval y) * q.eval y * Real.exp (-y ^ 2)) := by
    convert integrable_poly_mul_exp_neg_sq ((2 * Polynomial.X * p - Polynomial.derivative p) * q) using 1
    ext y; simp
  rw [integral_sub hint1 hint2] at hzero
  linarith

private noncomputable def K (k m : ℕ) (a : ℝ) : ℝ :=
  ∫ y : ℝ, (herm k).eval (y - a / 2) * (herm m).eval (y + a / 2) * Real.exp (-y ^ 2)

private lemma K_zero_zero (a : ℝ) : K 0 0 a = Real.sqrt Real.pi := by
  have hg := integral_gaussian (1 : ℝ)
  simpa [K, herm] using hg

private lemma K_zero_succ (m : ℕ) (a : ℝ) : K 0 (m + 1) a = a * K 0 m a := by
  let p : Polynomial ℝ := (herm m).comp (Polynomial.X + Polynomial.C (a / 2))
  have hcomp_deriv : Polynomial.derivative p =
      (Polynomial.derivative (herm m)).comp (Polynomial.X + Polynomial.C (a / 2)) := by
    simp [p, Polynomial.derivative_comp]
  have hibp := integral_poly_ibp p 1
  have hrhs : (∫ y : ℝ, p.eval y * (Polynomial.derivative (1 : Polynomial ℝ)).eval y * Real.exp (-y ^ 2)) = 0 := by
    simp
  rw [hrhs] at hibp
  have hlhs : (fun y : ℝ =>
      ((2 * Polynomial.X * p - Polynomial.derivative p).eval y) * (1 : Polynomial ℝ).eval y * Real.exp (-y ^ 2)) =
      fun y => (herm (m + 1)).eval (y + a / 2) * Real.exp (-y ^ 2) -
        a * ((herm m).eval (y + a / 2) * Real.exp (-y ^ 2)) := by
    ext y
    have hrec : (herm (m + 1)).eval (y + a / 2) =
        2 * (y + a / 2) * (herm m).eval (y + a / 2) - (Polynomial.derivative (herm m)).eval (y + a / 2) := by
      change (2 * Polynomial.X * herm m - Polynomial.derivative (herm m)).eval (y + a / 2) = _
      simp
    rw [hcomp_deriv]
    simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_one, mul_one]
    rw [hrec]
    ring
  rw [hlhs] at hibp
  have hint1 : Integrable (fun y : ℝ => (herm (m + 1)).eval (y + a / 2) * Real.exp (-y ^ 2)) := by
    convert integrable_poly_mul_exp_neg_sq ((herm (m + 1)).comp (Polynomial.X + Polynomial.C (a / 2))) using 1
    ext y; simp
  have hint2 : Integrable (fun y : ℝ => a * ((herm m).eval (y + a / 2) * Real.exp (-y ^ 2))) := by
    refine (Integrable.const_mul ?_ a)
    convert integrable_poly_mul_exp_neg_sq ((herm m).comp (Polynomial.X + Polynomial.C (a / 2))) using 1
    ext y; simp
  rw [integral_sub hint1 hint2, integral_const_mul] at hibp
  have hK1 : K 0 (m + 1) a = ∫ y : ℝ, (herm (m + 1)).eval (y + a / 2) * Real.exp (-y ^ 2) := by
    simp [K, herm]
  have hK0 : K 0 m a = ∫ y : ℝ, (herm m).eval (y + a / 2) * Real.exp (-y ^ 2) := by
    simp [K, herm]
  rw [hK1, hK0]
  linarith

private lemma K_succ_zero (k : ℕ) (a : ℝ) : K (k + 1) 0 a = -a * K k 0 a := by
  let p : Polynomial ℝ := (herm k).comp (Polynomial.X - Polynomial.C (a / 2))
  have hcomp_deriv : Polynomial.derivative p =
      (Polynomial.derivative (herm k)).comp (Polynomial.X - Polynomial.C (a / 2)) := by
    simp [p, Polynomial.derivative_comp]
  have hibp := integral_poly_ibp p 1
  have hrhs : (∫ y : ℝ, p.eval y * (Polynomial.derivative (1 : Polynomial ℝ)).eval y * Real.exp (-y ^ 2)) = 0 := by
    simp
  rw [hrhs] at hibp
  have hlhs : (fun y : ℝ =>
      ((2 * Polynomial.X * p - Polynomial.derivative p).eval y) * (1 : Polynomial ℝ).eval y * Real.exp (-y ^ 2)) =
      fun y => (herm (k + 1)).eval (y - a / 2) * Real.exp (-y ^ 2) +
        a * ((herm k).eval (y - a / 2) * Real.exp (-y ^ 2)) := by
    ext y
    have hrec : (herm (k + 1)).eval (y - a / 2) =
        2 * (y - a / 2) * (herm k).eval (y - a / 2) - (Polynomial.derivative (herm k)).eval (y - a / 2) := by
      change (2 * Polynomial.X * herm k - Polynomial.derivative (herm k)).eval (y - a / 2) = _
      simp
    rw [hcomp_deriv]
    simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_one, mul_one]
    rw [hrec]
    ring
  rw [hlhs] at hibp
  have hint1 : Integrable (fun y : ℝ => (herm (k + 1)).eval (y - a / 2) * Real.exp (-y ^ 2)) := by
    convert integrable_poly_mul_exp_neg_sq ((herm (k + 1)).comp (Polynomial.X - Polynomial.C (a / 2))) using 1
    ext y; simp
  have hint2 : Integrable (fun y : ℝ => a * ((herm k).eval (y - a / 2) * Real.exp (-y ^ 2))) := by
    refine (Integrable.const_mul ?_ a)
    convert integrable_poly_mul_exp_neg_sq ((herm k).comp (Polynomial.X - Polynomial.C (a / 2))) using 1
    ext y; simp
  rw [integral_add hint1 hint2, integral_const_mul] at hibp
  have hK1 : K (k + 1) 0 a = ∫ y : ℝ, (herm (k + 1)).eval (y - a / 2) * Real.exp (-y ^ 2) := by
    simp [K, herm]
  have hK0 : K k 0 a = ∫ y : ℝ, (herm k).eval (y - a / 2) * Real.exp (-y ^ 2) := by
    simp [K, herm]
  rw [hK1, hK0]
  linarith

private lemma K_succ_succ (k m : ℕ) (a : ℝ) :
    K (k + 1) (m + 1) a = 2 * ((m + 1 : ℕ) : ℝ) * K k m a - a * K k (m + 1) a := by
  let p : Polynomial ℝ := (herm k).comp (Polynomial.X - Polynomial.C (a / 2))
  let q : Polynomial ℝ := (herm (m + 1)).comp (Polynomial.X + Polynomial.C (a / 2))
  have hp_deriv : Polynomial.derivative p =
      (Polynomial.derivative (herm k)).comp (Polynomial.X - Polynomial.C (a / 2)) := by
    simp [p, Polynomial.derivative_comp]
  have hq_deriv : Polynomial.derivative q =
      (2 * ((m + 1 : ℕ) : Polynomial ℝ) * herm m).comp (Polynomial.X + Polynomial.C (a / 2)) := by
    simp [q, Polynomial.derivative_comp, herm_deriv]
  have hibp := integral_poly_ibp p q
  have hrhs : (fun y : ℝ => p.eval y * (Polynomial.derivative q).eval y * Real.exp (-y ^ 2)) =
      fun y => (2 * ((m + 1 : ℕ) : ℝ)) *
        ((herm k).eval (y - a / 2) * (herm m).eval (y + a / 2) * Real.exp (-y ^ 2)) := by
    ext y
    rw [hq_deriv]
    simp only [p, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_natCast, Polynomial.eval_X,
      Polynomial.eval_C]
    ring
  have hlhs : (fun y : ℝ =>
      ((2 * Polynomial.X * p - Polynomial.derivative p).eval y) * q.eval y * Real.exp (-y ^ 2)) =
      fun y => (herm (k + 1)).eval (y - a / 2) * (herm (m + 1)).eval (y + a / 2) * Real.exp (-y ^ 2) +
        a * ((herm k).eval (y - a / 2) * (herm (m + 1)).eval (y + a / 2) * Real.exp (-y ^ 2)) := by
    ext y
    have hrec : (herm (k + 1)).eval (y - a / 2) =
        2 * (y - a / 2) * (herm k).eval (y - a / 2) - (Polynomial.derivative (herm k)).eval (y - a / 2) := by
      change (2 * Polynomial.X * herm k - Polynomial.derivative (herm k)).eval (y - a / 2) = _
      simp
    rw [hp_deriv]
    simp only [p, q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C]
    rw [hrec]
    ring
  rw [hlhs, hrhs, integral_const_mul] at hibp
  have hint1 : Integrable (fun y : ℝ =>
      (herm (k + 1)).eval (y - a / 2) * (herm (m + 1)).eval (y + a / 2) * Real.exp (-y ^ 2)) := by
    convert integrable_poly_mul_exp_neg_sq
        ((herm (k + 1)).comp (Polynomial.X - Polynomial.C (a / 2)) *
         (herm (m + 1)).comp (Polynomial.X + Polynomial.C (a / 2))) using 1
    ext y; simp
  have hint2 : Integrable (fun y : ℝ =>
      a * ((herm k).eval (y - a / 2) * (herm (m + 1)).eval (y + a / 2) * Real.exp (-y ^ 2))) := by
    refine Integrable.const_mul ?_ a
    convert integrable_poly_mul_exp_neg_sq
        ((herm k).comp (Polynomial.X - Polynomial.C (a / 2)) *
         (herm (m + 1)).comp (Polynomial.X + Polynomial.C (a / 2))) using 1
    ext y; simp
  rw [integral_add hint1 hint2, integral_const_mul] at hibp
  unfold K
  linarith

private noncomputable def F (k m : ℕ) (a : ℝ) : ℝ :=
  Real.sqrt Real.pi * ∑ j ∈ Finset.range (k + 1),
    (2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (Nat.choose k j : ℝ) * (Nat.choose m j : ℝ) *
    (-a) ^ (k - j) * a ^ (m - j)

private lemma F_zero (m : ℕ) (a : ℝ) : F 0 m a = Real.sqrt Real.pi * a ^ m := by
  simp [F]

private lemma F_succ_zero (k : ℕ) (a : ℝ) : F (k + 1) 0 a = -a * F k 0 a := by
  have h : ∀ n : ℕ, F n 0 a = Real.sqrt Real.pi * (-a) ^ n := by
    intro n
    unfold F
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      have : Nat.choose 0 j = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)
      simp [this]
    · simp
  rw [h (k + 1), h k, pow_succ]
  ring

private lemma F_succ_succ (k m : ℕ) (a : ℝ) :
    F (k + 1) (m + 1) a = 2 * ((m + 1 : ℕ) : ℝ) * F k m a - a * F k (m + 1) a := by
  unfold F
  have hsum :
      (∑ j ∈ Finset.range (k + 2),
        (2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (Nat.choose (k + 1) j : ℝ) * (Nat.choose (m + 1) j : ℝ) *
        (-a) ^ (k + 1 - j) * a ^ (m + 1 - j)) =
      2 * ((m + 1 : ℕ) : ℝ) *
        (∑ j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (Nat.choose k j : ℝ) * (Nat.choose m j : ℝ) *
          (-a) ^ (k - j) * a ^ (m - j)) -
      a *
        (∑ j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (Nat.choose k j : ℝ) * (Nat.choose (m + 1) j : ℝ) *
          (-a) ^ (k - j) * a ^ (m + 1 - j)) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.choose_zero_right, Nat.sub_zero,
      Nat.cast_one, one_mul, mul_one]
    have hsplit : ∀ j ∈ Finset.range (k + 1),
        (2 : ℝ) ^ (j + 1) * (Nat.factorial (j + 1) : ℝ) * (Nat.choose (k + 1) (j + 1) : ℝ) *
          (Nat.choose (m + 1) (j + 1) : ℝ) * (-a) ^ (k + 1 - (j + 1)) * a ^ (m + 1 - (j + 1)) =
        2 * ((m + 1 : ℕ) : ℝ) *
          ((2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (Nat.choose k j : ℝ) * (Nat.choose m j : ℝ) *
            (-a) ^ (k - j) * a ^ (m - j)) +
        (-a) *
          ((2 : ℝ) ^ (j + 1) * (Nat.factorial (j + 1) : ℝ) * (Nat.choose k (j + 1) : ℝ) *
            (Nat.choose (m + 1) (j + 1) : ℝ) * (-a) ^ (k - (j + 1)) * a ^ (m + 1 - (j + 1))) := by
      intro j hj
      have hpas : (Nat.choose (k + 1) (j + 1) : ℝ) =
          (Nat.choose k j : ℝ) + (Nat.choose k (j + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ k j
      have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) := by
        have hnat' : (j + 1) * Nat.choose (m + 1) (j + 1) = (m + 1) * Nat.choose m j := by
          linarith [Nat.add_one_mul_choose_eq m j]
        exact_mod_cast hnat'
      have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
        exact_mod_cast Nat.factorial_succ j
      have hsubk : k + 1 - (j + 1) = k - j := Nat.succ_sub_succ k j
      have hsubm : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
      rw [hpas, hsubk, hsubm]
      have hterm2 : (-a) ^ (k - j) * (Nat.choose k (j + 1) : ℝ) =
          (-a) * (-a) ^ (k - (j + 1)) * (Nat.choose k (j + 1) : ℝ) := by
        by_cases hjk : j + 1 ≤ k
        · have heq : k - j = (k - (j + 1)) + 1 := by omega
          rw [heq, pow_succ]
          ring
        · have hcz : Nat.choose k (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hcz]
      have hterm1 : (2 : ℝ) ^ (j + 1) * (Nat.factorial (j + 1) : ℝ) * (Nat.choose k j : ℝ) *
          (Nat.choose (m + 1) (j + 1) : ℝ) =
          2 * ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ j * (Nat.factorial j : ℝ) *
            (Nat.choose k j : ℝ) * (Nat.choose m j : ℝ)) := by
        rw [pow_succ, hfac]
        calc
          (2 : ℝ) ^ j * 2 * (((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ)) * (Nat.choose k j : ℝ) *
              (Nat.choose (m + 1) (j + 1) : ℝ)
            = 2 * (2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (Nat.choose k j : ℝ) *
              (((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ)) := by ring
          _ = 2 * (2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (Nat.choose k j : ℝ) *
              (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ)) := by rw [hch]
          _ = 2 * ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ j * (Nat.factorial j : ℝ) *
              (Nat.choose k j : ℝ) * (Nat.choose m j : ℝ)) := by ring
      calc
        (2 : ℝ) ^ (j + 1) * (Nat.factorial (j + 1) : ℝ) *
            ((Nat.choose k j : ℝ) + (Nat.choose k (j + 1) : ℝ)) *
            (Nat.choose (m + 1) (j + 1) : ℝ) * (-a) ^ (k - j) * a ^ (m - j)
          = ((2 : ℝ) ^ (j + 1) * (Nat.factorial (j + 1) : ℝ) * (Nat.choose k j : ℝ) *
              (Nat.choose (m + 1) (j + 1) : ℝ)) * (-a) ^ (k - j) * a ^ (m - j) +
            (2 : ℝ) ^ (j + 1) * (Nat.factorial (j + 1) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) *
              ((-a) ^ (k - j) * (Nat.choose k (j + 1) : ℝ)) * a ^ (m - j) := by ring
        _ = 2 * ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ j * (Nat.factorial j : ℝ) *
              (Nat.choose k j : ℝ) * (Nat.choose m j : ℝ) * (-a) ^ (k - j) * a ^ (m - j)) +
            (2 : ℝ) ^ (j + 1) * (Nat.factorial (j + 1) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) *
              ((-a) * (-a) ^ (k - (j + 1)) * (Nat.choose k (j + 1) : ℝ)) * a ^ (m - j) := by
                rw [hterm1, hterm2]; ring
        _ = _ := by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hshift :
        (∑ j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (Nat.choose k j : ℝ) * (Nat.choose (m + 1) j : ℝ) *
          (-a) ^ (k - j) * a ^ (m + 1 - j)) =
        (∑ j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ (j + 1) * (Nat.factorial (j + 1) : ℝ) * (Nat.choose k (j + 1) : ℝ) *
          (Nat.choose (m + 1) (j + 1) : ℝ) * (-a) ^ (k - (j + 1)) * a ^ (m + 1 - (j + 1))) +
        (-a) ^ k * a ^ (m + 1) := by
      have h0 :
          (∑ j ∈ Finset.range (k + 2),
            (2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (Nat.choose k j : ℝ) * (Nat.choose (m + 1) j : ℝ) *
            (-a) ^ (k - j) * a ^ (m + 1 - j)) =
          (∑ j ∈ Finset.range (k + 1),
            (2 : ℝ) ^ j * (Nat.factorial j : ℝ) * (Nat.choose k j : ℝ) * (Nat.choose (m + 1) j : ℝ) *
            (-a) ^ (k - j) * a ^ (m + 1 - j)) := by
        rw [Finset.sum_range_succ]
        simp
      rw [← h0, Finset.sum_range_succ']
      simp
    rw [hshift]
    have hpow : (-a) ^ (k + 1) = (-a) * (-a) ^ k := by rw [pow_succ]; ring
    rw [hpow]
    ring
  rw [hsum]
  ring

private lemma K_eq_F (k m : ℕ) (a : ℝ) : K k m a = F k m a := by
  induction k generalizing m with
  | zero =>
    induction m with
    | zero =>
      rw [K_zero_zero, F_zero]
      simp
    | succ m ihm =>
      rw [K_zero_succ, ihm, F_zero, F_zero, pow_succ]
      ring
  | succ k ihk =>
    cases m with
    | zero =>
      rw [K_succ_zero, ihk 0, F_succ_zero]
    | succ m =>
      rw [K_succ_succ, ihk m, ihk (m + 1), F_succ_succ]

private lemma K_diag_eq_lag (k : ℕ) (a : ℝ) :
    K k k a = (2 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.sqrt Real.pi * lag k (a ^ 2 / 2) := by
  rw [K_eq_F]
  unfold F lag
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have hterm : ∀ r ∈ Finset.range (k + 1),
      (2 : ℝ) ^ (k - r) * (Nat.factorial (k - r) : ℝ) * (Nat.choose k (k - r) : ℝ) *
        (Nat.choose k (k - r) : ℝ) * (-a) ^ (k - (k - r)) * a ^ (k - (k - r)) =
      (2 : ℝ) ^ k * (Nat.factorial k : ℝ) *
        ((-1 : ℝ) ^ r * (Nat.choose k r : ℝ) * (a ^ 2 / 2) ^ r / (Nat.factorial r : ℝ)) := by
    intro r hr
    have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub : k - (k - r) = r := Nat.sub_sub_self hrle
    have hsym : Nat.choose k (k - r) = Nat.choose k r := Nat.choose_symm hrle
    have hfac_id : (Nat.factorial r : ℝ) * (Nat.factorial (k - r) : ℝ) * (Nat.choose k r : ℝ) =
        (Nat.factorial k : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial hrle
      exact_mod_cast (by linarith : r.factorial * (k - r).factorial * k.choose r = k.factorial)
    have hpow2 : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - r) * (2 : ℝ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hrle]
    have hne : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hne2 : (2 : ℝ) ^ r ≠ 0 := by positivity
    rw [hsub, hsym, div_pow, mul_assoc _ ((-a) ^ r) (a ^ r),
      show (-a) ^ r * a ^ r = (-1 : ℝ) ^ r * (a ^ 2) ^ r by
        rw [neg_eq_neg_one_mul, mul_pow, mul_assoc, ← mul_pow, ← sq]]
    rw [hpow2]
    field_simp [hne, hne2]
    linear_combination (Nat.choose k r : ℝ) * (a ^ 2) ^ r * hfac_id
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

private lemma lag_zero (k : ℕ) : lag k 0 = 1 := by
  unfold lag
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

private lemma abs_lag_mul_exp_le_one (k : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    |lag k u| * Real.exp (-(u / 2)) ≤ 1 := by
  set a : ℝ := Real.sqrt (2 * u)
  have ha2 : a ^ 2 = 2 * u := Real.sq_sqrt (by linarith)
  let f : ℝ → ℝ := fun x => (herm k).eval x * Real.exp (-x ^ 2 / 2)
  have hf_sq : ∀ x : ℝ, f x ^ 2 = (herm k).eval x * (herm k).eval x * Real.exp (-x ^ 2) := by
    intro x
    simp only [f]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1
    · ring
    · congr 1; ring
  have hshift :
      Real.exp (-(u / 2)) * K k k a = ∫ x : ℝ, f x * f (x + a) := by
    unfold K
    rw [← integral_const_mul]
    have htr := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun y : ℝ => Real.exp (-(u / 2)) *
        ((herm k).eval (y - a / 2) * (herm k).eval (y + a / 2) * Real.exp (-y ^ 2))) (a / 2)
    rw [← htr]
    congr 1
    ext x
    simp only [f]
    have h1 : x + a / 2 - a / 2 = x := by ring
    have h2 : x + a / 2 + a / 2 = x + a := by ring
    rw [h1, h2]
    calc
      Real.exp (-(u / 2)) * ((herm k).eval x * (herm k).eval (x + a) * Real.exp (-(x + a / 2) ^ 2))
        = (herm k).eval x * (herm k).eval (x + a) * (Real.exp (-(u / 2)) * Real.exp (-(x + a / 2) ^ 2)) := by ring
      _ = (herm k).eval x * (herm k).eval (x + a) * (Real.exp (-x ^ 2 / 2) * Real.exp (-(x + a) ^ 2 / 2)) := by
            congr 1
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            nlinarith [ha2]
      _ = _ := by ring
  have hf_sq_int : Integrable (fun x : ℝ => f x ^ 2) := by
    have hrew : (fun x : ℝ => f x ^ 2) = fun x => (herm k * herm k).eval x * Real.exp (-x ^ 2) := by
      ext x; rw [hf_sq, Polynomial.eval_mul]
    rw [hrew]
    exact integrable_poly_mul_exp_neg_sq (herm k * herm k)
  have hf_shift_sq_int : Integrable (fun x : ℝ => f (x + a) ^ 2) :=
    hf_sq_int.comp_add_right a
  have hprod_int : Integrable (fun x : ℝ => |f x * f (x + a)|) := by
    have hmaj : Integrable (fun x : ℝ => (f x ^ 2 + f (x + a) ^ 2) / 2) :=
      (hf_sq_int.add hf_shift_sq_int).div_const 2
    refine hmaj.mono' (Continuous.aestronglyMeasurable (by unfold f; fun_prop))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|f x| - |f (x + a)|), abs_mul (f x) (f (x + a)),
      sq_abs (f x), sq_abs (f (x + a))]
  have hK_norm : ∫ x : ℝ, f x ^ 2 = (2 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.sqrt Real.pi := by
    have h0 := K_diag_eq_lag k 0
    rw [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num, lag_zero, mul_one] at h0
    rw [← h0]
    unfold K
    congr 1
    ext x
    simp [hf_sq]
  have hle : |Real.exp (-(u / 2)) * K k k a| ≤ (2 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.sqrt Real.pi := by
    rw [hshift]
    calc
      |∫ x : ℝ, f x * f (x + a)|
        ≤ ∫ x : ℝ, |f x * f (x + a)| := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, (f x ^ 2 + f (x + a) ^ 2) / 2 := by
            refine integral_mono hprod_int ((hf_sq_int.add hf_shift_sq_int).div_const 2) fun x => ?_
            nlinarith [sq_nonneg (|f x| - |f (x + a)|), abs_mul (f x) (f (x + a)),
              sq_abs (f x), sq_abs (f (x + a))]
      _ = ((∫ x : ℝ, f x ^ 2) + (∫ x : ℝ, f (x + a) ^ 2)) / 2 := by
            rw [integral_div, integral_add hf_sq_int hf_shift_sq_int]
      _ = ∫ x : ℝ, f x ^ 2 := by
            rw [MeasureTheory.integral_add_right_eq_self (fun x : ℝ => f x ^ 2) a]
            ring
      _ = (2 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.sqrt Real.pi := hK_norm
  have hK_u : K k k a = (2 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.sqrt Real.pi * lag k u := by
    have h := K_diag_eq_lag k a
    rwa [show a ^ 2 / 2 = u by linarith] at h
  have hCpos : 0 < (2 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.sqrt Real.pi := by
    have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  rw [hK_u, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hCpos] at hle
  nlinarith

private lemma lag_three_term_zero (u : ℝ) : u * lag 0 u = lag 0 u - lag 1 u := by
  simp [lag, Finset.sum_range_succ]

private lemma lag_three_term_succ (k : ℕ) (u : ℝ) :
    u * lag (k + 1) u =
      (2 * ((k + 1 : ℕ) : ℝ) + 1) * lag (k + 1) u -
      ((k + 2 : ℕ) : ℝ) * lag (k + 2) u -
      ((k + 1 : ℕ) : ℝ) * lag k u := by
  unfold lag
  let term : ℕ → ℕ → ℝ := fun n j =>
    (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  have hpad1 : (∑ j ∈ Finset.range (k + 2), term (k + 1) j) =
      ∑ j ∈ Finset.range (k + 3), term (k + 1) j := by
    symm
    rw [Finset.sum_range_succ]
    simp [term]
  have hpad0 : (∑ j ∈ Finset.range (k + 1), term k j) =
      ∑ j ∈ Finset.range (k + 3), term k j := by
    symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h2 : Nat.choose k (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [term, h2]
  change u * (∑ j ∈ Finset.range (k + 2), term (k + 1) j) =
    (2 * ((k + 1 : ℕ) : ℝ) + 1) * (∑ j ∈ Finset.range (k + 2), term (k + 1) j) -
    ((k + 2 : ℕ) : ℝ) * (∑ j ∈ Finset.range (k + 3), term (k + 2) j) -
    ((k + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range (k + 1), term k j)
  rw [hpad1, hpad0]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ' (f := fun j =>
    (2 * ((k + 1 : ℕ) : ℝ) + 1) * term (k + 1) j -
    ((k + 2 : ℕ) : ℝ) * term (k + 2) j -
    ((k + 1 : ℕ) : ℝ) * term k j) (k + 2)]
  have h0 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * term (k + 1) 0 -
      ((k + 2 : ℕ) : ℝ) * term (k + 2) 0 -
      ((k + 1 : ℕ) : ℝ) * term k 0 = 0 := by
    simp only [term, pow_zero, Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one]
    push_cast
    ring
  rw [h0, add_zero]
  rw [Finset.sum_range_succ]
  have hlast : u * term (k + 1) (k + 2) = 0 := by
    simp [term]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [term]
  have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
    exact_mod_cast Nat.factorial_succ j
  have hne : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnej : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnat_id :
      (2 * (k + 1) + 1) * Nat.choose (k + 1) (j + 1) + (j + 1) * Nat.choose (k + 1) j =
      (k + 2) * Nat.choose (k + 2) (j + 1) + (k + 1) * Nat.choose k (j + 1) := by
    have hpas1 : Nat.choose (k + 2) (j + 1) = Nat.choose (k + 1) j + Nat.choose (k + 1) (j + 1) :=
      Nat.choose_succ_succ (k + 1) j
    have hpas2 : Nat.choose (k + 1) (j + 1) = Nat.choose k j + Nat.choose k (j + 1) :=
      Nat.choose_succ_succ k j
    have hmul : (j + 1) * Nat.choose (k + 1) (j + 1) = (k + 1) * Nat.choose k j := by
      linarith [Nat.add_one_mul_choose_eq k j]
    have hright : (k + 1 - j) * Nat.choose (k + 1) j = (j + 1) * Nat.choose (k + 1) (j + 1) := by
      linarith [Nat.choose_succ_right_eq (k + 1) j]
    have hdiff : (k + 1 - j) * Nat.choose (k + 1) j + (j + 1) * Nat.choose (k + 1) j =
        (k + 2) * Nat.choose (k + 1) j := by
      have : (k + 1 - j) + (j + 1) = k + 2 := by omega
      rw [← add_mul, this]
    have hsum_k : (k + 1) * Nat.choose (k + 1) (j + 1) =
        (k + 1) * Nat.choose k j + (k + 1) * Nat.choose k (j + 1) := by
      rw [hpas2]; ring
    have hpas1_mul : (k + 2) * Nat.choose (k + 2) (j + 1) =
        (k + 2) * Nat.choose (k + 1) j + (k + 2) * Nat.choose (k + 1) (j + 1) := by
      rw [hpas1]; ring
    linarith [hpas1_mul, hmul, hright, hdiff, hsum_k]
  have hreal_id :
      (2 * ((k + 1 : ℕ) : ℝ) + 1) * (Nat.choose (k + 1) (j + 1) : ℝ) -
      ((k + 2 : ℕ) : ℝ) * (Nat.choose (k + 2) (j + 1) : ℝ) -
      ((k + 1 : ℕ) : ℝ) * (Nat.choose k (j + 1) : ℝ) =
      -((j + 1 : ℕ) : ℝ) * (Nat.choose (k + 1) j : ℝ) := by
    have hr :
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * (Nat.choose (k + 1) (j + 1) : ℝ) +
        ((j + 1 : ℕ) : ℝ) * (Nat.choose (k + 1) j : ℝ) =
        ((k + 2 : ℕ) : ℝ) * (Nat.choose (k + 2) (j + 1) : ℝ) +
        ((k + 1 : ℕ) : ℝ) * (Nat.choose k (j + 1) : ℝ) := by
      exact_mod_cast hnat_id
    linarith
  rw [hfac, pow_succ (-1 : ℝ) j, pow_succ u j]
  field_simp [hne, hnej]
  have h1 :
      ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Nat.choose (k + 1) (j + 1) : ℝ) -
       ((k + 2 : ℕ) : ℝ) * (Nat.choose (k + 2) (j + 1) : ℝ) -
       ((k + 1 : ℕ) : ℝ) * (Nat.choose k (j + 1) : ℝ)) * (-(u ^ j * u)) =
      u * (Nat.choose (k + 1) j : ℝ) * u ^ j * ((j + 1 : ℕ) : ℝ) := by
    rw [hreal_id]; ring
  linarith [h1]

private lemma u_mul_abs_lag_le (k : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u * |lag k u| * Real.exp (-(u / 2)) ≤ 4 * ((k : ℝ) + 1) := by
  have hexp : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
  cases k with
  | zero =>
    have h0 := abs_lag_mul_exp_le_one 0 u hu
    have h1 := abs_lag_mul_exp_le_one 1 u hu
    have heq : u * |lag 0 u| = |u * lag 0 u| := by rw [abs_mul, abs_of_nonneg hu]
    rw [heq, lag_three_term_zero]
    have htri : |lag 0 u - lag 1 u| ≤ |lag 0 u| + |lag 1 u| := abs_sub _ _
    have hmul := mul_le_mul_of_nonneg_right htri hexp.le
    push_cast
    linarith
  | succ k =>
    have h0 := abs_lag_mul_exp_le_one k u hu
    have h1 := abs_lag_mul_exp_le_one (k + 1) u hu
    have h2 := abs_lag_mul_exp_le_one (k + 2) u hu
    have heq : u * |lag (k + 1) u| = |u * lag (k + 1) u| := by rw [abs_mul, abs_of_nonneg hu]
    rw [heq, lag_three_term_succ]
    have hc1 : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hc2 : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    have hc3 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have htri :
        |(2 * ((k + 1 : ℕ) : ℝ) + 1) * lag (k + 1) u -
          ((k + 2 : ℕ) : ℝ) * lag (k + 2) u -
          ((k + 1 : ℕ) : ℝ) * lag k u| ≤
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * |lag (k + 1) u| +
          ((k + 2 : ℕ) : ℝ) * |lag (k + 2) u| +
          ((k + 1 : ℕ) : ℝ) * |lag k u| := by
      have t1 := abs_sub
        ((2 * ((k + 1 : ℕ) : ℝ) + 1) * lag (k + 1) u - ((k + 2 : ℕ) : ℝ) * lag (k + 2) u)
        (((k + 1 : ℕ) : ℝ) * lag k u)
      have t2 := abs_sub
        ((2 * ((k + 1 : ℕ) : ℝ) + 1) * lag (k + 1) u)
        (((k + 2 : ℕ) : ℝ) * lag (k + 2) u)
      simp only [abs_mul, abs_of_nonneg hc1, abs_of_nonneg hc2, abs_of_nonneg hc3] at t1 t2
      linarith
    have hmul := mul_le_mul_of_nonneg_right htri hexp.le
    have hb1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * (|lag (k + 1) u| * Real.exp (-(u / 2))) ≤
        2 * ((k + 1 : ℕ) : ℝ) + 1 := by nlinarith
    have hb2 : ((k + 2 : ℕ) : ℝ) * (|lag (k + 2) u| * Real.exp (-(u / 2))) ≤
        ((k + 2 : ℕ) : ℝ) := by nlinarith
    have hb3 : ((k + 1 : ℕ) : ℝ) * (|lag k u| * Real.exp (-(u / 2))) ≤
        ((k + 1 : ℕ) : ℝ) := by nlinarith
    push_cast at hmul hb1 hb2 hb3 ⊢
    linarith

private lemma u_sq_mul_abs_lag_le (k : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u ^ 2 * |lag k u| * Real.exp (-(u / 2)) ≤ 16 * ((k : ℝ) + 1) ^ 2 := by
  have hexp : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
  cases k with
  | zero =>
    have h0 := u_mul_abs_lag_le 0 u hu
    have h1 := u_mul_abs_lag_le 1 u hu
    have heq : u ^ 2 * |lag 0 u| = u * |u * lag 0 u| := by
      rw [abs_mul, abs_of_nonneg hu]; ring
    rw [heq, lag_three_term_zero]
    have htri : |lag 0 u - lag 1 u| ≤ |lag 0 u| + |lag 1 u| := abs_sub _ _
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hu) hexp.le
    push_cast at h0 h1 ⊢
    linarith
  | succ k =>
    have h0 := u_mul_abs_lag_le k u hu
    have h1 := u_mul_abs_lag_le (k + 1) u hu
    have h2 := u_mul_abs_lag_le (k + 2) u hu
    have heq : u ^ 2 * |lag (k + 1) u| = u * |u * lag (k + 1) u| := by
      rw [abs_mul, abs_of_nonneg hu]; ring
    rw [heq, lag_three_term_succ]
    have hc1 : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hc2 : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    have hc3 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have htri :
        |(2 * ((k + 1 : ℕ) : ℝ) + 1) * lag (k + 1) u -
          ((k + 2 : ℕ) : ℝ) * lag (k + 2) u -
          ((k + 1 : ℕ) : ℝ) * lag k u| ≤
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * |lag (k + 1) u| +
          ((k + 2 : ℕ) : ℝ) * |lag (k + 2) u| +
          ((k + 1 : ℕ) : ℝ) * |lag k u| := by
      have t1 := abs_sub
        ((2 * ((k + 1 : ℕ) : ℝ) + 1) * lag (k + 1) u - ((k + 2 : ℕ) : ℝ) * lag (k + 2) u)
        (((k + 1 : ℕ) : ℝ) * lag k u)
      have t2 := abs_sub
        ((2 * ((k + 1 : ℕ) : ℝ) + 1) * lag (k + 1) u)
        (((k + 2 : ℕ) : ℝ) * lag (k + 2) u)
      simp only [abs_mul, abs_of_nonneg hc1, abs_of_nonneg hc2, abs_of_nonneg hc3] at t1 t2
      linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hu) hexp.le
    have hb1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * (u * |lag (k + 1) u| * Real.exp (-(u / 2))) ≤
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * (4 * (((k + 1 : ℕ) : ℝ) + 1)) := by nlinarith
    have hb2 : ((k + 2 : ℕ) : ℝ) * (u * |lag (k + 2) u| * Real.exp (-(u / 2))) ≤
        ((k + 2 : ℕ) : ℝ) * (4 * (((k + 2 : ℕ) : ℝ) + 1)) := by nlinarith
    have hb3 : ((k + 1 : ℕ) : ℝ) * (u * |lag k u| * Real.exp (-(u / 2))) ≤
        ((k + 1 : ℕ) : ℝ) * (4 * ((k : ℝ) + 1)) := by nlinarith
    push_cast at hmul hb1 hb2 hb3 ⊢
    nlinarith

end OMA.P_mo_454107_R1_H2

theorem OMA.solution : OMA.R_mo_454107_R1.H2 := by
  refine ⟨16, by norm_num, fun k u hu => ?_⟩
  constructor
  · exact (OMA.P_mo_454107_R1_H2.abs_lag_mul_exp_le_one k u hu).trans (by norm_num)
  · exact OMA.P_mo_454107_R1_H2.u_sq_mul_abs_lag_le k u hu
