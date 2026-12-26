import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @MonMothma1ABY
-- Credit: @chikchikchak
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c0cfa41d60611970fae0745a00494164f989a57/proofs/Green65.green_65.variants.prime_minus_one.R1.H2.R1.H2.R1.H2.R1.H2.lean#L154-L260 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c0cfa41d60611970fae0745a00494164f989a57/proofs/Green65.green_65.variants.prime_minus_one.R1.H2.R1.H2.R1.H2.R1.H2.lean#L230-L260 (via LTS Wiki)

/-!
# Approximation of a von Mangoldt exponential sum on a major arc

We first work at the rational phase a/q. On the reduced residue
classes the assumed progression errors contribute at most φ(q) B.
The remaining terms are supported on powers of primes dividing q.
We then apply finite summation by parts to introduce the offset β.

The Ramanujan identity and its helper lemmas below are from
@chikchikchak's proof of Green's Corollary 6.4, #301904.
-/

open Finset Real
open scoped FourierTransform ArithmeticFunction.Moebius

namespace Cor64

/-- `e(x) = 1` exactly at the integers. -/
lemma e_eq_one_iff (x : ℝ) : (𝐞 x : ℂ) = 1 ↔ ∃ n : ℤ, x = n := by
  rw [Real.fourierChar_apply, Complex.exp_eq_one_iff]
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : ((2 * π * x : ℝ) : ℂ) = ((2 * π * n : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]; push_cast; ring
    have h3 := Complex.ofReal_injective h2
    have h4 : (2 * π) * x = (2 * π) * (n : ℝ) := by linarith
    exact mul_left_cancel₀ hπ h4
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- The sum of `e(b m / k)` over `b < k` is `k` if `k ∣ m` and `0` otherwise. -/
lemma sum_e_range (k m : ℕ) (hk : 0 < k) :
    ∑ b ∈ range k, (𝐞 ((b : ℝ) * m / k) : ℂ) = if k ∣ m then (k : ℂ) else 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  set ζ : ℂ := (𝐞 ((m : ℝ) / k) : ℂ) with hζ
  have hpow : ∀ b : ℕ, (𝐞 ((b : ℝ) * m / k) : ℂ) = ζ ^ b := by
    intro b
    rw [hζ, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_div_assoc]
  simp_rw [hpow]
  split_ifs with hdvd
  · obtain ⟨j, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [hζ, e_eq_one_iff]
      exact ⟨j, by rw [Nat.cast_mul, mul_div_cancel_left₀ _ hk']; norm_cast⟩
    rw [hζ1]; simp
  · have hζk : ζ ^ k = 1 := by
      rw [hζ, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_div_cancel₀ _ hk',
        e_eq_one_iff]
      exact ⟨m, by norm_cast⟩
    have hζne : ζ ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := (e_eq_one_iff _).mp h
      apply hdvd
      have hm : (m : ℝ) = n * k := by rw [← hn]; field_simp
      have hmZ : (m : ℤ) = n * k := by exact_mod_cast hm
      have : (k : ℤ) ∣ (m : ℤ) := ⟨n, by rw [hmZ]; ring⟩
      exact_mod_cast this
    rw [geom_sum_eq hζne, hζk, sub_self, zero_div]

/-- Coprimality as a Möbius sum over common divisors. -/
lemma coprime_indicator (a q : ℕ) :
    (if a.Coprime q then (1 : ℂ) else 0) = ∑ d ∈ (Nat.gcd a q).divisors, (μ d : ℂ) := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f (Nat.gcd a q))
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply] at h
  rw [h]

/-- Reindexing the multiples of `d` below `q`. -/
lemma sum_filter_dvd_range (q d : ℕ) (hd : 0 < d) (hdq : d ∣ q) (g : ℕ → ℂ) :
    ∑ a ∈ (range q).filter (d ∣ ·), g a = ∑ b ∈ range (q / d), g (d * b) := by
  symm
  refine Finset.sum_nbij' (fun b => d * b) (fun a => a / d) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
    refine ⟨?_, dvd_mul_right d b⟩
    obtain ⟨k, rfl⟩ := hdq
    rw [Nat.mul_div_cancel_left _ hd] at hb
    exact Nat.mul_lt_mul_of_pos_left hb hd
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact Nat.div_lt_div_of_lt_of_dvd hdq ha.1
  · intro b _
    simp [Nat.mul_div_cancel_left _ hd]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    exact Nat.mul_div_cancel' ha.2
  · intro b _; rfl

/-- The Ramanujan sum as a Möbius sum. -/
lemma ramanujan_eq (q m : ℕ) (hq : 0 < q) :
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), (𝐞 ((a : ℝ) * m / q) : ℂ) =
      ∑ d ∈ q.divisors, (μ d : ℂ) * (if q / d ∣ m then ((q / d : ℕ) : ℂ) else 0) := by
  rw [Finset.sum_filter]
  have h1 : ∀ a ∈ range q, (if a.Coprime q then (𝐞 ((a : ℝ) * m / q) : ℂ) else 0) =
      ∑ d ∈ (Nat.gcd a q).divisors, (μ d : ℂ) * (𝐞 ((a : ℝ) * m / q) : ℂ) := by
    intro a _
    rw [← Finset.sum_mul, ← coprime_indicator]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := q.divisors) (s' := fun d => (range q).filter (d ∣ ·))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← Finset.mul_sum, sum_filter_dvd_range q d hd0 hdq]
    have hqd : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
    have hre : ∀ b : ℕ, (𝐞 (((d * b : ℕ) : ℝ) * m / q) : ℂ) = (𝐞 ((b : ℝ) * m / ((q / d : ℕ) : ℝ)) : ℂ) := by
      intro b
      congr 2
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      rw [Nat.cast_div hdq hd', Nat.cast_mul]
      field_simp
    simp_rw [hre]
    rw [sum_e_range (q / d) m hqd]
  · intro a d
    simp only [Finset.mem_range, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨ha, hd1, -⟩
      exact ⟨⟨ha, hd1.trans (Nat.gcd_dvd_left a q)⟩, hd1.trans (Nat.gcd_dvd_right a q), hq.ne'⟩
    · rintro ⟨⟨ha, hda⟩, hdq, -⟩
      exact ⟨ha, Nat.dvd_gcd hda hdq, (Nat.gcd_pos_of_pos_right a hq).ne'⟩

end Cor64

namespace MajorPhase

noncomputable def weight (q a r : ℕ) : ℂ := 𝐞 ((r:ℝ) * a / q)

lemma weight_norm (q a r : ℕ) : ‖weight q a r‖ = 1 := Circle.norm_coe _

theorem reduced (q a : ℕ) (hq : 1 ≤ q) (cop : a.Coprime q) :
    (∑ r ∈ (range q).filter (fun r => Nat.Coprime r q), weight q a r) = (μ q : ℂ) := by
  unfold weight
  rw [Cor64.ramanujan_eq q a hq, sum_eq_single_of_mem q (Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩)]
  · simp [Nat.div_self (show 0 < q by omega)]
  intro d hd ne
  have dv := Nat.dvd_of_mem_divisors hd
  have bad : ¬ q/d ∣ a := by
    intro divides
    have one := Nat.eq_one_of_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd divides (Nat.div_dvd_of_dvd dv) : q/d ∣ 1)
    have eq := Nat.div_mul_cancel dv
    rw [one,one_mul] at eq
    exact ne eq
  simp [bad]

lemma periodic (q a m : ℕ) (hq : 1 ≤ q) : weight q a m = weight q a (m%q) := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have ht : ((m%q:ℕ) : ℝ) + (q:ℝ) * (↑(m/q:ℕ) : ℝ) = m := by
    exact_mod_cast Nat.mod_add_div m q
  have rel : (m:ℝ) * a / q = (↑(m%q:ℕ) : ℝ) * a / q + (↑(m/q:ℕ) : ℝ)*a := by
    field_simp
    linear_combination - (a:ℝ)*ht
  have per : (𝐞 ((↑(m/q:ℕ) : ℝ)*a) : ℂ) = 1 :=
    (Cor64.e_eq_one_iff _).mpr ⟨(↑(m/q:ℕ) : ℤ) * a, by push_cast; rfl⟩
  unfold weight
  rw [rel, AddChar.map_add_eq_mul, Circle.coe_mul, per, mul_one]

theorem phase (q a m : ℕ) (hq : 1 ≤ q) (β : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)) =
      weight q a (m%q) * (𝐞 ((m : ℝ) * β) : ℂ) := by
  rw [← periodic q a m hq]
  unfold weight
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

end MajorPhase

namespace MajorPhase

theorem errors (q a x : ℕ) (hq : 1 ≤ q) (cop : a.Coprime q)
    (B : ℝ) (F : ℕ → ℝ)
    (h : ∀ r ∈ (range q).filter (fun r => Nat.Coprime r q),
      |F r - (x:ℝ) / Nat.totient q| ≤ B) :
    ‖(∑ r ∈ (range q).filter (fun r => Nat.Coprime r q), (F r : ℂ) * weight q a r)
      - (x:ℂ) * ((μ q : ℂ) / Nat.totient q)‖ ≤ (Nat.totient q : ℝ) * B := by
  let S := (range q).filter (fun r => Nat.Coprime r q)
  have card : S.card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
    exact congrArg Finset.card (Finset.filter_congr fun r _ => Nat.coprime_comm)
  let v := (x:ℝ) / Nat.totient q
  have main : (x:ℂ) * ((μ q : ℂ) / Nat.totient q) =
      ∑ r ∈ S, (v:ℂ) * weight q a r := by
    rw [← Finset.mul_sum, show ∑ r ∈ S, weight q a r = (μ q:ℂ) from reduced q a hq cop]
    unfold v
    push_cast
    ring
  rw [main, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ S, B := by
      apply Finset.sum_le_sum
      intro r hr
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, weight_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact h r hr
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card]

lemma geom (m : ℕ) (β : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) =
      (𝐞 ((m : ℝ) * β) : ℂ) := by
  rw [Real.fourierChar_apply]
  congr 1
  push_cast
  ring

end MajorPhase

namespace ANon

open ArithmeticFunction

theorem exceptional (N q x : ℕ) (hn : 2 ≤ N) (hq : 1 ≤ q) (hx : x ≤ N) :
    (∑ m ∈ (Icc 1 x).filter (fun m => ¬ Nat.Coprime m q), ArithmeticFunction.vonMangoldt m)
      ≤ (q : ℝ) * Real.log N := by
  let M := ∏ p ∈ Icc 1 q, p ^ Nat.log p N
  have mp : 0 < M := Finset.prod_pos fun p hp =>
    pow_pos (show 0 < p from (mem_Icc.mp hp).1) _
  have mb : M ≤ N^q := by
    calc
      _ ≤ ∏ _p ∈ Icc 1 q, N :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.pow_log_le_self p (by omega))
      _ = _ := by simp [Nat.card_Icc]
  rw [← Finset.sum_filter_ne_zero]
  calc
    _ ≤ ∑ m ∈ M.divisors, ArithmeticFunction.vonMangoldt m := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
      intro m hm
      obtain ⟨hm,hv⟩ := mem_filter.mp hm
      obtain ⟨hi,hc⟩ := mem_filter.mp hm
      obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff m).mp (vonMangoldt_ne_zero_iff.mp hv)
      have pd : p ∣ q := hp.dvd_iff_not_coprime.mpr (fun h => hc (h.pow_left k))
      have pq : p ∈ Icc 1 q := mem_Icc.mpr ⟨hp.pos, Nat.le_of_dvd hq pd⟩
      have kl := Nat.le_log_of_pow_le hp.one_lt ((mem_Icc.mp hi).2.trans hx)
      exact Nat.mem_divisors.mpr ⟨(pow_dvd_pow p kl).trans
        (Finset.dvd_prod_of_mem (fun t => t ^ Nat.log t N) pq), mp.ne'⟩
    _ = Real.log (M : ℝ) := vonMangoldt_sum
    _ ≤ Real.log ((N : ℝ)^q) := Real.log_le_log (by positivity) (by exact_mod_cast mb)
    _ = _ := Real.log_pow _ _

end ANon

namespace AGroup

theorem split (x q : ℕ) (hq : 1 ≤ q) (w : ℕ → ℂ) (f : ℕ → ℝ) :
    (∑ m ∈ Icc 1 x, (f m : ℂ) * w (m % q)) =
      (∑ r ∈ (range q).filter (fun r => Nat.Coprime r q),
        ((∑ m ∈ (Icc 1 x).filter (fun m => m % q = r), f m : ℝ) : ℂ) * w r) +
      ∑ m ∈ (Icc 1 x).filter (fun m => ¬ Nat.Coprime m q), (f m : ℂ) * w (m % q) := by
  let R := (range q).filter (fun r => Nat.Coprime r q)
  have mem (m : ℕ) : m % q ∈ R ↔ Nat.Coprime m q := by
    rw [mem_filter, mem_range, and_iff_right (Nat.mod_lt m hq)]
    unfold Nat.Coprime
    rw [← Nat.gcd_rec q m, Nat.gcd_comm]
  have fibers := sum_fiberwise_eq_sum_filter (Icc 1 x) R (fun m => m % q)
    (fun m => (f m : ℂ) * w (m % q))
  simp only [mem] at fibers
  rw [← sum_filter_add_sum_filter_not (Icc 1 x) (fun m => Nat.Coprime m q)
    (fun m => (f m : ℂ) * w (m % q)), ← fibers]
  refine congrArg (· + _) (sum_congr rfl fun r _ => ?_)
  rw [Complex.ofReal_sum, sum_mul]
  exact sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2]

end AGroup

namespace AAbel

theorem bound (N : ℕ) (hn : 2 ≤ N) (β C : ℝ) (hc : 0 ≤ C) (f : ℕ → ℂ)
    (h : ∀ x ∈ Icc 1 N, ‖∑ m ∈ Icc 1 x, f m‖ ≤ C) :
    ‖∑ m ∈ Icc 1 N, f m * (𝐞 ((m : ℝ) * β) : ℂ)‖ ≤
      (1 + 2 * Real.pi * (N : ℝ) * |β|) * C := by
  let e (m : ℕ) := (𝐞 ((m : ℝ) * β) : ℂ)
  have unit (m : ℕ) : ‖e m‖ = 1 := by
    unfold e
    rw [Real.fourierChar_apply,Complex.norm_exp_ofReal_mul_I]
  have diff (m : ℕ) : ‖e m - e (m+1)‖ ≤ 2 * Real.pi * |β| := by
    have step : e (m+1) = e m * (𝐞 β : ℂ) := by
      unfold e
      simp only [Real.fourierChar_apply]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [norm_sub_rev,step,← mul_sub_one,norm_mul,unit,one_mul,
      Real.fourierChar_apply,mul_comm _ Complex.I]
    have b := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2 * Real.pi * β)
    rwa [Real.norm_eq_abs, abs_mul,abs_of_pos (show 0 < 2 * Real.pi by positivity)] at b
  let S (x : ℕ) := ∑ m ∈ Icc 1 x, f m
  let W (x : ℕ) := ∑ m ∈ Icc 1 x, f m * e m
  have add (u : ℕ → ℂ) (x : ℕ) :
      ∑ m ∈ Icc 1 (x+1), u m = u (x+1) + ∑ m ∈ Icc 1 x, u m := by
    rw [show Icc 1 (x+1) = insert (x+1) (Icc 1 x) by ext a; simp; omega,
      sum_insert (by simp)]
  -- Subtract the partial sum multiplied by the next phase.
  have rem (x : ℕ) (hx : x ≤ N) :
      ‖W x - S x * e (x+1)‖ ≤ (x:ℝ) * C * (2 * Real.pi * |β|) := by
    induction x with
    | zero => simp [W,S]
    | succ x ih =>
      have eq : W (x+1) - S (x+1) * e (x+1+1) =
          W x - S x * e (x+1) + S (x+1) * (e (x+1) - e (x+1+1)) := by
        unfold W S
        rw [add (fun m => f m * e m) x,add f x]
        ring
      rw [eq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have b : ‖S (x+1)‖ ≤ C := h _ (mem_Icc.mpr ⟨by omega,hx⟩)
      refine (add_le_add (ih (by omega))
        (mul_le_mul b (diff (x+1)) (norm_nonneg _) hc)).trans ?_
      push_cast
      exact le_of_eq (by ring)
  change ‖W N‖ ≤ _
  calc
    ‖W N‖ ≤ ‖W N - S N * e (N+1)‖ + ‖S N * e (N+1)‖ := by
      simpa using norm_add_le (W N - S N * e (N+1)) (S N * e (N+1))
    _ ≤ (N:ℝ) * C * (2 * Real.pi * |β|) + C := by
      rw [norm_mul,unit,mul_one]
      exact add_le_add (rem N le_rfl) (h N (mem_Icc.mpr ⟨by omega,le_rfl⟩))
    _ = _ := by ring

end AAbel

namespace MajorPhase

noncomputable def discrepancy (q a m : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt m : ℂ) * weight q a (m % q) - (μ q : ℂ) / Nat.totient q

lemma partial_bound (N q a x : ℕ) (hn : 2 ≤ N) (hq : 1 ≤ q)
    (cop : a.Coprime q) (hx : x ≤ N) (B : ℝ)
    (h : ∀ r ∈ (range q).filter (fun r => Nat.Coprime r q),
      |∑ m ∈ (Icc 1 x).filter (fun m => m % q = r), ArithmeticFunction.vonMangoldt m
        - (x : ℝ) / (Nat.totient q : ℝ)| ≤ B) :
    ‖∑ m ∈ Icc 1 x, discrepancy q a m‖ ≤ (Nat.totient q : ℝ) * B + (q : ℝ) * Real.log N := by
  unfold discrepancy
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
    AGroup.split x q hq (weight q a) ArithmeticFunction.vonMangoldt, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact errors q a x hq cop B (fun r =>
      ∑ m ∈ (Icc 1 x).filter (fun m => m % q = r), ArithmeticFunction.vonMangoldt m) h
  · refine (norm_sum_le _ _).trans (le_trans ?_ (ANon.exceptional N q x hn hq hx))
    refine sum_le_sum fun m _ => ?_
    rw [norm_mul, weight_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg
      ArithmeticFunction.vonMangoldt_nonneg]

end MajorPhase

open MajorPhase

theorem OMA.solution : OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro N q a hn hq _ cop β B hb ap
  have ln : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  let C := (Nat.totient q : ℝ) * B + (q : ℝ) * Real.log N
  have pos : 0 ≤ C := by unfold C; positivity
  have estimate := AAbel.bound N hn β C pos (discrepancy q a)
    (fun x hx => partial_bound N q a x hn hq cop (mem_Icc.mp hx).2 B (ap x hx))
  refine le_trans (le_of_eq ?_) estimate
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [phase q a m hq β, geom m β]
  unfold discrepancy
  ring
