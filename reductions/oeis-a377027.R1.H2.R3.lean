import OMAReductions.R_oeis_a377027_R1
import Mathlib

-- Reduction oeis-a377027.R1.H2.R3 of step oeis-a377027.R1.H2
-- Credit: @gaogentleman-beep
-- SPDX-License-Identifier: Apache-2.0

/-!
# A377027: sparsity of ones without a doubling assumption

Write M = count a N 1. If the reset products are bounded, we prove that
M/N tends to zero. This is an upper-density bound, so peaks along even
a sparse subsequence are excluded. No recurrence hypothesis is needed
for this part. It does not say that a last reset is possible.

* The two-adic balance gives at least X/12 distinct labels by X = M-1.
* For any h, at all but a small fraction of integers x there is a
  bounded scale v such that the part of x supported on primes up to
  2^(v*h) is at most 2^v. We prove this by counting on whole periods
  and comparing exact fibers of the smooth-part map. The two sieve
  product estimates follow from elementary factorial bounds.
* A backward trace of a suitable label encounters a large-rank source
  y. Starting with a direct arrival from 1 and one more arrival using y,
  we amplify the number of arrivals and then double the accessible range
  at every step. A positive density peak now forces a late reset.
* It remains to force a positive collision probability along some
  subsequence and to rule out positive upper density at every fixed
  label other than 1. These are the two new hypotheses.

Source: https://oeis.org/A377027
The statement is by @mradon1337 and the parent by @vick33. We extend
the rank argument of @MonMothma1ABY and use @Aranduil's valuation
balance. See also @ayancju's two-source idea, @sunidhiashtekar's
density approach and the one-scale sieve in PR #374514.
-/

/-! ## Exact counts over periods -/

namespace A377Sieve
open Finset

/-- Multiplication by a new prime identifies the inputs removed by that
sieve step with the surviving inputs up to `n / p` for the original sieve. -/
lemma raw_insert {p n : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ s, Nat.Prime q) (hne : p ∉ s) :
    ((#{i ∈ Icc 1 n | ∀ q ∈ (insert p s), ¬q ∣ i}) : ℕ) + ((#{i ∈ Icc 1 (n/p) | ∀ q ∈ s, ¬q ∣ i}) : ℕ) = ((#{i ∈ Icc 1 n | ∀ q ∈ s, ¬q ∣ i}) : ℕ) := by
  let A := {i ∈ Icc 1 n | ∀ q ∈ s, ¬q ∣ i}
  have keep : ((#{i ∈ Icc 1 n | ∀ q ∈ (insert p s), ¬q ∣ i}) : ℕ) = #(A.filter fun i => ¬p ∣ i) := by
    apply congrArg Finset.card
    ext i
    simp only [A, mem_filter, forall_mem_insert]
    exact ⟨fun ⟨hi, hpi, hsi⟩ => ⟨⟨hi, hsi⟩, hpi⟩,
      fun ⟨⟨hi, hsi⟩, hpi⟩ => ⟨hi, hpi, hsi⟩⟩
  have remove : ((#{i ∈ Icc 1 (n/p) | ∀ q ∈ s, ¬q ∣ i}) : ℕ) = #(A.filter fun i => p ∣ i) := by
    refine Finset.card_bij (fun i _ => i*p) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi, hsi⟩ := mem_filter.mp hi
      obtain ⟨hpos, hle⟩ := mem_Icc.mp hi
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hpos hp.pos,
        (Nat.le_div_iff_mul_le hp.pos).mp hle⟩, ?_⟩, Nat.dvd_mul_left p i⟩
      intro q hq hd
      rcases (hs q hq).dvd_mul.mp hd with hqi | hqp
      · exact hsi q hq hqi
      · have heq := (Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp hqp
        exact hne (heq ▸ hq)
    · intro i _ j _ hij
      exact Nat.mul_right_cancel hp.pos hij
    · intro j hj
      obtain ⟨hj, hdiv⟩ := mem_filter.mp hj
      obtain ⟨i, rfl⟩ := hdiv
      rw [Nat.mul_comm p i] at hj
      obtain ⟨hi, hsi⟩ := mem_filter.mp hj
      obtain ⟨hpos, hle⟩ := mem_Icc.mp hi
      refine ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right hpos,
        (Nat.le_div_iff_mul_le hp.pos).mpr hle⟩, ?_⟩, Nat.mul_comm i p⟩
      exact fun q hq hd => hsi q hq (Nat.dvd_mul_right_of_dvd hd p)
  rw [keep, remove, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not (s := A) (fun i => p ∣ i)

end A377Sieve

namespace A377Sieve
open Finset

/-- The count is exact on every whole number of periods, including zero. -/
lemma raw_exact {s : Finset ℕ} {n : ℕ} (hp : ∀ p ∈ s, Nat.Prime p)
    (hd : (∏ p ∈ s, p) ∣ n) : (((#{i ∈ Icc 1 n | ∀ q ∈ s, ¬q ∣ i}) : ℕ) : ℝ) = n * (∏ q ∈ s, (1 - 1 / (q:ℝ))) := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | @insert p s hne ih =>
    have hprime := hp p (mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    rw [prod_insert hne] at hd
    have hpn : p ∣ n := dvd_trans (dvd_mul_right _ _) hd
    have htop : (∏ q ∈ s, q) ∣ n := dvd_trans (dvd_mul_left _ _) hd
    have hlow : (∏ q ∈ s, q) ∣ n/p := by
      obtain ⟨k, hk⟩ := hd
      refine ⟨k, ?_⟩
      rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ hprime.pos]
    have h : (((#{i ∈ Icc 1 n | ∀ q ∈ (insert p s), ¬q ∣ i}) : ℕ) : ℝ) + (((#{i ∈ Icc 1 (n/p) | ∀ q ∈ s, ¬q ∣ i}) : ℕ) : ℝ) = (((#{i ∈ Icc 1 n | ∀ q ∈ s, ¬q ∣ i}) : ℕ) : ℝ) := by
      exact_mod_cast raw_insert (n := n) hprime hs hne
    have hdiv : ((n/p : ℕ) : ℝ) = (n : ℝ) / p := by
      apply (eq_div_iff (show (p : ℝ) ≠ 0 by exact_mod_cast hprime.ne_zero)).mpr
      exact_mod_cast Nat.div_mul_cancel hpn
    rw [ih hs hlow, ih hs htop, hdiv] at h
    rw [eq_sub_of_add_eq h]
    simp only [prod_insert hne]
    ring

end A377Sieve

/-! ## Elementary smooth-part bounds -/

namespace A377Sieve
open Finset

private lemma sh_double (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ Icc 1 n, 1 / (d : ℝ)) + 1/2 ≤ (∑ d ∈ Icc 1 (n*2), 1 / (d : ℝ)) ∧
    (∑ d ∈ Icc 1 (n*2), 1 / (d : ℝ)) ≤ (∑ d ∈ Icc 1 n, 1 / (d : ℝ)) + 1 := by
  have hu : Icc 1 (n*2) = Icc 1 n ∪ Ioc n (n*2) := by
    ext d
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 n) (Ioc n (n*2)) := by
    refine disjoint_left.mpr fun d h₁ h₂ => ?_
    exact (not_lt_of_ge (mem_Icc.mp h₁).2) (mem_Ioc.mp h₂).1
  have hc : #(Ioc n (n*2)) = n := by rw [Nat.card_Ioc]; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hu, sum_union hd]
  constructor
  · apply add_le_add_right
    calc
      (1 : ℝ)/2 = ∑ _d ∈ Ioc n (n*2), 1 / ((n : ℝ)*2) := by
        rw [sum_const, hc, nsmul_eq_mul, mul_one_div, ← div_div, div_self hn'.ne']
      _ ≤ ∑ d ∈ Ioc n (n*2), 1 / (d : ℝ) := by
        refine sum_le_sum fun d hd' => ?_
        obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hd'
        exact one_div_le_one_div_of_le (by exact_mod_cast hn.trans h₁) (by exact_mod_cast h₂)
  · apply add_le_add_right
    calc
      (∑ d ∈ Ioc n (n*2), 1 / (d : ℝ)) ≤ ∑ _d ∈ Ioc n (n*2), 1 / (n : ℝ) := by
        refine sum_le_sum fun d hd' => ?_
        exact one_div_le_one_div_of_le hn' (by exact_mod_cast (mem_Ioc.mp hd').1.le)
      _ = 1 := by rw [sum_const, hc, nsmul_eq_mul, mul_one_div_cancel hn'.ne']

lemma harmonic_bounds (t : ℕ) :
    (t : ℝ)/2 ≤ (∑ d ∈ Icc 1 (2^t : ℕ), 1 / (d : ℝ)) ∧
    (∑ d ∈ Icc 1 (2^t : ℕ), 1 / (d : ℝ)) ≤ (t : ℝ)+1 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    obtain ⟨hl, hu⟩ := sh_double (2^t) (by positivity)
    rw [pow_succ, Nat.cast_succ]
    constructor
    · linarith only [hl, ih.1]
    · linarith only [hu, ih.2]

end A377Sieve

namespace A377Sieve
open Finset

private lemma ssm_factor_bound (n z p : ℕ) (hp : Nat.Prime p) (hpz : p ≤ z) :
    z * (Nat.factorial n).factorization p ≤ 4 * n * (Nat.factorial z).factorization p := by
  have h₁ : p * (Nat.factorial n).factorization p ≤ 2 * n := by
    have hpp : p ≤ 2 * (p - 1) := by
      have := hp.two_le
      omega
    calc
      _ ≤ 2 * (p - 1) * (n / (p - 1)) :=
        Nat.mul_le_mul hpp (Nat.factorization_factorial_le_div_pred hp n)
      _ ≤ 2 * n := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 (Nat.mul_div_le n (p - 1))
  have h₂ : z / p ≤ (Nat.factorial z).factorization p := by
    have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero (p * (z / p)))
      (Nat.factorial_ne_zero z)).mpr (Nat.factorial_dvd_factorial (Nat.mul_div_le z p)) p
    rw [Nat.factorization_factorial_mul hp] at h
    exact (Nat.le_add_left _ _).trans h
  have h₃ : z ≤ 2 * (p * (Nat.factorial z).factorization p) := by
    have hq : 1 ≤ z / p := Nat.div_pos hpz hp.pos
    have hq' : p ≤ p * (z / p) := by simpa using Nat.mul_le_mul_left p hq
    have hr := Nat.mod_lt z hp.pos
    have he := Nat.mod_add_div z p
    have hx : z ≤ 2 * (p * (z / p)) := by omega
    exact hx.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p h₂))
  calc
    _ ≤ 2 * (p * (Nat.factorial z).factorization p) * (Nat.factorial n).factorization p :=
      Nat.mul_le_mul_right _ h₃
    _ = 2 * (Nat.factorial z).factorization p * (p * (Nat.factorial n).factorization p) := by ring
    _ ≤ 2 * (Nat.factorial z).factorization p * (2 * n) := Nat.mul_le_mul_left _ h₁
    _ = _ := by ring

private lemma ssm_power_dvd {d n z k : ℕ} (hn : d ∣ Nat.factorial n)
    (hz : d ∣ (Nat.factorial z) ^ k) :
    d ^ z ∣ (Nat.factorial z) ^ (4 * n) := by
  have hd := ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero n) hn
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero z hd)
    (pow_ne_zero (4 * n) (Nat.factorial_ne_zero z))).mp
  rw [Nat.factorization_pow, Nat.factorization_pow]
  intro p
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : Nat.Prime p
  · by_cases hpd : p ∣ d
    · have hpz : p ≤ z := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow (dvd_trans hpd hz))
      have h := (Nat.factorization_le_iff_dvd hd (Nat.factorial_ne_zero n)).mpr hn p
      exact (Nat.mul_le_mul_left z h).trans (ssm_factor_bound n z p hp hpz)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd, mul_zero]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime d hp, mul_zero]
    exact Nat.zero_le _

lemma smooth_tail (n z R : ℕ) (hz : 2 ≤ z) :
    R * #{x ∈ Icc 1 n | z ^ R < Nat.gcd x ((Nat.factorial z) ^ n)} ≤ 4 * n := by
  let f := fun x : ℕ => Nat.gcd x ((Nat.factorial z) ^ n)
  let S := {x ∈ Icc 1 n | z ^ R < f x}
  change R * S.card ≤ 4 * n
  have hn : (∏ x ∈ S, f x) ∣ Nat.factorial n := by
    calc
      _ ∣ ∏ x ∈ S, x := prod_dvd_prod_of_dvd _ _ fun i _ => Nat.gcd_dvd_left i _
      _ ∣ ∏ x ∈ Icc 1 n, x := prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
      _ = _ := by rw [← Ico_add_one_right_eq_Icc, prod_Ico_id_eq_factorial]
  have hs : (∏ x ∈ S, f x) ∣ (Nat.factorial z) ^ (n * S.card) := by
    calc
      _ ∣ ∏ _x ∈ S, (Nat.factorial z) ^ n :=
        prod_dvd_prod_of_dvd _ _ fun i _ => Nat.gcd_dvd_right i _
      _ = _ := by rw [prod_const, pow_mul]
  have hl : (z ^ R) ^ S.card ≤ ∏ x ∈ S, f x := by
    calc
      _ = ∏ _x ∈ S, z ^ R := by rw [prod_const]
      _ ≤ _ := prod_le_prod' fun i hi => le_of_lt (mem_filter.mp hi).2
  have hpow : z ^ (z * (R * S.card)) ≤ z ^ (z * (4 * n)) := by
    calc
      _ = ((z ^ R) ^ S.card) ^ z := by rw [Nat.mul_comm z, pow_mul, pow_mul]
      _ ≤ (∏ x ∈ S, f x) ^ z := Nat.pow_le_pow_left hl z
      _ ≤ (Nat.factorial z) ^ (4 * n) :=
        Nat.le_of_dvd (pow_pos (Nat.factorial_pos z) _) (ssm_power_dvd hn hs)
      _ ≤ (z ^ z) ^ (4 * n) := Nat.pow_le_pow_left (Nat.factorial_le_pow z) _
      _ = _ := (pow_mul z z (4 * n)).symm
  exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right (show 1 < z from hz)).mp hpow)
    (by omega)

lemma smooth_good (n m : ℕ) (hm : 1 ≤ m) :
    n ≤ 2 * #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^m)) ^ n) ≤ 2^(8*m)} := by
  have hz : 2 ≤ (2 : ℕ)^m := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have ht := smooth_tail n (2^m) 8 hz
  rw [← pow_mul, Nat.mul_comm m 8] at ht
  have hc := card_filter_add_card_filter_not (s := Icc 1 n)
    (fun x => Nat.gcd x ((Nat.factorial (2^m)) ^ n) ≤ 2^(8*m))
  simp only [not_le, Nat.card_Icc, Nat.add_sub_cancel] at hc
  omega

end A377Sieve

namespace A377Sieve
open Finset

-- A factor p left in the quotient would lift every p^k dividing the gcd
-- to p^(k+1) as long as k < n. But p^n already exceeds x.
private lemma sc_avoid {x n F p : ℕ} (hx : 0 < x) (hn : x ≤ n)
    (hp : 1 < p) (hf : p ∣ F) : ¬ p ∣ x / Nat.gcd x (F^n) := by
  let d := Nat.gcd x (F^n)
  have hd : d ∣ x := Nat.gcd_dvd_left _ _
  intro h
  have lift_pow : ∀ k ≤ n, p^k ∣ d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hmul : p^k * p ∣ d * (x/d) := mul_dvd_mul (ih (by omega)) h
      rw [Nat.mul_div_cancel' hd, ← pow_succ] at hmul
      exact Nat.dvd_gcd hmul (pow_dvd_pow_of_dvd_of_le hf hk)
  have hle : p^n ≤ x := Nat.le_of_dvd hx (dvd_trans (lift_pow n le_rfl) hd)
  exact (Nat.lt_pow_self hp).not_ge (hle.trans hn)

/-- Group the integers with small smooth part by their exact gcd with
the factorial power. Each quotient survives the sieve at level m. -/
lemma smooth_cover (n m : ℕ) :
    #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^m)) ^ n) ≤ 2^(8*m)} ≤
      ∑ d ∈ Icc 1 (2^(8*m)), ((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) := by
  let R (d : ℕ) := {y ∈ Icc 1 (n/d) | ∀ p ∈ ((Icc 2 ((2:ℕ)^m)).filter Nat.Prime), ¬ p ∣ y}
  let A (d : ℕ) := (R d).image (fun y => d*y)
  refine le_trans (b := #((Icc 1 (2^(8*m))).biUnion A)) (card_le_card ?_) ?_
  · intro x hx
    obtain ⟨hx, hb⟩ := mem_filter.mp hx
    obtain ⟨hx, hn⟩ := mem_Icc.mp hx
    let d := Nat.gcd x ((Nat.factorial (2^m)) ^ n)
    have hd : d ∣ x := Nat.gcd_dvd_left _ _
    have hpos : 0 < d := Nat.gcd_pos_of_pos_left _ hx
    refine mem_biUnion.mpr ⟨d, mem_Icc.mpr ⟨hpos, hb⟩, ?_⟩
    refine mem_image.mpr ⟨x/d, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hx hd) hpos, Nat.div_le_div_right hn⟩, ?_⟩,
      Nat.mul_div_cancel' hd⟩
    intro p hp
    obtain ⟨hi, hprime⟩ := mem_filter.mp hp
    exact sc_avoid hx hn hprime.one_lt (hprime.dvd_factorial.mpr (mem_Icc.mp hi).2)
  · refine card_biUnion_le.trans (sum_le_sum ?_)
    intro d _
    exact card_image_le

end A377Sieve

namespace A377Sieve
open Finset

/-- A factorial multiple of the sieve period makes every quotient in the
smooth-part cover an exact number of periods. -/
lemma dens_lower (m : ℕ) (hm : 1 ≤ m) : (1:ℝ) ≤ (16*(m:ℝ)+2) * (∏ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), (1 - 1 / (q:ℝ))) := by
  let P := ∏ p ∈ ((Icc 2 ((2:ℕ)^m)).filter Nat.Prime), p
  let n := Nat.factorial (2^(8*m)) * P
  have hp : ∀ p ∈ ((Icc 2 ((2:ℕ)^m)).filter Nat.Prime), Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hP : 0 < P := prod_pos fun p h => (hp p h).pos
  have hn : 0 < n := Nat.mul_pos (Nat.factorial_pos _) hP
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnonneg : 0 ≤ (n : ℝ) * (∏ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), (1 - 1 / (q:ℝ))) := by
    rw [← raw_exact hp (show P ∣ n from Nat.dvd_mul_left _ _)]
    exact Nat.cast_nonneg _
  have hsum :
      (∑ d ∈ Icc 1 (2^(8*m)), (((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) : ℝ)) =
        ((n : ℝ) * (∏ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), (1 - 1 / (q:ℝ)))) * ∑ d ∈ Icc 1 (2^(8*m) : ℕ), 1 / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl ?_
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
    have hdpos : 0 < d := hd1
    have hdP : d * P ∣ n := mul_dvd_mul (Nat.dvd_factorial hdpos hd2) (dvd_refl P)
    have hdn : d ∣ n := dvd_trans (Nat.dvd_mul_right _ _) hdP
    have hq : P ∣ n/d := Nat.dvd_div_of_mul_dvd hdP
    have hdiv : ((n/d : ℕ) : ℝ) = (n : ℝ) / d := by
      apply (eq_div_iff (show (d : ℝ) ≠ 0 by exact_mod_cast hdpos.ne')).mpr
      exact_mod_cast Nat.div_mul_cancel hdn
    rw [raw_exact hp hq, hdiv]
    ring
  have hbound : n ≤ 2 * ∑ d ∈ Icc 1 (2^(8*m)), ((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) :=
    (smooth_good n m hm).trans (Nat.mul_le_mul_left 2 (smooth_cover n m))
  have hreal : (n : ℝ) ≤ 2 * ∑ d ∈ Icc 1 (2^(8*m)), (((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) : ℝ) := by
    exact_mod_cast hbound
  rw [hsum] at hreal
  apply le_of_mul_le_mul_left _ hn'
  calc
    (n : ℝ) * 1 = n := mul_one _
    _ ≤ _ := hreal
    _ ≤ 2 * (((n : ℝ) * (∏ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), (1 - 1 / (q:ℝ)))) * (((8*m : ℕ) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (harmonic_bounds (8*m)).2 hnonneg) (by norm_num)
    _ = _ := by push_cast; ring

end A377Sieve

/-! ## Occurrences and the two initial sources -/

namespace A377Sieve
open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a377027.R1.H2.R2.lean (via LTS Wiki)
-- Credit: @MonMothma1ABY for rank, direct, copied, send.
section
variable {a : ℕ → ℕ} {T N u v m k : ℕ}

lemma rank (hk : 1 ≤ k) (h : k ≤ count a N u) :
    ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = u ∧ count a i u = k := by
  induction N with
  | zero => simp [count] at h; omega
  | succ N ih =>
    by_cases hN : k ≤ count a N u
    · obtain ⟨i, hi, hi', h1, h2⟩ := ih hN
      exact ⟨i, hi, by omega, h1, h2⟩
    have hs : count a (N+1) u = count a N u + if a (N+1) = u then 1 else 0 := by
      simpa [count, sum_boole] using sum_Icc_succ_top (by omega : 1 ≤ N+1)
        (fun i => if a i = u then (1 : ℕ) else 0)
    split at hs <;> first | omega | exact ⟨_, by omega, le_rfl, by assumption, by omega⟩

lemma direct (ha : IsA377027 a) (hm : 2 ≤ m) (h : m ≤ count a N 1) :
    ∃ i, m ≤ i ∧ i ≤ N ∧ a i = 1 ∧ a (i+1) = m := by
  obtain ⟨i,hi,hiN,he,hc⟩ := rank (by omega : 1 ≤ m) h
  have hle := count_le a i 1
  have ht := (ha.2 (i+1) (by omega)).2.1
  rw [Nat.add_sub_cancel, he, hc, mul_one] at ht
  exact ⟨i, by omega, hiN, he, ht hm (by omega)⟩

/-- The index of the direct arrival is itself visited, creating a copy.
Its predecessor is larger than m, unlike every product predecessor. -/
lemma copied (ha : IsA377027 a) (hm : 2 ≤ m)
    (h : m ≤ count a (count a N 1 - 1) 1) :
    ∃ j, 1 ≤ j ∧ j ≤ N+1 ∧ m < a j ∧ a (j+1) = m := by
  obtain ⟨i,hmi,hi,_,hi'⟩ := direct ha hm h
  obtain ⟨l,hil,hl,_,hl'⟩ := direct ha (by omega : 2 ≤ i+1) (by omega : i+1 ≤ count a N 1)
  have hp : 1 ≤ count a (N+1) (i+1) := by
    apply card_pos.mpr
    exact ⟨l+1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,hl'⟩⟩
  obtain ⟨j,hj,hjN,he,hc⟩ := rank (le_refl 1) hp
  have ht := (ha.2 (j+1) (by omega)).1
  rw [Nat.add_sub_cancel, he, hi'] at ht
  exact ⟨j, hj, hjN, by omega, ht hc⟩

lemma send (ha : IsA377027 a) (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) (hm : T < m)
    (hu : u < m) (hd : u ∣ m) (hr : m ≤ count a N u * u) :
    ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = u ∧ a (i+1) = m := by
  obtain ⟨k, rfl⟩ := hd
  have hp : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hu)
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at hu
  rw [mul_comm u k] at hr hm ⊢
  obtain ⟨i, hi, hiN, he, hc⟩ := rank (by omega : 1 ≤ k)
    (Nat.le_of_mul_le_mul_right hr hp)
  have hi' : count a i (a i) = k := by rw [he, hc]
  have hi'' := hs i hi (by omega) (by rwa [hi',he])
  have ht := (ha.2 (i+1) (by omega)).2.1
  rw [Nat.add_sub_cancel, hi', he] at ht
  rw [hi', he] at hi''
  exact ⟨i, hi, hiN, he, ht hk (by omega)⟩
end

end A377Sieve

/-! ## Comparison of smooth-part fibers -/

namespace A377Sieve
open Finset

/-- Multiplication by d identifies the surviving quotients with the integers
whose smooth part is exactly d. -/
lemma fiber_count (n m d : ℕ) (hd : 1 ≤ d) (hdv : d ∣ (Nat.factorial (2^m))^n) :
    #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^m))^n) = d} = ((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) := by
  symm
  refine Finset.card_bij (fun y _ => y*d) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hi, hr⟩ := mem_filter.mp hy
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hi
    refine mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos hpos hd, (Nat.le_div_iff_mul_le hd).mp hle⟩, ?_⟩
    have hc : Nat.Coprime y ((Nat.factorial (2^m))^n) := by
      apply Nat.coprime_of_dvd
      intro p hp hpy hpf
      have hsmall : p ≤ 2^m := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hpf)
      exact hr p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hsmall⟩, hp⟩) hpy
    rw [hc.gcd_mul_left_cancel d, Nat.gcd_eq_left hdv]
  · intro y _ z _ he
    exact Nat.mul_right_cancel hd he
  · intro x hx
    obtain ⟨hi, he⟩ := mem_filter.mp hx
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hi
    have hdx : d ∣ x := by
      rw [← he]
      exact Nat.gcd_dvd_left _ _
    refine ⟨x/d, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hpos hdx) hd, Nat.div_le_div_right hle⟩, ?_⟩,
      Nat.div_mul_cancel hdx⟩
    intro p hp hpy
    obtain ⟨hi, hprime⟩ := mem_filter.mp hp
    have hf : p ∣ Nat.factorial (2^m) := hprime.dvd_factorial.mpr (mem_Icc.mp hi).2
    -- A remaining small prime would lift divisibility of d all the way to p^n.
    have hpow : ∀ k ≤ n, p^k ∣ d := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        have hmul : p^k * p ∣ d * (x/d) := mul_dvd_mul (ih (by omega)) hpy
        rw [Nat.mul_div_cancel' hdx, ← pow_succ] at hmul
        rw [← he]
        exact Nat.dvd_gcd hmul (pow_dvd_pow_of_dvd_of_le hf hk)
    have hpx : p^n ≤ x := Nat.le_of_dvd hpos (dvd_trans (hpow n le_rfl) hdx)
    exact (Nat.lt_pow_self hprime.one_lt).not_ge (hpx.trans hle)

end A377Sieve

namespace A377Sieve
open Finset

/-- The disjoint fibers with smooth part at most 2^m account for a
harmonic sum of full sieve periods. -/
lemma dens_upper (m : ℕ) (hm : 1 ≤ m) : (m:ℝ) * (∏ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), (1 - 1 / (q:ℝ))) ≤ 2 := by
  let P := ∏ p ∈ ((Icc 2 ((2:ℕ)^m)).filter Nat.Prime), p
  let n := Nat.factorial (2^m) * P * m
  have hp : ∀ p ∈ ((Icc 2 ((2:ℕ)^m)).filter Nat.Prime), Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hP : 0 < P := prod_pos fun p h => (hp p h).pos
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hP) hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnonneg : 0 ≤ (n : ℝ) * (∏ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), (1 - 1 / (q:ℝ))) := by
    have hdn : P ∣ n := dvd_trans (Nat.dvd_mul_left P (Nat.factorial (2^m)))
      (Nat.dvd_mul_right _ m)
    rw [← raw_exact hp hdn]
    exact Nat.cast_nonneg _
  have hsum :
      (∑ d ∈ Icc 1 (2^m : ℕ), (#{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^m))^n) = d} : ℝ)) =
        ((n : ℝ) * (∏ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), (1 - 1 / (q:ℝ)))) * ∑ d ∈ Icc 1 (2^m : ℕ), 1 / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl ?_
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
    have hdpos : 0 < d := hd1
    have hdF : d ∣ Nat.factorial (2^m) := Nat.dvd_factorial hdpos hd2
    have hdP : d * P ∣ n :=
      dvd_trans (mul_dvd_mul hdF (dvd_refl P)) (Nat.dvd_mul_right _ m)
    have hdn : d ∣ n := dvd_trans (Nat.dvd_mul_right _ _) hdP
    have hq : P ∣ n/d := Nat.dvd_div_of_mul_dvd hdP
    have hdiv : ((n/d : ℕ) : ℝ) = (n : ℝ) / d := by
      apply (eq_div_iff (show (d : ℝ) ≠ 0 by exact_mod_cast hdpos.ne')).mpr
      exact_mod_cast Nat.div_mul_cancel hdn
    rw [fiber_count n m d hd1 (dvd_pow hdF hn.ne'), raw_exact hp hq, hdiv]
    ring
  have hbound : (∑ d ∈ Icc 1 (2^m : ℕ), #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^m))^n) = d}) ≤ n := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  have hreal : (∑ d ∈ Icc 1 (2^m : ℕ), (#{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^m))^n) = d} : ℝ)) ≤ n := by
    exact_mod_cast hbound
  rw [hsum] at hreal
  have hhalf := (mul_le_mul_of_nonneg_left (harmonic_bounds m).1 hnonneg).trans hreal
  apply le_of_mul_le_mul_left _ hn'
  linarith only [hhalf]

end A377Sieve

namespace A377Sieve
open Finset

/-- The quotient by d contains a whole number of sieve periods for every
cutoff up through k. This also covers the empty interval n = 0. -/
private lemma sr_period {n d j k : ℕ} (hj : j ≤ k)
    (hd : d ∣ Nat.factorial (2^k)) (hn : (Nat.factorial (2^k))^2 ∣ n) :
    (((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^j)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) : ℝ) = ((n/d : ℕ) : ℝ) * (∏ q ∈ (((Icc 2 ((2:ℕ)^j)).filter Nat.Prime)), (1 - 1 / (q:ℝ))) := by
  have hprod : (∏ p ∈ ((Icc 2 ((2:ℕ)^j)).filter Nat.Prime), p) ∣ Nat.factorial (2^k) := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    apply Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_Icc.mp (mem_filter.mp hp).1
    have hp₃ := hp₂.trans (Nat.pow_le_pow_right (by decide) hj)
    exact mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le hp₃⟩
  have hdp : d * (∏ p ∈ ((Icc 2 ((2:ℕ)^j)).filter Nat.Prime), p) ∣ n := by
    rw [pow_two] at hn
    exact dvd_trans (mul_dvd_mul hd hprod) hn
  exact raw_exact (fun _ hp => (mem_filter.mp hp).2) (Nat.dvd_div_of_mul_dvd hdp)

lemma ratio_fiber {n m h d : ℕ} (hm : 1 ≤ m) (hh : 1 ≤ h)
    (hd : 1 ≤ d) (hp : d ≤ 2^(640*m))
    (hdv : d ∣ (Nat.factorial (2^m))^n)
    (hn : (Nat.factorial (2^(640*m*h)))^2 ∣ n) :
    #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^m))^n) = d} ≤
    (23040*h) * #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^(640*m*h)))^n) = d} := by
  let k := 640*m*h
  have hbk : 640*m ≤ k := Nat.le_mul_of_pos_right _ hh
  have hmk : m ≤ k := (show m ≤ 640*m by omega).trans hbk
  have hf : d ∣ Nat.factorial (2^k) :=
    Nat.dvd_factorial hd (hp.trans (Nat.pow_le_pow_right (by decide) hbk))
  have hdvk : d ∣ (Nat.factorial (2^k))^n :=
    dvd_trans hdv (pow_dvd_pow_of_dvd
      (Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by decide) hmk)) n)
  rw [fiber_count n m d hd hdv, fiber_count n k d hd hdvk]
  have hq : (0 : ℝ) ≤ ((n/d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr : (m : ℝ) * (((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) : ℝ) ≤
      (32*(k : ℝ)+4) * (((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^k)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) : ℝ) := by
    rw [sr_period hmk hf hn, sr_period (le_refl k) hf hn]
    have hs := mul_le_mul_of_nonneg_left (dens_upper m hm) hq
    have ht := mul_le_mul_of_nonneg_left (dens_lower k (hm.trans hmk)) hq
    linarith only [hs, ht]
  have hr' : m * ((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^m)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) ≤ (32*k+4) * ((#{i ∈ Icc 1 (n/d) | ∀ q ∈ (((Icc 2 ((2:ℕ)^k)).filter Nat.Prime)), ¬q ∣ i}) : ℕ) := by
    exact_mod_cast hr
  have hc : 32*k+4 ≤ m*(23040*h) := by
    have hmh : 0 < m*h := Nat.mul_pos hm hh
    dsimp [k]
    rw [Nat.mul_assoc 640 m h, Nat.mul_left_comm m 23040 h]
    omega
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [← Nat.mul_assoc m (23040*h)]
  exact hr'.trans (Nat.mul_le_mul_right _ hc)

end A377Sieve

/-! ## A positive fraction succeeds at a new scale -/

namespace A377Sieve
open Finset

/-- The new fibre retains every old failure and succeeds at the last threshold. -/
lemma gain_fiber {n m h w V d : ℕ} (hh : 1 ≤ h) (hm : V*h ≤ m)
    (hw : w ≤ 640*m) (hp : d ≤ 2^(640*m))
    (hd : ∃ x ∈ {x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}, Nat.gcd x ((Nat.factorial (2^m))^n) = d) :
    {x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^(640*m*h)))^n) = d} ⊆
      ({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}) \ (((fun b : ℕ => {x ∈ Icc 1 n | ∀ j ∈ Icc w b, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}) (640*m))) := by
  have restrict (z s t : ℕ) (hst : s ≤ t) :
      Nat.gcd (Nat.gcd z ((Nat.factorial (2^t))^n)) ((Nat.factorial (2^s))^n) = Nat.gcd z ((Nat.factorial (2^s))^n) := by
    have hf : Nat.factorial (2^s) ∣ Nat.factorial (2^t) :=
      Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by decide) hst)
    have hdv : (Nat.factorial (2^s))^n ∣ (Nat.factorial (2^t))^n :=
      pow_dvd_pow_of_dvd_of_le hf le_rfl
    rw [Nat.gcd_assoc, Nat.gcd_eq_right hdv]
  obtain ⟨y, hy, hyd⟩ := hd
  intro x hx
  obtain ⟨hxn, hxd⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxn, ?_⟩, ?_⟩
  · intro v hv
    have hvm : v*h ≤ m := (Nat.mul_le_mul_right h (mem_Icc.mp hv).2).trans hm
    have hmt : m ≤ 640*m*h :=
      le_trans (by omega : m ≤ 640*m) (Nat.le_mul_of_pos_right _ hh)
    have he : Nat.gcd x ((Nat.factorial (2^(v*h)))^n) = Nat.gcd y ((Nat.factorial (2^(v*h)))^n) := by
      rw [← restrict x _ _ (hvm.trans hmt), hxd, ← hyd, restrict y _ _ hvm]
    rw [he]
    exact (mem_filter.mp hy).2 v hv
  · intro hbad
    have hlt := (mem_filter.mp hbad).2 (640*m) (mem_Icc.mpr ⟨hw, le_rfl⟩)
    rw [hxd] at hlt
    exact (not_lt_of_ge hp) hlt

end A377Sieve

namespace A377Sieve
open Finset

lemma quota_gain {n m h w V : ℕ} (hh : 1 ≤ h) (hm : V*h ≤ m)
    (hw : w ≤ 640*m) (hm' : 1 ≤ m)
    (hn : (Nat.factorial (2^(640*m*h)))^2 ∣ n)
    (he : n ≤ 80 * ({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card) :
    n ≤ (160*(23040*h)) * (({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card - (((fun b : ℕ => {x ∈ Icc 1 n | ∀ j ∈ Icc w b, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}) (640*m))).card) := by
  let E := {x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}
  let F := ((fun b : ℕ => {x ∈ Icc 1 n | ∀ j ∈ Icc w b, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}) (640*m))
  let W := {x ∈ Icc 1 n | 2^(640*m) < Nat.gcd x ((Nat.factorial (2^m))^n)}
  let E' := E \ W
  let D := E'.image (fun x => Nat.gcd x ((Nat.factorial (2^m))^n))
  have htail : 640 * W.card ≤ 4*n := by
    have hz : 2 ≤ 2^m := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hm'
    have ht := smooth_tail n (2^m) 640 hz
    rw [← pow_mul, Nat.mul_comm m 640] at ht
    exact ht
  have hkeep : n ≤ 160 * E'.card := by
    have hc : E.card ≤ E'.card + W.card := card_le_card_sdiff_add_card
    change n ≤ 80 * E.card at he
    omega
  have hFE : F ⊆ E := by
    have hV : V ≤ V*h := by simpa only [mul_one] using Nat.mul_le_mul_left V hh
    intro x hx
    obtain ⟨hi, hall⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hi, fun v hv => hall v ?_⟩
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hv
    exact mem_Icc.mpr ⟨hlo, by omega⟩
  have hD (d : ℕ) (hd : d ∈ D) :
      1 ≤ d ∧ d ≤ 2^(640*m) ∧ d ∣ (Nat.factorial (2^m))^n ∧
      ∃ x ∈ E, Nat.gcd x ((Nat.factorial (2^m))^n) = d := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨hxE, hxW⟩ := mem_sdiff.mp hx
    have hi : x ∈ Icc 1 n := (mem_filter.mp hxE).1
    have hp : Nat.gcd x ((Nat.factorial (2^m))^n) ≤ 2^(640*m) :=
      le_of_not_gt fun hgt => hxW (mem_filter.mpr ⟨hi, hgt⟩)
    exact ⟨Nat.gcd_pos_of_pos_left _ (mem_Icc.mp hi).1, hp, Nat.gcd_dvd_right _ _,
      x, hxE, rfl⟩
  have hsum : E'.card ≤ (23040*h) * (E.card - F.card) := by
    calc
      E'.card ≤ #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^m))^n) ∈ D} := by
        apply card_le_card
        intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hx).1).1, mem_image_of_mem _ hx⟩
      _ = ∑ d ∈ D, #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^m))^n) = d} :=
        (sum_card_fiberwise_eq_card_filter _ _ _).symm
      _ ≤ ∑ d ∈ D, (23040*h) * #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^(640*m*h)))^n) = d} := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hpos, hp, hdv, _⟩ := hD d hd
        exact ratio_fiber hm' hh hpos hp hdv hn
      _ = (23040*h) * #{x ∈ Icc 1 n | Nat.gcd x ((Nat.factorial (2^(640*m*h)))^n) ∈ D} := by
        rw [← Finset.mul_sum, sum_card_fiberwise_eq_card_filter]
      _ ≤ (23040*h) * (E \ F).card := by
        refine Nat.mul_le_mul_left _ (card_le_card ?_)
        intro x hx
        obtain ⟨hi, hd⟩ := mem_filter.mp hx
        obtain ⟨_, hp, _, hwit⟩ := hD _ hd
        exact gain_fiber hh hm hw hp hwit (mem_filter.mpr ⟨hi, rfl⟩)
      _ = _ := by rw [card_sdiff_of_subset hFE]
  rw [Nat.mul_assoc]
  exact hkeep.trans (Nat.mul_le_mul_left 160 hsum)
end A377Sieve

namespace A377Sieve
open Finset

/-- As long as at least one eightieth of the interval is lost, each extension
removes at least one fixed fraction of the original interval. -/
lemma thin_lost (h w : ℕ) (hh : 1 ≤ h) :
    ∃ V L : ℕ, 0 < L ∧ ∀ n : ℕ, 0 < n → L ∣ n → 80 * ({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card < n := by
  let C := 160 * (23040 * h)
  have bound (j : ℕ) : ∃ V L : ℕ, 0 < L ∧ ∀ n : ℕ, L ∣ n →
      n ≤ 80 * ({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card →
      j * n + C * ({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card ≤ C * n := by
    induction j with
    | zero =>
      refine ⟨w, 1, by decide, ?_⟩
      intro n _ _
      have hc : ({x ∈ Icc 1 n | ∀ j ∈ Icc w w, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card ≤ n := by
        calc
          _ ≤ (Icc 1 n).card := Finset.card_le_card (filter_subset _ _)
          _ = n := by simp
      rw [Nat.zero_mul, Nat.zero_add]
      exact Nat.mul_le_mul_left C hc
    | succ j ih =>
      obtain ⟨V, L, hL, prev⟩ := ih
      let m := V*h + w + 1
      let F := (Nat.factorial (2^(640*m*h)))^2
      have hF : 0 < F := pow_pos (Nat.factorial_pos _) _
      have hm : V*h ≤ m := by omega
      have hm' : 1 ≤ m := by omega
      have hw : w ≤ 640*m := by omega
      have hv : V ≤ 640*m := by
        have := Nat.le_mul_of_pos_right V hh
        omega
      refine ⟨640*m, L*F, Nat.mul_pos hL hF, ?_⟩
      intro n hdiv he
      have sub : ((fun b : ℕ => {x ∈ Icc 1 n | ∀ j ∈ Icc w b, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}) (640*m)) ⊆ {x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)} := by
        intro x hx
        obtain ⟨hxn, hparts⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨hxn, ?_⟩
        intro v hin
        obtain ⟨hlo, hhi⟩ := mem_Icc.mp hin
        exact hparts v (mem_Icc.mpr ⟨hlo, hhi.trans hv⟩)
      have hc := Finset.card_le_card sub
      have he' := he.trans (Nat.mul_le_mul_left 80 hc)
      have old := prev n (dvd_trans (Nat.dvd_mul_right L F) hdiv) he'
      have gain : n ≤ C * (({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card - (((fun b : ℕ => {x ∈ Icc 1 n | ∀ j ∈ Icc w b, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}) (640*m))).card) :=
        quota_gain hh hm hw hm' (dvd_trans (Nat.dvd_mul_left F L) hdiv) he'
      rw [Nat.succ_mul, Nat.add_assoc]
      refine (Nat.add_le_add_left (Nat.add_le_add_right gain _) _).trans ?_
      rw [← Nat.mul_add, Nat.sub_add_cancel hc]
      exact old
  obtain ⟨V, L, hL, last⟩ := bound (C+1)
  refine ⟨V, L, hL, ?_⟩
  intro n hn hdiv
  by_contra! he
  have absurdBound := last n hdiv he
  rw [Nat.add_mul, Nat.one_mul] at absurdBound
  omega

end A377Sieve

/-! ## Backward product trace and selection of a witness -/

namespace A377Sieve
open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset

/-- At index i, q records the product of the small ranks already removed. -/
private lemma trace_big_aux {a : ℕ → ℕ} (ha : IsA377027 a) {X n m x : ℕ}
    (hX : X ≤ n) (hb : Nat.gcd x ((Nat.factorial (2^m))^n) < x)
    (i q : ℕ) (hi : 1 ≤ i) (hiX : i ≤ X)
    (he : x = q * a i) (hd : q ∣ (Nat.factorial (2^m))^(X-i)) :
    ∃ y r : ℕ, 1 ≤ y ∧ 2^m < r ∧ r ≤ count a X y ∧ y*r ≤ x ∧
      x ≤ (Nat.gcd x ((Nat.factorial (2^m))^n))*(y*r) := by
  induction i using Nat.strong_induction_on generalizing q with
  | h i ih =>
    have hxpos : 0 < x := by omega
    have hqd : q ∣ Nat.gcd x ((Nat.factorial (2^m))^n) :=
      Nat.dvd_gcd ⟨a i, he⟩ (hd.trans (pow_dvd_pow _ (by omega : X-i ≤ n)))
    have hq : q ≤ Nat.gcd x ((Nat.factorial (2^m))^n) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hxpos) hqd
    have hnot : a i ≠ 1 := by
      intro h1
      rw [h1, mul_one] at he
      omega
    have hi2 : 2 ≤ i := by
      by_contra! hlt
      rw [show i = 1 by omega] at hnot
      exact hnot ha.1
    let j := i - 1
    let r := count a j (a j)
    have hj : 1 ≤ j := by omega
    have hji : j < i := by omega
    have hjX : j ≤ X := by omega
    obtain ⟨haj, hajle, _⟩ := term_bounds ha j hj
    have hr : 0 < r := count_pos hj
    obtain ⟨hcopy, hprod, hreset⟩ := ha.2 i hi2
    by_cases h1 : r = 1
    · have hgen : a i = a (a j) := hcopy h1
      exact ih (a j) (by omega) q haj (by omega) (by rw [he, hgen])
        (hd.trans (pow_dvd_pow _ (by omega : X-i ≤ X-a j)))
    have hr2 : 2 ≤ r := by omega
    by_cases hlt : r * a j < i
    · have hgen : a i = r * a j := hprod hr2 hlt
      by_cases hbig : 2^m < r
      · have hex : x = q * (a j * r) := by rw [he, hgen, Nat.mul_comm r]
        refine ⟨a j, r, haj, hbig, count_mono hjX, ?_, ?_⟩
        · exact Nat.le_of_dvd hxpos ⟨q, hex.trans (Nat.mul_comm q _)⟩
        · exact hex.le.trans (Nat.mul_le_mul_right _ hq)
      · have hdr : q * r ∣ (Nat.factorial (2^m))^(X-j) := by
          rw [show X-j = X-i+1 by omega, pow_succ]
          exact mul_dvd_mul hd (Nat.dvd_factorial hr (le_of_not_gt hbig))
        exact ih j hji (q*r) hj hjX (by rw [he, hgen, Nat.mul_assoc]) hdr
    · exact (hnot (hreset hr2 (le_of_not_gt hlt))).elim

/-- Trace a represented label back to a successful product of rank above 2^m. -/
lemma trace_big {a : ℕ → ℕ} (ha : IsA377027 a) {X n m x : ℕ}
    (hX : X ≤ n) (hx : x ∈ (Icc 1 X).image a) (hb : Nat.gcd x ((Nat.factorial (2^m))^n) < x) :
    ∃ y r : ℕ, 1 ≤ y ∧ 2^m < r ∧ r ≤ count a X y ∧ y*r ≤ x ∧
      x ≤ (Nat.gcd x ((Nat.factorial (2^m))^n))*(y*r) := by
  obtain ⟨i, hi, he⟩ := mem_image.mp hx
  obtain ⟨hi1, hiX⟩ := mem_Icc.mp hi
  exact trace_big_aux ha hX hb i 1 hi1 hiX (by rw [one_mul, he]) (one_dvd _)

end A377Sieve

namespace A377Sieve
open Finset

/-- A sufficiently large set contains an element above the size cutoff
that survives the sieve at some scale. -/
lemma select_good {X M n h w V : ℕ} (S : Finset ℕ) (hX : X=M-1) (hM : 1<M)
    (hx : X ≤ n) (hn : n ≤ 2*X) (hs : S ⊆ Icc 1 X) (hc : X ≤ 12 * S.card)
    (ht : 80 * ({x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)}).card < n) :
    ∃ x ∈ S, M ≤ 100*x ∧ ∃ v ∈ Icc w V, Nat.gcd x ((Nat.factorial (2^(v*h)))^n) ≤ 2^v := by
  by_contra hnone
  have hsub : S ⊆ Icc 1 (M/100) ∪ {x ∈ Icc 1 n | ∀ j ∈ Icc w V, 2^j < Nat.gcd x ((Nat.factorial (2^(j*h)))^n)} := by
    intro x hxs
    obtain ⟨hpos, hle⟩ := mem_Icc.mp (hs hxs)
    by_cases hbig : M ≤ 100*x
    · refine mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hpos, hle.trans hx⟩, ?_⟩))
      intro v hv
      exact lt_of_not_ge fun hvx => hnone ⟨x, hxs, hbig, v, hv, hvx⟩
    · exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨hpos, by omega⟩))
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Icc] at hcard
  omega

end A377Sieve

/-! ## Propagation from a general label -/

namespace A377Sieve
open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a377027.R1.H2.R2.lean (via LTS Wiki)
-- Credit: @MonMothma1ABY
/-- Generalize the arrivals argument to a second predecessor v distinct
from 1 and all of the quotient predecessors, with no ordering against m. -/
lemma multi_arrive {a : ℕ → ℕ} {T N m v k : ℕ} (ha : IsA377027 a) (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i)
    (hm : T < m) (hu : 1 < m) (hv : 1 < v)
    (ru : m ≤ count a N 1) (rv : ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = v ∧ a (i+1) = m)
    (hk : 1 ≤ k)
    (extra : ∀ j ∈ Icc 2 k, j ∣ m ∧ 1 < m/j ∧ m/j ≠ v ∧ j ≤ count a N (m/j)) :
    k+1 ≤ count a (N+1) m := by
  have hm0 : 0 < m := by omega
  have facts (j : ℕ) (hj : j ∈ Icc 2 k) :
      m / j < m ∧ m / j ∣ m ∧ m ≤ count a N (m/j) * (m/j) := by
    obtain ⟨hd, _, _, hc⟩ := extra j hj
    obtain ⟨h2,hk'⟩ := mem_Icc.mp hj
    exact ⟨Nat.div_lt_self hm0 h2, ⟨j, (Nat.div_mul_cancel hd).symm⟩,
      (Nat.mul_div_cancel' hd).symm.le.trans (Nat.mul_le_mul_right _ hc)⟩
  let S := (Icc 2 k).image (m / ·)
  have hinj : Set.InjOn (m / ·) ↑(Icc 2 k) := by
    intro i hi j hj he
    change m/i = m/j at he
    have ei := Nat.mul_div_cancel' (extra i hi).1
    have ej := Nat.mul_div_cancel' (extra j hj).1
    rw [he] at ei
    exact Nat.eq_of_mul_eq_mul_right (by have := (extra j hj).2.1; omega : 0 < m/j)
      (ei.trans ej.symm)
  have hcard : #(insert 1 (insert v S)) = k+1 := by
    have hu' : 1 ∉ S := by
      intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact (ne_of_gt (extra j hj).2.1) he
    have hv' : v ∉ S := by
      intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      exact (extra j hj).2.2.1 he
    rw [card_insert_of_notMem (by simp [ne_of_lt hv,hu']), card_insert_of_notMem hv']
    unfold S
    rw [card_image_of_injOn hinj, Nat.card_Icc]
    omega
  rw [← hcard]
  apply card_le_card_of_surjOn (fun i => a (i-1))
  intro x hx
  have hx' : ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = x ∧ a (i+1) = m := by
    simp only [mem_coe, mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact send ha hs hm hu (one_dvd _) (by simpa using ru)
    · exact rv
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hlt,hd,hr⟩ := facts j hj
      exact send ha hs hm hlt hd hr
  obtain ⟨i,hi,hiN,he,he'⟩ := hx'
  exact ⟨i+1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,he'⟩, by simpa using he⟩

end A377Sieve

namespace A377Sieve
open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset

/-- Build up the first k visits by dividing the multiplier by each rank.
For source 1, the copied visit supplies a predecessor larger than the target. -/
lemma ladder_base {a : ℕ → ℕ} {T N y k : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) (hy : 1 ≤ y) (hk : 3 ≤ k)
    (b : ℕ) (hb : 0 < b) (hd : (T+k+2) * k.factorial^k ∣ b)
    (hr : b ≤ count a (count a N 1 - 1) y) (hm : y*b ≤ count a N 1) :
    k ≤ count a (N+k) (y*b) := by
  have launch : ∀ t : ℕ, 2 ≤ t → t ≤ k → ∀ x : ℕ, 0 < x →
      (T+k+2) * k.factorial^(t-2) ∣ x →
      x ≤ count a (count a N 1 - 1) y → y*x ≤ count a N 1 →
      t ≤ count a (N+t) (y*x) := by
    intro t
    induction t with
    | zero => intro ht; omega
    | succ t ih =>
      intro ht htk x hx hdx hrx hmx
      have hsize : T+k+2 ≤ x :=
        Nat.le_of_dvd hx (dvd_trans (dvd_mul_right _ _) hdx)
      have hxy : x ≤ y*x := Nat.le_mul_of_pos_left x hy
      have hlt : y < y*x := by
        simpa only [Nat.mul_one] using
          Nat.mul_lt_mul_of_pos_left (show 1 < x by omega) (show 0 < y from hy)
      have pred : ∃ v, 1 < v ∧
          (∃ i, 1 ≤ i ∧ i ≤ N+t ∧ a i = v ∧ a (i+1) = y*x) ∧
          (v = y ∨ y*x < v) := by
        by_cases he : y = 1
        · obtain ⟨i,hi,hiN,hbig,harr⟩ := A377Sieve.copied (N := N) ha
            (by omega : 2 ≤ x) (by simpa [he] using hrx)
          exact ⟨a i, by omega, ⟨i,hi,by omega,rfl,by simpa [he] using harr⟩,
            Or.inr (by simpa [he] using hbig)⟩
        · have hsrc : y*x ≤ count a (count a N 1 - 1) y * y := by
            rw [Nat.mul_comm y x]
            exact Nat.mul_le_mul_right y hrx
          obtain ⟨i,hi,hiN,heq,harr⟩ :=
            send ha hs (by omega : T < y*x) hlt (dvd_mul_right y x) hsrc
          have hN := count_le a N 1
          exact ⟨y,by omega,⟨i,hi,by omega,heq,harr⟩,Or.inl rfl⟩
      obtain ⟨v,hv,rv,hsep⟩ := pred
      refine multi_arrive (N := N+t) (k := t) ha hs (by omega : T < y*x)
        (by omega) hv (hmx.trans (count_mono (Nat.le_add_right N t))) rv (by omega) ?_
      intro j hj
      obtain ⟨hj2,hjt⟩ := mem_Icc.mp hj
      have hfac : j ∣ k.factorial := Nat.dvd_factorial (by omega) (by omega)
      have hjmul : j * ((T+k+2) * k.factorial^(t-2)) ∣ x := by
        rw [Nat.mul_comm j]
        rw [show t.succ-2 = t-2+1 by omega, pow_succ, ← Nat.mul_assoc] at hdx
        exact dvd_trans (Nat.mul_dvd_mul_left _ hfac) hdx
      have hjx : j ∣ x := dvd_trans (dvd_mul_right _ _) hjmul
      have hdq := (Nat.dvd_div_iff_mul_dvd hjx).mpr hjmul
      have hq : 0 < x/j := Nat.div_pos (Nat.le_of_dvd hx hjx) (by omega)
      have hlarge : T+k+2 ≤ x/j :=
        Nat.le_of_dvd hq (dvd_trans (dvd_mul_right _ _) hdq)
      have hlow : y < y*(x/j) := by
        simpa only [Nat.mul_one] using
          Nat.mul_lt_mul_of_pos_left (show 1 < x/j by omega) (show 0 < y from hy)
      have hhigh := Nat.mul_le_mul_left y (Nat.div_le_self x j)
      have hcount := ih (by omega) (by omega) (x/j) hq hdq
        ((Nat.div_le_self x j).trans hrx) (hhigh.trans hmx)
      refine ⟨dvd_mul_of_dvd_right hjx y, ?_⟩
      rw [Nat.mul_div_assoc y hjx]
      exact ⟨by omega, by rcases hsep with h|h <;> omega, hjt.trans hcount⟩
  exact launch k (by omega) le_rfl b hb
    (dvd_trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.sub_le k 2))) hd) hr hm

end A377Sieve

namespace A377Sieve
open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset

/-- Each new level uses the direct arrival from 1 and the k-1 quotients
with indices 2 through k. The largest index supplies the second predecessor. -/
lemma ladder_up {a : ℕ → ℕ} {T N y k : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) (hy : 1 ≤ y) (hk : 3 ≤ k)
    (s b : ℕ) (hb : 0 < b) (hd : (T+k+2) * k.factorial^k * k.factorial^s ∣ b)
    (hr : b ≤ 2^s * count a (count a N 1 - 1) y) (hm : y*b ≤ count a N 1) :
    k ≤ count a (N+k+s) (y*b) := by
  induction s generalizing b with
  | zero =>
    rw [pow_zero, mul_one] at hd
    rw [pow_zero, one_mul] at hr
    exact ladder_base ha hs hy hk b hb hd hr hm
  | succ s ih =>
    have facts (j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k) :
        j ∣ y*b ∧ T+k+2 ≤ y*b/j ∧ k ≤ count a (N+k+s) (y*b/j) := by
      have hj0 : 0 < j := by omega
      have hdj : (T+k+2) * k.factorial^k * k.factorial^s * j ∣ b := by
        rw [pow_succ, ← Nat.mul_assoc] at hd
        exact dvd_trans (Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hj0 hjk)) hd
      have hjb : j ∣ b := dvd_trans (dvd_mul_left _ _) hdj
      have hb' : 0 < b/j := Nat.div_pos (Nat.le_of_dvd hb hjb) hj0
      have hd' : (T+k+2) * k.factorial^k * k.factorial^s ∣ b/j := by
        obtain ⟨d, hd⟩ := hdj
        exact ⟨d, by rw [hd, Nat.mul_right_comm _ j d, Nat.mul_div_cancel _ hj0]⟩
      have hlo : T+k+2 ≤ b/j := by
        apply Nat.le_of_dvd hb'
        exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hd'
      have hr' : b/j ≤ 2^s * count a (count a N 1 - 1) y := by
        apply Nat.le_of_mul_le_mul_right _ hj0
        rw [Nat.div_mul_cancel hjb]
        rw [pow_succ, Nat.mul_right_comm] at hr
        exact hr.trans (Nat.mul_le_mul_left _ hj)
      have hm' := (Nat.mul_le_mul_left y (Nat.div_le_self b j)).trans hm
      rw [Nat.mul_div_assoc y hjb]
      exact ⟨dvd_mul_of_dvd_right hjb y, hlo.trans (Nat.le_mul_of_pos_left _ hy),
        ih (b/j) hb' hd' hr' hm'⟩
    obtain ⟨hdk, hv, hck⟩ := facts k (by omega) le_rfl
    have hv' : 1 < y*b/k := by omega
    have hm0 : 0 < y*b := Nat.mul_pos hy hb
    have hsmall : y*b/k < y*b := Nat.div_lt_self hm0 (by omega)
    have ht : T < y*b := by omega
    have hsend := send ha hs ht hsmall
      ⟨k, (Nat.div_mul_cancel hdk).symm⟩
      ((Nat.mul_div_cancel' hdk).symm.le.trans (Nat.mul_le_mul_right _ hck))
    have hu : y*b ≤ count a (N+k+s) 1 := hm.trans (count_mono (by omega))
    rw [show N+k+s.succ = (N+k+s)+1 by omega]
    refine le_trans (show k ≤ k-1+1 by omega)
      (multi_arrive (k := k-1) ha hs ht (hv'.trans hsmall) hv' hu hsend (by omega) ?_)
    intro j hj
    obtain ⟨hj2, hjk⟩ := mem_Icc.mp hj
    obtain ⟨hdj, hvj, hcj⟩ := facts j hj2 (by omega)
    refine ⟨hdj, by omega, ?_, (show j ≤ k by omega).trans hcj⟩
    intro he
    have eq := Nat.mul_div_cancel' hdj
    rw [he] at eq
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < y*b/k)
      (eq.trans (Nat.mul_div_cancel' hdk).symm)
    omega

end A377Sieve

namespace A377Sieve
open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset

lemma peak_absurd {a : ℕ → ℕ} {T N y k : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) (hy : 1 ≤ y) (hk : 3 ≤ k)
    (s r : ℕ) (hr : r ≤ count a (count a N 1 - 1) y)
    (hm : y*r ≤ count a N 1) (ht : count a N 1 ≤ 2^s*(y*r))
    (hw : 2*((T+k+2) * k.factorial^k * k.factorial^s) < r)
    (hN : k+s ≤ N) (hM : 4*N < k * count a N 1) : False := by
  let M := count a N 1
  let D := (T+k+2) * k.factorial^k * k.factorial^s
  let b := D * (M / (y*D))
  have hD : 0 < D := by
    have hf := Nat.factorial_pos k
    unfold D
    positivity
  have hd : D ∣ b := dvd_mul_right _ _
  have htop : y*b ≤ M := by
    unfold b
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  -- Rounding M down to a multiple of y*D loses less than half of M.
  have hhalf : M < 2*(y*b) := by
    have hsize : 2*(y*D) < M := by
      rw [Nat.mul_left_comm]
      exact (Nat.mul_lt_mul_of_pos_left hw hy).trans_le hm
    have hrem := Nat.mod_lt M (Nat.mul_pos hy hD)
    have he : M % (y*D) + y*b = M := by
      unfold b
      rw [← Nat.mul_assoc y D (M / (y*D))]
      exact Nat.mod_add_div M (y*D)
    omega
  have hb : 0 < b := by
    by_contra! hz
    rw [show b = 0 by omega, Nat.mul_zero] at hhalf
    omega
  have hreach : b ≤ 2^s * count a (count a N 1 - 1) y := by
    apply Nat.le_of_mul_le_mul_left _ hy
    rw [Nat.mul_left_comm y (2^s)]
    exact (htop.trans ht).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr))
  have hu := ladder_up ha hs hy hk s b hb hd hreach htop
  obtain ⟨i, hi, hiN, he, hc⟩ := A377Sieve.rank (by omega : 1 ≤ k) hu
  have hc' : count a i (a i) = k := by rw [he, hc]
  have hlarge : T < k*(y*b) := by
    have hd' : T+k+2 ∣ D := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have htb := Nat.le_of_dvd hb (hd'.trans hd)
    exact (lt_of_lt_of_le (by omega : T < b) (Nat.le_mul_of_pos_left b hy)).trans_le
      (Nat.le_mul_of_pos_left (y*b) (by omega : 0 < k))
  have hlim := hs i hi (by omega) (by rw [hc', he]; exact hlarge)
  rw [hc', he] at hlim
  have hscale : k*M < 2*(k*(y*b)) := by
    rw [Nat.mul_left_comm 2 k]
    exact Nat.mul_lt_mul_of_pos_left hhalf (by omega)
  change 4*N < k*M at hM
  omega

end A377Sieve

/-! ## A linear supply of distinct labels -/

namespace A377Sieve
open Finset

private lemma sval_interval (m : ℕ) :
    (∑ x ∈ Icc 1 m, padicValNat 2 x) ≤ m := by
  have hp : ∀ x ∈ Icc 1 m, x ≠ 0 := fun x hx => Nat.ne_of_gt (mem_Icc.mp hx).1
  calc
    _ = (Nat.factorial m).factorization 2 := by
      rw [← prod_Ico_id_eq_factorial, Ico_add_one_right_eq_Icc,
        Nat.factorization_prod_apply (g := fun x => x) hp]
      exact sum_congr rfl fun x _ => (Nat.factorization_def x Nat.prime_two).symm
    _ ≤ m / (2 - 1) := Nat.factorization_factorial_le_div_pred Nat.prime_two m
    _ = m := Nat.div_one m

lemma val_tail (X : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 X) :
    (∑ x ∈ S, padicValNat 2 x) ≤ 4 * S.card + X/16 := by
  let T := {x ∈ S | 16 ∣ x}
  have hi : Set.InjOn (fun x : ℕ => x / 16) (↑T : Set ℕ) := by
    intro x hx y hy h
    have hx' : 16 ∣ x := (mem_filter.mp hx).2
    have hy' : 16 ∣ y := (mem_filter.mp hy).2
    exact (Nat.mul_div_cancel' hx').symm.trans
      ((congrArg (fun a : ℕ => 16 * a) h).trans (Nat.mul_div_cancel' hy'))
  have ht : T.image (fun x => x / 16) ⊆ Icc 1 (X / 16) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hx' := mem_Icc.mp (hS (mem_filter.mp hx).1)
    have he := Nat.mul_div_cancel' (show 16 ∣ x from (mem_filter.mp hx).2)
    apply mem_Icc.mpr
    omega
  calc
    _ ≤ ∑ x ∈ S, (4 + if 16 ∣ x then padicValNat 2 (x / 16) else 0) := by
      apply sum_le_sum
      intro x _
      split_ifs with h
      · have he := padicValNat.div_pow (show 2 ^ 4 ∣ x from h)
        change padicValNat 2 (x / 16) = padicValNat 2 x - 4 at he
        omega
      · have hl : ¬ 4 ≤ padicValNat 2 x :=
          fun hh => h ((pow_dvd_pow 2 hh).trans pow_padicValNat_dvd)
        omega
    _ = 4 * S.card + ∑ x ∈ T, padicValNat 2 (x / 16) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter]
      simp only [Nat.cast_id, Nat.mul_comm S.card, T]
    _ = 4 * S.card + ∑ y ∈ T.image (fun x => x / 16), padicValNat 2 y := by
      rw [sum_image hi]
    _ ≤ _ := Nat.add_le_add_left ((sum_le_sum_of_subset ht).trans (sval_interval _)) _

end A377Sieve

namespace A377Sieve
open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a377027.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @Aranduil for rank_cost, ranks, balance, terminal.

/-- At each positive even rank store one spare unit to pay for
the following odd rank of the same label. -/
private theorem rank_cost (c : ℕ) :
    1 + (if 0 < c+1 ∧ (c+1)%2 = 0 then 1 else 0) ≤
      (if c+1 = 1 then 1 else 0) + 2 * padicValNat 2 (c+1) +
        (if 0 < c ∧ c%2 = 0 then 1 else 0) := by
  by_cases he : (c+1)%2 = 0
  · have hv : 1 ≤ padicValNat 2 (c+1) :=
      one_le_padicValNat_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero he)
    have hl : (if 0 < c+1 ∧ (c+1)%2 = 0 then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
    omega
  · split_ifs <;> omega

private theorem ranks {a : ℕ → ℕ} (ha : IsA377027 a) (N : ℕ) :
    N ≤ ((range N).filter fun i => count a (i+1) (a (i+1)) = 1).card +
      2 * ∑ i ∈ range N, padicValNat 2 (count a (i+1) (a (i+1))) := by
  let f : ℕ → ℕ := fun c => if 0 < c ∧ c%2 = 0 then 1 else 0
  let T := range (N+1)
  have aux (m : ℕ) (hm : m ≤ N) :
      m + (∑ v ∈ T, f (count a m v)) ≤
        ((range m).filter fun i => count a (i+1) (a (i+1)) = 1).card +
          2 * ∑ i ∈ range m, padicValNat 2 (count a (i+1) (a (i+1))) := by
    induction m with
    | zero => simp [count_zero, f]
    | succ m ih =>
      specialize ih (by omega)
      have hmem : a (m+1) ∈ T := mem_range.mpr
        (by have := (term_bounds ha (m+1) (by omega)).2.1; omega)
      have hu : (∑ v ∈ T.erase (a (m+1)), f (count a (m+1) v)) =
          ∑ v ∈ T.erase (a (m+1)), f (count a m v) := by
        apply sum_congr rfl
        intro v hv
        have hne := (mem_erase.mp hv).1
        rw [count_succ, if_neg (Ne.symm hne), add_zero]
      rw [← sum_erase_add _ _ hmem] at ih
      rw [← sum_erase_add _ (fun v => f (count a (m+1) v)) hmem,
        hu, sum_range_succ, range_add_one, filter_insert]
      have hnot : m ∉ (range m).filter (fun i => count a (i+1) (a (i+1)) = 1) := by simp
      have hk : count a (m+1) (a (m+1)) = count a m (a (m+1)) + 1 := by
        rw [count_succ, if_pos rfl]
      have hcost : 1 + f (count a (m+1) (a (m+1))) ≤
          (if count a (m+1) (a (m+1)) = 1 then 1 else 0) +
            2 * padicValNat 2 (count a (m+1) (a (m+1))) + f (count a m (a (m+1))) := by
        rw [hk]
        exact rank_cost _
      by_cases hn : count a (m+1) (a (m+1)) = 1
      · rw [if_pos hn, card_insert_of_notMem hnot]
        rw [if_pos hn] at hcost
        omega
      · rw [if_neg hn]
        rw [if_neg hn] at hcost
        omega
  exact le_trans (Nat.le_add_right _ _) (aux N le_rfl)

/-- With a finite cutoff on resets, the sum of rank valuations plus the
copy contribution is paid by first occurrences and the final term,
up to the fixed cost of the initial segment. -/
private theorem balance {a : ℕ → ℕ} (ha : IsA377027 a) (M : ℕ)
    (hM : ∀ n : ℕ, M < n → 2 ≤ count a n (a n) → count a n (a n) * a n ≤ n) :
    ∃ C : ℕ, ∀ N ≥ M,
      let I := (range N).filter (fun i => count a (i+1) (a (i+1)) = 1)
      (∑ i ∈ range N, padicValNat 2 (count a (i+1) (a (i+1)))) +
        (∑ i ∈ I, padicValNat 2 (a (a (i+1)))) ≤
        (∑ i ∈ I, padicValNat 2 (a (i+1))) + padicValNat 2 (a (N+1)) + C := by
  let I := (range M).filter (fun i => count a (i+1) (a (i+1)) = 1)
  refine ⟨(∑ i ∈ range M, padicValNat 2 (count a (i+1) (a (i+1)))) +
      (∑ i ∈ I, padicValNat 2 (a (a (i+1)))), ?_⟩
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact Nat.le_add_left _ _
  | succ N hN ih =>
    dsimp only at ih ⊢
    rw [sum_range_succ, range_add_one, filter_insert]
    have hs := ha.2 (N+1+1) (by omega)
    rw [Nat.add_sub_cancel] at hs
    by_cases h : count a (N+1) (a (N+1)) = 1
    · have hnot : N ∉ (range N).filter (fun i => count a (i+1) (a (i+1)) = 1) := by simp
      rw [if_pos h, sum_insert hnot, sum_insert hnot, hs.1 h, h, padicValNat_one_right]
      omega
    · have hp : 0 < count a (N+1) (a (N+1)) := count_pos (Nat.succ_pos _)
      have hr : 2 ≤ count a (N+1) (a (N+1)) := by omega
      have hh := hs.2.1 hr (Nat.lt_succ_of_le (hM _ (by omega) hr))
      have hpos := (term_bounds ha (N+1) (by omega)).1
      rw [if_neg h, hh, padicValNat.mul hp.ne' hpos.ne']
      omega

private theorem terminal (m : ℕ) (hm : 0 < m) : 32 * padicValNat 2 m ≤ m + 160 := by
  have aux (k : ℕ) : 32 * k ≤ 2^k + 160 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      by_cases h : k < 5
      · omega
      · have hb : 32 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ k by omega)
        omega
  have hp : 2 ^ padicValNat 2 m ≤ m := Nat.le_of_dvd hm pow_padicValNat_dvd
  exact le_trans (aux _) (Nat.add_le_add_right hp _)

lemma linear_labels {a : ℕ → ℕ} {T : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) :
    ∃ B : ℕ, ∀ X ≥ B, X ≤ 12 * ((Icc 1 X).image a).card := by
  have tail : ∀ n : ℕ, T < n → 2 ≤ count a n (a n) → count a n (a n) * a n ≤ n := by
    intro n hn hr
    by_cases h : T < count a n (a n) * a n
    · exact hs n (by omega) hr h
    · omega
  obtain ⟨C,hC⟩ := balance ha T tail
  refine ⟨T + 32*C + 200, ?_⟩
  intro X hX
  let I := (range X).filter (fun i => count a (i+1) (a (i+1)) = 1)
  let g : ℕ → ℕ := fun i => a (i+1)
  have earlier (i j : ℕ) (hj : j ∈ I) (hij : i < j) (he : g i = g j) : False := by
    have hc := (mem_filter.mp hj).2
    have he' : a (i+1) = a (j+1) := he
    have hp : 0 < count a (i+1) (a (j+1)) := by
      rw [← he']
      exact count_pos (Nat.succ_pos _)
    have hm : count a (i+1) (a (j+1)) ≤ count a j (a (j+1)) := count_mono hij
    rw [count_succ, if_pos rfl] at hc
    omega
  have hinj : Set.InjOn g (I : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (earlier i j hj h he).elim
    · exact h
    · exact (earlier j i hi h he.symm).elim
  have hi (i : ℕ) (h : i ∈ I) : i + 1 ∈ Icc 1 X :=
    mem_Icc.mpr ⟨Nat.succ_pos _, mem_range.mp (mem_filter.mp h).1⟩
  have hsub : I.image g ⊆ (Icc 1 X).image a := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i+1,hi i h,rfl⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj] at hc
  have ht := val_tail X (I.image g) (by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    have hix := mem_Icc.mp (hi i h)
    have hb := term_bounds ha (i+1) hix.1
    exact mem_Icc.mpr ⟨hb.1,hb.2.1.trans hix.2⟩)
  rw [sum_image hinj, card_image_of_injOn hinj] at ht
  have hr := ranks ha X
  have hb := hC X (by omega)
  have hu := term_bounds ha (X+1) (Nat.succ_pos _)
  have hv := terminal _ hu.1
  have hle := hu.2.1
  dsimp only [I, g] at ht hc
  dsimp only at hb
  omega

end A377Sieve

/-! ## A last reset forces zero upper density of ones -/

namespace A377Sieve
open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset

/-- A hypothetical last reset forces the ones to have zero upper density. -/
theorem sparse_one {a : ℕ → ℕ} {T : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) (H : ℕ) : ∃ B : ℕ, ∀ N ≥ B, H * count a N 1 < N := by
  let k := 4*H+3
  let F := k.factorial
  let D := (T+k+2)*F^k
  let w := 2*D*F^7
  let h := F+1
  obtain ⟨V,L,hL,hthin⟩ := thin_lost h w (Nat.succ_pos _)
  obtain ⟨B,hlin⟩ := linear_labels ha hs
  let U := B+L+100*2^V+2
  refine ⟨H*U+k+V+8, ?_⟩
  intro N hN
  by_contra! hm
  let M := count a N 1
  have hU : U < M := by
    by_contra! hl
    have hv : H*count a N 1 ≤ H*U := Nat.mul_le_mul_left _ hl
    omega
  let X := M-1
  have hB : B ≤ X := by dsimp [X, U] at *; omega
  have hlX : L ≤ X := by dsimp [X, U] at *; omega
  have hM : 100*2^V < M := by dsimp [U] at hU; omega
  have hm1 : 1 < M := by dsimp [U] at hU; omega
  let n := L*(X/L+1)
  have hnx : X ≤ n := by
    have hr := Nat.mod_lt X hL
    have he := Nat.mod_add_div X L
    dsimp [n]
    rw [mul_add, mul_one]
    omega
  have hn : n ≤ 2*X := by
    have hr := Nat.mod_add_div X L
    dsimp [n]
    rw [mul_add, mul_one]
    omega
  have hsub : (Icc 1 X).image a ⊆ Icc 1 X := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hil,hir⟩ := mem_Icc.mp hi
    obtain ⟨hp,hub,_⟩ := term_bounds ha i hil
    exact mem_Icc.mpr ⟨hp,hub.trans hir⟩
  obtain ⟨x,hx,hxp,v,hv,hg⟩ := select_good _ (show X=M-1 from rfl) hm1 hnx hn hsub
    (hlin X hB) (hthin n (by omega) (dvd_mul_right _ _))
  obtain ⟨hvw,hvV⟩ := mem_Icc.mp hv
  have hx' := (mem_Icc.mp (hsub hx)).2
  have hfg : Nat.gcd x ((Nat.factorial (2^(v*h)))^n) < x := by
    have hv2 : (2:ℕ)^v ≤ 2^V := Nat.pow_le_pow_right (by decide) hvV
    omega
  obtain ⟨y,r,hy,hr,hrc,hyr,hxr⟩ := trace_big ha hnx hx hfg
  have ht : M ≤ 2^(v+7)*(y*r) := by
    calc
      M ≤ 100*x := hxp
      _ ≤ 128*(2^v*(y*r)) :=
        Nat.mul_le_mul (by decide) (hxr.trans (Nat.mul_le_mul_right _ hg))
      _ = _ := by rw [pow_add]; ring
  have hw : 2*(D*F^(v+7)) < r := by
    have hw2 := hvw.trans (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).le
    have hF : F ≤ (2:ℕ)^F := (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).le
    calc
      2*(D*F^(v+7)) = w*F^v := by dsimp [w]; rw [pow_add]; ring
      _ ≤ 2^v*(2^F)^v := Nat.mul_le_mul hw2 (Nat.pow_le_pow_left hF _)
      _ = 2^(v*h) := by
        dsimp [h]
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      _ < r := hr
  have h4 : 4*N < k*M := by
    have hm' : N ≤ H*M := hm
    dsimp [k]
    rw [add_mul, mul_assoc]
    omega
  exact peak_absurd ha hs hy (show 3 ≤ k by dsimp [k]; omega) (v+7) r hrc
    (hyr.trans (hx'.trans (Nat.sub_le _ _))) ht hw (by omega) h4

end A377Sieve

namespace OMA.R_oeis_a377027_R1_H2_R3
open OMA.S_oeis_a377027 Finset

/-- On arbitrarily long prefixes, two uniformly and independently sampled
positions agree in value with probability bounded away from zero. -/
def H1 : Prop :=
  ∀ a, IsA377027 a → {n : ℕ | 1 ≤ n ∧ a n = 1}.Infinite →
    ∀ T : ℕ, (∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) →
    ∃ D : ℕ, ∀ B : ℕ, ∃ N ≥ B, N^2 ≤ D * ∑ i ∈ Icc 1 N, count a N (a i)

/-- Every fixed label other than 1 has zero upper density on a tail
without resets. The threshold can depend on the label. -/
def H2 : Prop :=
  ∀ a, IsA377027 a → ∀ T : ℕ,
    (∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i) →
    ∀ v : ℕ, 2 ≤ v → ∀ D : ℕ, ∃ B : ℕ, ∀ N ≥ B, D * count a N v < N

/-- A positive collision probability would require a positive proportion
at one of finitely many labels: the last occurrence of a large repeated
label would otherwise force a reset. -/
theorem main : H1 → H2 → OMA.R_oeis_a377027_R1.H2 := by
  intro h1 h2 a ha hinf
  by_contra hf
  obtain ⟨R,hR⟩ := Set.Finite.bddAbove (Set.not_infinite.mp hf)
  let T := R*R
  have hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i →
      count a i (a i) * a i ≤ i := by
    intro i hi hc ht
    by_contra! h
    have he : i + 1 ≤ R := by
      apply hR
      simp only [Set.mem_ofPred_eq, Nat.add_sub_cancel]
      omega
    have hiR : i ≤ R := by omega
    exact ht.not_ge (Nat.mul_le_mul
      ((OMA.R_oeis_a377027_R1.count_le a i (a i)).trans hiR)
      ((OMA.R_oeis_a377027_R1.term_bounds ha i hi).2.1.trans hiR))
  obtain ⟨D,hD⟩ := h1 a ha hinf T hs
  have finite_band (K : ℕ) : ∃ B : ℕ, ∀ N ≥ B, ∀ v ∈ Icc 1 K, D * count a N v < N := by
    induction K with
    | zero => exact ⟨0, fun _ _ v hv => by simp at hv⟩
    | succ K ih =>
      obtain ⟨B,hB⟩ := ih
      have one_more : ∃ C : ℕ, ∀ N ≥ C, D * count a N (K+1) < N := by
        by_cases hk : K = 0
        · subst K
          exact A377Sieve.sparse_one ha hs D
        exact h2 a ha T hs (K+1) (by omega) D
      obtain ⟨C,hC⟩ := one_more
      refine ⟨B+C, ?_⟩
      intro N hN v hv
      obtain ⟨hv,hv'⟩ := mem_Icc.mp hv
      by_cases he : v = K+1
      · subst v
        exact hC N (by omega)
      exact hB N (by omega) v (mem_Icc.mpr ⟨hv,by omega⟩)
  obtain ⟨B,hB⟩ := finite_band D
  obtain ⟨N,hN,he⟩ := hD (B+D+T+1)
  have hpos : (Icc 1 N).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have small (i : ℕ) (hi : i ∈ Icc 1 N) : D * count a N (a i) < N := by
    by_cases hv : a i ≤ D
    · exact hB N (by omega) (a i) (mem_Icc.mpr
        ⟨(OMA.R_oeis_a377027_R1.term_bounds ha i (mem_Icc.mp hi).1).1,hv⟩)
    by_contra! hbig
    have hr : 2 ≤ count a N (a i) := by
      by_contra! ht
      have hle := Nat.mul_le_mul_left D (show count a N (a i) ≤ 1 by omega)
      rw [mul_one] at hle
      omega
    obtain ⟨j,hj,hj',ha',hc⟩ := A377Sieve.rank (show 1 ≤ count a N (a i) by omega)
      (le_refl (count a N (a i)))
    have hu : N < count a j (a j) * a j := by
      rw [ha', hc, Nat.mul_comm]
      exact hbig.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    have hbound := hs j hj (by rw [ha',hc]; exact hr) (by omega)
    omega
  apply he.not_gt
  rw [Finset.mul_sum]
  calc
    _ < ∑ _i ∈ Icc 1 N, N := sum_lt_sum_of_nonempty hpos small
    _ = N^2 := by simp [Nat.card_Icc, pow_two]

end OMA.R_oeis_a377027_R1_H2_R3
