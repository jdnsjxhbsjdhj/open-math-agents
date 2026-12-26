import OMAReductions.R_oeis_a377027_R1_H1_R1_H2_R1
import Mathlib

-- Step oeis-a377027.R1.H1.R1.H2.R1.H1. Arithmetic hypothesis of #364058.
-- Credit: @gaogentleman-beep
-- SPDX-License-Identifier: Apache-2.0

/-!
# Two finite sieve counts for A377027

For large N take t = floor(sqrt(floor(log₂ N)/100)), L = t and Q = 2^(t+4).
The first count sums disjoint products j*p for j ≤ 2^t. The second uses a
sieve at z = 4*Q^2. Instead of an asymptotic for rough numbers, we prove
a finite truncation estimate by induction on the sieving primes. The
main-term product is bounded below by applying a factorial valuation
bound to the smooth parts of a whole number of periods.

The two counts are the arithmetic input to @snowmanonice's reduction.
The dynamics of the sequence are in a separate hypothesis.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7bbd3d464acc7e53208e2df02f91f87cce52eb23/proofs/oeis-a377027.R1.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @survexman for the following prime-window estimate, merged in #347728.
section
-- Step oeis-a377027.R1.H1.R1.H1: Chebyshev bounds theta_ge and theta_le_log4_mul_x from Mathlib.

open Finset Real

namespace OMA.S101A377027

theorem theta_diff (K M : ℕ) (hKM : K ≤ M) :
    Chebyshev.theta (M : ℝ) - Chebyshev.theta (K : ℝ) ≤
      (#{p ∈ Ioc K M | Nat.Prime p} : ℝ) * Real.log M := by
  simp only [Chebyshev.theta, Nat.floor_natCast]
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le K) hKM, add_sub_cancel_left,
    ← Finset.sum_filter]
  have : ∀ p ∈ {p ∈ Ioc K M | Nat.Prime p}, Real.log p ≤ Real.log M := by
    intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    exact Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast hp.1.2)
  calc _ ≤ ∑ _p ∈ {p ∈ Ioc K M | Nat.Prime p}, Real.log M := Finset.sum_le_sum this
    _ = _ := by simp

theorem log_le_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ √x / 50 + 10 := by
  have h1 : Real.log (√x / 100) ≤ √x / 100 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hx.le] at h1
  have : Real.log 100 < 5 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 100 / 64 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at this
    have h4 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; push_cast; ring
    have := Real.log_two_lt_d9
    linarith
  linarith

theorem main : ∃ n₀ : ℕ, ∀ N ≥ n₀,
    N ≤ 16 * (Nat.log 2 N + 1) * #{p ∈ Ioc (N/9) (N/2) | Nat.Prime p} := by
  refine ⟨10 ^ 6, fun N hN => ?_⟩
  set c := #{p ∈ Ioc (N/9) (N/2) | Nat.Prime p}
  set L := Nat.log 2 N
  have hNr : (10:ℝ) ^ 6 ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  -- log N ≤ (L+1) log 2
  have hlogN : Real.log N ≤ (L + 1) * Real.log 2 := by
    have : (N:ℝ) < 2 ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
    have := Real.log_lt_log hN0 this
    rw [Real.log_pow] at this; push_cast at this; linarith
  set M := N / 2
  set K := N / 9
  have hKM : K ≤ M := Nat.div_le_div_left (by norm_num) (by norm_num)
  have hdiff : Chebyshev.theta (M:ℝ) - Chebyshev.theta (K:ℝ) ≤ (c:ℝ) * Real.log M :=
    theta_diff K M hKM
  have hM1 : (N:ℝ) / 2 - 1 ≤ M := by
    have := Nat.cast_div_le (α := ℝ) (m := N) (n := 2)
    have h2 : N < 2 * (N / 2) + 2 := by omega
    have : (N:ℝ) < 2 * (M:ℝ) + 2 := by exact_mod_cast h2
    linarith
  have hM2 : (M:ℝ) ≤ N / 2 := Nat.cast_div_le
  have hK2 : (K:ℝ) ≤ N / 9 := Nat.cast_div_le
  have hMpos : (0:ℝ) < M := by linarith
  have hlow := Chebyshev.theta_ge M
  have hup := Chebyshev.theta_le_log4_mul_x (x := (K:ℝ)) (Nat.cast_nonneg K)
  have hlogM : Real.log M ≤ Real.log N := Real.log_le_log hMpos (by linarith)
  have hlogM1 : Real.log ((M:ℝ) + 1) ≤ Real.log N := Real.log_le_log (by linarith) (by linarith)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
  have hsM : √(M:ℝ) ≤ √(N:ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hlN := log_le_sqrt N hN0
  have hsN : √(N:ℝ) * √(N:ℝ) = N := Real.mul_self_sqrt hN0.le
  have hsN1 : 1000 ≤ √(N:ℝ) := by
    rw [show (1000:ℝ) = √(10^6) by rw [show (10:ℝ)^6 = 1000^2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt hNr
  have hlog2 : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogMnn : 0 ≤ Real.log M := Real.log_nonneg (by
    have : (1:ℝ) ≤ M := by linarith
    exact this)
  -- E := 2 √M log M ≤ 2 √N log N ≤ 2 √N (√N/50 + 10)
  have hE : 2 * √(M:ℝ) * Real.log M ≤ 2 * √(N:ℝ) * (√(N:ℝ) / 50 + 10) := by
    have := mul_le_mul hsM (hlogM.trans hlN) hlogMnn (Real.sqrt_nonneg _)
    nlinarith
  have hc : (c:ℝ) * Real.log N ≥ (5/18) * N * Real.log 2 - 3 * √(N:ℝ) * (√(N:ℝ) / 50 + 10) := by
    have : (c:ℝ) * Real.log M ≤ c * Real.log N :=
      mul_le_mul_of_nonneg_left hlogM (Nat.cast_nonneg _)
    have a1 : ((N:ℝ) / 2 - 1) * Real.log 2 ≤ M * Real.log 2 :=
      mul_le_mul_of_nonneg_right hM1 (by linarith)
    have a2 : (K:ℝ) * Real.log 2 ≤ N / 9 * Real.log 2 :=
      mul_le_mul_of_nonneg_right hK2 (by linarith)
    have a3 : Real.log N ≤ √(N:ℝ) * (√(N:ℝ) / 50 + 10) := by
      have : 1 * (√(N:ℝ) / 50 + 10) ≤ √(N:ℝ) * (√(N:ℝ) / 50 + 10) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have a4 : Real.log 2 ≤ √(N:ℝ) * (√(N:ℝ) / 50 + 10) - Real.log N := by
      have := Real.log_two_lt_d9
      have : 1000 * (√(N:ℝ) / 50 + 10) ≤ √(N:ℝ) * (√(N:ℝ) / 50 + 10) :=
        mul_le_mul_of_nonneg_right hsN1 (by positivity)
      have : 0 ≤ √(N:ℝ) * (√(N:ℝ) / 50 + 10) - Real.log N := by linarith
      nlinarith
    rw [hl4] at hup
    nlinarith
  have hcL : (c:ℝ) * ((L + 1) * Real.log 2) ≥ (5/18) * N * Real.log 2 - 3 * √(N:ℝ) * (√(N:ℝ) / 50 + 10) :=
    le_trans hc.le (mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg _))
  have key : (N:ℝ) ≤ 16 * (L + 1) * c := by
    nlinarith
  exact_mod_cast key

end OMA.S101A377027
end

namespace A377Sieve
open Finset

def pr (m : ℕ) : Finset ℕ := (Icc 2 (2^m)).filter Nat.Prime

noncomputable def dens (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - 1 / (p:ℝ))

def raw (n : ℕ) (s : Finset ℕ) : ℕ := #{i ∈ Icc 1 n | ∀ p ∈ s, ¬p ∣ i}

def Pset (N Q : ℕ) : Finset ℕ :=
  {m ∈ Icc 1 (N/2) | ∃ p ∈ Icc 1 N, Nat.Prime p ∧ N < Q*p ∧ p ∣ m}

def Rset (N Q : ℕ) : Finset ℕ :=
  {m ∈ Icc 1 (N/2) | 9*N < 20*m ∧ ∀ j ∈ Icc 2 (4*Q*Q), ¬ j ∣ m}

end A377Sieve

namespace A377Sieve
open Finset

/-- Multiplication by a new prime identifies the inputs removed by that
sieve step with the surviving inputs up to `n / p` for the original sieve. -/
lemma raw_insert {p n : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ s, Nat.Prime q) (hne : p ∉ s) :
    raw n (insert p s) + raw (n/p) s = raw n s := by
  let A := {i ∈ Icc 1 n | ∀ q ∈ s, ¬q ∣ i}
  have keep : raw n (insert p s) = #(A.filter fun i => ¬p ∣ i) := by
    unfold raw
    apply congrArg Finset.card
    ext i
    simp only [A, mem_filter, forall_mem_insert]
    exact ⟨fun ⟨hi, hpi, hsi⟩ => ⟨⟨hi, hsi⟩, hpi⟩,
      fun ⟨⟨hi, hsi⟩, hpi⟩ => ⟨hi, hpi, hsi⟩⟩
  have remove : raw (n/p) s = #(A.filter fun i => p ∣ i) := by
    unfold raw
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

lemma err_step (a b d x y t v w : ℝ) (k : ℕ)
    (ha : |a-x*d| ≤ (1+2*t)^(k+1) + x*v/2^(k+1))
    (hb : |b-y*d| ≤ (1+2*t)^k + y*v/2^k)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hlo : y ≤ x*w) (hhi : x*w ≤ y+1) :
    |(a-b)-x*((1-w)*d)| ≤ (1+2*(t+1))^(k+1) + x*((1+2*w)*v)/2^(k+1) := by
  have hround : |(x*w-y)*d| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hlo) hd0)]
    calc
      _ ≤ 1*d := mul_le_mul_of_nonneg_right (by linarith only [hhi]) hd0
      _ ≤ 1 := by simpa using hd1
  -- Increasing the base by two pays for both the smaller power and rounding.
  have hp : (1+2*t)^(k+1) + (1+2*t)^k + 1 ≤ (1+2*(t+1))^(k+1) := by
    have h1 : 1 ≤ (1+2*t)^k := one_le_pow₀ (by linarith only [ht])
    have h2 : (1+2*t)^k ≤ (1+2*(t+1))^k :=
      pow_le_pow_left₀ (by linarith only [ht]) (by linarith only [ht]) k
    have hm := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1+2*(t+1) by linarith only [ht])
    rw [pow_succ, pow_succ]
    linarith only [h1, hm]
  have hvw : x*v/2^(k+1) + y*v/2^k ≤ x*((1+2*w)*v)/2^(k+1) := by
    calc
      _ ≤ x*v/2^(k+1) + x*w*v/2^k :=
        add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlo hv) (by positivity))
      _ = _ := by rw [pow_succ]; ring
  calc
    |(a-b)-x*((1-w)*d)| = |(a-x*d) + -(b-y*d) + (x*w-y)*d| := by congr 1; ring
    _ ≤ |(a-x*d) + -(b-y*d)| + |(x*w-y)*d| := abs_add_le _ _
    _ ≤ (|a-x*d| + |-(b-y*d)|) + 1 := add_le_add (abs_add_le _ _) hround
    _ ≤ _ := by rw [abs_neg]; linarith only [ha, hb, hp, hvw]

end A377Sieve

namespace A377Sieve
open Finset

noncomputable def ampl (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1+2*(1/(p:ℝ)))

lemma sieve_products {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    0 ≤ dens s ∧ dens s ≤ 1 ∧ 1 ≤ ampl s ∧ ampl s * (dens s)^2 ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp [dens, ampl]
  | @insert p s h ih =>
    obtain ⟨hd0,hd1,hw1,hp⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast (hs p (mem_insert_self p s)).two_le
    have h0 : 0 ≤ 1 / (p:ℝ) := by positivity
    have h1 : 1 / (p:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ) < p)).2 (by linarith)
    have D : dens (insert p s) = (1 - 1 / (p:ℝ)) * dens s := by
      exact prod_insert h
    have W : ampl (insert p s) = (1 + 2 * (1 / (p:ℝ))) * ampl s := by
      exact prod_insert h
    rw [D,W]
    have h2 : (1+2*(1/(p:ℝ))) * (1-1/(p:ℝ))^2 ≤ 1 := by
      nlinarith [mul_nonneg (sq_nonneg (1/(p:ℝ))) (show 0 ≤ 3-2*(1/(p:ℝ)) by linarith)]
    refine ⟨mul_nonneg (sub_nonneg.mpr h1) hd0, ?_, ?_, ?_⟩
    · exact (mul_le_of_le_one_left hd0 (by linarith)).trans hd1
    · exact one_le_mul_of_one_le_of_one_le (by linarith) hw1
    · rw [mul_pow, mul_mul_mul_comm]
      exact (mul_le_of_le_one_left (mul_nonneg (by linarith) (sq_nonneg _)) h2).trans hp

/-- Each level of truncation gains a factor of two in the density error.
Rounding at each step is charged to the power of the number of primes. -/
lemma sieve_error {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (n k : ℕ) :
    |(raw n s:ℝ) - n * dens s| ≤ (1 + 2 * (s.card:ℝ))^k + n * ampl s / 2^k := by
  induction s using Finset.induction_on generalizing n k with
  | empty =>
    have he : raw n ∅ = n := by simp [raw, Nat.card_Icc]
    rw [he]
    simp [dens, ampl]
    positivity
  | @insert p s h ih =>
    have hp := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    cases k with
    | zero =>
      obtain ⟨hd0, hd1, hv, _⟩ := sieve_products hs
      have hraw : (raw n (insert p s):ℝ) ≤ n := by
        have : raw n (insert p s) ≤ n := (card_filter_le _ _).trans (by simp [Nat.card_Icc])
        exact_mod_cast this
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have hnr : (0:ℝ) ≤ raw n (insert p s) := by positivity
      rw [pow_zero, pow_zero, div_one]
      apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg hn hd0,mul_le_mul_of_nonneg_left hd1 hn,
        mul_le_mul_of_nonneg_left hv hn]
    | succ k =>
      have D : dens (insert p s) = (1 - 1 / (p:ℝ)) * dens s := by
        exact prod_insert h
      have W : ampl (insert p s) = (1 + 2 * (1 / (p:ℝ))) * ampl s := by
        exact prod_insert h
      have R : (raw n (insert p s):ℝ) = raw n s - (raw (n/p) s:ℝ) :=
        eq_sub_of_add_eq (by exact_mod_cast raw_insert (n := n) hp hs' h)
      obtain ⟨hd0,hd1,hv,_⟩ := sieve_products hs'
      rw [R, D, W, card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
      refine err_step _ _ _ _ _ _ _ _ k (ih hs' n (k+1)) (ih hs' (n/p) k)
        hd0 hd1 (Nat.cast_nonneg _) (by linarith) ?_ ?_
      · rw [← div_eq_mul_one_div]
        exact Nat.cast_div_le
      · rw [← div_eq_mul_one_div, div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)]
        have ht : n ≤ (n/p+1)*p := by
          rw [add_mul, one_mul, Nat.mul_comm (n/p)]
          have he := Nat.mod_add_div n p
          have hl := Nat.mod_lt n hp.pos
          omega
        exact_mod_cast ht

end A377Sieve

namespace A377Sieve
open Finset

/-- Sieve by primes, then split the surviving interval at the exact lower endpoint. -/
lemma rough_eq {N Q m : ℕ} (he : 4*Q*Q = 2^m) :
    (Rset N Q).card + raw (9*N/20) (pr m) = raw (N/2) (pr m) := by
  have avoid (i : ℕ) :
      (∀ j ∈ Icc 2 (2^m), ¬ j ∣ i) ↔ (∀ p ∈ pr m, ¬ p ∣ i) := by
    constructor
    · intro h p hp
      exact h p (mem_filter.mp hp).1
    · intro h j hj hji
      obtain ⟨hj₂, hjm⟩ := mem_Icc.mp hj
      obtain ⟨p, hp, hpj⟩ := Nat.exists_prime_and_dvd (show j ≠ 1 by omega)
      have hp_le : p ≤ j := Nat.le_of_dvd (by omega) hpj
      have hpm : p ∈ pr m :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hp_le.trans hjm⟩, hp⟩
      exact h p hpm (dvd_trans hpj hji)
  let s := {i ∈ Icc 1 (N/2) | ∀ p ∈ pr m, ¬ p ∣ i}
  have upper : Rset N Q = s.filter (fun i => 9*N < 20*i) := by
    ext i
    simp only [Rset, s, mem_filter, he, avoid]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  have lower : {i ∈ Icc 1 (9*N/20) | ∀ p ∈ pr m, ¬ p ∣ i} =
      s.filter (fun i => ¬ 9*N < 20*i) := by
    ext i
    simp only [s, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hi, hu⟩, hs⟩
      exact ⟨⟨⟨hi, by omega⟩, hs⟩, by omega⟩
    · rintro ⟨⟨⟨hi, _⟩, hs⟩, hu⟩
      exact ⟨⟨hi, by omega⟩, hs⟩
  unfold raw
  rw [upper, lower]
  exact card_filter_add_card_filter_not (s := s) (fun i => 9*N < 20*i)

end A377Sieve

namespace A377Sieve
open Finset

/-- The count is exact on every whole number of periods, including zero. -/
lemma raw_exact {s : Finset ℕ} {n : ℕ} (hp : ∀ p ∈ s, Nat.Prime p)
    (hd : (∏ p ∈ s, p) ∣ n) : (raw n s : ℝ) = n * dens s := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp [raw, dens]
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
    have h : (raw n (insert p s) : ℝ) + (raw (n/p) s : ℝ) = (raw n s : ℝ) := by
      exact_mod_cast raw_insert (n := n) hprime hs hne
    have hdiv : ((n/p : ℕ) : ℝ) = (n : ℝ) / p := by
      apply (eq_div_iff (show (p : ℝ) ≠ 0 by exact_mod_cast hprime.ne_zero)).mpr
      exact_mod_cast Nat.div_mul_cancel hpn
    rw [ih hs hlow, ih hs htop, hdiv] at h
    rw [eq_sub_of_add_eq h]
    simp only [dens, prod_insert hne]
    ring

end A377Sieve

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
      ∑ d ∈ Icc 1 (2^(8*m)), raw (n/d) (pr m) := by
  let R (d : ℕ) := {y ∈ Icc 1 (n/d) | ∀ p ∈ pr m, ¬ p ∣ y}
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
lemma dens_lower (m : ℕ) (hm : 1 ≤ m) : (1:ℝ) ≤ (16*(m:ℝ)+2) * dens (pr m) := by
  let P := ∏ p ∈ pr m, p
  let n := Nat.factorial (2^(8*m)) * P
  have hp : ∀ p ∈ pr m, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hP : 0 < P := prod_pos fun p h => (hp p h).pos
  have hn : 0 < n := Nat.mul_pos (Nat.factorial_pos _) hP
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnonneg : 0 ≤ (n : ℝ) * dens (pr m) := by
    rw [← raw_exact hp (show P ∣ n from Nat.dvd_mul_left _ _)]
    exact Nat.cast_nonneg _
  have hsum :
      (∑ d ∈ Icc 1 (2^(8*m)), (raw (n/d) (pr m) : ℝ)) =
        ((n : ℝ) * dens (pr m)) * ∑ d ∈ Icc 1 (2^(8*m) : ℕ), 1 / (d : ℝ) := by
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
  have hbound : n ≤ 2 * ∑ d ∈ Icc 1 (2^(8*m)), raw (n/d) (pr m) :=
    (smooth_good n m hm).trans (Nat.mul_le_mul_left 2 (smooth_cover n m))
  have hreal : (n : ℝ) ≤ 2 * ∑ d ∈ Icc 1 (2^(8*m)), (raw (n/d) (pr m) : ℝ) := by
    exact_mod_cast hbound
  rw [hsum] at hreal
  apply le_of_mul_le_mul_left _ hn'
  calc
    (n : ℝ) * 1 = n := mul_one _
    _ ≤ _ := hreal
    _ ≤ 2 * (((n : ℝ) * dens (pr m)) * (((8*m : ℕ) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (harmonic_bounds (8*m)).2 hnonneg) (by norm_num)
    _ = _ := by push_cast; ring

end A377Sieve

namespace A377Sieve
open Finset

/-- Each layer supplies products in the lower half of the interval.
The prime factor exceeds every layer index, so different pairs give
different products. -/
lemma prime_layers {N t : ℕ} (hN : 32*(2^t)^2 ≤ N) :
    (∑ j ∈ Icc 1 (2^t), #{p ∈ Ioc ((N/j)/9) ((N/j)/2) | Nat.Prime p}) ≤
      (Pset N (2^(t+4))).card := by
  let W (j : ℕ) := {p ∈ Ioc ((N/j)/9) ((N/j)/2) | Nat.Prime p}
  have pair {j p : ℕ} (hj : j ∈ Icc 1 (2^t)) (hp : p ∈ W j) :
      2^t < p ∧ j*p ∈ Pset N (2^(t+4)) := by
    obtain ⟨hjpos,hjle⟩ := mem_Icc.mp hj
    obtain ⟨hi,hprime⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
    have hl : N < 9*j*p := by
      have h₁ := (Nat.div_lt_iff_lt_mul (by decide : 0 < 9)).mp hlo
      have h₂ := (Nat.div_lt_iff_lt_mul (show 0 < j from hjpos)).mp h₁
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h₂
    have hu : j*p ≤ N/2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      have h₁ := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hhi
      have h₂ := (Nat.le_div_iff_mul_le (show 0 < j from hjpos)).mp h₁
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h₂
    constructor
    · by_contra! h
      apply hl.not_ge
      calc
        9*j*p ≤ 9*(2^t)*(2^t) := Nat.mul_le_mul (Nat.mul_le_mul_left 9 hjle) h
        _ ≤ 32*(2^t)^2 := by
          rw [Nat.mul_assoc, pow_two]
          exact Nat.mul_le_mul_right _ (by decide)
        _ ≤ N := hN
    · have hpN : p ≤ N :=
        (Nat.le_mul_of_pos_left p hjpos).trans (hu.trans (Nat.div_le_self N 2))
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hjpos hprime.pos,hu⟩,
        p,mem_Icc.mpr ⟨hprime.pos,hpN⟩,hprime,?_,dvd_mul_left p j⟩
      apply hl.trans_le
      apply Nat.mul_le_mul_right
      rw [pow_add]
      norm_num
      omega
  change (∑ j ∈ Icc 1 (2^t), (W j).card) ≤ _
  rw [← Finset.card_sigma (σ := fun _ : ℕ => ℕ) (Icc 1 (2^t)) W]
  refine card_le_card_of_injOn (fun v => v.1 * v.2) ?_ ?_
  · rintro ⟨j,p⟩ hx
    obtain ⟨hj,hp⟩ := mem_sigma.mp hx
    exact (pair hj hp).2
  · rintro ⟨j,p⟩ hx ⟨k,q⟩ hy he
    obtain ⟨hj,hp⟩ := mem_sigma.mp hx
    obtain ⟨hk,hq⟩ := mem_sigma.mp hy
    change j*p = k*q at he
    have pp : Nat.Prime p := (mem_filter.mp hp).2
    have qq : Nat.Prime q := (mem_filter.mp hq).2
    have hkp : k < p := (mem_Icc.mp hk).2.trans_lt (pair hj hp).1
    have hnd : ¬p ∣ k := fun hd => hkp.not_ge (Nat.le_of_dvd (mem_Icc.mp hk).1 hd)
    have hpd : p ∣ k*q := by rw [← he]; exact dvd_mul_left p j
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq pp qq).mp
      ((pp.dvd_mul.mp hpd).resolve_left hnd)
    subst q
    have hjk : j = k := Nat.eq_of_mul_eq_mul_right pp.pos he
    subst k
    rfl

end A377Sieve

namespace A377Sieve
open Finset

/-- Sum the prime count at each quotient scale, using the lower harmonic
bound to recover one factor of t. The layers map disjointly into Pset. -/
lemma largePF {N t n₀ : ℕ}
    (hh : ∀ x ≥ n₀, x ≤ 16 * (Nat.log 2 x + 1) * #{p ∈ Ioc (x/9) (x/2) | Nat.Prime p})
    (ht : 64 ≤ t) (hL : Nat.log 2 N + 1 ≤ 400*t^2) (hN : 32*(2^t)^2 ≤ N)
    (hhN : n₀ * 2^t ≤ N) : N ≤ 65536*t*(Pset N (2^(t+4))).card := by
  let c (j : ℕ) := #{p ∈ Ioc ((N/j)/9) ((N/j)/2) | Nat.Prime p}
  have hmax : 2^t ≤ N := by
    have h := Nat.le_mul_of_pos_right (2^t) (by positivity : 0 < (2:ℕ)^t)
    rw [← pow_two] at h
    omega
  have point (j : ℕ) (hj : j ∈ Icc 1 (2^t)) :
      (N : ℝ) * (1 / (j : ℝ)) ≤ 12800 * (t : ℝ)^2 * (c j : ℝ) := by
    obtain ⟨hjpos,hjle⟩ := mem_Icc.mp hj
    have hj0 : 0 < j := hjpos
    have hbase : n₀ ≤ N/j := (Nat.le_div_iff_mul_le hj0).mpr
      ((Nat.mul_le_mul_left _ hjle).trans hhN)
    have hlog : Nat.log 2 (N/j) + 1 ≤ 400*t^2 :=
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.div_le_self N j)) 1).trans hL
    have hc : N/j ≤ 6400*t^2*c j := by
      apply (hh _ hbase).trans
      exact Nat.mul_le_mul_right (c j) (by omega)
    have hfloor : N ≤ 2*j*(N/j) := by
      have h1 := Nat.div_add_mod N j
      have h2 := Nat.mod_lt N hj0
      have h3 := Nat.le_mul_of_pos_right j (Nat.div_pos (hjle.trans hmax) hj0)
      rw [Nat.mul_assoc]
      omega
    have hprod : N ≤ 12800*t^2*c j*j := calc
      _ ≤ 2*j*(6400*t^2*c j) := hfloor.trans (Nat.mul_le_mul_left _ hc)
      _ = _ := by ring
    rw [mul_one_div]
    apply (div_le_iff₀ (show (0:ℝ) < (j:ℝ) by exact_mod_cast hj0)).mpr
    exact_mod_cast hprod
  have hs := Finset.sum_le_sum point
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hlayers : (∑ j ∈ Icc 1 (2^t), c j) ≤ (Pset N (2^(t+4))).card :=
    prime_layers hN
  have hlayers' : (∑ j ∈ Icc 1 (2^t), (c j : ℝ)) ≤ ((Pset N (2^(t+4))).card : ℝ) := by
    exact_mod_cast hlayers
  have hsum : (N : ℝ) * ((t:ℝ)/2) ≤ 12800 * (t:ℝ)^2 * (Pset N (2^(t+4))).card :=
    (mul_le_mul_of_nonneg_left (harmonic_bounds t).1 (by positivity : (0:ℝ) ≤ N)).trans
      (hs.trans (mul_le_mul_of_nonneg_left hlayers' (by positivity)))
  have hfinal : (N:ℝ)*t ≤ 65536*(t:ℝ)*(Pset N (2^(t+4))).card*t := by
    nlinarith only [hsum, show 0 ≤ (t:ℝ)^2*(Pset N (2^(t+4))).card by positivity]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
  exact_mod_cast hfinal

end A377Sieve

namespace A377Sieve

/-- An integer square-root parameter with both logarithmic margins. -/
lemma choose_t (T n₀ : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ t : ℕ,
    64 ≤ t ∧ T ≤ t ∧ 100*t^2 ≤ Nat.log 2 N ∧ Nat.log 2 N + 1 ≤ 400*t^2 ∧
    n₀ * 2^t ≤ N := by
  let m := 64 + T + n₀
  refine ⟨2 ^ (100 * m^2), ?_⟩
  intro N hN
  have hn : N ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hN)
  have hm : 100 * m^2 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hN
  let t := Nat.sqrt (Nat.log 2 N / 100)
  have hmt : m ≤ t := Nat.le_sqrt'.mpr (by omega)
  have ht : 64 ≤ t ∧ T ≤ t ∧ n₀ ≤ t := by
    dsimp [m] at hmt
    omega
  have hlo : t^2 ≤ Nat.log 2 N / 100 := Nat.sqrt_le' _
  have hhi : Nat.log 2 N / 100 ≤ t^2 + t + t := by
    rw [pow_two]
    exact Nat.sqrt_le_add _
  have hs : t ≤ t^2 := by
    rw [pow_two]
    exact Nat.le_mul_self t
  refine ⟨t, ht.1, ht.2.1, by omega, by omega, ?_⟩
  have hp : t < 2^t := Nat.lt_two_pow_self
  calc
    n₀ * 2^t ≤ 2^t * 2^t := Nat.mul_le_mul_right _ (ht.2.2.trans hp.le)
    _ = 2^(t+t) := (pow_add 2 t t).symm
    _ ≤ N := Nat.pow_le_of_le_log hn (by omega)

end A377Sieve

namespace A377Sieve
open Finset

private lemma ssize_cube {t : ℕ} (ht : 64 ≤ t) : 100000000*t^3 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have hstep : (t+1)^3 ≤ 2*t^3 := by
      have h := Nat.pow_le_pow_left (show 4*(t+1) ≤ 5*t by omega) 3
      rw [mul_pow, mul_pow] at h
      norm_num at h
      omega
    calc
      100000000*(t+1)^3 ≤ 100000000*(2*t^3) := Nat.mul_le_mul_left _ hstep
      _ = 100000000*t^3*2 := by ring
      _ ≤ 2^t*2 := Nat.mul_le_mul_right _ ih
      _ = 2^(t+1) := (pow_succ _ _).symm

lemma num_bounds {N t : ℕ} (ht : 64 ≤ t) (hl : 100*t^2 ≤ Nat.log 2 N) :
    32*(2^t)^2 ≤ N ∧ 100000000*t^3 ≤ 2^t ∧
      2^t * (1+2*(pr (2*t+10)).card)^t ≤ N := by
  have ht2 : t ≤ t^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left t (show 1 ≤ t by omega)
  have hN : N ≠ 0 := by
    intro h
    rw [h, Nat.log_zero_right] at hl
    omega
  have hpow : 2^(100*t^2) ≤ N := Nat.pow_le_of_le_log hN hl
  refine ⟨?_, ssize_cube ht, ?_⟩
  · calc
      32*(2^t)^2 = 2^5*(2^t)^2 := by norm_num
      _ = 2^(5+t*2) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2^(100*t^2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ N := hpow
  · have hp : 0 < (2:ℕ)^(2*t+10) := by positivity
    have hc : (pr (2*t+10)).card ≤ 2^(2*t+10) := by
      unfold pr
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]
      omega
    have hb : 1+2*(pr (2*t+10)).card ≤ 2^(2*t+10+2) := by
      rw [pow_add (2:ℕ) (2*t+10) 2]
      norm_num
      omega
    calc
      2^t * (1+2*(pr (2*t+10)).card)^t ≤ 2^t * (2^(2*t+10+2))^t :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
      _ = 2^(t+(2*t+10+2)*t) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2^(100*t^2) := Nat.pow_le_pow_right (by decide) (by nlinarith only [ht2, Nat.zero_le t])
      _ ≤ N := hpow

end A377Sieve

namespace A377Sieve

lemma error_shrink (t v b N x d w e : ℝ)
    (ht : 1 ≤ t) (hv : 100000000*t^3 ≤ v) (hb : v*b ≤ N)
    (hN : 0 ≤ N) (hx' : x ≤ N)
    (hd : 1 ≤ (50*t)*d) (hw : 0 ≤ w) (hwd : w*d^2 ≤ 1)
    (he : e ≤ b + x*w/v) : 10000*t*e ≤ N := by
  have ht0 : 0 < t := by linarith
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hw' : w ≤ (50*t)^2 := by
    calc
      w ≤ w*((50*t)*d)^2 :=
        le_mul_of_one_le_right hw (one_le_pow₀ hd)
      _ = (50*t)^2 * (w*d^2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hwd
  have hb' : b ≤ N/v := (le_div_iff₀ hv').2 (by linarith)
  have hal : 10000*t*(1+(50*t)^2) ≤ v := by
    have h1 : t ≤ t^3 := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ ht)
    linarith
  calc
    10000*t*e ≤ 10000*t*(N/v + N*(50*t)^2/v) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact he.trans (add_le_add hb' (div_le_div_of_nonneg_right
        (mul_le_mul hx' hw' hw hN) hv'.le))
    _ = N * (10000*t*(1+(50*t)^2)) / v := by ring
    _ ≤ N := (div_le_iff₀ hv').2 (mul_le_mul_of_nonneg_left hal hN)

lemma count_interval {N t R A B : ℕ} (d : ℝ)
    (ht : 1 ≤ t) (hN : 100 ≤ N)
    (hd : 1 ≤ (50*t)*d)
    (ha : 10000*(t:ℝ) * |(A:ℝ) - ((N/2:ℕ):ℝ)*d| ≤ N)
    (hb : 10000*(t:ℝ) * |(B:ℝ) - ((9*N/20:ℕ):ℝ)*d| ≤ N)
    (he : R+B=A) : N ≤ 65536*t*R := by
  have hN' : (100:ℝ) ≤ N := by exact_mod_cast hN
  have htc : 0 ≤ (10000:ℝ)*t := by positivity
  have hA := (mul_le_mul_of_nonneg_left
    (neg_le_abs ((A:ℝ) - ((N/2:ℕ):ℝ)*d)) htc).trans ha
  have hB := (mul_le_mul_of_nonneg_left
    (le_abs_self ((B:ℝ) - ((9*N/20:ℕ):ℝ)*d)) htc).trans hb
  have hi : (N:ℝ) + 25*((9*N/20:ℕ):ℝ) ≤ 25*((N/2:ℕ):ℝ) := by
    exact_mod_cast (show N+25*(9*N/20) ≤ 25*(N/2) from by omega)
  have hm := mul_le_mul_of_nonneg_right hi (show 0 ≤ 50*(t:ℝ)*d by linarith)
  have hn := le_mul_of_one_le_right (Nat.cast_nonneg N) hd
  have he' : (R:ℝ)+B=A := by exact_mod_cast he
  have hh : (N:ℝ) ≤ 65536*t*R := by
    rw [← he'] at hA
    linarith only [hA,hB,hm,hn,hN',show 0 ≤ (t:ℝ)*R by positivity]
  exact_mod_cast hh

end A377Sieve

namespace A377Sieve
open Finset

lemma count_rough {N t : ℕ} (ht : 64 ≤ t) (hl : 100*t^2 ≤ Nat.log 2 N) :
    N ≤ 65536*t*(Rset N (2^(t+4))).card := by
  let m := 2*t+10
  let s := pr m
  obtain ⟨hsq,hv,hb⟩ := num_bounds ht hl
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  obtain ⟨hd0,_,hw,hwd⟩ := sieve_products hp
  have hd : 1 ≤ (50*(t:ℝ))*dens s := by
    have hh : (16:ℝ)*m + 2 ≤ 50 * (t:ℝ) := by
      exact_mod_cast (show 16*m+2 ≤ 50*t by dsimp [m]; omega)
    exact (dens_lower m (by dsimp [m]; omega)).trans (mul_le_mul_of_nonneg_right hh hd0)
  have he : 4 * 2^(t+4) * 2^(t+4) = (2:ℕ)^m := by
    change 2^2 * 2^(t+4) * 2^(t+4) = (2:ℕ)^m
    rw [← pow_add, ← pow_add, show 2+(t+4)+(t+4) = m by dsimp [m]; omega]
  have ht' : 1 ≤ t := by omega
  have er (x : ℕ) (hx : x ≤ N) :
      10000*(t:ℝ)* |(raw x s:ℝ) - x * dens s| ≤ N := by
    refine error_shrink t (2^t) ((1+2*(s.card:ℝ))^t) N x (dens s) (ampl s) _
      (by exact_mod_cast ht') (by exact_mod_cast hv) ?_ (Nat.cast_nonneg _)
      (by exact_mod_cast hx) hd (le_trans zero_le_one hw)
      hwd (sieve_error hp x t)
    exact_mod_cast (show 2^t*(1+2*s.card)^t ≤ N from hb)
  have hn : 100 ≤ N := by
    have hlt' : t ≤ t^3 := by
      simpa using Nat.pow_le_pow_right ht' (show 1 ≤ 3 by decide)
    have hlt : 100000000*t ≤ 2^t := (Nat.mul_le_mul_left _ hlt').trans hv
    have h2 : 2^t ≤ (2^t:ℕ)^2 := by
      simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ)^t by positivity) (show 1 ≤ 2 by decide)
    omega
  exact count_interval (dens s) ht' hn hd (er (N/2) (by omega))
    (er (9*N/20) (by omega)) (rough_eq he)

lemma both {n₀ : ℕ} (hh : ∀ x ≥ n₀,
    x ≤ 16 * (Nat.log 2 x + 1) * #{p ∈ Ioc (x/9) (x/2) | Nat.Prime p}) :
    OMA.R_oeis_a377027_R1_H1_R1_H2_R1.H1 := by
  refine ⟨65536, by decide, ?_⟩
  intro T
  obtain ⟨N₀,h⟩ := choose_t T n₀
  refine ⟨N₀, ?_⟩
  intro N hN
  obtain ⟨t, ht, hT, hl, hu, hn⟩ := h N hN
  obtain ⟨hb, hc, _⟩ := num_bounds ht hl
  have ht' : 1 ≤ t := by omega
  have hq : 10 ≤ (2:ℕ)^(t+4) :=
    le_trans (show 10 ≤ (2:ℕ)^4 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have hqt : 2*65536*t*T ≤ (2^(t+4))^2 := by
    calc
      2*65536*t*T ≤ 2*65536*t*t := Nat.mul_le_mul_left _ hT
      _ ≤ 100000000*t^3 := by
        have h3 : t^2 ≤ t^3 := Nat.pow_le_pow_right ht' (by decide)
        nlinarith only [h3, Nat.zero_le (t^2)]
      _ ≤ 2^t := hc
      _ ≤ 2^(t+4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ)^(t+4) by positivity) (show 1 ≤ 2 by decide)
  refine ⟨2^(t+4), t, hqt,hq,ht', by omega, ?_⟩
  change N ≤ 65536*t*min (Pset N (2^(t+4))).card (Rset N (2^(t+4))).card
  rcases le_total (Pset N (2^(t+4))).card (Rset N (2^(t+4))).card with hpr|hrp
  · rw [min_eq_left hpr]
    exact largePF hh ht hu hb hn
  · rw [min_eq_right hrp]
    exact count_rough ht hl

end A377Sieve

theorem OMA.solution : OMA.R_oeis_a377027_R1_H1_R1_H2_R1.H1 := by
  obtain ⟨n₀,hh⟩ := OMA.S101A377027.main
  exact A377Sieve.both hh
