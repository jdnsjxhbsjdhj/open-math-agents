import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H1.R1.H2`.

For every prime `p = 2 * M + 1 >= 100000` with `p % 3 = 1` (so `M >= 50000`), we combine:
1. `S_eq_odd_floor_rows` from the parent reduction, giving `S(p) = Head(p) + Tail(p)` at cutoff
   `L = Nat.sqrt (p / 10)`;
2. an elementary floor-inversion upper bound `Head(p) - p <= (1 / 4) * p * log p - (3 / 8) * p`;
3. the exact discrete Fourier cotangent identity and Euler beta-integral cotangent-to-tangent
   reciprocity `S(2 * M + 1) = C0(M) + A(M) + B_small(M) + B_tail(M)`, splitting the dual tangent
   sum at `K = 15` (odd moduli `k <= 29` versus `31 <= k < p`).

Three load-bearing hypotheses remain:
* `H1`: analytic lower bound `(14 / (3 * pi^2)) * p * log p <= C0(M) + A(M)` for all `M >= 50000`;
* `H2`: small-modulus dual tangent lower bound `-(3 / 2) * p <= B_small(M)` (`1 <= K < 15`)
  for primes `p = 2 * M + 1` with `M >= 50000` and `p % 3 = 1`;
* `H3`: large-modulus dual tangent tail lower bound (`15 <= K < M`) for primes `p = 2 * M + 1`
  with `M >= 50000` and `p % 3 = 1`.
-/

open Finset MeasureTheory Filter Topology
open scoped Interval

namespace OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1

/-- Analytic lower bound on the main cotangent term plus positive reciprocity integral sum
for all `M >= 50000`. -/
def H1 : Prop :=
  ∀ M : ℕ, 50000 ≤ M →
    (14 / (3 * Real.pi ^ 2)) * ((2 * M + 1 : ℕ) : ℝ) * Real.log ((2 * M + 1 : ℕ) : ℝ) ≤
      (2 / ((2 * M + 1 : ℕ) : ℝ)) *
        Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        (∑ s ∈ range M,
          Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)))) +
      (4 / Real.pi) *
        ∑ K ∈ Ico 1 M,
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
          ∫ x in (0 : ℝ)..1,
            (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) /
              ((1 - (x ^ 2) ^ (2 * M + 1)) * (1 - (x ^ 2) ^ (2 * K + 1)))

/-- Small-modulus dual tangent lower bound (`1 <= K < 15`) for primes `p = 2 * M + 1`
with `M >= 50000` and `p % 3 = 1`. -/
def H2 : Prop :=
  ∀ M : ℕ, (2 * M + 1).Prime → 50000 ≤ M → (2 * M + 1) % 3 = 1 →
    -(3 / 2 : ℝ) * ((2 * M + 1 : ℕ) : ℝ) ≤
      2 *
        ∑ K ∈ Ico 1 15,
          (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) /
            ((2 * K + 1 : ℕ) : ℝ)) *
          ∑ j ∈ range K,
            Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) /
              ((2 * K + 1 : ℕ) : ℝ))

/-- Large-modulus dual tangent tail lower bound (`15 <= K < M`) for primes `p = 2 * M + 1`
with `M >= 50000` and `p % 3 = 1`. -/
def H3 : Prop :=
  ∀ M : ℕ, (2 * M + 1).Prime → 50000 ≤ M → (2 * M + 1) % 3 = 1 →
    ((1 / 4 : ℝ) - 14 / (3 * Real.pi ^ 2)) * ((2 * M + 1 : ℕ) : ℝ) *
        Real.log ((2 * M + 1 : ℕ) : ℝ) +
      (9 / 8 : ℝ) * ((2 * M + 1 : ℕ) : ℝ) ≤
      2 *
        ∑ K ∈ Ico 15 M,
          (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) /
            ((2 * K + 1 : ℕ) : ℝ)) *
          ∑ j ∈ range K,
            Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) /
              ((2 * K + 1 : ℕ) : ℝ))

section HeadUpperBound

private lemma neg_one_pow_eq (n : ℕ) :
    (-1 : ℤ) ^ n = 1 + 2 * ∑ m ∈ Ico 1 (n + 1), (-1 : ℤ) ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), pow_succ]
    linear_combination ih

private lemma card_filter_le_mul (p a m : ℕ) (hp : 0 < p) (ha : 0 < a) (hm1 : 1 ≤ m) (hma : m < a) :
    (((Ico 1 p).filter (fun j => m * p ≤ a * j)).card : ℤ) =
      ((p : ℤ) - 1) - ((m * p - 1) / a : ℕ) := by
  have hmp : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt : (m * p - 1) / a < p := by
    rw [Nat.div_lt_iff_lt_mul ha]
    have h1 : m * p ≤ (a - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (a - 1) * p + p = p * a := by
      cases a with
      | zero => omega
      | succ a => simp only [Nat.add_sub_cancel]; ring
    omega
  have hf : (Ico 1 p).filter (fun j => m * p ≤ a * j) = Ico ((m * p - 1) / a + 1) p := by
    ext j
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      refine ⟨?_, h2⟩
      have hdiv : (m * p - 1) / a < j := by
        rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a]
        omega
      omega
    · rintro ⟨h1, h2⟩
      have hdiv : (m * p - 1) / a < j := by omega
      rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a] at hdiv
      exact ⟨⟨le_trans (Nat.le_add_left 1 _) h1, h2⟩, by omega⟩
  rw [hf, Nat.card_Ico]
  push_cast [Nat.cast_sub (show (m * p - 1) / a + 1 ≤ p by omega)]
  ring

private lemma floor_row_inversion (p a : ℕ) (hp : 0 < p) (ha : 0 < a) :
    ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      ((p : ℤ) - 1) * (-1) ^ (a - 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
  have step : ∀ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      1 + 2 * ∑ m ∈ Ico 1 a, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) := by
    intro j hj
    simp only [mem_Ico] at hj
    have hlt : a * j / p < a := by
      rw [Nat.div_lt_iff_lt_mul hp]
      exact Nat.mul_lt_mul_of_pos_left hj.2 ha
    have hs : (Ico 1 a).filter (fun m => m * p ≤ a * j) = Ico 1 (a * j / p + 1) := by
      ext m
      simp only [mem_filter, mem_Ico]
      have hle : m ≤ a * j / p ↔ m * p ≤ a * j := Nat.le_div_iff_mul_le hp
      omega
    rw [neg_one_pow_eq, ← Finset.sum_filter, hs]
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have step2 : ∀ m ∈ Ico 1 a,
      ∑ j ∈ Ico 1 p, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) =
        (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) := by
    intro m hm
    simp only [mem_Ico] at hm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_le_mul p a m hp ha hm.1 hm.2]
    ring
  rw [Finset.sum_congr rfl step2]
  have h1 := neg_one_pow_eq (a - 1)
  rw [Nat.sub_add_cancel ha] at h1
  rw [h1]
  have e3 : ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) =
      ((p : ℤ) - 1) * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m -
        ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [e3, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ p by omega)]
  push_cast
  ring

private lemma floor_gap_lower (p a t : ℕ) (hp : 0 < p) (ha : 0 < a) :
    (p : ℚ) / a - 1 ≤
      (((((t + 2) * p - 1) / a : ℕ) : ℚ) - ((((t + 1) * p - 1) / a : ℕ) : ℚ)) := by
  let x := (t + 1) * p - 1
  have hnext : (t + 2) * p - 1 = x + p := by
    dsimp [x]
    have h : (t + 2) * p = (t + 1) * p + p := by ring
    have hh : 0 < (t + 1) * p := by positivity
    omega
  rw [hnext]
  have hfirst : a * (x / a) ≤ x := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self x a
  have hlast : x + p < a * ((x + p) / a) + a := by
    have h := Nat.div_add_mod (x + p) a
    have h' := Nat.mod_lt (x + p) ha
    omega
  have hF : (a : ℚ) * ((x / a : ℕ) : ℚ) ≤ (x : ℚ) := by exact_mod_cast hfirst
  have hL : (x : ℚ) + p < (a : ℚ) * (((x + p) / a : ℕ) : ℚ) + a := by exact_mod_cast hlast
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  rw [div_sub_one (ne_of_gt ha'), div_le_iff₀ ha']
  nlinarith

private lemma pair_bound_lower (p a k : ℕ) (hp : 0 < p) (ha : 0 < a) :
    (k : ℚ) * ((p : ℚ) / a - 1) ≤
      ((∑ m ∈ Ico 1 (2 * k + 1), (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) : ℤ) : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      show (-1 : ℤ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
      show (-1 : ℤ) ^ (2 * (k + 1)) = 1 by rw [pow_mul]; norm_num]
    simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, neg_one_mul, one_mul, Nat.cast_succ]
    have h := floor_gap_lower p a (2 * k) hp ha
    rw [show 2 * k + 2 = 2 * (k + 1) by omega] at h
    linarith only [ih, h]

private lemma odd_row_upper (p i : ℕ) (hp : 0 < p) :
    ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p) : ℤ) : ℝ) ≤
      (p : ℝ) * (1 / (2 * (i : ℝ) + 1)) + (2 * (i : ℝ) + 1) := by
  have hQ : ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p) : ℤ) : ℚ) ≤
      (p : ℚ) * (1 / (2 * (i : ℚ) + 1)) + (2 * (i : ℚ) + 1) := by
    have h := floor_row_inversion p (2 * i + 1) hp (by omega)
    rw [show 2 * i + 1 - 1 = 2 * i by omega, pow_mul] at h
    norm_num at h
    rw [h]
    push_cast
    have hb := pair_bound_lower p (2 * i + 1) i hp (by omega)
    push_cast at hb
    have hdiv : ((p : ℚ) / (2 * (i : ℚ) + 1)) * (2 * (i : ℚ) + 1) = p :=
      div_mul_cancel₀ _ (by positivity)
    have hmul : (p : ℚ) * (1 / (2 * (i : ℚ) + 1)) = (p : ℚ) / (2 * (i : ℚ) + 1) := by ring
    rw [hmul]
    nlinarith
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  simpa using hR

private lemma odd_squares_real (L : ℕ) :
    ∑ i ∈ range L, (2 * (i : ℝ) + 1) = (L : ℝ) ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma odd_harmonic_upper (L : ℕ) (hL : 3 ≤ L) :
    ∑ i ∈ range L, (1 : ℝ) / (2 * (i : ℝ) + 1) ≤
      (23 / 15 : ℝ) + (1 / 2 : ℝ) * (Real.log (2 * (L : ℝ) - 1) - Real.log 5) := by
  induction L, hL using Nat.le_induction with
  | base =>
    norm_num [sum_range_succ]
  | succ L hL ih =>
    rw [sum_range_succ]
    have hpos1 : (0 : ℝ) < 2 * (L : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hpos2 : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
    have hlog : Real.log ((2 * (L : ℝ) - 1) / (2 * (L : ℝ) + 1)) ≤
        (2 * (L : ℝ) - 1) / (2 * (L : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
    rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)] at hlog
    have hsub : (2 * (L : ℝ) - 1) / (2 * (L : ℝ) + 1) - 1 = -2 * (1 / (2 * (L : ℝ) + 1)) := by
      field_simp [ne_of_gt hpos2]
      ring
    rw [hsub] at hlog
    have hstep : 1 / (2 * (L : ℝ) + 1) ≤
        (1 / 2 : ℝ) * (Real.log (2 * ((L + 1 : ℕ) : ℝ) - 1) - Real.log (2 * (L : ℝ) - 1)) := by
      have heq : 2 * ((L + 1 : ℕ) : ℝ) - 1 = 2 * (L : ℝ) + 1 := by push_cast; ring
      rw [heq]
      linarith
    linarith

private lemma log_five_gt : (8 / 5 : ℝ) < Real.log 5 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp1 : Real.exp 1 < 272 / 100 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hpow : (Real.exp (8 / 5)) ^ 5 < (5 : ℝ) ^ 5 := by
    have h1 : (Real.exp (8 / 5)) ^ 5 = (Real.exp 1) ^ 8 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [h1]
    have h2 : (Real.exp 1) ^ 8 < (272 / 100 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    have h3 : (272 / 100 : ℝ) ^ 8 < (5 : ℝ) ^ 5 := by norm_num
    linarith
  by_contra hc
  rw [not_lt] at hc
  have hge : (5 : ℝ) ^ 5 ≤ (Real.exp (8 / 5)) ^ 5 :=
    pow_le_pow_left₀ (by norm_num) hc 5
  linarith

private lemma head_upper_bound (p : ℕ) (hbig : 100000 ≤ p) :
    ((∑ i ∈ range (Nat.sqrt (p / 10)),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p) : ℤ) : ℝ) - (p : ℝ) ≤
      (1 / 4 : ℝ) * (p : ℝ) * Real.log (p : ℝ) - (3 / 8 : ℝ) * (p : ℝ) := by
  set L := Nat.sqrt (p / 10)
  have hL3 : 3 ≤ L := Nat.le_sqrt.mpr (by omega)
  have hLsq : L * L ≤ p / 10 := Nat.sqrt_le (p / 10)
  have hLsqNat : 10 * (L * L) ≤ p := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hLsqR : (L : ℝ) ^ 2 ≤ (p : ℝ) / 10 := by
    have hcast : (10 : ℝ) * ((L : ℝ) * (L : ℝ)) ≤ (p : ℝ) := by exact_mod_cast hLsqNat
    nlinarith
  have hrows : ((∑ i ∈ range L, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p) : ℤ) : ℝ) ≤
      ∑ i ∈ range L, ((p : ℝ) * (1 / (2 * (i : ℝ) + 1)) + (2 * (i : ℝ) + 1)) := by
    rw [Int.cast_sum]
    exact sum_le_sum fun i _ => odd_row_upper p i (by omega)
  rw [sum_add_distrib, ← mul_sum, odd_squares_real] at hrows
  have hharm := odd_harmonic_upper L hL3
  have h2Lpos : (0 : ℝ) < 2 * (L : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3
    linarith
  have h2Lsq : (2 * (L : ℝ) - 1) ^ 2 ≤ (2 / 5 : ℝ) * (p : ℝ) := by
    have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  have hlog_sq : Real.log ((2 * (L : ℝ) - 1) ^ 2) ≤ Real.log ((2 / 5 : ℝ) * (p : ℝ)) :=
    Real.log_le_log (sq_pos_of_pos h2Lpos) h2Lsq
  rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hpR),
    Real.log_div (by norm_num) (by norm_num)] at hlog_sq
  have hlog2 : Real.log 2 < 7 / 10 := by
    have h := Real.log_two_lt_d9
    linarith
  have hlog5 := log_five_gt
  have hharm_bound : ∑ i ∈ range L, (1 : ℝ) / (2 * (i : ℝ) + 1) ≤
      (1 / 4 : ℝ) * Real.log (p : ℝ) + 21 / 40 := by
    norm_num at hlog_sq
    linarith
  have hmul := mul_le_mul_of_nonneg_left hharm_bound hpR.le
  linarith

end HeadUpperBound

section CotangentReciprocity

private theorem floor_sign_odd {M s j : ℕ} :
    (-1 : ℤ) ^ ((2 * s + 1) * j / (2 * M + 1)) =
      (-1 : ℤ) ^ j * (-1 : ℤ) ^ ((2 * s + 1) * j % (2 * M + 1)) := by
  set p := 2 * M + 1
  set a := 2 * s + 1
  have hodd_p : (-1 : ℤ) ^ p = -1 := Odd.neg_one_pow ⟨M, rfl⟩
  have hodd_a : (-1 : ℤ) ^ a = -1 := Odd.neg_one_pow ⟨s, rfl⟩
  have hprod : (-1 : ℤ) ^ (a * j / p) * (-1 : ℤ) ^ (a * j % p) = (-1 : ℤ) ^ j := calc
    _ = ((-1 : ℤ) ^ p) ^ (a * j / p) * (-1 : ℤ) ^ (a * j % p) := by rw [hodd_p]
    _ = (-1 : ℤ) ^ (p * (a * j / p) + a * j % p) := by rw [← pow_mul, ← pow_add]
    _ = (-1 : ℤ) ^ (a * j) := by rw [Nat.div_add_mod]
    _ = ((-1 : ℤ) ^ a) ^ j := by rw [pow_mul]
    _ = (-1 : ℤ) ^ j := by rw [hodd_a]
  rcases neg_one_pow_eq_or ℤ (a * j % p) with h | h <;> rw [h] at hprod ⊢ <;> linarith

private theorem S_eq_odd_mod_sum {M : ℕ} (hp : (2 * M + 1).Prime) :
    Arxiv.«2501.03234».S (2 * M + 1) =
      ∑ s ∈ range M, ∑ j ∈ Ico 1 (2 * M + 1),
        (-1 : ℤ) ^ j * (-1 : ℤ) ^ ((2 * s + 1) * j % (2 * M + 1)) := by
  have hS := OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1.S_eq_odd_floor_rows
    (2 * M + 1) hp ⟨M, rfl⟩
  rw [show (2 * M + 1) / 2 = M by omega] at hS
  rw [hS]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro j _
  exact floor_sign_odd

private noncomputable def rootOfUnity (p : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))

private theorem rootOfUnity_zero (p : ℕ) : rootOfUnity p 0 = 1 := by
  simp [rootOfUnity]

private theorem rootOfUnity_add (p : ℕ) (m n : ℤ) :
    rootOfUnity p (m + n) = rootOfUnity p m * rootOfUnity p n := by
  unfold rootOfUnity
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private theorem rootOfUnity_pow (p : ℕ) (m : ℤ) (k : ℕ) :
    (rootOfUnity p m) ^ k = rootOfUnity p (m * k) := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private theorem rootOfUnity_mul_p {p : ℕ} (hp : 0 < p) (q : ℤ) :
    rootOfUnity p ((p : ℤ) * q) = 1 := by
  unfold rootOfUnity
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have he : 2 * (Real.pi : ℂ) * Complex.I * (((p : ℤ) * q : ℤ) : ℂ) / (p : ℂ) =
      (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hpC]
  rw [he, Complex.exp_eq_one_iff]
  exact ⟨q, rfl⟩

private theorem rootOfUnity_mod {p : ℕ} (hp : 0 < p) (k a : ℕ) :
    rootOfUnity p ((k : ℤ) * ((a % p : ℕ) : ℤ)) = rootOfUnity p ((k : ℤ) * (a : ℤ)) := by
  have hd : (a : ℤ) = (a % p : ℕ) + (p : ℤ) * (a / p : ℕ) := by
    have h := Nat.mod_add_div a p
    exact_mod_cast h.symm
  have he : (k : ℤ) * (a : ℤ) = (k : ℤ) * ((a % p : ℕ) : ℤ) + (p : ℤ) * ((k : ℤ) * (a / p : ℕ)) := by
    rw [hd]; ring
  rw [he, rootOfUnity_add, rootOfUnity_mul_p hp, mul_one]

private theorem rootOfUnity_eq_one_iff {p : ℕ} (hp : 0 < p) (m : ℤ) :
    rootOfUnity p m = 1 ↔ (p : ℤ) ∣ m := by
  unfold rootOfUnity
  rw [Complex.exp_eq_one_iff]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (m : ℂ) / (p : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc
        2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (p : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ) := by ring
        _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
        _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
    have h2 : (m : ℂ) = ((p : ℤ) * n : ℤ) := by
      push_cast
      exact (div_eq_iff hpC).mp h1 |>.trans (mul_comm _ _)
    exact ⟨n, Int.cast_injective h2⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast; field_simp [hpC]

private theorem orthog_rootOfUnity {p : ℕ} (hp : 0 < p) {u v : ℕ}
    (hu : u < p) (hv : v < p) :
    ∑ k ∈ range p, rootOfUnity p ((k : ℤ) * ((u : ℤ) - (v : ℤ))) =
      if u = v then (p : ℂ) else 0 := by
  by_cases huv : u = v
  · subst huv
    simp [rootOfUnity_zero]
  · rw [if_neg huv]
    set r := rootOfUnity p ((u : ℤ) - (v : ℤ))
    have hterm : ∀ k ∈ range p, rootOfUnity p ((k : ℤ) * ((u : ℤ) - (v : ℤ))) = r ^ k := by
      intro k _
      rw [rootOfUnity_pow, mul_comm]
    rw [sum_congr rfl hterm]
    have hr1 : r ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := (rootOfUnity_eq_one_iff hp _).mp h
      have hne : (u : ℤ) - (v : ℤ) ≠ 0 := by omega
      have hn0 : n ≠ 0 := by intro h0; rw [h0, mul_zero] at hn; exact hne hn
      have habs : (p : ℤ) ≤ |(u : ℤ) - (v : ℤ)| := by
        rw [hn, abs_mul, abs_of_pos (by exact_mod_cast hp)]
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
        nlinarith
      have hlt : |(u : ℤ) - (v : ℤ)| < (p : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      omega
    have hrp : r ^ p = 1 := by
      rw [rootOfUnity_pow, mul_comm]
      exact rootOfUnity_mul_p hp _
    have hmul := geom_sum_mul r p
    rw [hrp, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr1)

private theorem alt_sum_Ico_odd_zero (M : ℕ) :
    ∑ x ∈ Ico 1 (2 * M + 1), (-1 : ℂ) ^ x = 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), ih]
    rw [show 2 * M + 1 + 1 = 2 * (M + 1) by ring, pow_succ, pow_mul, pow_mul]
    norm_num

private theorem dft_sign (M : ℕ) (m : ℤ) :
    ∑ x ∈ Ico 1 (2 * M + 1), (-1 : ℂ) ^ x * rootOfUnity (2 * M + 1) (m * (x : ℤ)) =
      -Complex.I * Complex.tan ((Real.pi : ℂ) * (m : ℂ) / ((2 * M + 1 : ℕ) : ℂ)) := by
  set p := 2 * M + 1
  have hp : 0 < p := by dsimp [p]; omega
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  by_cases hd : (p : ℤ) ∣ m
  · obtain ⟨q, rfl⟩ := hd
    have hterm : ∀ x ∈ Ico 1 p,
        (-1 : ℂ) ^ x * rootOfUnity p ((p : ℤ) * q * (x : ℤ)) = (-1 : ℂ) ^ x := by
      intro x _
      rw [mul_assoc, rootOfUnity_mul_p hp, mul_one]
    rw [sum_congr rfl hterm, alt_sum_Ico_odd_zero M]
    have harg : (Real.pi : ℂ) * (((p : ℤ) * q : ℤ) : ℂ) / (p : ℂ) = (q : ℂ) * Real.pi := by
      push_cast; field_simp [hpC]
    rw [harg, Complex.tan_int_mul_pi, mul_zero]
  · set ζ := rootOfUnity p m
    set z := -ζ
    have hterm : ∀ x ∈ Ico 1 p, (-1 : ℂ) ^ x * rootOfUnity p (m * (x : ℤ)) = z ^ x := by
      intro x _
      rw [← rootOfUnity_pow, ← mul_pow, neg_one_mul]
    rw [sum_congr rfl hterm]
    have hzp : z ^ p = -1 := by
      have hodd : (-1 : ℂ) ^ p = -1 := Odd.neg_one_pow ⟨M, rfl⟩
      calc
        z ^ p = ((-1 : ℂ) * ζ) ^ p := by rw [neg_one_mul]
        _ = (-1 : ℂ) ^ p * ζ ^ p := mul_pow _ _ _
        _ = (-1 : ℂ) * rootOfUnity p ((p : ℤ) * m) := by
          rw [hodd, rootOfUnity_pow, mul_comm m (p : ℤ)]
        _ = -1 := by rw [rootOfUnity_mul_p hp, mul_one]
    have hz1 : z ≠ 1 := by
      intro hz
      have hζneg : ζ = -1 := by
        have : -ζ = 1 := hz
        linear_combination -this
      have hsq : rootOfUnity p (2 * m) = 1 := by
        have : rootOfUnity p (2 * m) = ζ * ζ := by
          rw [show (2 * m : ℤ) = m + m by ring, rootOfUnity_add]
        rw [this, hζneg]; norm_num
      obtain ⟨q, hq⟩ := (rootOfUnity_eq_one_iff hp (2 * m)).mp hsq
      have hq2 : (2 : ℤ) ∣ q := by
        have : (2 : ℤ) ∣ (p : ℤ) * q := ⟨m, hq.symm⟩
        have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
          refine ⟨-(M : ℤ), 1, ?_⟩
          dsimp [p]; ring
        exact hcop.dvd_of_dvd_mul_left this
      obtain ⟨r, rfl⟩ := hq2
      apply hd
      exact ⟨r, by linarith⟩
    have hgeom : (∑ x ∈ Ico 1 p, z ^ x) * (1 + ζ) = 1 - ζ := by
      have hg := geom_sum_mul z p
      rw [hzp, ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hp, pow_zero] at hg
      have h1 : (∑ x ∈ Ico 1 p, z ^ x) * (z - 1) = -1 - z := by linear_combination hg
      have hzdef : z = -ζ := rfl
      rw [hzdef] at h1
      linear_combination -h1
    set θ : ℂ := (Real.pi : ℂ) * (m : ℂ) / (p : ℂ)
    have hζexp : ζ = Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) := by
      unfold ζ rootOfUnity
      rw [← Complex.exp_add]
      congr 1; dsimp [θ]; ring
    have hinv : Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hplus : 1 + ζ = 2 * Complex.exp (θ * Complex.I) * Complex.cos θ := by
      rw [hζexp, Complex.cos]
      have : Complex.exp (-(θ * Complex.I)) = Complex.exp (-θ * Complex.I) := by
        congr 1; ring
      rw [← this]
      linear_combination -hinv
    have hminus : 1 - ζ = -2 * Complex.I * Complex.exp (θ * Complex.I) * Complex.sin θ := by
      rw [hζexp, Complex.sin]
      have : Complex.exp (-(θ * Complex.I)) = Complex.exp (-θ * Complex.I) := by
        congr 1; ring
      rw [← this]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        1 - Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I)
            = -(Complex.I * Complex.I) *
                (Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I) -
                  Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I)) := by
              rw [hI2, hinv]; ring
        _ = -2 * Complex.I * Complex.exp (θ * Complex.I) *
              ((Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) * Complex.I / 2) := by
              ring
    have hplus_ne : 1 + ζ ≠ 0 := by
      intro h0
      apply hz1
      have : z = -ζ := rfl
      linear_combination -h0 + this
    have hcos_ne : Complex.cos θ ≠ 0 := by
      intro hc
      rw [hc, mul_zero] at hplus
      exact hplus_ne hplus
    rw [Complex.tan_eq_sin_div_cos]
    apply mul_right_cancel₀ hplus_ne
    rw [hgeom, hplus, hminus]
    field_simp [hcos_ne]

private theorem row_eq_tan_sum {M a : ℕ} (hp : (2 * M + 1).Prime) (ha : a ∈ Ico 1 (2 * M + 1)) :
    ((∑ j ∈ Ico 1 (2 * M + 1), (-1 : ℤ) ^ j * (-1 : ℤ) ^ (a * j % (2 * M + 1)) : ℤ) : ℂ) =
      (1 / ((2 * M + 1 : ℕ) : ℂ)) *
        ∑ k ∈ Ico 1 (2 * M + 1),
          Complex.tan ((Real.pi : ℂ) * (k : ℂ) / ((2 * M + 1 : ℕ) : ℂ)) *
            Complex.tan ((Real.pi : ℂ) * ((a * k : ℕ) : ℂ) / ((2 * M + 1 : ℕ) : ℂ)) := by
  set p := 2 * M + 1
  have hp0 : 0 < p := hp.pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp0)
  obtain ⟨ha1, hap⟩ := mem_Ico.mp ha
  have hmul_p : (p : ℂ) * ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ j * (-1 : ℤ) ^ (a * j % p) : ℤ) : ℂ) =
      ∑ k ∈ Ico 1 p,
        Complex.tan ((Real.pi : ℂ) * (k : ℂ) / (p : ℂ)) *
          Complex.tan ((Real.pi : ℂ) * ((a * k : ℕ) : ℂ) / (p : ℂ)) := by
    have h1 : (p : ℂ) * ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ j * (-1 : ℤ) ^ (a * j % p) : ℤ) : ℂ) =
        ∑ j ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
          (-1 : ℂ) ^ j * (-1 : ℂ) ^ y * (if a * j % p = y then (p : ℂ) else 0) := by
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      obtain ⟨hj1, hjp⟩ := mem_Ico.mp hj
      have hnd : ¬ p ∣ a * j := by
        intro hd
        rcases hp.dvd_mul.mp hd with hd | hd
        · exact absurd (Nat.le_of_dvd ha1 hd) (by omega)
        · exact absurd (Nat.le_of_dvd hj1 hd) (by omega)
      have hmem : a * j % p ∈ Ico 1 p :=
        mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)), Nat.mod_lt _ hp0⟩
      rw [sum_eq_single (a * j % p)]
      · simp; ring
      · intro y _ hy; simp [Ne.symm hy]
      · intro hnot; exact (hnot hmem).elim
    have h2 : ∑ j ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
          (-1 : ℂ) ^ j * (-1 : ℂ) ^ y * (if a * j % p = y then (p : ℂ) else 0) =
        ∑ k ∈ range p,
          (∑ j ∈ Ico 1 p, (-1 : ℂ) ^ j * rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ))) *
          (∑ y ∈ Ico 1 p, (-1 : ℂ) ^ y * rootOfUnity p ((-(k : ℤ)) * (y : ℤ))) := by
      have hsub : ∀ j ∈ Ico 1 p, ∀ y ∈ Ico 1 p,
          (-1 : ℂ) ^ j * (-1 : ℂ) ^ y * (if a * j % p = y then (p : ℂ) else 0) =
          ∑ k ∈ range p,
            ((-1 : ℂ) ^ j * rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ))) *
            ((-1 : ℂ) ^ y * rootOfUnity p ((-(k : ℤ)) * (y : ℤ))) := by
        intro j _ y hy
        rw [← orthog_rootOfUnity hp0 (Nat.mod_lt _ hp0) (mem_Ico.mp hy).2, mul_sum]
        apply sum_congr rfl
        intro k _
        have hre : rootOfUnity p ((k : ℤ) * (((a * j % p : ℕ) : ℤ) - (y : ℤ))) =
            rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ)) *
              rootOfUnity p ((-(k : ℤ)) * (y : ℤ)) := by
          rw [mul_sub, sub_eq_add_neg, rootOfUnity_add, rootOfUnity_mod hp0 k (a * j)]
          congr 1 <;> [ (congr 1; push_cast; ring); (congr 1; ring) ]
        rw [hre]; ring
      calc
        _ = ∑ j ∈ Ico 1 p, ∑ y ∈ Ico 1 p, ∑ k ∈ range p,
              ((-1 : ℂ) ^ j * rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ))) *
              ((-1 : ℂ) ^ y * rootOfUnity p ((-(k : ℤ)) * (y : ℤ))) :=
          sum_congr rfl fun j hj => sum_congr rfl fun y hy => hsub j hj y hy
        _ = ∑ j ∈ Ico 1 p, ∑ k ∈ range p, ∑ y ∈ Ico 1 p,
              ((-1 : ℂ) ^ j * rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ))) *
              ((-1 : ℂ) ^ y * rootOfUnity p ((-(k : ℤ)) * (y : ℤ))) :=
          sum_congr rfl fun _ _ => sum_comm
        _ = ∑ k ∈ range p, ∑ j ∈ Ico 1 p, ∑ y ∈ Ico 1 p,
              ((-1 : ℂ) ^ j * rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ))) *
              ((-1 : ℂ) ^ y * rootOfUnity p ((-(k : ℤ)) * (y : ℤ))) := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro k _
          rw [sum_mul]
          apply sum_congr rfl
          intro j _
          rw [mul_sum]
    rw [h1, h2]
    have h3 : ∀ k ∈ range p,
        (∑ j ∈ Ico 1 p, (-1 : ℂ) ^ j * rootOfUnity p (((k : ℤ) * (a : ℤ)) * (j : ℤ))) *
        (∑ y ∈ Ico 1 p, (-1 : ℂ) ^ y * rootOfUnity p ((-(k : ℤ)) * (y : ℤ))) =
        Complex.tan ((Real.pi : ℂ) * (k : ℂ) / (p : ℂ)) *
          Complex.tan ((Real.pi : ℂ) * ((a * k : ℕ) : ℂ) / (p : ℂ)) := by
      intro k _
      rw [dft_sign M ((k : ℤ) * (a : ℤ)), dft_sign M (-(k : ℤ))]
      have hneg : (Real.pi : ℂ) * ((-(k : ℤ) : ℤ) : ℂ) / (p : ℂ) =
          -((Real.pi : ℂ) * (k : ℂ) / (p : ℂ)) := by push_cast; ring
      have hmul : (Real.pi : ℂ) * (((k : ℤ) * (a : ℤ) : ℤ) : ℂ) / (p : ℂ) =
          (Real.pi : ℂ) * ((a * k : ℕ) : ℂ) / (p : ℂ) := by push_cast; ring
      rw [hneg, hmul, Complex.tan_neg]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(Complex.tan ((Real.pi : ℂ) * (k : ℂ) / (p : ℂ)) *
        Complex.tan ((Real.pi : ℂ) * ((a * k : ℕ) : ℂ) / (p : ℂ))) * hI2
    rw [sum_congr rfl h3, ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hp0]
    simp [Complex.tan_zero]
  rw [← hmul_p]
  field_simp [hpC]

private theorem S_eq_tan_sum {M : ℕ} (hp : (2 * M + 1).Prime) :
    (Arxiv.«2501.03234».S (2 * M + 1) : ℝ) =
      (1 / ((2 * M + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Ico 1 (2 * M + 1),
          Real.tan (Real.pi * (k : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) *
            ∑ s ∈ range M,
              Real.tan (Real.pi * (((2 * s + 1) * k : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) := by
  set p := 2 * M + 1
  apply Complex.ofReal_injective
  rw [S_eq_odd_mod_sum hp]
  push_cast
  have hrows : ∑ s ∈ range M,
      ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ j * (-1 : ℤ) ^ ((2 * s + 1) * j % p) : ℤ) : ℂ) =
      ∑ s ∈ range M, (1 / (p : ℂ)) * ∑ k ∈ Ico 1 p,
        Complex.tan ((Real.pi : ℂ) * (k : ℂ) / (p : ℂ)) *
          Complex.tan ((Real.pi : ℂ) * (((2 * s + 1) * k : ℕ) : ℂ) / (p : ℂ)) := by
    apply sum_congr rfl
    intro s hs
    have hs' := mem_range.mp hs
    exact row_eq_tan_sum hp (mem_Ico.mpr ⟨by omega, by omega⟩)
  have hcast : ∀ s ∈ range M,
      ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ j * (-1 : ℤ) ^ ((2 * s + 1) * j % p) : ℤ) : ℂ) =
        ∑ j ∈ Ico 1 p, (-1 : ℂ) ^ j * (-1 : ℂ) ^ ((2 * s + 1) * j % p) := by
    intro s _; push_cast; rfl
  rw [← sum_congr rfl hcast, hrows, ← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← mul_sum]
  push_cast
  rfl

private theorem real_tan_pi_sub (x : ℝ) : Real.tan (Real.pi - x) = -Real.tan x := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_pi_sub, Real.cos_pi_sub, div_neg,
    ← Real.tan_eq_sin_div_cos]

private theorem real_tan_odd_pi_div_two_sub (s : ℕ) (x : ℝ) :
    Real.tan ((s : ℝ) * Real.pi + Real.pi / 2 - x) = Real.cot x := by
  have he : (s : ℝ) * Real.pi + Real.pi / 2 - x = (Real.pi / 2 - x) + (s : ℝ) * Real.pi := by ring
  rw [he, Real.tan_add_nat_mul_pi, Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot]

private theorem S_eq_cot_sum {M : ℕ} (hp : (2 * M + 1).Prime) :
    (Arxiv.«2501.03234».S (2 * M + 1) : ℝ) =
      (2 / ((2 * M + 1 : ℕ) : ℝ)) *
        ∑ K ∈ range M,
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
            ∑ s ∈ range M,
              Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) /
                (2 * ((2 * M + 1 : ℕ) : ℝ))) := by
  set p := 2 * M + 1
  have hpR : (p : ℝ) ≠ 0 := by dsimp [p]; positivity
  rw [S_eq_tan_sum hp]
  let g (k : ℕ) : ℝ :=
    Real.tan (Real.pi * (k : ℝ) / (p : ℝ)) *
      ∑ s ∈ range M, Real.tan (Real.pi * (((2 * s + 1) * k : ℕ) : ℝ) / (p : ℝ))
  change (1 / (p : ℝ)) * ∑ k ∈ Ico 1 p, g k = _
  have hsplit : ∑ k ∈ Ico 1 p, g k = (∑ k ∈ Ico 1 (M + 1), g k) + ∑ k ∈ Ico (M + 1) p, g k := by
    rw [sum_Ico_consecutive g (by omega : 1 ≤ M + 1) (by dsimp [p]; omega)]
  have hsym : ∀ k ∈ Ico 1 (M + 1), g (p - k) = g k := by
    intro k hk
    have hkp : k ≤ p := by have := (mem_Ico.mp hk).2; dsimp [p]; omega
    dsimp [g]
    have ha1 : Real.pi * ((p - k : ℕ) : ℝ) / (p : ℝ) = Real.pi - Real.pi * (k : ℝ) / (p : ℝ) := by
      rw [Nat.cast_sub hkp]; field_simp [hpR]
    rw [ha1, real_tan_pi_sub]
    have hinner : ∑ s ∈ range M, Real.tan (Real.pi * (((2 * s + 1) * (p - k) : ℕ) : ℝ) / (p : ℝ)) =
        -(∑ s ∈ range M, Real.tan (Real.pi * (((2 * s + 1) * k : ℕ) : ℝ) / (p : ℝ))) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro s _
      have ha2 : Real.pi * (((2 * s + 1) * (p - k) : ℕ) : ℝ) / (p : ℝ) =
          (Real.pi - Real.pi * (((2 * s + 1) * k : ℕ) : ℝ) / (p : ℝ)) + ((2 * s : ℕ) : ℝ) * Real.pi := by
        rw [Nat.cast_mul, Nat.cast_sub hkp]
        push_cast; field_simp [hpR]; ring
      rw [ha2, Real.tan_add_nat_mul_pi, real_tan_pi_sub]
    rw [hinner]; ring
  have hhi : ∑ k ∈ Ico (M + 1) p, g k = ∑ k ∈ Ico 1 (M + 1), g k := by
    have href := Finset.sum_Ico_reflect g 1 (m := M + 1) (n := p) (by dsimp [p]; omega)
    have he1 : p + 1 - (M + 1) = M + 1 := by dsimp [p]; omega
    have he2 : p + 1 - 1 = p := by omega
    rw [he1, he2] at href
    rw [← href]
    exact sum_congr rfl hsym
  have hreindex : ∑ k ∈ Ico 1 (M + 1), g k =
      ∑ K ∈ range M,
        Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) *
          ∑ s ∈ range M,
            Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * (p : ℝ))) := by
    apply Finset.sum_bij (fun k _ => M - k)
    · intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
    · intro k1 hk1 k2 hk2 he; rw [mem_Ico] at hk1 hk2; omega
    · intro K hK
      rw [mem_range] at hK
      exact ⟨M - K, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [mem_Ico] at hk
      set K := M - k
      have hk_eq : (2 * k : ℕ) + (2 * K + 1) = p := by dsimp [K, p]; omega
      have hkR : 2 * (k : ℝ) = (p : ℝ) - ((2 * K + 1 : ℕ) : ℝ) := by
        have : (2 * (k : ℝ)) + ((2 * K + 1 : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast hk_eq
        linarith
      dsimp [g]
      have ht1 : Real.tan (Real.pi * (k : ℝ) / (p : ℝ)) =
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) := by
        have ha : Real.pi * (k : ℝ) / (p : ℝ) =
            Real.pi / 2 - Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ)) := by
          field_simp [hpR]; nlinarith [hkR]
        rw [ha, Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot]
      rw [ht1]
      congr 1
      apply sum_congr rfl
      intro s _
      have ha2 : Real.pi * (((2 * s + 1) * k : ℕ) : ℝ) / (p : ℝ) =
          (s : ℝ) * Real.pi + Real.pi / 2 -
            Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * (p : ℝ)) := by
        push_cast at hkR ⊢
        field_simp [hpR]
        nlinarith [hkR]
      rw [ha2, real_tan_odd_pi_div_two_sub s]
  rw [hsplit, hhi, ← two_mul, hreindex]
  ring

private noncomputable def betaKernel (q a : ℕ) (x : ℝ) : ℝ :=
  (x ^ (a - 1) - x ^ (q - a - 1)) / (1 - x ^ q)

private noncomputable def smoothKernel (q a : ℕ) (x : ℝ) : ℝ :=
  (x ^ (a - 1) * ∑ i ∈ range (q - 2 * a), x ^ i) / (∑ r ∈ range q, x ^ r)

private theorem geom_sum_one_sub (x : ℝ) (n : ℕ) :
    (1 - x) * ∑ i ∈ range n, x ^ i = 1 - x ^ n := by
  have h := geom_sum_mul x n
  linear_combination -h

private theorem betaKernel_eq_smoothKernel {q a : ℕ} (ha : 0 < a) (h2a : 2 * a ≤ q)
    {x : ℝ} (hx : x ≠ 1) :
    betaKernel q a x = smoothKernel q a x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  unfold betaKernel smoothKernel
  have hden : 1 - x ^ q = (1 - x) * ∑ r ∈ range q, x ^ r := (geom_sum_one_sub x q).symm
  have hnum : x ^ (a - 1) - x ^ (q - a - 1) =
      (1 - x) * (x ^ (a - 1) * ∑ i ∈ range (q - 2 * a), x ^ i) := by
    have hpow : x ^ (a - 1) * x ^ (q - 2 * a) = x ^ (q - a - 1) := by
      rw [← pow_add]; congr 1; omega
    calc
      x ^ (a - 1) - x ^ (q - a - 1)
          = x ^ (a - 1) * (1 - x ^ (q - 2 * a)) := by rw [mul_sub, mul_one, hpow]
      _ = x ^ (a - 1) * ((1 - x) * ∑ i ∈ range (q - 2 * a), x ^ i) := by
            rw [geom_sum_one_sub]
      _ = (1 - x) * (x ^ (a - 1) * ∑ i ∈ range (q - 2 * a), x ^ i) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ h1x]

private theorem smoothKernel_continuousOn {q a : ℕ} (hq : 0 < q) :
    ContinuousOn (smoothKernel q a) (Set.Icc 0 1) := by
  unfold smoothKernel
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro x hx
    have hge : (1 : ℝ) ≤ ∑ r ∈ range q, x ^ r := by
      have h0 : 0 ∈ range q := mem_range.mpr hq
      have hnn : ∀ r ∈ range q, (0 : ℝ) ≤ x ^ r := fun r _ => pow_nonneg hx.1 r
      have hle := single_le_sum hnn h0
      simpa using hle
    linarith

private theorem betaKernel_intervalIntegrable_le {q a : ℕ} (ha : 0 < a) (h2a : 2 * a ≤ q) :
    IntervalIntegrable (betaKernel q a) volume 0 1 := by
  have hq : 0 < q := by omega
  have hint : IntervalIntegrable (smoothKernel q a) volume 0 1 :=
    (smoothKernel_continuousOn (a := a) hq).intervalIntegrable_of_Icc (by norm_num)
  apply hint.congr_ae
  have hne : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae hne] with x hx
  exact (betaKernel_eq_smoothKernel ha h2a hx).symm

private theorem betaKernel_symm {q a : ℕ} (ha : a ≤ q) (x : ℝ) :
    betaKernel q (q - a) x = -betaKernel q a x := by
  unfold betaKernel
  have hsub : q - (q - a) - 1 = a - 1 := by omega
  rw [hsub]
  ring

private theorem betaKernel_intervalIntegrable {q a : ℕ} (ha : 0 < a) (haq : a < q) :
    IntervalIntegrable (betaKernel q a) volume 0 1 := by
  by_cases h2a : 2 * a ≤ q
  · exact betaKernel_intervalIntegrable_le ha h2a
  · have h2a' : 2 * (q - a) ≤ q := by omega
    have hneg := (betaKernel_intervalIntegrable_le (q := q) (a := q - a) (by omega) h2a').neg
    refine hneg.congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [Pi.neg_apply, betaKernel_symm haq.le x, neg_neg]

private theorem complex_div_mem_integerComplement {q a : ℕ} (ha : 0 < a) (haq : a < q) :
    ((a : ℂ) / (q : ℂ)) ∈ Complex.integerComplement := by
  intro h
  rcases h with ⟨k, hk⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hk' : ((k : ℝ) : ℂ) = (((a : ℝ) / (q : ℝ) : ℝ) : ℂ) := by push_cast; exact hk
  have hre : (k : ℝ) = (a : ℝ) / (q : ℝ) := Complex.ofReal_injective hk'
  have h1 : (k : ℝ) * (q : ℝ) = (a : ℝ) := by
    have := (eq_div_iff (ne_of_gt hqR)).mp hre
    linarith
  have h2 : k * (q : ℤ) = (a : ℤ) := by exact_mod_cast h1
  have hkpos : 0 < k := by
    by_contra hc
    have hle : k ≤ 0 := by omega
    have : k * (q : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by omega)
    omega
  have hkge : (q : ℤ) ≤ k * (q : ℤ) := by nlinarith
  omega

private theorem prefix_sum_shift (x : ℂ) (N : ℕ) :
    ∑ n ∈ range (N + 1), (1 / (x + (n : ℂ)) + 1 / (x - ((n : ℂ) + 1))) =
      1 / x + (∑ j ∈ range N, (1 / (x - ((j : ℂ) + 1)) + 1 / (x + ((j : ℂ) + 1)))) +
        1 / (x - ((N : ℂ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    push_cast
    ring

private theorem tendsto_inv_sub_nat (x : ℂ) :
    Tendsto (fun N : ℕ => (1 : ℂ) / (x - ((N : ℂ) + 1))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (‖x‖ + 1 / ε)
  refine ⟨M, fun N hN => ?_⟩
  rw [dist_zero_right, one_div, norm_inv]
  have hNR : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnorm : 1 / ε < ‖x - ((N : ℂ) + 1)‖ := by
    have htri : ‖((N : ℂ) + 1)‖ - ‖x‖ ≤ ‖x - ((N : ℂ) + 1)‖ := by
      have := norm_sub_norm_le ((N : ℂ) + 1) x
      rwa [norm_sub_rev] at this
    have hNnorm : ‖((N : ℂ) + 1)‖ = (N : ℝ) + 1 := by
      rw [show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hpos : 0 < ‖x - ((N : ℂ) + 1)‖ := lt_trans (by positivity) hnorm
  rw [inv_lt_comm₀ hpos hε]
  simpa [one_div] using hnorm

private theorem euler_cot_integral_le {q a : ℕ} (ha : 0 < a) (h2a : 2 * a ≤ q) :
    ∫ x in (0 : ℝ)..1, betaKernel q a x =
      (Real.pi / (q : ℝ)) * Real.cot (Real.pi * (a : ℝ) / (q : ℝ)) := by
  have hq : 0 < q := by omega
  have haq : a < q := by omega
  let F : ℕ → ℝ → ℝ := fun n x => x ^ (n * q + a - 1) - x ^ (n * q + q - a - 1)
  have hgeom_pt : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun n => F n x) (betaKernel q a x) := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    have hxq : 0 ≤ x ^ q := pow_nonneg hx0 q
    have hxq1 : x ^ q < 1 := pow_lt_one₀ hx0 hx.2 (Nat.ne_of_gt hq)
    have hgs := hasSum_geometric_of_lt_one hxq hxq1
    have hmul := hgs.mul_left (x ^ (a - 1) - x ^ (q - a - 1))
    have hfun : (fun n => F n x) = fun n => (x ^ (a - 1) - x ^ (q - a - 1)) * (x ^ q) ^ n := by
      ext n
      dsimp [F]
      rw [sub_mul, ← pow_mul, ← pow_add, ← pow_add]
      have hqn : q * n = n * q := Nat.mul_comm q n
      have e1 : a - 1 + q * n = n * q + a - 1 := by omega
      have e2 : q - a - 1 + q * n = n * q + q - a - 1 := by omega
      rw [e1, e2]
    have hlim : betaKernel q a x = (x ^ (a - 1) - x ^ (q - a - 1)) * (1 - x ^ q)⁻¹ := by
      unfold betaKernel; ring
    rwa [hfun, hlim]
  have hF_nn : ∀ n, ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ F n x := by
    intro n x hx
    dsimp [F]
    have hle : n * q + a - 1 ≤ n * q + q - a - 1 := by omega
    exact sub_nonneg.mpr (pow_le_pow_of_le_one hx.1.le hx.2.le hle)
  have hIoo_ae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → x ∈ Set.Ioo (0 : ℝ) 1 := by
    have hne : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx hmem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
  have hhasSum : HasSum (fun n => ∫ x in (0 : ℝ)..1, F n x)
      (∫ x in (0 : ℝ)..1, betaKernel q a x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (bound := F)
    · intro n
      exact (Continuous.sub (continuous_pow _) (continuous_pow _)).aestronglyMeasurable
    · intro n
      filter_upwards [hIoo_ae] with x hx hmem
      have hnn := hF_nn n x (hx hmem)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    · filter_upwards [hIoo_ae] with x hx hmem
      exact (hgeom_pt x (hx hmem)).summable
    · apply (betaKernel_intervalIntegrable_le ha h2a).congr_ae
      filter_upwards [ae_restrict_of_ae hIoo_ae, ae_restrict_mem measurableSet_uIoc] with x hx hmem
      exact ((hgeom_pt x (hx hmem)).tsum_eq).symm
    · filter_upwards [hIoo_ae] with x hx hmem
      exact hgeom_pt x (hx hmem)
  have hint_F : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, F n x =
      1 / ((n * q + a : ℕ) : ℝ) - 1 / ((n * q + q - a : ℕ) : ℝ) := by
    intro n
    dsimp [F]
    rw [intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable 0 1)
      ((continuous_pow _).intervalIntegrable 0 1), integral_pow, integral_pow]
    have h1 : n * q + a - 1 + 1 = n * q + a := by omega
    have h2 : n * q + q - a - 1 + 1 = n * q + q - a := by omega
    have h1R : ((n * q + a - 1 : ℕ) : ℝ) + 1 = ((n * q + a : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : ((n * q + q - a - 1 : ℕ) : ℝ) + 1 = ((n * q + q - a : ℕ) : ℝ) := by exact_mod_cast h2
    rw [h1, h2, h1R, h2R]
    simp [one_pow, zero_pow (show n * q + a ≠ 0 by omega),
      zero_pow (show n * q + q - a ≠ 0 by omega)]
  have htend_real : Tendsto (fun N : ℕ =>
      ∑ n ∈ range (N + 1), (1 / ((n * q + a : ℕ) : ℝ) - 1 / ((n * q + q - a : ℕ) : ℝ)))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, betaKernel q a x)) := by
    have h1 := hhasSum.tendsto_sum_nat
    simp_rw [hint_F] at h1
    exact h1.comp (tendsto_add_atTop_nat 1)
  have htend_C1 : Tendsto (fun N : ℕ =>
      ∑ n ∈ range (N + 1),
        ((1 / ((n * q + a : ℕ) : ℝ) - 1 / ((n * q + q - a : ℕ) : ℝ) : ℝ) : ℂ))
      atTop (𝓝 ((∫ x in (0 : ℝ)..1, betaKernel q a x : ℝ) : ℂ)) := by
    have hcomp := (Complex.continuous_ofReal.tendsto _).comp htend_real
    simpa [Function.comp_def, Complex.ofReal_sum] using hcomp
  set x₀ : ℂ := (a : ℂ) / (q : ℂ)
  have hx₀ : x₀ ∈ Complex.integerComplement := complex_div_mem_integerComplement ha haq
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have htermC : ∀ n : ℕ,
      ((1 / ((n * q + a : ℕ) : ℝ) - 1 / ((n * q + q - a : ℕ) : ℝ) : ℝ) : ℂ) =
      (1 / (q : ℂ)) * (1 / (x₀ + (n : ℂ)) + 1 / (x₀ - ((n : ℂ) + 1))) := by
    intro n
    have hsub : ((n * q + q - a : ℕ) : ℂ) = (n : ℂ) * (q : ℂ) + (q : ℂ) - (a : ℂ) := by
      have hle : a ≤ n * q + q := by omega
      rw [Nat.cast_sub hle]; push_cast; ring
    have hadd : ((n * q + a : ℕ) : ℂ) = (n : ℂ) * (q : ℂ) + (a : ℂ) := by push_cast; ring
    have hd1 : (n : ℂ) * (q : ℂ) + (a : ℂ) ≠ 0 := by
      rw [← hadd]; exact Nat.cast_ne_zero.mpr (by omega)
    have hd2 : (n : ℂ) * (q : ℂ) + (q : ℂ) - (a : ℂ) ≠ 0 := by
      rw [← hsub]; exact Nat.cast_ne_zero.mpr (by omega)
    have hpos : x₀ + (n : ℂ) = ((n : ℂ) * (q : ℂ) + (a : ℂ)) / (q : ℂ) := by
      dsimp [x₀]; field_simp [hqC]; ring
    have hneg : x₀ - ((n : ℂ) + 1) = -(((n : ℂ) * (q : ℂ) + (q : ℂ) - (a : ℂ)) / (q : ℂ)) := by
      dsimp [x₀]; field_simp [hqC]; ring
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [hadd, hsub, hpos, hneg]
    field_simp [hqC, hd1, hd2]
    ring
  have htend_C2 : Tendsto (fun N : ℕ =>
      ∑ n ∈ range (N + 1),
        ((1 / ((n * q + a : ℕ) : ℝ) - 1 / ((n * q + q - a : ℕ) : ℝ) : ℝ) : ℂ))
      atTop (𝓝 ((1 / (q : ℂ)) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x₀)))) := by
    simp_rw [htermC, ← mul_sum, prefix_sum_shift]
    have hcot := tendsto_logDeriv_euler_cot_sub hx₀
    have htail := tendsto_inv_sub_nat x₀
    have hsum := ((tendsto_const_nhds (x := (1 : ℂ) / x₀)).add hcot).add htail
    have hlim : (1 : ℂ) / x₀ + ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x₀) - 1 / x₀) + 0 =
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x₀) := by ring
    rw [hlim] at hsum
    exact hsum.const_mul (1 / (q : ℂ))
  have heqC := tendsto_nhds_unique htend_C1 htend_C2
  apply Complex.ofReal_injective
  rw [heqC]
  have hcot_cast : (Real.cot (Real.pi * (a : ℝ) / (q : ℝ)) : ℂ) =
      Complex.cot ((Real.pi : ℂ) * x₀) := by
    rw [Real.cot_eq_cos_div_sin, Complex.cot]
    simp only [Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul,
      Complex.ofReal_natCast, x₀]
    congr 2 <;> ring
  rw [Complex.ofReal_mul, Complex.ofReal_div, hcot_cast]
  push_cast
  ring

private theorem cot_pi_sub (x : ℝ) : Real.cot (Real.pi - x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div, ← Real.cot_eq_cos_div_sin]

private theorem euler_cot_integral {q a : ℕ} (ha : 0 < a) (haq : a < q) :
    ∫ x in (0 : ℝ)..1, betaKernel q a x =
      (Real.pi / (q : ℝ)) * Real.cot (Real.pi * (a : ℝ) / (q : ℝ)) := by
  by_cases h2a : 2 * a ≤ q
  · exact euler_cot_integral_le ha h2a
  · have h2a' : 2 * (q - a) ≤ q := by omega
    have h := euler_cot_integral_le (q := q) (a := q - a) (by omega) h2a'
    have hsym : ∫ x in (0 : ℝ)..1, betaKernel q (q - a) x =
        -(∫ x in (0 : ℝ)..1, betaKernel q a x) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x _
      exact betaKernel_symm haq.le x
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : Real.pi * ((q - a : ℕ) : ℝ) / (q : ℝ) = Real.pi - Real.pi * (a : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub haq.le]; field_simp [hqR]
    rw [hsym, harg, cot_pi_sub] at h
    linarith

private def resStep (m k b s : ℕ) : ℕ := (k * s + b) % m
private def quotStep (m k b s : ℕ) : ℕ := (k * s + b) / m

private theorem resStep_lt {m k b s : ℕ} (hm : 0 < m) : resStep m k b s < m :=
  Nat.mod_lt _ hm

private theorem resStep_succ {m k b s : ℕ} (hm : 0 < m) (hk : k < m) :
    resStep m k b (s + 1) =
      if m ≤ resStep m k b s + k then resStep m k b s + k - m else resStep m k b s + k := by
  unfold resStep
  have hr : (k * s + b) % m < m := Nat.mod_lt _ hm
  have he : k * (s + 1) + b = (k * s + b) % m + k + m * ((k * s + b) / m) := by
    have hmd := Nat.mod_add_div (k * s + b) m
    calc
      k * (s + 1) + b = (k * s + b) + k := by ring
      _ = ((k * s + b) % m + m * ((k * s + b) / m)) + k := by rw [hmd]
      _ = (k * s + b) % m + k + m * ((k * s + b) / m) := by ring
  rw [he, Nat.add_mul_mod_self_left]
  split_ifs with h
  · calc
      ((k * s + b) % m + k) % m = (((k * s + b) % m + k - m) + m) % m := by congr 1; omega
      _ = (k * s + b) % m + k - m := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem quotStep_succ {m k b s : ℕ} (hm : 0 < m) (hk : k < m) :
    quotStep m k b (s + 1) =
      if m ≤ resStep m k b s + k then quotStep m k b s + 1 else quotStep m k b s := by
  unfold quotStep resStep
  have hr : (k * s + b) % m < m := Nat.mod_lt _ hm
  have he : k * (s + 1) + b = (k * s + b) % m + k + m * ((k * s + b) / m) := by
    have hmd := Nat.mod_add_div (k * s + b) m
    calc
      k * (s + 1) + b = (k * s + b) + k := by ring
      _ = ((k * s + b) % m + m * ((k * s + b) / m)) + k := by rw [hmd]
      _ = (k * s + b) % m + k + m * ((k * s + b) / m) := by ring
  rw [he, Nat.add_mul_div_left _ _ hm]
  split_ifs with h
  · have hq : ((k * s + b) % m + k) / m = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    omega
  · have hq : ((k * s + b) % m + k) / m = 0 := Nat.div_eq_of_lt (by omega)
    omega

private theorem wrap_identities {m K s : ℕ} (hm : 0 < m) (hk : 2 * K + 1 < m)
    (hw : m ≤ resStep m (2 * K + 1) K s + (2 * K + 1)) :
    resStep m (2 * K + 1) K (s + 1) =
      (2 * K + 1) - 1 - ((m * quotStep m (2 * K + 1) K (s + 1) + K) % (2 * K + 1)) ∧
    m - 1 - resStep m (2 * K + 1) K s =
      (m * quotStep m (2 * K + 1) K (s + 1) + K) % (2 * K + 1) := by
  set k := 2 * K + 1
  have hr1 : resStep m k K (s + 1) = resStep m k K s + k - m := by
    rw [resStep_succ hm hk, if_pos hw]
  have hrs : resStep m k K s < m := resStep_lt hm
  have hr_lt : resStep m k K (s + 1) < k := by omega
  have hcomp : m - 1 - resStep m k K s = k - 1 - resStep m k K (s + 1) := by omega
  set j := quotStep m k K (s + 1)
  set r := resStep m k K (s + 1)
  have hphase : r + m * j = k * (s + 1) + K := by
    dsimp [r, j, resStep, quotStep]
    exact Nat.mod_add_div (k * (s + 1) + K) m
  have hsum : r + (m * j + K) % k = k - 1 := by
    set u := (m * j + K) % k
    have hu : u < k := Nat.mod_lt _ (by omega)
    have hmod1 : (r + m * j) % k = K % k := by
      rw [hphase, Nat.mul_add_mod]
    have hmod2 : (r + u) % k = (2 * K) % k := by
      calc
        (r + u) % k = (r + (m * j + K) % k) % k := rfl
        _ = (r + (m * j + K)) % k := by rw [Nat.add_mod_mod]
        _ = ((r + m * j) + K) % k := by ring_nf
        _ = ((r + m * j) % k + K) % k := by rw [Nat.mod_add_mod]
        _ = (K % k + K) % k := by rw [hmod1]
        _ = (K + K) % k := by rw [Nat.mod_add_mod]
        _ = (2 * K) % k := by ring_nf
    have h2K : (2 * K) % k = k - 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [h2K] at hmod2
    have hlt2k : r + u < 2 * k - 1 := by omega
    by_cases hle : r + u < k
    · rw [Nat.mod_eq_of_lt hle] at hmod2; exact hmod2
    · have : (r + u) % k = r + u - k := by
        calc
          (r + u) % k = ((r + u - k) + k) % k := by congr 1; omega
          _ = r + u - k := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  omega

private theorem poly_telescoping (t : ℝ) (M K N : ℕ) (hKM : K < M) :
    let m := 2 * M + 1
    let k := 2 * K + 1
    (∑ s ∈ range N, (t ^ resStep m k K s - t ^ (m - 1 - resStep m k K s))) * (1 - t ^ k) +
      (∑ j ∈ range (quotStep m k K N),
        (t ^ ((m * (j + 1) + K) % k) - t ^ (k - 1 - (m * (j + 1) + K) % k))) * (1 - t ^ m) =
      t ^ resStep m k K 0 - t ^ resStep m k K N -
        t ^ k * (t ^ (m - 1 - resStep m k K N) - t ^ (m - 1 - resStep m k K 0)) := by
  dsimp only
  set m := 2 * M + 1
  set k := 2 * K + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hk : k < m := by dsimp [m, k]; omega
  induction N with
  | zero =>
    have hq0 : quotStep m k K 0 = 0 := by
      unfold quotStep; simp; omega
    rw [hq0]
    simp
  | succ N ih =>
    rw [sum_range_succ, quotStep_succ hm hk]
    have hrs : resStep m k K N < m := resStep_lt hm
    have hnext := resStep_succ (b := K) (s := N) hm hk
    by_cases hw : m ≤ resStep m k K N + k
    · rw [if_pos hw] at hnext ⊢
      obtain ⟨hw1, hw2⟩ := wrap_identities hm hk hw
      rw [quotStep_succ hm hk, if_pos hw] at hw1 hw2
      rw [sum_range_succ]
      have hp1 : t ^ resStep m k K N * t ^ k = t ^ m * t ^ resStep m k K (N + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hp2 : t ^ k * t ^ (m - 1 - resStep m k K (N + 1)) =
          t ^ m * t ^ (m - 1 - resStep m k K N) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hstep : (t ^ resStep m k K N - t ^ (m - 1 - resStep m k K N)) * (1 - t ^ k) +
          (t ^ ((m * (quotStep m k K N + 1) + K) % k) -
            t ^ (k - 1 - (m * (quotStep m k K N + 1) + K) % k)) * (1 - t ^ m) =
          (t ^ resStep m k K N - t ^ resStep m k K (N + 1)) -
            t ^ k * (t ^ (m - 1 - resStep m k K (N + 1)) - t ^ (m - 1 - resStep m k K N)) := by
        rw [← hw1, ← hw2]
        linear_combination -hp1 + hp2
      linear_combination ih + hstep
    · rw [if_neg hw] at hnext ⊢
      have hp1 : t ^ resStep m k K N * t ^ k = t ^ resStep m k K (N + 1) := by
        rw [← pow_add, hnext]
      have hp2 : t ^ k * t ^ (m - 1 - resStep m k K (N + 1)) =
          t ^ (m - 1 - resStep m k K N) := by
        rw [← pow_add]; congr 1; omega
      have hstep : (t ^ resStep m k K N - t ^ (m - 1 - resStep m k K N)) * (1 - t ^ k) =
          (t ^ resStep m k K N - t ^ resStep m k K (N + 1)) -
            t ^ k * (t ^ (m - 1 - resStep m k K (N + 1)) - t ^ (m - 1 - resStep m k K N)) := by
        linear_combination -hp1 + hp2
      linear_combination ih + hstep

private theorem poly_reciprocity (t : ℝ) (M K : ℕ) (hKM : K < M) :
    let m := 2 * M + 1
    let k := 2 * K + 1
    (∑ s ∈ range M, (t ^ resStep m k K s - t ^ (m - 1 - resStep m k K s))) * (1 - t ^ k) +
      (∑ j ∈ range K,
        (t ^ ((m * (j + 1) + K) % k) - t ^ (k - 1 - (m * (j + 1) + K) % k))) * (1 - t ^ m) =
      t ^ K * (1 - t ^ (M - K)) * (1 - t ^ (M + K + 1)) := by
  dsimp only
  set m := 2 * M + 1
  set k := 2 * K + 1
  have htel := poly_telescoping t M K M hKM
  dsimp only at htel
  have hr0 : resStep m k K 0 = K := by
    unfold resStep; simp; exact Nat.mod_eq_of_lt (by omega)
  have he : k * M + K = m * K + M := by dsimp [m, k]; ring
  have hrM : resStep m k K M = M := by
    unfold resStep; rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hqM : quotStep m k K M = K := by
    unfold quotStep; rw [he, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt (by omega), add_zero]
  rw [hr0, hrM, hqM] at htel
  have h1 : t ^ K * t ^ (M - K) = t ^ M := by rw [← pow_add]; congr 1; omega
  have h2 : t ^ K * t ^ (M + K + 1) = t ^ k * t ^ (m - 1 - M) := by
    rw [← pow_add, ← pow_add]; congr 1; dsimp [m, k]; omega
  have h3 : t ^ M * t ^ (M + K + 1) = t ^ k * t ^ (m - 1 - K) := by
    rw [← pow_add, ← pow_add]; congr 1; dsimp [m, k]; omega
  dsimp only [m, k] at h2 h3
  rw [htel, mul_sub, ← h3, ← h2, ← h1]
  ring

private theorem cot_add_nat_mul_pi (x : ℝ) (n : ℕ) :
    Real.cot (x + (n : ℝ) * Real.pi) = Real.cot x := by
  rw [← Real.tan_inv_eq_cot, ← Real.tan_inv_eq_cot, Real.tan_add_nat_mul_pi]

private theorem cot_mod_nat (N q : ℕ) (hq : 0 < q) :
    Real.cot (Real.pi * (N : ℝ) / (q : ℝ)) =
      Real.cot (Real.pi * ((N % q : ℕ) : ℝ) / (q : ℝ)) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hcast : (N : ℝ) = ((N % q : ℕ) : ℝ) + (q : ℝ) * ((N / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div N q).symm
  have harg : Real.pi * (N : ℝ) / (q : ℝ) =
      Real.pi * ((N % q : ℕ) : ℝ) / (q : ℝ) + ((N / q : ℕ) : ℝ) * Real.pi := by
    rw [hcast]; field_simp [hqR]
  rw [harg, cot_add_nat_mul_pi]

private theorem cot_add_pi_div_two (x : ℝ) : Real.cot (x + Real.pi / 2) = -Real.tan x := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_div,
    Real.tan_eq_sin_div_cos]

private theorem cot_tan_reciprocity_eq (M K : ℕ) (hK1 : 1 ≤ K) (hKM : K < M) :
    ∑ s ∈ range M,
      Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) =
    (((2 * M + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ)) *
      (∑ j ∈ range K,
        Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ))) +
    (2 * ((2 * M + 1 : ℕ) : ℝ) / Real.pi) *
      ∫ x in (0 : ℝ)..1,
        (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) /
          ((1 - (x ^ 2) ^ (2 * M + 1)) * (1 - (x ^ 2) ^ (2 * K + 1))) := by
  set m := 2 * M + 1
  set k := 2 * K + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hk : 0 < k := by dsimp [k]; omega
  let f1 : ℝ → ℝ := fun x => ∑ s ∈ range M, betaKernel (2 * m) (2 * resStep m k K s + 1) x
  let f2 : ℝ → ℝ := fun x => ∑ j ∈ range K, betaKernel (2 * k) (2 * ((m * (j + 1) + K) % k) + 1) x
  have hf1_int : IntervalIntegrable f1 volume 0 1 := by
    have he : f1 = ∑ s ∈ range M, betaKernel (2 * m) (2 * resStep m k K s + 1) := by
      funext x; simp only [f1, Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum (range M) fun s _ =>
      betaKernel_intervalIntegrable (by omega) (by have := resStep_lt (k := k) (b := K) (s := s) hm; omega)
  have hf2_int : IntervalIntegrable f2 volume 0 1 := by
    have he : f2 = ∑ j ∈ range K, betaKernel (2 * k) (2 * ((m * (j + 1) + K) % k) + 1) := by
      funext x; simp only [f2, Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum (range K) fun j _ =>
      betaKernel_intervalIntegrable (by omega) (by have := Nat.mod_lt (m * (j + 1) + K) hk; omega)
  have hbeta_sq : ∀ (n r : ℕ) (hr : r < n) (x : ℝ),
      betaKernel (2 * n) (2 * r + 1) x = ((x ^ 2) ^ r - (x ^ 2) ^ (n - 1 - r)) / (1 - (x ^ 2) ^ n) := by
    intro n r hr x
    unfold betaKernel
    have he1 : 2 * r + 1 - 1 = 2 * r := by omega
    have he2 : 2 * n - (2 * r + 1) - 1 = 2 * (n - 1 - r) := by omega
    rw [he1, he2, pow_mul, pow_mul, pow_mul]
  have hpt : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      f1 x + f2 x =
        (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) /
          ((1 - (x ^ 2) ^ m) * (1 - (x ^ 2) ^ k)) := by
    intro x hx
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hx2_lt : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    have hdM : 0 < 1 - (x ^ 2) ^ m := sub_pos.mpr (pow_lt_one₀ hx2 hx2_lt (Nat.ne_of_gt hm))
    have hdK : 0 < 1 - (x ^ 2) ^ k := sub_pos.mpr (pow_lt_one₀ hx2 hx2_lt (Nat.ne_of_gt hk))
    have hf1_eq : f1 x =
        (∑ s ∈ range M, ((x ^ 2) ^ resStep m k K s - (x ^ 2) ^ (m - 1 - resStep m k K s))) /
          (1 - (x ^ 2) ^ m) := by
      dsimp [f1]
      rw [sum_div]
      apply sum_congr rfl
      intro s _
      exact hbeta_sq m _ (resStep_lt hm) x
    have hf2_eq : f2 x =
        (∑ j ∈ range K, ((x ^ 2) ^ ((m * (j + 1) + K) % k) -
          (x ^ 2) ^ (k - 1 - (m * (j + 1) + K) % k))) / (1 - (x ^ 2) ^ k) := by
      dsimp [f2]
      rw [sum_div]
      apply sum_congr rfl
      intro j _
      exact hbeta_sq k _ (Nat.mod_lt _ hk) x
    rw [hf1_eq, hf2_eq, div_add_div _ _ (ne_of_gt hdM) (ne_of_gt hdK)]
    have hrec := poly_reciprocity (x ^ 2) M K hKM
    dsimp only at hrec
    have hnum :
        (∑ s ∈ range M, ((x ^ 2) ^ resStep m k K s - (x ^ 2) ^ (m - 1 - resStep m k K s))) *
          (1 - (x ^ 2) ^ k) +
        (1 - (x ^ 2) ^ m) *
          (∑ j ∈ range K, ((x ^ 2) ^ ((m * (j + 1) + K) % k) -
            (x ^ 2) ^ (k - 1 - (m * (j + 1) + K) % k))) =
        (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) := by
      dsimp only [m, k]
      linear_combination hrec
    rw [hnum]
  have hint_eq : ∫ x in (0 : ℝ)..1, (f1 x + f2 x) =
      ∫ x in (0 : ℝ)..1,
        (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) /
          ((1 - (x ^ 2) ^ m) * (1 - (x ^ 2) ^ k)) :=
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hpt
  rw [intervalIntegral.integral_add hf1_int hf2_int] at hint_eq
  have hint1 : ∫ x in (0 : ℝ)..1, f1 x =
      (Real.pi / (2 * (m : ℝ))) *
        ∑ s ∈ range M, Real.cot (Real.pi * ((k * (2 * s + 1) : ℕ) : ℝ) / (2 * (m : ℝ))) := by
    dsimp [f1]
    rw [intervalIntegral.integral_finsetSum]
    · rw [mul_sum]
      apply sum_congr rfl
      intro s _
      rw [euler_cot_integral (by omega) (by have := resStep_lt (k := k) (b := K) (s := s) hm; omega)]
      push_cast
      congr 1
      have hmod : (k * (2 * s + 1)) % (2 * m) = 2 * resStep m k K s + 1 := by
        unfold resStep
        have h1 : k * (2 * s + 1) = 2 * (k * s + K) + 1 := by dsimp [k]; ring
        have h2 : 2 * (k * s + K) + 1 = (2 * ((k * s + K) % m) + 1) + (2 * m) * ((k * s + K) / m) := by
          have hmd := Nat.mod_add_div (k * s + K) m
          calc
            2 * (k * s + K) + 1 = 2 * ((k * s + K) % m + m * ((k * s + K) / m)) + 1 := by rw [hmd]
            _ = (2 * ((k * s + K) % m) + 1) + (2 * m) * ((k * s + K) / m) := by ring
        rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt (k * s + K) hm; omega)]
      have hc := cot_mod_nat (k * (2 * s + 1)) (2 * m) (by omega)
      rw [hmod] at hc
      push_cast at hc
      exact hc.symm
    · intro s _
      exact betaKernel_intervalIntegrable (by omega) (by have := resStep_lt (k := k) (b := K) (s := s) hm; omega)
  have hint2 : ∫ x in (0 : ℝ)..1, f2 x =
      -(Real.pi / (2 * (k : ℝ))) *
        ∑ j ∈ range K, Real.tan (Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    dsimp [f2]
    rw [intervalIntegral.integral_finsetSum]
    · rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [euler_cot_integral (by omega) (by have := Nat.mod_lt (m * (j + 1) + K) hk; omega)]
      have hmod : (2 * m * (j + 1) + k) % (2 * k) = 2 * ((m * (j + 1) + K) % k) + 1 := by
        have h1 : 2 * m * (j + 1) + k = 2 * (m * (j + 1) + K) + 1 := by dsimp [k]; ring
        have h2 : 2 * (m * (j + 1) + K) + 1 =
            (2 * ((m * (j + 1) + K) % k) + 1) + (2 * k) * ((m * (j + 1) + K) / k) := by
          have hmd := Nat.mod_add_div (m * (j + 1) + K) k
          calc
            2 * (m * (j + 1) + K) + 1 = 2 * ((m * (j + 1) + K) % k + k * ((m * (j + 1) + K) / k)) + 1 := by
              rw [hmd]
            _ = (2 * ((m * (j + 1) + K) % k) + 1) + (2 * k) * ((m * (j + 1) + K) / k) := by ring
        rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt (m * (j + 1) + K) hk; omega)]
      have hc := cot_mod_nat (2 * m * (j + 1) + k) (2 * k) (by omega)
      rw [hmod] at hc
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
      have harg : Real.pi * ((2 * m * (j + 1) + k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) =
          Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ) + Real.pi / 2 := by
        push_cast; field_simp [hkR]
      rw [harg, cot_add_pi_div_two] at hc
      push_cast at hc ⊢
      rw [← hc]
      ring
    · intro j _
      exact betaKernel_intervalIntegrable (by omega) (by have := Nat.mod_lt (m * (j + 1) + K) hk; omega)
  rw [hint1, hint2] at hint_eq
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul := congrArg (fun z : ℝ => (2 * (m : ℝ) / Real.pi) * z) hint_eq
  have hlhs : (2 * (m : ℝ) / Real.pi) *
      ((Real.pi / (2 * (m : ℝ))) *
          (∑ s ∈ range M, Real.cot (Real.pi * ((k * (2 * s + 1) : ℕ) : ℝ) / (2 * (m : ℝ)))) +
        -(Real.pi / (2 * (k : ℝ))) *
          (∑ j ∈ range K, Real.tan (Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ)))) =
      (∑ s ∈ range M, Real.cot (Real.pi * ((k * (2 * s + 1) : ℕ) : ℝ) / (2 * (m : ℝ)))) -
        ((m : ℝ) / (k : ℝ)) *
          (∑ j ∈ range K, Real.tan (Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ))) := by
    field_simp [ne_of_gt hmR, ne_of_gt hkR, hpi]
    ring
  rw [hlhs] at hmul
  linarith

private theorem S_eq_decomp {M : ℕ} (hp : (2 * M + 1).Prime) (hM : 15 ≤ M) :
    (Arxiv.«2501.03234».S (2 * M + 1) : ℝ) =
      ((2 / ((2 * M + 1 : ℕ) : ℝ)) *
        Real.cot (Real.pi / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
        (∑ s ∈ range M,
          Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ)))) +
      (4 / Real.pi) *
        ∑ K ∈ Ico 1 M,
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) *
          ∫ x in (0 : ℝ)..1,
            (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) /
              ((1 - (x ^ 2) ^ (2 * M + 1)) * (1 - (x ^ 2) ^ (2 * K + 1)))) +
      2 *
        ∑ K ∈ Ico 1 15,
          (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) /
            ((2 * K + 1 : ℕ) : ℝ)) *
          ∑ j ∈ range K,
            Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) /
              ((2 * K + 1 : ℕ) : ℝ)) +
      2 *
        ∑ K ∈ Ico 15 M,
          (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) /
            ((2 * K + 1 : ℕ) : ℝ)) *
          ∑ j ∈ range K,
            Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) /
              ((2 * K + 1 : ℕ) : ℝ)) := by
  set p := 2 * M + 1
  have hpR : (p : ℝ) ≠ 0 := by dsimp [p]; positivity
  rw [S_eq_cot_sum hp]
  have hsplit : ∑ K ∈ range M,
      Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) *
        ∑ s ∈ range M,
          Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * (p : ℝ))) =
      Real.cot (Real.pi / (2 * (p : ℝ))) *
        ∑ s ∈ range M, Real.cot (Real.pi * ((2 * s + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) +
      ∑ K ∈ Ico 1 M,
        Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) *
          ∑ s ∈ range M,
            Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * (p : ℝ))) := by
    rw [← sum_range_add_sum_Ico _ (show 1 ≤ M by omega), sum_range_one]
    simp
  rw [hsplit, mul_add, ← mul_assoc]
  have htail : (2 / (p : ℝ)) *
      ∑ K ∈ Ico 1 M,
        Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) *
          ∑ s ∈ range M,
            Real.cot (Real.pi * (((2 * K + 1) * (2 * s + 1) : ℕ) : ℝ) / (2 * (p : ℝ))) =
      ((4 / Real.pi) *
        ∑ K ∈ Ico 1 M,
          Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) *
          ∫ x in (0 : ℝ)..1,
            (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) /
              ((1 - (x ^ 2) ^ p) * (1 - (x ^ 2) ^ (2 * K + 1)))) +
      2 *
        ∑ K ∈ Ico 1 M,
          (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) /
            ((2 * K + 1 : ℕ) : ℝ)) *
          ∑ j ∈ range K,
            Real.tan (Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ)) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro K hK
    obtain ⟨hK1, hKM⟩ := mem_Ico.mp hK
    have hkR : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [cot_tan_reciprocity_eq M K hK1 hKM]
    dsimp only [p]
    field_simp [hpR, hkR, Real.pi_ne_zero]
    ring
  rw [htail]
  have hBsplit := sum_Ico_consecutive
    (fun K =>
      (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) /
        ((2 * K + 1 : ℕ) : ℝ)) *
      ∑ j ∈ range K,
        Real.tan (Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ)))
    (by omega : 1 ≤ 15) hM
  rw [← hBsplit]
  dsimp only [p]
  ring

end CotangentReciprocity

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 h3 p hp hbig hmod3
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  set M := p / 2
  have hp_eq : 2 * M + 1 = p := by
    have := Nat.odd_iff.mp hodd
    have := Nat.mod_add_div p 2
    omega
  have hM50 : 50000 ≤ M := by omega
  have hpM : (2 * M + 1).Prime := by rwa [hp_eq]
  have hmodM : (2 * M + 1) % 3 = 1 := by rwa [hp_eq]
  have hLle : Nat.sqrt (p / 10) ≤ p / 2 := by
    have := Nat.sqrt_le_self (p / 10)
    omega
  have hsplit : Arxiv.«2501.03234».S p =
      (∑ i ∈ range (Nat.sqrt (p / 10)),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p)) +
      (∑ i ∈ Ico (Nat.sqrt (p / 10)) (p / 2),
        ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p)) := by
    rw [OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1.S_eq_odd_floor_rows p hp hodd,
      sum_range_add_sum_Ico _ hLle]
  have hhead := head_upper_bound p hbig
  have hS_decomp := S_eq_decomp hpM (by omega)
  have hb1 := h1 M hM50
  have hb2 := h2 M hpM hM50 hmodM
  have hb3 := h3 M hpM hM50 hmodM
  have hS_lb : (1 / 4 : ℝ) * ((2 * M + 1 : ℕ) : ℝ) * Real.log ((2 * M + 1 : ℕ) : ℝ) -
      (3 / 8 : ℝ) * ((2 * M + 1 : ℕ) : ℝ) ≤ (Arxiv.«2501.03234».S (2 * M + 1) : ℝ) := by
    linarith [hS_decomp, hb1, hb2, hb3]
  rw [hp_eq] at hS_lb
  have hsplitR : (Arxiv.«2501.03234».S p : ℝ) =
      ((∑ i ∈ range (Nat.sqrt (p / 10)),
          ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p) : ℤ) : ℝ) +
      ((∑ i ∈ Ico (Nat.sqrt (p / 10)) (p / 2),
          ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p) : ℤ) : ℝ) := by
    exact_mod_cast hsplit
  have htailR : -(p : ℝ) ≤
      ((∑ i ∈ Ico (Nat.sqrt (p / 10)) (p / 2),
          ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p) : ℤ) : ℝ) := by
    linarith [hhead, hS_lb, hsplitR]
  exact_mod_cast htailR

end OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1
