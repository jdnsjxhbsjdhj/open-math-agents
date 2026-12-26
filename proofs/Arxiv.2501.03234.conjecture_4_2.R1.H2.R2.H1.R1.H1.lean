import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H1.R1.H1`:
for every prime `p ≥ 100000` (with `p % 3 = 1`), the sum of the first `L = Nat.sqrt (p / 10)`
odd floor-sign rows strictly exceeds `3 * p`.

Each odd row `a = 2 * i + 1 < p` satisfies the elementary floor-inversion lower bound
`p / (2 * i + 1) - (2 * i + 1) ≤ floorRow p i`. Summing over `i < L` gives
`p * (∑ i ∈ range L, 1 / (2 * i + 1)) - L ^ 2`.
Since `100000 ≤ p`, we have `96 ≤ L` and `L ^ 2 ≤ p / 10`. Five tangent-line doubling steps
from `1 + 1/3 + 1/5 = 23/15` show `16/5 ≤ ∑ i ∈ range 96, 1 / (2 * i + 1)`, hence
`head ≥ (16 / 5 - 1 / 10) * p = (31 / 10) * p > 3 * p`.
-/

namespace OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H1

open Finset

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

private lemma floor_gap (p a t : ℕ) (hp : 0 < p) (ha : 0 < a) :
    (((((t + 2) * p - 1) / a : ℕ) : ℚ) - ((((t + 1) * p - 1) / a : ℕ) : ℚ)) ≤ (p : ℚ) / a + 1 := by
  let x := (t + 1) * p - 1
  have hnext : (t + 2) * p - 1 = x + p := by
    dsimp [x]
    have h : (t + 2) * p = (t + 1) * p + p := by ring
    have hh : 0 < (t + 1) * p := by positivity
    omega
  rw [hnext]
  have hfirst : a * ((x + p) / a) ≤ x + p := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self (x + p) a
  have hlast : x < a * (x / a) + a := by
    have h := Nat.div_add_mod x a
    have h' := Nat.mod_lt x ha
    omega
  have hF : (a : ℚ) * (((x + p) / a : ℕ) : ℚ) ≤ (x : ℚ) + p := by exact_mod_cast hfirst
  have hL : (x : ℚ) < (a : ℚ) * ((x / a : ℕ) : ℚ) + a := by exact_mod_cast hlast
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  rw [div_add_one (by positivity : (a : ℚ) ≠ 0), le_div_iff₀ ha']
  nlinarith

private lemma pair_bound (p a k : ℕ) (hp : 0 < p) (ha : 0 < a) :
    ((∑ m ∈ Ico 1 (2 * k + 1), (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) : ℤ) : ℚ) ≤
      (k : ℚ) * ((p : ℚ) / a + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      show (-1 : ℤ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
      show (-1 : ℤ) ^ (2 * (k + 1)) = 1 by rw [pow_mul]; norm_num]
    simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, neg_one_mul, one_mul, Nat.cast_succ]
    have h := floor_gap p a (2 * k) hp ha
    rw [show 2 * k + 2 = 2 * (k + 1) by omega] at h
    linarith only [ih, h]

private lemma odd_row_lower (p i : ℕ) (hp : 0 < p) :
    (p : ℚ) * (1 / (2 * (i : ℚ) + 1)) - (2 * (i : ℚ) + 1) ≤
      ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p) : ℤ) : ℚ) := by
  have h := floor_row_inversion p (2 * i + 1) hp (by omega)
  rw [show 2 * i + 1 - 1 = 2 * i by omega, pow_mul] at h
  norm_num at h
  rw [h]
  push_cast
  have hb := pair_bound p (2 * i + 1) i hp (by omega)
  push_cast at hb
  have hdiv : ((p : ℚ) / (2 * (i : ℚ) + 1)) * (2 * (i : ℚ) + 1) = p :=
    div_mul_cancel₀ _ (by positivity)
  have hmul : (p : ℚ) * (1 / (2 * (i : ℚ) + 1)) = (p : ℚ) / (2 * (i : ℚ) + 1) := by ring
  rw [hmul]
  nlinarith

private lemma odd_squares (L : ℕ) :
    ∑ i ∈ range L, (2 * (i : ℚ) + 1) = (L : ℚ) ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma inv_tangent (x c : ℚ) (hx : 0 < x) (hc : 0 < c) :
    2 / c - x / c ^ 2 ≤ 1 / x := by
  have h : 2 / c - x / c ^ 2 = (2 * c - x) / c ^ 2 := by field_simp
  rw [h, div_le_div_iff₀ (by positivity) hx]
  nlinarith [sq_nonneg (x - c)]

private lemma linear_block_sum (c : ℚ) (n : ℕ) :
    ∑ k ∈ range n, (2 * (c + k) + 1) = 2 * c * n + (n : ℚ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma odd_harmonic_block (m : ℕ) (hm : 0 < m) :
    (1 : ℚ) / 3 ≤ ∑ k ∈ range m, (1 : ℚ) / (2 * ((m + k : ℕ) : ℚ) + 1) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 : ∀ k ∈ range m,
      2 / (3 * (m : ℚ)) - (2 * ((m : ℚ) + k) + 1) / (3 * (m : ℚ)) ^ 2 ≤
        (1 : ℚ) / (2 * ((m + k : ℕ) : ℚ) + 1) := by
    intro k _
    have h := inv_tangent (2 * ((m : ℚ) + k) + 1) (3 * m) (by positivity) (by positivity)
    push_cast
    exact h
  have h2 := sum_le_sum h1
  rw [sum_sub_distrib, ← sum_div, ← sum_div, linear_block_sum, sum_const, card_range,
    nsmul_eq_mul] at h2
  have h3 : (m : ℚ) * 2 / (3 * (m : ℚ)) - (2 * (m : ℚ) * m + (m : ℚ) ^ 2) / (3 * (m : ℚ)) ^ 2 =
      1 / 3 := by
    field_simp
    ring
  linarith

private lemma odd_harmonic_doubling (j : ℕ) :
    (23 : ℚ) / 15 + (j : ℚ) / 3 ≤ ∑ k ∈ range (3 * 2 ^ j), (1 : ℚ) / (2 * (k : ℚ) + 1) := by
  induction j with
  | zero => norm_num [sum_range_succ]
  | succ j ih =>
    rw [show 3 * 2 ^ (j + 1) = 3 * 2 ^ j + 3 * 2 ^ j by ring, sum_range_add]
    have hb := odd_harmonic_block (3 * 2 ^ j) (by positivity)
    have hc : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; ring
    rw [hc]
    linarith

private lemma odd_harmonic_ge_96 (L : ℕ) (hL : 96 ≤ L) :
    (16 : ℚ) / 5 ≤ ∑ i ∈ range L, (1 : ℚ) / (2 * (i : ℚ) + 1) := by
  have h5 := odd_harmonic_doubling 5
  rw [show (3 * 2 ^ 5 : ℕ) = 96 by decide,
    show (23 : ℚ) / 15 + ((5 : ℕ) : ℚ) / 3 = 16 / 5 by norm_num] at h5
  have hmono : ∑ i ∈ range 96, (1 : ℚ) / (2 * (i : ℚ) + 1) ≤
      ∑ i ∈ range L, (1 : ℚ) / (2 * (i : ℚ) + 1) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hL) (fun _ _ _ => by positivity)
  linarith

theorem head_lower_bound (p : ℕ) (hbig : 100000 ≤ p) :
    3 * (p : ℤ) < ∑ i ∈ range (Nat.sqrt (p / 10)),
      ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p) := by
  set L := Nat.sqrt (p / 10)
  have hL96 : 96 ≤ L := by
    apply Nat.le_sqrt.mpr
    omega
  have hLsq : L * L ≤ p / 10 := Nat.sqrt_le (p / 10)
  have hLsqNat : 10 * (L * L) ≤ p := by omega
  have hLsqQ : (L : ℚ) ^ 2 ≤ (p : ℚ) / 10 := by
    have hcast : (10 : ℚ) * ((L : ℚ) * L) ≤ p := by exact_mod_cast hLsqNat
    nlinarith
  have hrows : ∑ i ∈ range L, ((p : ℚ) * (1 / (2 * (i : ℚ) + 1)) - (2 * (i : ℚ) + 1)) ≤
      ∑ i ∈ range L, ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p) : ℤ) : ℚ) :=
    sum_le_sum (fun i _ => odd_row_lower p i (by omega))
  rw [sum_sub_distrib, ← mul_sum, odd_squares, ← Int.cast_sum] at hrows
  have hharm := odd_harmonic_ge_96 L hL96
  have hpQ : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hmul := mul_le_mul_of_nonneg_left hharm hpQ.le
  have hQ : (3 : ℚ) * p <
      ((∑ i ∈ range L, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p) : ℤ) : ℚ) := by
    linarith
  exact_mod_cast hQ

end OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1.H1 := by
  intro p _ hbig _
  exact OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H1.head_lower_bound p hbig
