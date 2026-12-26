import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1
import Mathlib.Tactic

/-! Remove from step OeisA245211.conjecture.R1.H2.R1.H3 two infinite families of cofactors `m = r^e * s` (`r` prime,
`r ∤ s`, `K = 4 τ(m) + 1`, `F(s) = ∑_{d ∣ s} d τ(d)`), for which no `p`, `q` at all solve the fixed-point equation:
* `family`: `e ≥ 3` and `r ≥ 128 K (e+1) s F(s) + 2` (a huge prime);
* `family2`: `r ∤ F(s)` and, for some `c` with `16 (e+1) (K s) (4 F(s)) < r^c`,
  `64 (e+1) (K s)^2 (4 F(s)) r^6 r^(c+1) < r^e` (a huge exponent: `r` may be far smaller than `s`).
What stays open is split by the number of distinct primes of `m`.

Idea (as for prime powers): with `P = 2p+1`, `Q = 2q+1`, `N = r^e`, `K = 4τ(m)+1`, `D = K m - 4 F(m)` and
`X = D P - K m`, `Y = D Q - K m`, the equation is `X Y = 4 K m F(m)`; `(r-1)^2 D = N G - 4 F(s)` with
`G ≥ r^2/2`, so `X G + 4 K s F(s)` is a positive multiple of `D`; the smaller cofactor has `P < r`, so `r^e ∣ Q`,
and the sizes then contradict each other. -/

open Finset OeisA245211

namespace OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1

/-- Closed form of `∑_{j ≤ e} (j+1) r^j`, multiplied by `(r-1)^2`. -/
lemma sum_closed (r e : ℕ) :
    ((r : ℤ) - 1) ^ 2 * (((∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j : ℕ)) : ℤ) =
      ((e : ℤ) + 1) * (r : ℤ) ^ 2 * (r : ℤ) ^ e - ((e : ℤ) + 2) * r * (r : ℤ) ^ e + 1 := by
  induction e with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    rw [mul_add, ih]
    ring

lemma full_mul {m n : ℕ} (h : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, d * d.divisors.card) =
    (∑ d ∈ m.divisors, d * d.divisors.card) * ∑ d ∈ n.divisors, d * d.divisors.card := by
  rw [h.divisors_mul, sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    x.val.1 * x.val.2 * (x.val.1 * x.val.2).divisors.card) = _
  rw [sum_attach (f := fun x : ℕ × ℕ => x.1 * x.2 * (x.1 * x.2).divisors.card)]
  rw [sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

lemma full_prime_pow {r e : ℕ} (hr : r.Prime) :
    (∑ d ∈ (r ^ e).divisors, d * d.divisors.card) =
    ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j := by
  rw [Nat.divisors_prime_pow hr, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  have hc : (r ^ j).divisors.card = j + 1 := by
    rw [Nat.divisors_prime_pow hr, Finset.card_map, Finset.card_range]
  simp [hc, mul_comm]

/-- `∑_{j ≤ e} (j+1) r^j` is `1` plus a multiple of `r`. -/
lemma sum_mod_r (r e : ℕ) : ∃ M, ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j = r * M + 1 := by
  rw [Finset.sum_range_succ']
  refine ⟨∑ i ∈ Finset.range e, (i + 1 + 1) * r ^ i, ?_⟩
  rw [Finset.mul_sum]
  simp only [pow_succ, zero_add, pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Size facts used throughout, from `R ≥ 16 W + 2` with `W ≥ 1`. -/
lemma sizes (R W : ℤ) (hW1 : 1 ≤ W) (hRW : 16 * W + 2 ≤ R) :
    4 ≤ R ∧ 0 < R ∧ 0 < (R - 1) ^ 2 ∧ (R - 1) ^ 2 ≤ R ^ 2 ∧ R ^ 2 ≤ 2 * (R - 1) ^ 2 ∧
      0 < R ^ 2 ∧ 16 * W ≤ R ∧ R ≤ R ^ 2 := by
  have h4 : 4 ≤ R := by linarith
  refine ⟨h4, by linarith, pow_pos (by linarith) 2, ?_, ?_, by positivity, by linarith, ?_⟩
  · have e : R ^ 2 - (R - 1) ^ 2 = 2 * R - 1 := by ring
    linarith
  · have e : 2 * (R - 1) ^ 2 - R ^ 2 = (R - 4) * R + 2 := by ring
    have : 0 ≤ (R - 4) * R := mul_nonneg (by linarith) (by linarith)
    linarith
  · have e : R ^ 2 - R = R * (R - 1) := by ring
    have : 0 ≤ R * (R - 1) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- `G ≥ R^2/2`, from `G = c₀ R(R-2) - 4 E Fs R + K S` and the size of `R`. -/
lemma G_bound (R E S Fs K G N D W : ℤ) (hE : 3 ≤ E) (hS : 0 < S) (hFs : 0 < Fs) (hK : 0 < K)
    (hN0 : 0 < N) (hDpos : 0 < D)
    (hG : G = K * S * (R - 1) ^ 2 - 4 * ((E + 1) * R ^ 2 - (E + 2) * R) * Fs)
    (hD : (R - 1) ^ 2 * D = N * G - 4 * Fs) (hW : W = 8 * K * (E + 1) * S * Fs)
    (hRW : 16 * W + 2 ≤ R) : R ^ 2 ≤ 2 * G := by
  have hKS : 1 ≤ K * S := by have := mul_pos hK hS; linarith
  have hEF : 1 ≤ (E + 1) * Fs := by
    have := mul_pos (show (0 : ℤ) < E + 1 by linarith) hFs; linarith
  have hW1 : 1 ≤ W := by
    rw [hW]
    have e : 8 * K * (E + 1) * S * Fs = 8 * (K * S) * ((E + 1) * Fs) := by ring
    rw [e]; have := mul_le_mul hKS hEF (by norm_num) (by linarith); linarith
  obtain ⟨hR4, hR0, hc0, -, -, -, h16, -⟩ := sizes R W hW1 hRW
  have hWKS : K * S ≤ W := by
    rw [hW]
    have e : 8 * K * (E + 1) * S * Fs = (K * S) * (8 * ((E + 1) * Fs)) := by ring
    rw [e]; have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 8 * ((E + 1) * Fs) by linarith)
      (show 0 ≤ K * S by linarith)
    linarith
  have hWEF : 8 * E * Fs ≤ W := by
    rw [hW]
    have e : 8 * K * (E + 1) * S * Fs = (K * S) * (8 * (E + 1) * Fs) := by ring
    rw [e]
    have a := mul_le_mul_of_nonneg_right hKS (show 0 ≤ 8 * (E + 1) * Fs by positivity)
    have b : 8 * E * Fs ≤ 8 * (E + 1) * Fs := by nlinarith
    linarith
  have hG0 : 0 < G := by
    have a : 0 < (R - 1) ^ 2 * D := mul_pos hc0 hDpos
    have b : 0 < N * G := by linarith
    exact pos_of_mul_pos_right b hN0.le
  have hGform : G = (K * S - 4 * (E + 1) * Fs) * (R * (R - 2)) - 4 * E * Fs * R + K * S := by
    rw [hG]; ring
  have hR2 : 0 ≤ R * (R - 2) := mul_nonneg hR0.le (by linarith)
  have hEFsR : R ≤ 4 * E * Fs * R := by
    have : (1 : ℤ) ≤ 4 * E * Fs := by nlinarith
    nlinarith
  rcases le_or_gt (K * S - 4 * (E + 1) * Fs) 0 with hc | hc
  · exfalso
    have h1 : (K * S - 4 * (E + 1) * Fs) * (R * (R - 2)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hR2
    linarith
  · have h1 : R * (R - 2) ≤ (K * S - 4 * (E + 1) * Fs) * (R * (R - 2)) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ K * S - 4 * (E + 1) * Fs by linarith) hR2
      linarith
    have h3 : 8 * E * Fs + 4 ≤ R := by linarith
    have h4 : R ^ 2 ≤ 2 * (R * (R - 2) - 4 * E * Fs * R) := by
      have e : 2 * (R * (R - 2) - 4 * E * Fs * R) - R ^ 2 = R * (R - 4 - 8 * E * Fs) := by ring
      have : 0 ≤ R * (R - 4 - 8 * E * Fs) := mul_nonneg hR0.le (by linarith)
      linarith
    linarith

/-- `D > 0` follows from the equation. -/
lemma D_pos (Fn Fs K N S P Q : ℤ) (hFn : 0 < Fn) (hFs : 0 < Fs) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (heq : 4 * Fn * Fs * P * Q = K * N * S * (P - 1) * (Q - 1)) : 0 < K * N * S - 4 * Fn * Fs := by
  by_contra hc; push_neg at hc
  have h1 : K * N * S ≤ 4 * Fn * Fs := by linarith
  have h2 : 0 ≤ (P - 1) * (Q - 1) := mul_nonneg (by linarith) (by linarith)
  have h3 : K * N * S * ((P - 1) * (Q - 1)) ≤ 4 * Fn * Fs * ((P - 1) * (Q - 1)) :=
    mul_le_mul_of_nonneg_right h1 h2
  have h4 : 4 * Fn * Fs * ((P - 1) * (Q - 1)) < 4 * Fn * Fs * (P * Q) := by
    apply mul_lt_mul_of_pos_left _ (by positivity)
    have e : P * Q - (P - 1) * (Q - 1) = P + Q - 1 := by ring
    linarith
  have e1 : K * N * S * ((P - 1) * (Q - 1)) = K * N * S * (P - 1) * (Q - 1) := by ring
  have e2 : 4 * Fn * Fs * (P * Q) = 4 * Fn * Fs * P * Q := by ring
  linarith

/-- `(R-1)^2 D ≥ N R^2 / 4`. -/
lemma D_big (R N G Fs D W : ℤ) (hW1 : 1 ≤ W) (hRW : 16 * W + 2 ≤ R) (hFsW : Fs ≤ W)
    (hN3 : R ^ 3 ≤ N) (hG2 : R ^ 2 ≤ 2 * G) (hD : (R - 1) ^ 2 * D = N * G - 4 * Fs) :
    N * R ^ 2 ≤ 4 * ((R - 1) ^ 2 * D) := by
  obtain ⟨hR4, hR0, hc0, -, -, hR2, h16, hRR⟩ := sizes R W hW1 hRW
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN3
  rw [hD]
  have a : N * R ^ 2 ≤ 2 * (N * G) := by
    have := mul_le_mul_of_nonneg_left hG2 hN0.le; linarith
  have hRN : R ≤ N := by
    have : R ≤ R ^ 3 := by
      have e : R ^ 3 = R * R ^ 2 := by ring
      rw [e]; have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ R ^ 2 by linarith) hR0.le; linarith
    linarith
  have b : 16 * Fs ≤ N * R ^ 2 := by
    have : 16 * Fs ≤ N := by linarith
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ R ^ 2 by linarith) hN0.le
    linarith
  linarith

/-- The two cofactors cannot both be negative. -/
lemma not_both_neg (R N S K D G Fs W P Q : ℤ) (hW1 : 1 ≤ W) (hRW : 16 * W + 2 ≤ R)
    (hFsW : Fs ≤ W) (hKSW : K * S ≤ W) (hK : 0 < K) (hS : 0 < S)
    (hN3 : R ^ 3 ≤ N) (hG2 : R ^ 2 ≤ 2 * G) (hD : (R - 1) ^ 2 * D = N * G - 4 * Fs)
    (hDpos : 0 < D) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hPQn : N ≤ P * Q)
    (hX : D * P - K * N * S < 0) (hY : D * Q - K * N * S < 0) : False := by
  obtain ⟨hR4, hR0, hc0, hRsq, -, hR2, h16, hRR⟩ := sizes R W hW1 hRW
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN3
  have hD4 := D_big R N G Fs D W hW1 hRW hFsW hN3 hG2 hD
  have hKNS : 0 < K * N * S := by positivity
  have h1 : (D * P) * (D * Q) < (K * N * S) * (K * N * S) :=
    mul_lt_mul'' (by linarith) (by linarith) (by positivity) (by positivity)
  have h2 : D * D * N ≤ (D * P) * (D * Q) := by
    have e : (D * P) * (D * Q) = D * D * (P * Q) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hPQn (by positivity)
  have h3 : (N * R ^ 2) * (N * R ^ 2) * N ≤ 16 * ((R - 1) ^ 2 * (R - 1) ^ 2 * (D * D * N)) := by
    have a := mul_le_mul hD4 hD4 (by positivity) (by positivity)
    have b := mul_le_mul_of_nonneg_right a hN0.le
    have e : 4 * ((R - 1) ^ 2 * D) * (4 * ((R - 1) ^ 2 * D)) * N =
      16 * ((R - 1) ^ 2 * (R - 1) ^ 2 * (D * D * N)) := by ring
    linarith
  have h4 : (R - 1) ^ 2 * (R - 1) ^ 2 * (D * D * N) < R ^ 2 * R ^ 2 * ((K * N * S) * (K * N * S)) := by
    have a : (R - 1) ^ 2 * (R - 1) ^ 2 * (D * D * N) <
        (R - 1) ^ 2 * (R - 1) ^ 2 * ((K * N * S) * (K * N * S)) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have b : (R - 1) ^ 2 * (R - 1) ^ 2 ≤ R ^ 2 * R ^ 2 := mul_le_mul hRsq hRsq hc0.le hR2.le
    have c := mul_le_mul_of_nonneg_right b (show 0 ≤ (K * N * S) * (K * N * S) by positivity)
    linarith
  have h5 : (R ^ 2 * R ^ 2 * (N * N)) * N < (R ^ 2 * R ^ 2 * (N * N)) * (16 * (K * S) * (K * S)) := by
    have e1 : (R ^ 2 * R ^ 2 * (N * N)) * N = (N * R ^ 2) * (N * R ^ 2) * N := by ring
    have e2 : (R ^ 2 * R ^ 2 * (N * N)) * (16 * (K * S) * (K * S)) =
        16 * (R ^ 2 * R ^ 2 * ((K * N * S) * (K * N * S))) := by ring
    linarith
  have h6 : N < 16 * (K * S) * (K * S) := lt_of_mul_lt_mul_left h5 (by positivity)
  have hKS0 : 0 < K * S := mul_pos hK hS
  have h7 : 16 * (K * S) * (K * S) ≤ R * R := by
    have a : 4 * (K * S) ≤ R := by linarith
    have b := mul_le_mul a a (by positivity) (by linarith)
    linarith
  have h8 : R * R ≤ N := by
    have e : R * R = R ^ 2 := by ring
    have : R ^ 2 ≤ R ^ 3 := by
      have e3 : R ^ 3 = R ^ 2 * R := by ring
      rw [e3]; have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ R by linarith) hR2.le; linarith
    linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- Integer core: the smaller cofactor `X ≤ Y` gives a contradiction. -/
lemma core (R E N s Fs Fn K D G W X Y P Q : ℤ) (hE : 3 ≤ E) (hN3 : R ^ 3 ≤ N)
    (hFn : (R - 1) ^ 2 * Fn = (E + 1) * R ^ 2 * N - (E + 2) * R * N + 1)
    (hD : (R - 1) ^ 2 * D = N * G - 4 * Fs) (hG2 : R ^ 2 ≤ 2 * G) (hDpos : 0 < D)
    (hW : W = 8 * K * (E + 1) * s * Fs) (hRW : 16 * W + 2 ≤ R)
    (hK : 0 < K) (hs : 0 < s) (hFs : 0 < Fs) (hP : 1 ≤ P)
    (hX : X = D * P - K * N * s) (hY : Y = D * Q - K * N * s)
    (hXpos : 0 < X) (hXY : X ≤ Y) (hprod : X * Y = 4 * K * N * s * Fn * Fs)
    (hsmall : P < R → N ≤ Q) : False := by
  have hE0 : 0 < E + 1 := by linarith
  have hKs : 1 ≤ K * s := by have := mul_pos hK hs; linarith
  have hEF : 1 ≤ (E + 1) * Fs := by have := mul_pos hE0 hFs; linarith
  have hW1 : 1 ≤ W := by
    rw [hW]
    have e : 8 * K * (E + 1) * s * Fs = 8 * (K * s) * ((E + 1) * Fs) := by ring
    rw [e]; have := mul_le_mul hKs hEF (by norm_num) (by linarith); linarith
  have hWKs : K * s ≤ W := by
    rw [hW]
    have e : 8 * K * (E + 1) * s * Fs = (K * s) * (8 * ((E + 1) * Fs)) := by ring
    rw [e]; have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 8 * ((E + 1) * Fs) by linarith)
      (show 0 ≤ K * s by linarith)
    linarith
  have hW8 : 8 * K * s * Fs ≤ W := by
    rw [hW]
    have e : 8 * K * (E + 1) * s * Fs = (8 * K * s * Fs) * (E + 1) := by ring
    rw [e]; have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ E + 1 by linarith)
      (show 0 ≤ 8 * K * s * Fs by positivity)
    linarith
  have hFsW : Fs ≤ W := by
    have : Fs ≤ 8 * K * s * Fs := by
      have e : 8 * K * s * Fs = (8 * (K * s)) * Fs := by ring
      rw [e]; have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ 8 * (K * s) by linarith) hFs.le
      linarith
    linarith
  obtain ⟨hR4, hR0, hc0, hRsq, hRsq2, hR2pos, h16, hRR⟩ := sizes R W hW1 hRW
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN3
  have hG0 : 0 < G := by linarith
  have hYpos : 0 < Y := lt_of_lt_of_le hXpos hXY
  have hRN : R ^ 2 ≤ N := by
    have e3 : R ^ 3 = R ^ 2 * R := by ring
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ R by linarith) hR2pos.le
    linarith
  have h4WN : 4 * W ≤ N := by
    have : 4 * W ≤ R := by linarith
    linarith
  -- (a) X ≤ W N
  have hFn2 : Fn ≤ 2 * (E + 1) * N := by
    have h1 : (R - 1) ^ 2 * Fn ≤ (E + 1) * R ^ 2 * N := by
      have : 0 < (E + 2) * R * N := by
        have : (0 : ℤ) < E + 2 := by linarith
        positivity
      linarith
    have h3 : (E + 1) * R ^ 2 * N ≤ (R - 1) ^ 2 * (2 * (E + 1) * N) := by
      have := mul_le_mul_of_nonneg_left hRsq2 (show 0 ≤ (E + 1) * N by positivity)
      have e1 : (E + 1) * R ^ 2 * N = (E + 1) * N * R ^ 2 := by ring
      have e2 : (R - 1) ^ 2 * (2 * (E + 1) * N) = (E + 1) * N * (2 * (R - 1) ^ 2) := by ring
      linarith
    by_contra hc; push_neg at hc
    have := mul_lt_mul_of_pos_left hc hc0
    linarith
  have hXW : X ≤ W * N := by
    have h1 : X * X ≤ X * Y := mul_le_mul_of_nonneg_left hXY hXpos.le
    have h2 : 4 * K * N * s * Fn * Fs ≤ W * N * N := by
      have e1 : 4 * K * N * s * Fn * Fs = (4 * K * N * s * Fs) * Fn := by ring
      have e2 : W * N * N = (4 * K * N * s * Fs) * (2 * (E + 1) * N) := by rw [hW]; ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_left hFn2 (by positivity)
    have h3 : W * N * N ≤ (W * N) * (W * N) := by
      have a : N ≤ W * N := by
        have := mul_le_mul_of_nonneg_right hW1 hN0.le; linarith
      have b := mul_le_mul_of_nonneg_left a (show 0 ≤ W * N by positivity)
      have e : W * N * N = (W * N) * N := by ring
      linarith
    by_contra hc; push_neg at hc
    have := mul_self_lt_mul_self (by positivity) hc
    linarith
  -- (b) P < R
  have hD4 := D_big R N G Fs D W hW1 hRW hFsW hN3 hG2 hD
  have hPlt : P < R := by
    have hDP : D * P ≤ 2 * W * N := by
      have e : D * P = X + K * N * s := by rw [hX]; ring
      have : K * N * s ≤ W * N := by
        have := mul_le_mul_of_nonneg_right hWKs hN0.le
        have e2 : K * N * s = K * s * N := by ring
        linarith
      linarith
    have h1 : N * R ^ 2 * P ≤ 4 * ((R - 1) ^ 2 * D) * P :=
      mul_le_mul_of_nonneg_right hD4 (by linarith)
    have h2 : 4 * ((R - 1) ^ 2 * D) * P ≤ 4 * (R - 1) ^ 2 * (2 * W * N) := by
      have e : 4 * ((R - 1) ^ 2 * D) * P = 4 * (R - 1) ^ 2 * (D * P) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left hDP (by positivity)
    have h3 : 4 * (R - 1) ^ 2 * (2 * W * N) ≤ 4 * R ^ 2 * (2 * W * N) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have h4 : (N * R ^ 2) * P ≤ (N * R ^ 2) * (8 * W) := by
      have e : 4 * R ^ 2 * (2 * W * N) = (N * R ^ 2) * (8 * W) := by ring
      linarith
    have h5 : P ≤ 8 * W := le_of_mul_le_mul_left h4 (by positivity)
    linarith
  have hNQ := hsmall hPlt
  -- (c) X G + 4 K s Fs ≥ D
  have hk : X * G + 4 * K * s * Fs = D * (P * G - K * s * (R - 1) ^ 2) := by
    rw [hX]; linear_combination (K * s) * hD
  have hXG : D ≤ X * G + 4 * K * s * Fs := by
    have hpos : 0 < X * G + 4 * K * s * Fs := by
      have := mul_pos hXpos hG0
      have : 0 ≤ 4 * K * s * Fs := by positivity
      linarith
    rw [hk] at hpos ⊢
    have hk1 : 0 < P * G - K * s * (R - 1) ^ 2 := pos_of_mul_pos_right hpos hDpos.le
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ P * G - K * s * (R - 1) ^ 2 by linarith)
      hDpos.le
    linarith
  -- (d) Y ≥ D N - K N s
  have hYN : D * N - K * N * s ≤ Y := by
    have := mul_le_mul_of_nonneg_left hNQ hDpos.le
    rw [hY]; linarith
  -- (e) (D - 4KsFs) Y ≤ G (4 K N s Fn Fs)
  have he : (D - 4 * K * s * Fs) * Y ≤ G * (4 * K * N * s * Fn * Fs) := by
    have h1 : (D - 4 * K * s * Fs) * Y ≤ (X * G) * Y :=
      mul_le_mul_of_nonneg_right (by linarith) hYpos.le
    have h2 : (X * G) * Y = G * (X * Y) := by ring
    rw [h2, hprod] at h1; exact h1
  -- (f) scaled lower bounds
  have hNG : N * R ^ 2 ≤ 2 * (N * G) := by
    have := mul_le_mul_of_nonneg_left hG2 hN0.le; linarith
  have h4WR : 4 * W * R ^ 2 ≤ N * R ^ 2 := mul_le_mul_of_nonneg_right h4WN hR2pos.le
  have hsmallterms : 8 * Fs + 8 * K * s * Fs * (R - 1) ^ 2 ≤ N * G := by
    have a1 : 8 * K * s * Fs * (R - 1) ^ 2 ≤ W * R ^ 2 := mul_le_mul hW8 hRsq hc0.le (by linarith)
    have a2 : 8 * Fs ≤ W * R ^ 2 := by
      have b1 : 8 * Fs ≤ W := by
        have : 8 * Fs ≤ 8 * K * s * Fs := by
          have e : 8 * K * s * Fs = (K * s) * (8 * Fs) := by ring
          rw [e]; have := mul_le_mul_of_nonneg_right hKs (show 0 ≤ 8 * Fs by linarith); linarith
        linarith
      have b2 : W ≤ W * R ^ 2 := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ R ^ 2 by linarith) (by linarith : (0 : ℤ) ≤ W)
        linarith
      linarith
    linarith
  have hsmallterms2 : 8 * Fs + 2 * K * s * (R - 1) ^ 2 ≤ N * G := by
    have : 2 * K * s * (R - 1) ^ 2 ≤ 8 * K * s * Fs * (R - 1) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ hc0.le
      have e : 8 * K * s * Fs = (2 * K * s) * (4 * Fs) := by ring
      rw [e]; have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 4 * Fs by linarith)
        (show 0 ≤ 2 * K * s by positivity)
      linarith
    linarith
  have hA : (R - 1) ^ 2 * (D - 4 * K * s * Fs) = N * G - 4 * Fs - 4 * K * s * Fs * (R - 1) ^ 2 := by
    linear_combination hD
  have hA2 : N * G ≤ 2 * ((R - 1) ^ 2 * (D - 4 * K * s * Fs)) := by rw [hA]; linarith
  have hB : (R - 1) ^ 2 * (D * N - K * N * s) = N * (N * G - 4 * Fs - K * s * (R - 1) ^ 2) := by
    linear_combination N * hD
  have hB2 : N * (N * G) ≤ 2 * ((R - 1) ^ 2 * (D * N - K * N * s)) := by
    rw [hB]
    have a : N * G ≤ 2 * (N * G - 4 * Fs - K * s * (R - 1) ^ 2) := by linarith
    have b := mul_le_mul_of_nonneg_left a hN0.le
    have e : N * (2 * (N * G - 4 * Fs - K * s * (R - 1) ^ 2)) =
      2 * (N * (N * G - 4 * Fs - K * s * (R - 1) ^ 2)) := by ring
    linarith
  have hBY : (R - 1) ^ 2 * (D * N - K * N * s) ≤ (R - 1) ^ 2 * Y :=
    mul_le_mul_of_nonneg_left hYN hc0.le
  have hNGpos : 0 < N * G := mul_pos hN0 hG0
  have hApos : 0 < (R - 1) ^ 2 * (D - 4 * K * s * Fs) := by linarith
  -- (g) upper bound
  have hAY : ((R - 1) ^ 2 * (D - 4 * K * s * Fs)) * ((R - 1) ^ 2 * Y) ≤
      (R - 1) ^ 2 * (R - 1) ^ 2 * (G * (4 * K * N * s * Fn * Fs)) := by
    have e : ((R - 1) ^ 2 * (D - 4 * K * s * Fs)) * ((R - 1) ^ 2 * Y) =
        (R - 1) ^ 2 * (R - 1) ^ 2 * ((D - 4 * K * s * Fs) * Y) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left he (by positivity)
  have hFnR : (R - 1) ^ 2 * Fn ≤ (E + 1) * R ^ 2 * N := by
    have : 0 < (E + 2) * R * N := by
      have : (0 : ℤ) < E + 2 := by linarith
      positivity
    linarith
  have hRHS : 2 * ((R - 1) ^ 2 * (R - 1) ^ 2 * (G * (4 * K * N * s * Fn * Fs))) ≤
      W * G * (N * N) * R ^ 4 := by
    have e : (R - 1) ^ 2 * (R - 1) ^ 2 * (G * (4 * K * N * s * Fn * Fs)) =
        (4 * K * N * s * Fs * G * (R - 1) ^ 2) * ((R - 1) ^ 2 * Fn) := by ring
    rw [e]
    have hc : 0 ≤ 4 * K * N * s * Fs * G * (R - 1) ^ 2 := by positivity
    have s1 := mul_le_mul_of_nonneg_left hFnR hc
    have s2 : (4 * K * N * s * Fs * G * (R - 1) ^ 2) * ((E + 1) * R ^ 2 * N) ≤
        (4 * K * N * s * Fs * G * R ^ 2) * ((E + 1) * R ^ 2 * N) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hRsq (by positivity)
    have e2 : 2 * ((4 * K * N * s * Fs * G * R ^ 2) * ((E + 1) * R ^ 2 * N)) =
        W * G * (N * N) * R ^ 4 := by rw [hW]; ring
    linarith
  have hAB : ((R - 1) ^ 2 * (D - 4 * K * s * Fs)) * ((R - 1) ^ 2 * (D * N - K * N * s)) ≤
      ((R - 1) ^ 2 * (D - 4 * K * s * Fs)) * ((R - 1) ^ 2 * Y) :=
    mul_le_mul_of_nonneg_left hBY hApos.le
  have hlow : (N * G) * (N * (N * G)) ≤
      (2 * ((R - 1) ^ 2 * (D - 4 * K * s * Fs))) * (2 * ((R - 1) ^ 2 * (D * N - K * N * s))) :=
    mul_le_mul hA2 hB2 (by positivity) (by linarith)
  have hfin : (N * N * G) * (N * G) ≤ (N * N * G) * (2 * W * R ^ 4) := by
    have e1 : (N * N * G) * (N * G) = (N * G) * (N * (N * G)) := by ring
    have e2 : (2 * ((R - 1) ^ 2 * (D - 4 * K * s * Fs))) * (2 * ((R - 1) ^ 2 * (D * N - K * N * s)))
        = 4 * (((R - 1) ^ 2 * (D - 4 * K * s * Fs)) * ((R - 1) ^ 2 * (D * N - K * N * s))) := by ring
    have e3 : (N * N * G) * (2 * W * R ^ 4) = 2 * (W * G * (N * N) * R ^ 4) := by ring
    rw [e1, e3]; rw [e2] at hlow; linarith
  have hfin2 : N * G ≤ 2 * W * R ^ 4 := le_of_mul_le_mul_left hfin (by positivity)
  have hfin3 : R ^ 3 * R ^ 2 ≤ N * (2 * G) := mul_le_mul hN3 hG2 hR2pos.le hN0.le
  have hfin4 : R ^ 4 * R ≤ R ^ 4 * (4 * W) := by
    have e1 : R ^ 4 * R = R ^ 3 * R ^ 2 := by ring
    have e2 : R ^ 4 * (4 * W) = 4 * W * R ^ 4 := by ring
    rw [e1, e2]; linarith
  have := le_of_mul_le_mul_left hfin4 (by positivity)
  linarith

set_option maxHeartbeats 1000000 in
/-- For each exponent `e ≥ 3` and cofactor `s`, a prime `r ∤ s` beyond an explicit bound never gives
`m = r^e s` a solution of the fixed-point equation, whatever `p` and `q`. -/
theorem family (r e s p q : ℕ) (hr : r.Prime) (he : 3 ≤ e) (hs : 0 < s) (hrs : ¬ r ∣ s)
    (hR : 128 * (4 * (r ^ e * s).divisors.card + 1) * (e + 1) * s *
      (∑ d ∈ s.divisors, d * d.divisors.card) + 2 ≤ r) :
    (∑ d ∈ (r ^ e * s).divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * (r ^ e * s).divisors.card + 1) * (r ^ e * s) * p * q := by
  intro heqN
  have hcop : (r ^ e).Coprime s := Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrs)
  rw [full_mul hcop, full_prime_pow hr] at heqN
  obtain ⟨Fn, hFndef⟩ : ∃ Fn : ℕ, Fn = ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j := ⟨_, rfl⟩
  obtain ⟨Fs, hFsdef⟩ : ∃ Fs : ℕ, Fs = ∑ d ∈ s.divisors, d * d.divisors.card := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 4 * (r ^ e * s).divisors.card + 1 := ⟨_, rfl⟩
  rw [← hFndef, ← hFsdef, ← hκ] at heqN
  rw [← hFsdef, ← hκ] at hR
  have hFn0 := sum_closed r e
  rw [← hFndef] at hFn0
  obtain ⟨M, hM⟩ := sum_mod_r r e
  rw [← hFndef] at hM
  have hFs1 : 1 ≤ Fs := by
    rw [hFsdef]
    have h1 : (1 : ℕ) ∈ s.divisors := Nat.mem_divisors.mpr ⟨one_dvd s, hs.ne'⟩
    have := Finset.single_le_sum (f := fun d => d * d.divisors.card) (fun x _ => Nat.zero_le _) h1
    simpa using this
  have hκ1 : 1 ≤ κ := by omega
  clear hFndef hFsdef hκ
  -- basic facts in ℕ
  have hFsr : Fs < r := by
    have h1 : 1 ≤ 128 * κ * (e + 1) * s := by
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num : 0 < 128) hκ1) (Nat.succ_pos e)) hs
    have h2 : Fs ≤ 128 * κ * (e + 1) * s * Fs := Nat.le_mul_of_pos_left Fs h1
    linarith
  have hrFs : ¬ r ∣ Fs := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hrFn : ¬ r ∣ Fn := by
    rw [hM]
    intro h
    have : r ∣ 1 := (Nat.dvd_add_right (dvd_mul_right r M)).mp h
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  have hNdvd : r ^ e ∣ (2 * p + 1) * (2 * q + 1) := by
    have h1 : r ^ e ∣ (Fn * Fs) * ((2 * p + 1) * (2 * q + 1)) := by
      have : (Fn * Fs) * ((2 * p + 1) * (2 * q + 1)) = κ * s * p * q * r ^ e := by
        calc (Fn * Fs) * ((2 * p + 1) * (2 * q + 1)) = Fn * Fs * (2 * p + 1) * (2 * q + 1) := by ring
          _ = κ * (r ^ e * s) * p * q := heqN
          _ = κ * s * p * q * r ^ e := by ring
      rw [this]; exact dvd_mul_left _ _
    have h2 : (r ^ e).Coprime (Fn * Fs) := by
      apply Nat.Coprime.pow_left
      exact Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrFn)
        ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrFs)
    exact h2.dvd_of_dvd_mul_left h1
  have small : ∀ a b : ℕ, r ^ e ∣ (2 * a + 1) * (2 * b + 1) → 2 * a + 1 < r →
      r ^ e ≤ 2 * b + 1 := by
    intro a b hab hlt
    have hnd : ¬ r ∣ 2 * a + 1 := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have hc : (r ^ e).Coprime (2 * a + 1) :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hr).mpr hnd)
    exact Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left hab)
  have hNPQ : r ^ e ≤ (2 * p + 1) * (2 * q + 1) := Nat.le_of_dvd (by positivity) hNdvd
  have hsP := small p q hNdvd
  have hsQ := small q p (by rw [mul_comm]; exact hNdvd)
  have hr1 := hr.one_le
  clear small hrFs hrFn hcop hrs
  -- move to ℤ
  have hRWn : 16 * (8 * κ * (e + 1) * s * Fs) + 2 ≤ r := by linarith
  have hFn0' : ((r : ℤ) - 1) ^ 2 * (Fn : ℤ) =
      ((e : ℤ) + 1) * (r : ℤ) ^ 2 * (r : ℤ) ^ e - ((e : ℤ) + 2) * r * (r : ℤ) ^ e + 1 := hFn0
  have heqZ : 4 * (Fn : ℤ) * Fs * (2 * p + 1) * (2 * q + 1) =
      (κ : ℤ) * (r : ℤ) ^ e * s * ((2 * p + 1) - 1) * ((2 * q + 1) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) heqN
    push_cast at this
    linear_combination 4 * this
  have hN3 : (r : ℤ) ^ 3 ≤ (r : ℤ) ^ e := pow_le_pow_right₀ (by exact_mod_cast hr1) he
  have hPQZ : (r : ℤ) ^ e ≤ (2 * p + 1) * (2 * q + 1) := by exact_mod_cast hNPQ
  have hsPZ : (2 * (p : ℤ) + 1) < r → (r : ℤ) ^ e ≤ 2 * q + 1 := fun h => by
    have := hsP (by exact_mod_cast h); exact_mod_cast this
  have hsQZ : (2 * (q : ℤ) + 1) < r → (r : ℤ) ^ e ≤ 2 * p + 1 := fun h => by
    have := hsQ (by exact_mod_cast h); exact_mod_cast this
  have hRWZ : 16 * (8 * (κ : ℤ) * ((e : ℤ) + 1) * s * Fs) + 2 ≤ r := by exact_mod_cast hRWn
  have hEZ : (3 : ℤ) ≤ e := by exact_mod_cast he
  have hKZ : (0 : ℤ) < κ := by exact_mod_cast hκ1
  have hSZ : (0 : ℤ) < s := by exact_mod_cast hs
  have hFsZ : (0 : ℤ) < Fs := by exact_mod_cast hFs1
  have hFnZ : (0 : ℤ) < Fn := by rw [hM]; push_cast; positivity
  have hR1Z : (1 : ℤ) ≤ r := by exact_mod_cast hr1
  have hPZ : (1 : ℤ) ≤ 2 * p + 1 := by linarith [(show (0 : ℤ) ≤ p by positivity)]
  have hQZ : (1 : ℤ) ≤ 2 * q + 1 := by linarith [(show (0 : ℤ) ≤ q by positivity)]
  clear heqN hNPQ hsP hsQ hRWn hFn0 hR hM
  generalize (r : ℤ) = R at *
  generalize (e : ℤ) = E at *
  generalize R ^ e = N at *
  generalize (s : ℤ) = S at *
  generalize (Fs : ℤ) = F2 at *
  generalize (Fn : ℤ) = F1 at *
  generalize (κ : ℤ) = K at *
  generalize 2 * (p : ℤ) + 1 = P at *
  generalize 2 * (q : ℤ) + 1 = Q at *
  have hDpos := D_pos F1 F2 K N S P Q hFnZ hFsZ hPZ hQZ heqZ
  obtain ⟨D, hDdef⟩ : ∃ D : ℤ, D = K * N * S - 4 * F1 * F2 := ⟨_, rfl⟩
  rw [← hDdef] at hDpos
  obtain ⟨G, hGdef⟩ : ∃ G : ℤ, G = K * S * (R - 1) ^ 2 - 4 * ((E + 1) * R ^ 2 - (E + 2) * R) * F2 :=
    ⟨_, rfl⟩
  have hD : (R - 1) ^ 2 * D = N * G - 4 * F2 := by
    rw [hDdef, hGdef]; linear_combination (-4 * F2) * hFn0'
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = 8 * K * (E + 1) * S * F2 := ⟨_, rfl⟩
  rw [← hW] at hRWZ
  have hN0 : 0 < N := lt_of_lt_of_le (by
    have : (0 : ℤ) < R := by linarith
    positivity) hN3
  have hG2 := G_bound R E S F2 K G N D W hEZ hSZ hFsZ hKZ hN0 hDpos hGdef hD hW hRWZ
  have hprod : (D * P - K * N * S) * (D * Q - K * N * S) = 4 * K * N * S * F1 * F2 := by
    rw [hDdef]; linear_combination (-(K * N * S - 4 * F1 * F2)) * heqZ
  -- W facts for not_both_neg
  have hKS1 : 1 ≤ K * S := by have := mul_pos hKZ hSZ; linarith
  have hEF : 1 ≤ (E + 1) * F2 := by
    have := mul_pos (show (0 : ℤ) < E + 1 by linarith) hFsZ; linarith
  have hW1 : 1 ≤ W := by
    rw [hW]
    have e : 8 * K * (E + 1) * S * F2 = 8 * (K * S) * ((E + 1) * F2) := by ring
    rw [e]; have := mul_le_mul hKS1 hEF (by norm_num) (by linarith); linarith
  have hKSW : K * S ≤ W := by
    rw [hW]
    have e : 8 * K * (E + 1) * S * F2 = (K * S) * (8 * ((E + 1) * F2)) := by ring
    rw [e]; have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 8 * ((E + 1) * F2) by linarith)
      (show 0 ≤ K * S by linarith)
    linarith
  have hFsW : F2 ≤ W := by
    rw [hW]
    have e : 8 * K * (E + 1) * S * F2 = (8 * (K * S) * (E + 1)) * F2 := by ring
    rw [e]
    have : (1 : ℤ) ≤ 8 * (K * S) * (E + 1) := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ E + 1 by linarith) (show (0:ℤ) ≤ 8 * (K * S) by linarith)
      linarith
    have := mul_le_mul_of_nonneg_right this hFsZ.le
    linarith
  have hXYpos : 0 < (D * P - K * N * S) * (D * Q - K * N * S) := by
    rw [hprod]; positivity
  have hXpos : 0 < D * P - K * N * S := by
    by_contra hc; push_neg at hc
    have hY : D * Q - K * N * S < 0 := by
      by_contra hc'; push_neg at hc'
      have : (D * P - K * N * S) * (D * Q - K * N * S) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hc'
      linarith
    have hX : D * P - K * N * S < 0 := by
      rcases lt_or_eq_of_le hc with h | h
      · exact h
      · rw [h, zero_mul] at hXYpos; exact absurd hXYpos (lt_irrefl 0)
    exact not_both_neg R N S K D G F2 W P Q hW1 hRWZ hFsW hKSW hKZ hSZ hN3 hG2 hD hDpos hPZ hQZ
      hPQZ hX hY
  have hYpos : 0 < D * Q - K * N * S := by
    by_contra hc; push_neg at hc
    have : (D * P - K * N * S) * (D * Q - K * N * S) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hXpos.le hc
    linarith
  rcases le_total (D * P - K * N * S) (D * Q - K * N * S) with hle | hle
  · exact core R E N S F2 F1 K D G W _ _ P Q hEZ hN3 hFn0' hD hG2 hDpos hW hRWZ hKZ hSZ hFsZ hPZ
      rfl rfl hXpos hle hprod hsPZ
  · exact core R E N S F2 F1 K D G W _ _ Q P hEZ hN3 hFn0' hD hG2 hDpos hW hRWZ hKZ hSZ hFsZ hQZ
      rfl rfl hYpos hle (by rw [mul_comm]; exact hprod) hsQZ


/-- `P < r^k` and `r^e ∣ P Q` give `r^(e+1-k) ∣ Q`. -/
lemma pow_dvd_of_small {r e k P Q : ℕ} (hr : r.Prime) (hP : 0 < P) (hQ : 0 < Q)
    (hPlt : P < r ^ k) (h : r ^ e ∣ P * Q) : r ^ (e + 1 - k) ∣ Q := by
  have hPQ : P * Q ≠ 0 := by positivity
  rw [hr.pow_dvd_iff_le_factorization hPQ, Nat.factorization_mul hP.ne' hQ.ne',
    Finsupp.add_apply] at h
  rw [hr.pow_dvd_iff_le_factorization hQ.ne']
  have hv : P.factorization r + 1 ≤ k := by
    by_contra hc
    have hk : r ^ k ∣ P := (hr.pow_dvd_iff_le_factorization hP.ne').mpr (by omega)
    exact absurd (Nat.le_of_dvd hP hk) (by omega)
  omega

/-- `D > 0` from `U F P Q = T N (P-1)(Q-1)`. -/
lemma D_pos2 (T N U Fn P Q : ℤ) (hUF : 0 < U * Fn) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (heq : U * Fn * P * Q = T * N * (P - 1) * (Q - 1)) : 0 < T * N - U * Fn := by
  by_contra hc; push_neg at hc
  have h2 : 0 ≤ (P - 1) * (Q - 1) := mul_nonneg (by linarith) (by linarith)
  have h3 : T * N * ((P - 1) * (Q - 1)) ≤ U * Fn * ((P - 1) * (Q - 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) h2
  have h4 : U * Fn * ((P - 1) * (Q - 1)) < U * Fn * (P * Q) := by
    apply mul_lt_mul_of_pos_left _ hUF
    have e : P * Q - (P - 1) * (Q - 1) = P + Q - 1 := by ring
    linarith
  have e1 : T * N * ((P - 1) * (Q - 1)) = T * N * (P - 1) * (Q - 1) := by ring
  have e2 : U * Fn * (P * Q) = U * Fn * P * Q := by ring
  linarith

/-- The cofactor `D P - T N` is positive. -/
lemma X_pos2 (T N U Fn D P Q : ℤ) (hD : D = T * N - U * Fn) (hTN : 0 < T * N) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (heq : U * Fn * P * Q = T * N * (P - 1) * (Q - 1)) (hprod0 : 0 < T * N * U * Fn) :
    0 < D * P - T * N := by
  have hid : D * P * Q = T * N * (P + Q - 1) := by rw [hD]; linear_combination (-1 : ℤ) * heq
  by_contra hc; push_neg at hc
  have h1 : D * P * Q ≤ T * N * Q := by
    have := mul_le_mul_of_nonneg_right (show D * P ≤ T * N by linarith) (show (0 : ℤ) ≤ Q by linarith)
    linarith
  rw [hid] at h1
  have h2 : T * N * (P - 1) ≤ 0 := by
    have e : T * N * (P + Q - 1) - T * N * Q = T * N * (P - 1) := by ring
    linarith
  have h3 : P - 1 ≤ 0 := by
    by_contra h4; push_neg at h4
    have := mul_pos hTN h4; linarith
  have hP1 : P = 1 := by linarith
  subst hP1
  have : D * 1 - T * N = - (U * Fn) := by rw [hD]; ring
  -- with P = 1 the equation forces `U Fn Q = 0`
  have h5 : U * Fn * 1 * Q = 0 := by rw [heq]; ring
  have h6 : 0 < U * Fn := by
    by_contra h7; push_neg at h7
    have : T * N * U * Fn = (T * N) * (U * Fn) := by ring
    nlinarith
  have := mul_pos h6 (show (0 : ℤ) < Q by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- Integer core of the second family: a huge exponent instead of a huge prime. -/
lemma core2 (R E N T U Fn D G X Y P Q A M : ℤ) (hR : 2 ≤ R) (hE : 0 ≤ E) (hT : 1 ≤ T) (hU : 1 ≤ U)
    (hFn : (R - 1) ^ 2 * Fn = (E + 1) * R ^ 2 * N - (E + 2) * R * N + 1)
    (hD : (R - 1) ^ 2 * D = N * G - U)
    (hGdef : G = T * (R - 1) ^ 2 - U * ((E + 1) * R ^ 2 - (E + 2) * R))
    (hDpos : 0 < D) (hX : X = D * P - T * N) (hY : Y = D * Q - T * N)
    (hXpos : 0 < X) (hXY : X ≤ Y) (hprod : X * Y = T * N * U * Fn) (hP : 1 ≤ P)
    (hA : 16 * (E + 1) * T * U < A) (hsmall : P < A * R ^ 2 → M ≤ Q)
    (hM : 64 * (E + 1) * T ^ 2 * U * R ^ 6 < M) (hNM : M ≤ N) : False := by
  have hR0 : 0 < R := by linarith
  have hc0 : 0 < (R - 1) ^ 2 := pow_pos (by linarith) 2
  have hRsq : (R - 1) ^ 2 ≤ R ^ 2 := by
    have e : R ^ 2 - (R - 1) ^ 2 = 2 * R - 1 := by ring
    linarith
  have hR4 : R ^ 2 ≤ 4 * (R - 1) ^ 2 := by
    have e : 4 * (R - 1) ^ 2 - R ^ 2 = (3 * R - 2) * (R - 2) := by ring
    have : 0 ≤ (3 * R - 2) * (R - 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hR2 : 0 < R ^ 2 := by positivity
  have hE1 : 1 ≤ E + 1 := by linarith
  have hYpos : 0 < Y := lt_of_lt_of_le hXpos hXY
  -- sizes of the constants
  have hTT : 1 ≤ T * T := by nlinarith
  have hb1 : 1 ≤ (E + 1) * T := by nlinarith
  have hb2 : 1 ≤ (E + 1) * T * R ^ 4 := by
    have : 1 ≤ R ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  have hb3 : 1 ≤ (E + 1) * T ^ 2 * R ^ 6 := by
    have : 1 ≤ R ^ 6 := one_le_pow₀ (by linarith)
    have : 1 ≤ T ^ 2 := by nlinarith
    have : 1 ≤ (E + 1) * T ^ 2 := by nlinarith
    nlinarith
  have hM0 : 0 < M := by
    have : 0 < 64 * (E + 1) * T ^ 2 * U * R ^ 6 := by positivity
    linarith
  have hN0 : 0 < N := lt_of_lt_of_le hM0 hNM
  have hN2U : 2 * U ≤ N := by
    have e : 64 * (E + 1) * T ^ 2 * U * R ^ 6 = 64 * U * ((E + 1) * T ^ 2 * R ^ 6) := by ring
    have := mul_le_mul_of_nonneg_left hb3 (show (0 : ℤ) ≤ 64 * U by linarith)
    linarith
  have hbigTR : 4 * U * T * R ^ 2 ≤ M := by
    have e : 64 * (E + 1) * T ^ 2 * U * R ^ 6 = (4 * U * T * R ^ 2) * (16 * ((E + 1) * T * R ^ 4)) := by ring
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 16 * ((E + 1) * T * R ^ 4) by linarith)
      (show (0 : ℤ) ≤ 4 * U * T * R ^ 2 by positivity)
    linarith
  have hM4T : 4 * T * R ^ 2 ≤ M := by
    have : 4 * T * R ^ 2 ≤ 4 * U * T * R ^ 2 := by
      have e : 4 * U * T * R ^ 2 = U * (4 * T * R ^ 2) := by ring
      rw [e]; have := mul_le_mul_of_nonneg_right hU (show (0 : ℤ) ≤ 4 * T * R ^ 2 by positivity); linarith
    linarith
  -- G between 1 and T R^2
  have hG0 : 0 < G := by
    have a : 0 < (R - 1) ^ 2 * D := mul_pos hc0 hDpos
    have b : 0 < N * G := by linarith
    exact pos_of_mul_pos_right b hN0.le
  have hGT : G ≤ T * R ^ 2 := by
    have hh : 0 ≤ (E + 1) * R ^ 2 - (E + 2) * R := by
      have e : (E + 1) * R ^ 2 - (E + 2) * R = R * ((E + 1) * (R - 1) - 1) := by ring
      rw [e]; apply mul_nonneg hR0.le
      have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ R - 1 by linarith) (show (0 : ℤ) ≤ E + 1 by linarith)
      linarith
    have : 0 ≤ U * ((E + 1) * R ^ 2 - (E + 2) * R) := mul_nonneg (by linarith) hh
    have := mul_le_mul_of_nonneg_left hRsq (show (0 : ℤ) ≤ T by linarith)
    linarith
  -- Fn ≤ 4 (E+1) N
  have hFnb : Fn ≤ 4 * (E + 1) * N := by
    have h1 : (R - 1) ^ 2 * Fn ≤ (E + 1) * R ^ 2 * N := by
      have : 1 ≤ (E + 2) * R * N := by
        have a : 1 ≤ (E + 2) * R := by nlinarith
        have b : (1 : ℤ) ≤ N := by linarith
        nlinarith
      linarith
    have h2 : (E + 1) * R ^ 2 * N ≤ (R - 1) ^ 2 * (4 * (E + 1) * N) := by
      have := mul_le_mul_of_nonneg_left hR4 (show 0 ≤ (E + 1) * N by positivity)
      have e1 : (E + 1) * R ^ 2 * N = (E + 1) * N * R ^ 2 := by ring
      have e2 : (R - 1) ^ 2 * (4 * (E + 1) * N) = (E + 1) * N * (4 * (R - 1) ^ 2) := by ring
      linarith
    by_contra hc; push_neg at hc
    have := mul_lt_mul_of_pos_left hc hc0
    linarith
  have hFn0 : 0 < Fn := by
    have : 0 < X * Y := mul_pos hXpos hYpos
    rw [hprod] at this
    have hTNU : 0 < T * N * U := by positivity
    have e : T * N * U * Fn = (T * N * U) * Fn := by ring
    rw [e] at this
    exact pos_of_mul_pos_right this hTNU.le
  -- X ≤ L N with L = 4 (E+1) T U
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = 4 * (E + 1) * T * U := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL]; have : 1 ≤ (E + 1) * T * U := by nlinarith
    linarith
  have hTL : T ≤ L := by
    rw [hL]
    have e : 4 * (E + 1) * T * U = T * (4 * (E + 1) * U) := by ring
    rw [e]; have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 4 * (E + 1) * U by nlinarith)
      (show (0 : ℤ) ≤ T by linarith)
    linarith
  have hXL : X ≤ L * N := by
    have h1 : X * X ≤ X * Y := mul_le_mul_of_nonneg_left hXY hXpos.le
    have h2 : T * N * U * Fn ≤ L * N * N := by
      have e1 : T * N * U * Fn = (T * N * U) * Fn := by ring
      have e2 : L * N * N = (T * N * U) * (4 * (E + 1) * N) := by rw [hL]; ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_left hFnb (by positivity)
    have h3 : L * N * N ≤ (L * N) * (L * N) := by
      have a : N ≤ L * N := by have := mul_le_mul_of_nonneg_right hL1 hN0.le; linarith
      have b := mul_le_mul_of_nonneg_left a (show 0 ≤ L * N by positivity)
      have e : L * N * N = (L * N) * N := by ring
      linarith
    by_contra hc; push_neg at hc
    have := mul_self_lt_mul_self (by positivity) hc
    linarith
  -- 2 D (R-1)^2 ≥ N
  have hDN : N ≤ 2 * ((R - 1) ^ 2 * D) := by
    have : N ≤ N * G := by have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ G by linarith) hN0.le; linarith
    linarith
  have hDN2 : N ≤ 2 * D * R ^ 2 := by
    have := mul_le_mul_of_nonneg_right hRsq hDpos.le
    have e : 2 * ((R - 1) ^ 2 * D) = 2 * ((R - 1) ^ 2 * D) := rfl
    have e2 : 2 * D * R ^ 2 = 2 * (R ^ 2 * D) := by ring
    linarith
  -- P < A R^2, so M ≤ Q
  have hPA : P < A * R ^ 2 := by
    have hPD : P * D ≤ 2 * L * N := by
      have e : P * D = X + T * N := by rw [hX]; ring
      have := mul_le_mul_of_nonneg_right hTL hN0.le
      linarith
    have h1 : P * N ≤ P * (2 * ((R - 1) ^ 2 * D)) := mul_le_mul_of_nonneg_left hDN (by linarith)
    have h2 : P * (2 * ((R - 1) ^ 2 * D)) ≤ 2 * R ^ 2 * (2 * L * N) := by
      have e : P * (2 * ((R - 1) ^ 2 * D)) = 2 * (R - 1) ^ 2 * (P * D) := by ring
      rw [e]
      have a := mul_le_mul_of_nonneg_left hPD (show (0 : ℤ) ≤ 2 * (R - 1) ^ 2 by positivity)
      have b := mul_le_mul_of_nonneg_right hRsq (show (0 : ℤ) ≤ 2 * (2 * L * N) by positivity)
      linarith
    have h3 : N * P ≤ N * (4 * L * R ^ 2) := by
      have e : 2 * R ^ 2 * (2 * L * N) = N * (4 * L * R ^ 2) := by ring
      linarith
    have h4 : P ≤ 4 * L * R ^ 2 := le_of_mul_le_mul_left h3 hN0
    have h5 : 4 * L < A := by rw [hL]; linarith
    have := mul_lt_mul_of_pos_right h5 hR2
    linarith
  have hMQ := hsmall hPA
  -- lower bounds
  have hDUT : 2 * (U * T) ≤ D := by
    have h1 : (2 * (U * T)) * (2 * R ^ 2) ≤ D * (2 * R ^ 2) := by
      have e : (2 * (U * T)) * (2 * R ^ 2) = 4 * U * T * R ^ 2 := by ring
      have e2 : D * (2 * R ^ 2) = 2 * D * R ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hk : X * G + U * T = D * (P * G - T * (R - 1) ^ 2) := by
    rw [hX]; linear_combination T * hD
  have hXG : D ≤ X * G + U * T := by
    have hpos : 0 < X * G + U * T := by
      have := mul_pos hXpos hG0
      have : 0 ≤ U * T := by positivity
      linarith
    rw [hk] at hpos ⊢
    have hk1 : 0 < P * G - T * (R - 1) ^ 2 := pos_of_mul_pos_right hpos hDpos.le
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ P * G - T * (R - 1) ^ 2 by linarith) hDpos.le
    linarith
  have hYM : D * M ≤ 2 * Y := by
    have a := mul_le_mul_of_nonneg_left hMQ hDpos.le
    have b : 2 * T * N ≤ D * M := by
      have h1 : (2 * T * N) * (2 * R ^ 2) ≤ (D * M) * (2 * R ^ 2) := by
        have c1 : N * (4 * T * R ^ 2) ≤ (2 * D * R ^ 2) * M :=
          mul_le_mul hDN2 hM4T (by positivity) (by positivity)
        have e1 : (2 * T * N) * (2 * R ^ 2) = N * (4 * T * R ^ 2) := by ring
        have e2 : (D * M) * (2 * R ^ 2) = (2 * D * R ^ 2) * M := by ring
        linarith
      exact le_of_mul_le_mul_right h1 (by positivity)
    rw [hY]; linarith
  -- (D - U T) Y ≤ G X Y ≤ 4 (E+1) T^2 U R^2 N^2
  have hup : (D - U * T) * Y ≤ 4 * (E + 1) * T ^ 2 * U * R ^ 2 * (N * N) := by
    have h1 : (D - U * T) * Y ≤ (X * G) * Y := mul_le_mul_of_nonneg_right (by linarith) hYpos.le
    have h2 : (X * G) * Y = G * (T * N * U * Fn) := by rw [← hprod]; ring
    have h3 : G * (T * N * U * Fn) ≤ (T * R ^ 2) * (T * N * U * (4 * (E + 1) * N)) := by
      apply mul_le_mul hGT _ (by positivity) (by positivity)
      have e1 : T * N * U * Fn = (T * N * U) * Fn := by ring
      have e2 : T * N * U * (4 * (E + 1) * N) = (T * N * U) * (4 * (E + 1) * N) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_left hFnb (by positivity)
    have e : (T * R ^ 2) * (T * N * U * (4 * (E + 1) * N)) = 4 * (E + 1) * T ^ 2 * U * R ^ 2 * (N * N) := by ring
    linarith
  -- D^2 M ≤ 4 (D - U T) Y
  have hlow : D * (D * M) ≤ 4 * ((D - U * T) * Y) := by
    have a : D ≤ 2 * (D - U * T) := by linarith
    have b := mul_le_mul a hYM (by positivity) (by linarith)
    have e : 2 * (D - U * T) * (2 * Y) = 4 * ((D - U * T) * Y) := by ring
    linarith
  -- N^2 ≤ 4 D^2 R^4
  have hND : N * N ≤ (2 * D * R ^ 2) * (2 * D * R ^ 2) := mul_le_mul hDN2 hDN2 hN0.le (by positivity)
  have hfin : (N * N) * M ≤ (N * N) * (64 * (E + 1) * T ^ 2 * U * R ^ 6) := by
    have a := mul_le_mul_of_nonneg_right hND hM0.le
    have e1 : (2 * D * R ^ 2) * (2 * D * R ^ 2) * M = 4 * R ^ 4 * (D * (D * M)) := by ring
    have b := mul_le_mul_of_nonneg_left hlow (show (0 : ℤ) ≤ 4 * R ^ 4 by positivity)
    have c := mul_le_mul_of_nonneg_left hup (show (0 : ℤ) ≤ 4 * R ^ 4 * 4 by positivity)
    have e2 : 4 * R ^ 4 * 4 * (4 * (E + 1) * T ^ 2 * U * R ^ 2 * (N * N)) =
        (N * N) * (64 * (E + 1) * T ^ 2 * U * R ^ 6) := by ring
    have e3 : 4 * R ^ 4 * (4 * ((D - U * T) * Y)) = 4 * R ^ 4 * 4 * ((D - U * T) * Y) := by ring
    linarith
  have := le_of_mul_le_mul_left hfin (by positivity)
  linarith

set_option maxHeartbeats 1000000 in
/-- Second family: for `m = r^e s` with `r ∤ s`, `r ∤ F(s)` and an exponent `e` so large that
`64 (e+1) (K s)^2 (4 F(s)) r^6 r^(c+1) < r^e` for some `c` with `16 (e+1) (K s)(4 F(s)) < r^c`, no `p`, `q` at all
solve the equation. Here `r` may be far smaller than `s`. -/
theorem family2 (r e s c p q : ℕ) (hr : r.Prime) (hs : 0 < s) (hrs : ¬ r ∣ s)
    (hrF : ¬ r ∣ ∑ d ∈ s.divisors, d * d.divisors.card)
    (hc : 16 * (e + 1) * ((4 * (r ^ e * s).divisors.card + 1) * s) *
      (4 * ∑ d ∈ s.divisors, d * d.divisors.card) < r ^ c)
    (hbig : 64 * (e + 1) * ((4 * (r ^ e * s).divisors.card + 1) * s) ^ 2 *
      (4 * ∑ d ∈ s.divisors, d * d.divisors.card) * r ^ 6 * r ^ (c + 1) < r ^ e) :
    (∑ d ∈ (r ^ e * s).divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * (r ^ e * s).divisors.card + 1) * (r ^ e * s) * p * q := by
  intro heqN
  have hcop : (r ^ e).Coprime s := Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrs)
  rw [full_mul hcop, full_prime_pow hr] at heqN
  obtain ⟨Fn, hFndef⟩ : ∃ Fn : ℕ, Fn = ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j := ⟨_, rfl⟩
  obtain ⟨Fs, hFsdef⟩ : ∃ Fs : ℕ, Fs = ∑ d ∈ s.divisors, d * d.divisors.card := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 4 * (r ^ e * s).divisors.card + 1 := ⟨_, rfl⟩
  rw [← hFndef, ← hFsdef, ← hκ] at heqN
  rw [← hFsdef, ← hκ] at hc hbig
  rw [← hFsdef] at hrF
  have hFn0 := sum_closed r e
  rw [← hFndef] at hFn0
  obtain ⟨Mr, hM⟩ := sum_mod_r r e
  rw [← hFndef] at hM
  have hFs1 : 1 ≤ Fs := by
    rw [hFsdef]
    have h1 : (1 : ℕ) ∈ s.divisors := Nat.mem_divisors.mpr ⟨one_dvd s, hs.ne'⟩
    have := Finset.single_le_sum (f := fun d => d * d.divisors.card) (fun x _ => Nat.zero_le _) h1
    simpa using this
  have hκ1 : 1 ≤ κ := by omega
  clear hFndef hFsdef hκ
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = κ * s := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ, U = 4 * Fs := ⟨_, rfl⟩
  rw [← hT, ← hU] at hc hbig
  have hT1 : 1 ≤ T := by rw [hT]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hκ1 hs).ne'
  have hU1 : 1 ≤ U := by omega
  have hr2 := hr.two_le
  have hrFn : ¬ r ∣ Fn := by
    rw [hM]
    intro h
    have : r ∣ 1 := (Nat.dvd_add_right (dvd_mul_right r Mr)).mp h
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  have hNdvd : r ^ e ∣ (2 * p + 1) * (2 * q + 1) := by
    have h1 : r ^ e ∣ (Fn * Fs) * ((2 * p + 1) * (2 * q + 1)) := by
      have : (Fn * Fs) * ((2 * p + 1) * (2 * q + 1)) = κ * s * p * q * r ^ e := by
        calc (Fn * Fs) * ((2 * p + 1) * (2 * q + 1)) = Fn * Fs * (2 * p + 1) * (2 * q + 1) := by ring
          _ = κ * (r ^ e * s) * p * q := heqN
          _ = κ * s * p * q * r ^ e := by ring
      rw [this]; exact dvd_mul_left _ _
    have h2 : (r ^ e).Coprime (Fn * Fs) := by
      apply Nat.Coprime.pow_left
      exact Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrFn)
        ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrF)
    exact h2.dvd_of_dvd_mul_left h1
  -- the exponent split e = (e - c - 1) + (c + 1)
  have hce : c + 1 < e := by
    have h1 : r ^ (c + 1) < r ^ e := by
      have : 1 ≤ 64 * (e + 1) * T ^ 2 * U * r ^ 6 := by
        have a : 1 ≤ T ^ 2 := Nat.one_le_pow _ _ (by omega)
        have b : 1 ≤ r ^ 6 := Nat.one_le_pow _ _ (by omega)
        have : 1 ≤ 64 * (e + 1) * T ^ 2 * U * r ^ 6 := by
          apply Nat.one_le_iff_ne_zero.mpr; positivity
        exact this
      calc r ^ (c + 1) = 1 * r ^ (c + 1) := (one_mul _).symm
        _ ≤ 64 * (e + 1) * T ^ 2 * U * r ^ 6 * r ^ (c + 1) := Nat.mul_le_mul_right _ this
        _ < r ^ e := hbig
    exact (Nat.pow_lt_pow_iff_right (by omega)).mp h1
  have hNsplit : r ^ e = r ^ (e - c - 1) * r ^ (c + 1) := by
    rw [← pow_add]; congr 1; omega
  have hMbig : 64 * (e + 1) * T ^ 2 * U * r ^ 6 < r ^ (e - c - 1) := by
    rw [hNsplit] at hbig
    exact Nat.lt_of_mul_lt_mul_right hbig
  have hMN : r ^ (e - c - 1) ≤ r ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have hsP : 2 * p + 1 < r ^ c * r ^ 2 → r ^ (e - c - 1) ≤ 2 * q + 1 := by
    intro h
    have h' : 2 * p + 1 < r ^ (c + 2) := by rw [pow_add]; exact h
    have := pow_dvd_of_small hr (by omega) (by omega) h' hNdvd
    have e1 : e + 1 - (c + 2) = e - c - 1 := by omega
    rw [e1] at this
    exact Nat.le_of_dvd (by omega) this
  have hsQ : 2 * q + 1 < r ^ c * r ^ 2 → r ^ (e - c - 1) ≤ 2 * p + 1 := by
    intro h
    have h' : 2 * q + 1 < r ^ (c + 2) := by rw [pow_add]; exact h
    have hNdvd' : r ^ e ∣ (2 * q + 1) * (2 * p + 1) := by rw [Nat.mul_comm]; exact hNdvd
    have := pow_dvd_of_small hr (by omega) (by omega) h' hNdvd'
    have e1 : e + 1 - (c + 2) = e - c - 1 := by omega
    rw [e1] at this
    exact Nat.le_of_dvd (by omega) this
  -- to ℤ
  have heqZ : (U : ℤ) * Fn * (2 * p + 1) * (2 * q + 1) =
      (T : ℤ) * (r : ℤ) ^ e * ((2 * p + 1) - 1) * ((2 * q + 1) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) heqN
    push_cast at this
    rw [hT, hU]; push_cast
    linear_combination 4 * this
  have hFn0' : ((r : ℤ) - 1) ^ 2 * (Fn : ℤ) =
      ((e : ℤ) + 1) * (r : ℤ) ^ 2 * (r : ℤ) ^ e - ((e : ℤ) + 2) * r * (r : ℤ) ^ e + 1 := hFn0
  have hFnpos : (0 : ℤ) < Fn := by rw [hM]; push_cast; positivity
  have hAZ : 16 * ((e : ℤ) + 1) * T * U < (r : ℤ) ^ c := by exact_mod_cast hc
  have hMZ : 64 * ((e : ℤ) + 1) * (T : ℤ) ^ 2 * U * (r : ℤ) ^ 6 < ((r ^ (e - c - 1) : ℕ) : ℤ) := by
    exact_mod_cast hMbig
  have hMNZ : ((r ^ (e - c - 1) : ℕ) : ℤ) ≤ (r : ℤ) ^ e := by exact_mod_cast hMN
  have hsPZ : (2 * (p : ℤ) + 1) < (r : ℤ) ^ c * (r : ℤ) ^ 2 →
      ((r ^ (e - c - 1) : ℕ) : ℤ) ≤ 2 * q + 1 := fun h => by
    have := hsP (by exact_mod_cast h); exact_mod_cast this
  have hsQZ : (2 * (q : ℤ) + 1) < (r : ℤ) ^ c * (r : ℤ) ^ 2 →
      ((r ^ (e - c - 1) : ℕ) : ℤ) ≤ 2 * p + 1 := fun h => by
    have := hsQ (by exact_mod_cast h); exact_mod_cast this
  have hRZ : (2 : ℤ) ≤ r := by exact_mod_cast hr2
  have hEZ : (0 : ℤ) ≤ e := by positivity
  have hTZ : (1 : ℤ) ≤ T := by exact_mod_cast hT1
  have hUZ : (1 : ℤ) ≤ U := by exact_mod_cast hU1
  have hPZ : (1 : ℤ) ≤ 2 * p + 1 := by linarith [(show (0 : ℤ) ≤ p by positivity)]
  have hQZ : (1 : ℤ) ≤ 2 * q + 1 := by linarith [(show (0 : ℤ) ≤ q by positivity)]
  clear heqN hsP hsQ hMbig hMN hFn0 hM hc hbig hNsplit hNdvd hrFn hT hU
  generalize ((r ^ (e - c - 1) : ℕ) : ℤ) = M at *
  generalize (r : ℤ) ^ c = A at *
  generalize (r : ℤ) = R at *
  generalize (e : ℤ) = E at *
  generalize R ^ e = N at *
  generalize (T : ℤ) = T' at *
  generalize (U : ℤ) = U' at *
  generalize (Fn : ℤ) = F1 at *
  generalize 2 * (p : ℤ) + 1 = P at *
  generalize 2 * (q : ℤ) + 1 = Q at *
  have hN0 : 0 < N := by
    have : 0 < 64 * (E + 1) * T' ^ 2 * U' * R ^ 6 := by
      have : (0 : ℤ) < E + 1 := by linarith
      have : (0 : ℤ) < R := by linarith
      positivity
    linarith
  have hUF : 0 < U' * F1 := mul_pos (by linarith) hFnpos
  have hTN : 0 < T' * N := mul_pos (by linarith) hN0
  have hprod0 : 0 < T' * N * U' * F1 := by
    have e : T' * N * U' * F1 = (T' * N) * (U' * F1) := by ring
    rw [e]; exact mul_pos hTN hUF
  have heq' : U' * F1 * P * Q = T' * N * (P - 1) * (Q - 1) := by rw [heqZ]
  have hDpos := D_pos2 T' N U' F1 P Q hUF hPZ hQZ heq'
  obtain ⟨D, hDdef⟩ : ∃ D : ℤ, D = T' * N - U' * F1 := ⟨_, rfl⟩
  rw [← hDdef] at hDpos
  obtain ⟨G, hGdef⟩ : ∃ G : ℤ, G = T' * (R - 1) ^ 2 - U' * ((E + 1) * R ^ 2 - (E + 2) * R) := ⟨_, rfl⟩
  have hD : (R - 1) ^ 2 * D = N * G - U' := by
    rw [hDdef, hGdef]; linear_combination (-U') * hFn0'
  have hprod : (D * P - T' * N) * (D * Q - T' * N) = T' * N * U' * F1 := by
    rw [hDdef]; linear_combination (-(T' * N - U' * F1)) * heq'
  have hXpos := X_pos2 T' N U' F1 D P Q hDdef hTN hPZ hQZ heq' hprod0
  have hYpos := X_pos2 T' N U' F1 D Q P hDdef hTN hQZ hPZ (by linear_combination heq') hprod0
  rcases le_total (D * P - T' * N) (D * Q - T' * N) with hle | hle
  · exact core2 R E N T' U' F1 D G _ _ P Q A M hRZ hEZ hTZ hUZ hFn0' hD hGdef hDpos rfl rfl
      hXpos hle hprod hPZ hAZ hsPZ hMZ hMNZ
  · exact core2 R E N T' U' F1 D G _ _ Q P A M hRZ hEZ hTZ hUZ hFn0' hD hGdef hDpos rfl rfl
      hYpos hle (by rw [← hprod]; ring) hQZ hAZ hsQZ hMZ hMNZ

/-- Mixed non-squarefree cofactors with exactly two distinct primes, outside both families (no prime power `r^e` of `m` with a huge prime or a huge exponent), give no fixed point. -/
def H1 : Prop := ∀ m p q : ℕ, ¬ Squarefree m → m.primeFactors.card = 2 →
  (∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
    (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * m.divisors.card < p → 2 * m.divisors.card < q →
  (m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
    ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
      (m.factorization r = 1 → r % 3 = 2)) →
  (∀ r e s : ℕ, r.Prime → 3 ≤ e → ¬ r ∣ s → m = r ^ e * s →
    r < 128 * (4 * m.divisors.card + 1) * (e + 1) * s * (∑ d ∈ s.divisors, d * d.divisors.card) + 2) →
  (∀ r e s c : ℕ, r.Prime → ¬ r ∣ s → ¬ r ∣ ∑ d ∈ s.divisors, d * d.divisors.card → m = r ^ e * s →
    16 * (e + 1) * ((4 * m.divisors.card + 1) * s) * (4 * ∑ d ∈ s.divisors, d * d.divisors.card) < r ^ c →
    r ^ e ≤ 64 * (e + 1) * ((4 * m.divisors.card + 1) * s) ^ 2 *
      (4 * ∑ d ∈ s.divisors, d * d.divisors.card) * r ^ 6 * r ^ (c + 1)) →
  (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
    (4 * m.divisors.card + 1) * m * p * q

/-- Mixed non-squarefree cofactors with at least three distinct primes, outside both families (no prime power `r^e` of `m` with a huge prime or a huge exponent), give no fixed point. -/
def H2 : Prop := ∀ m p q : ℕ, ¬ Squarefree m → 3 ≤ m.primeFactors.card →
  (∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
    (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * m.divisors.card < p → 2 * m.divisors.card < q →
  (m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
    ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
      (m.factorization r = 1 → r % 3 = 2)) →
  (∀ r e s : ℕ, r.Prime → 3 ≤ e → ¬ r ∣ s → m = r ^ e * s →
    r < 128 * (4 * m.divisors.card + 1) * (e + 1) * s * (∑ d ∈ s.divisors, d * d.divisors.card) + 2) →
  (∀ r e s c : ℕ, r.Prime → ¬ r ∣ s → ¬ r ∣ ∑ d ∈ s.divisors, d * d.divisors.card → m = r ^ e * s →
    16 * (e + 1) * ((4 * m.divisors.card + 1) * s) * (4 * ∑ d ∈ s.divisors, d * d.divisors.card) < r ^ c →
    r ^ e ≤ 64 * (e + 1) * ((4 * m.divisors.card + 1) * s) ^ 2 *
      (4 * ∑ d ∈ s.divisors, d * d.divisors.card) * r ^ 6 * r ^ (c + 1)) →
  (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
    (4 * m.divisors.card + 1) * m * p * q

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 m p q hsq hcard hrm hp hq hmp hmq hpq hpgt hqgt h3
  have hm0 : m ≠ 0 := by rintro rfl; simp at hcard
  by_cases hfam : ∃ r e s : ℕ, r.Prime ∧ 3 ≤ e ∧ ¬ r ∣ s ∧ m = r ^ e * s ∧
      128 * (4 * m.divisors.card + 1) * (e + 1) * s * (∑ d ∈ s.divisors, d * d.divisors.card) + 2 ≤ r
  · obtain ⟨r, e, s, hr, he, hrs, hm, hb⟩ := hfam
    have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; exact hm0 hm)
    subst hm
    exact family r e s p q hr he hs hrs hb
  by_cases hfam2 : ∃ r e s c : ℕ, r.Prime ∧ ¬ r ∣ s ∧ ¬ r ∣ ∑ d ∈ s.divisors, d * d.divisors.card ∧
      m = r ^ e * s ∧
      16 * (e + 1) * ((4 * m.divisors.card + 1) * s) * (4 * ∑ d ∈ s.divisors, d * d.divisors.card) < r ^ c ∧
      64 * (e + 1) * ((4 * m.divisors.card + 1) * s) ^ 2 *
        (4 * ∑ d ∈ s.divisors, d * d.divisors.card) * r ^ 6 * r ^ (c + 1) < r ^ e
  · obtain ⟨r, e, s, c, hr, hrs, hrF, hm, hc, hb⟩ := hfam2
    have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; exact hm0 hm)
    subst hm
    exact family2 r e s c p q hr hs hrs hrF hc hb
  push_neg at hfam hfam2
  have hf1 : ∀ r e s : ℕ, r.Prime → 3 ≤ e → ¬ r ∣ s → m = r ^ e * s →
      r < 128 * (4 * m.divisors.card + 1) * (e + 1) * s * (∑ d ∈ s.divisors, d * d.divisors.card) + 2 :=
    fun r e s hr he hrs hm => hfam r e s hr he hrs hm
  have hf2 : ∀ r e s c : ℕ, r.Prime → ¬ r ∣ s → ¬ r ∣ ∑ d ∈ s.divisors, d * d.divisors.card →
      m = r ^ e * s →
      16 * (e + 1) * ((4 * m.divisors.card + 1) * s) * (4 * ∑ d ∈ s.divisors, d * d.divisors.card) < r ^ c →
      r ^ e ≤ 64 * (e + 1) * ((4 * m.divisors.card + 1) * s) ^ 2 *
        (4 * ∑ d ∈ s.divisors, d * d.divisors.card) * r ^ 6 * r ^ (c + 1) :=
    fun r e s c hr hrs hrF hm hc => hfam2 r e s c hr hrs hrF hm hc
  rcases (show m.primeFactors.card = 2 ∨ 3 ≤ m.primeFactors.card by omega) with h | h
  · exact h1 m p q hsq h hrm hp hq hmp hmq hpq hpgt hqgt h3 hf1 hf2
  · exact h2 m p q hsq h hrm hp hq hmp hmq hpq hpgt hqgt h3 hf1 hf2

end OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1
