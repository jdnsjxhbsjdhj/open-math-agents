import OMAReductions.R_integral_abundancy_quotient_consecutive_integers_R1_H4_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Proof of `OMA.R_integral_abundancy_quotient_consecutive_integers_R1_H4_R1.H1`:
For every `n ≥ 2` with `9 * n ≤ σ 1 n`:
1. `n` has at least 35 distinct prime factors, because
   `σ 1 n / n < ∏_{p ∈ n.primeFactors} p / (p - 1) ≤ ∏_{i < 34} p_i / (p_i - 1) ≤ 9`.
2. `n > 2640613187108172385060527075832127439576877188692288659543713302176447365`,
   proved via the exact colossally-abundant Lagrange multiplier `λ = 1 / 833`,
   with all exponent checks and the final product bound verified using
   fixed-point rounded binary exponentiation in `ℕ`.
-/

open ArithmeticFunction Finset
open scoped sigma

namespace OMAIntAbundH4R1H1

private def b : ℕ := 4379
private def Q64 : ℕ := 2 ^ 64
private def target : ℕ := 7 * 10 ^ 297

private def exps : List (ℕ × ℕ) :=
  [
    (2, 11), (3, 7), (5, 4), (7, 3), (11, 3), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2),
    (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1),
    (73, 1), (79, 1), (83, 1), (89, 1), (97, 1), (101, 1), (103, 1), (107, 1), (109, 1), (113, 1),
    (127, 1), (131, 1), (137, 1), (139, 1), (149, 1), (151, 1), (157, 1), (163, 1), (167, 1), (173, 1),
    (179, 1), (181, 1), (191, 1), (193, 1), (197, 1), (199, 1), (211, 1), (223, 1), (227, 1), (229, 1),
    (233, 1), (239, 1), (241, 1), (251, 1), (257, 1), (263, 1), (269, 1), (271, 1), (277, 1), (281, 1),
    (283, 1), (293, 1), (307, 1), (311, 1), (313, 1), (317, 1), (331, 1), (337, 1), (347, 1), (349, 1),
    (353, 1), (359, 1), (367, 1), (373, 1), (379, 1), (383, 1), (389, 1), (397, 1), (401, 1), (409, 1),
    (419, 1), (421, 1), (431, 1), (433, 1), (439, 1), (443, 1), (449, 1), (457, 1), (461, 1), (463, 1),
    (467, 1), (479, 1), (487, 1), (491, 1), (499, 1), (503, 1), (509, 1), (521, 1), (523, 1), (541, 1),
    (547, 1), (557, 1), (563, 1), (569, 1), (571, 1), (577, 1), (587, 1), (593, 1), (599, 1), (601, 1),
    (607, 1), (613, 1), (617, 1), (619, 1), (631, 1), (641, 1), (643, 1), (647, 1), (653, 1), (659, 1),
    (661, 1)
  ]

private def primes121 : List ℕ := exps.map Prod.fst
private def primes115 : List ℕ := primes121.take 115

private lemma ceil_div_mul_le {a c : ℕ} (hc : 0 < c) : a ≤ ((a + c - 1) / c) * c := by
  have hdiv := Nat.div_add_mod (a + c - 1) c
  have hmod := Nat.mod_lt (a + c - 1) hc
  rw [mul_comm] at hdiv
  omega

/-! ### Sum of divisors of a prime power -/

private def spp (p e : ℕ) : ℕ := ∑ i ∈ Finset.range (e + 1), p ^ i

private lemma sigma_prime_pow_eq_spp {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) = spp p e := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp [spp]

private lemma spp_succ (p e : ℕ) : spp p (e + 1) = spp p e + p ^ (e + 1) := by
  simp [spp, Finset.sum_range_succ]

private lemma spp_mul_pred_add_one (p e : ℕ) (hp : 1 ≤ p) :
    spp p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [spp]; omega
  | succ e ih =>
    rw [spp_succ, Nat.add_mul, Nat.add_right_comm, ih, pow_succ]
    zify [hp]
    ring

private lemma spp_mul_pred_lt (p e : ℕ) (hp : 1 ≤ p) :
    spp p e * (p - 1) < p * p ^ e := by
  have h := spp_mul_pred_add_one p e hp
  rw [pow_succ'] at h
  omega

private lemma spp_pos (p e : ℕ) : 0 < spp p e := by
  have : 1 ≤ spp p e := by
    calc 1 = p ^ 0 := by simp
      _ ≤ ∑ i ∈ Finset.range (e + 1), p ^ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ e))
  omega

private lemma spp_log_concave (p e : ℕ) (hp : 2 ≤ p) :
    spp p (e + 2) * spp p e ≤ spp p (e + 1) ^ 2 := by
  have hpm : 0 < p - 1 := by omega
  have h_eq : ∀ k, spp p k * (p - 1) = p ^ (k + 1) - 1 := fun k => by
    have := spp_mul_pred_add_one p k (by omega); omega
  have hpow : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
  have hpow2 : 1 ≤ p ^ (e + 2) := Nat.one_le_pow _ _ (by omega)
  have hpow3 : 1 ≤ p ^ (e + 3) := Nat.one_le_pow _ _ (by omega)
  suffices h : (spp p (e + 2) * (p - 1)) * (spp p e * (p - 1)) ≤
      (spp p (e + 1) * (p - 1)) ^ 2 by
    have h1 : (spp p (e + 2) * spp p e) * (p - 1) ^ 2 ≤
        (spp p (e + 1) ^ 2) * (p - 1) ^ 2 := by
      calc (spp p (e + 2) * spp p e) * (p - 1) ^ 2
          = (spp p (e + 2) * (p - 1)) * (spp p e * (p - 1)) := by ring
        _ ≤ (spp p (e + 1) * (p - 1)) ^ 2 := h
        _ = (spp p (e + 1) ^ 2) * (p - 1) ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hpm)
  rw [h_eq (e + 2), h_eq e, h_eq (e + 1)]
  zify [hpow, hpow2, hpow3]
  have h2 : (p : ℤ) ^ (e + 2) = (p : ℤ) ^ (e + 1) * (p : ℤ) := by ring
  have h3 : (p : ℤ) ^ (e + 3) = (p : ℤ) ^ (e + 1) * (p : ℤ) ^ 2 := by ring
  nlinarith [sq_nonneg ((p : ℤ) - 1), h2, h3]

/-! ### Multiplicativity of `σ 1` on `n.factorization` -/

private lemma sigma_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
  have h1 : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    have := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this.symm
  conv_lhs => rw [h1]
  have hmul : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      σ 1 (∏ p ∈ S, p ^ n.factorization p) = ∏ p ∈ S, σ 1 (p ^ n.factorization p) := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hap : a.Prime := hS a (Finset.mem_cons_self _ _)
      have hsp : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_cons_of_mem hp)
      have hcop : Nat.Coprime (a ^ n.factorization a) (∏ p ∈ s, p ^ n.factorization p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hne : a ≠ p := fun heq => ha (heq ▸ hp)
        exact ((Nat.coprime_primes hap (hsp p hp)).mpr hne).pow _ _
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ih hsp]
  exact hmul n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma nat_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
  have := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at this
  exact this.symm

/-! ### Fixed-point rounded binary exponentiation -/

private def mulUp (Q a c : ℕ) : ℕ := (a * c + Q - 1) / Q
private def mulDn (Q a c : ℕ) : ℕ := (a * c) / Q

private lemma mulUp_spec {Q a c x1 y1 x2 y2 : ℕ} (hQ : 0 < Q)
    (h1 : x1 * Q ≤ a * y1) (h2 : x2 * Q ≤ c * y2) :
    (x1 * x2) * Q ≤ mulUp Q a c * (y1 * y2) := by
  have hQmul : a * c ≤ mulUp Q a c * Q := ceil_div_mul_le hQ
  have hmul : (x1 * x2) * (Q * Q) ≤ (a * c) * (y1 * y2) := by
    calc (x1 * x2) * (Q * Q) = (x1 * Q) * (x2 * Q) := by ring
      _ ≤ (a * y1) * (c * y2) := Nat.mul_le_mul h1 h2
      _ = (a * c) * (y1 * y2) := by ring
  have hfin : (x1 * x2) * Q * Q ≤ mulUp Q a c * (y1 * y2) * Q := by
    calc (x1 * x2) * Q * Q = (x1 * x2) * (Q * Q) := by ring
      _ ≤ (a * c) * (y1 * y2) := hmul
      _ ≤ (mulUp Q a c * Q) * (y1 * y2) := Nat.mul_le_mul_right _ hQmul
      _ = mulUp Q a c * (y1 * y2) * Q := by ring
  exact Nat.le_of_mul_le_mul_right hfin hQ

private lemma mulDn_spec {Q a c x1 y1 x2 y2 : ℕ} (hQ : 0 < Q)
    (h1 : a * y1 ≤ x1 * Q) (h2 : c * y2 ≤ x2 * Q) :
    mulDn Q a c * (y1 * y2) ≤ (x1 * x2) * Q := by
  have hQmul : mulDn Q a c * Q ≤ a * c := by
    unfold mulDn; rw [mul_comm]; exact Nat.mul_div_le (a * c) Q
  have hmul : (a * c) * (y1 * y2) ≤ (x1 * x2) * (Q * Q) := by
    calc (a * c) * (y1 * y2) = (a * y1) * (c * y2) := by ring
      _ ≤ (x1 * Q) * (x2 * Q) := Nat.mul_le_mul h1 h2
      _ = (x1 * x2) * (Q * Q) := by ring
  have hfin : mulDn Q a c * (y1 * y2) * Q ≤ (x1 * x2) * Q * Q := by
    calc mulDn Q a c * (y1 * y2) * Q = (mulDn Q a c * Q) * (y1 * y2) := by ring
      _ ≤ (a * c) * (y1 * y2) := Nat.mul_le_mul_right _ hQmul
      _ ≤ (x1 * x2) * (Q * Q) := hmul
      _ = (x1 * x2) * Q * Q := by ring
  exact Nat.le_of_mul_le_mul_right hfin hQ

private def powUpAux (Q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, k, base, acc =>
    if k = 0 then acc
    else if k % 2 = 1 then
      powUpAux Q fuel (k / 2) (mulUp Q base base) (mulUp Q acc base)
    else
      powUpAux Q fuel (k / 2) (mulUp Q base base) acc

private def powDnAux (Q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, k, base, acc =>
    if k = 0 then acc
    else if k % 2 = 1 then
      powDnAux Q fuel (k / 2) (mulDn Q base base) (mulDn Q acc base)
    else
      powDnAux Q fuel (k / 2) (mulDn Q base base) acc

private lemma powUpAux_spec {Q : ℕ} (hQ : 0 < Q) :
    ∀ fuel k base acc x y xn yn,
      k < 2 ^ fuel →
      x * Q ≤ base * y →
      xn * Q ≤ acc * yn →
      (x ^ k * xn) * Q ≤ powUpAux Q fuel k base acc * (y ^ k * yn)
  | 0, k, _, acc, x, y, xn, yn, hk, _, hacc => by
    have : k = 0 := by omega
    subst this
    simpa [powUpAux] using hacc
  | fuel + 1, k, base, acc, x, y, xn, yn, hk, hb, hacc => by
    unfold powUpAux
    split_ifs with h0 hodd
    · subst h0; simpa using hacc
    · have hk2 : k / 2 < 2 ^ fuel := by rw [pow_succ'] at hk; omega
      have hsq : (x * x) * Q ≤ mulUp Q base base * (y * y) := mulUp_spec hQ hb hb
      have hk_eq : k = 2 * (k / 2) + k % 2 := by omega
      have hacc' : (xn * x) * Q ≤ mulUp Q acc base * (yn * y) := mulUp_spec hQ hacc hb
      have hrec := powUpAux_spec hQ fuel (k / 2) (mulUp Q base base) (mulUp Q acc base)
        (x * x) (y * y) (xn * x) (yn * y) hk2 hsq hacc'
      have hx : (x * x) ^ (k / 2) * (xn * x) = x ^ k * xn := by
        conv_rhs => rw [hk_eq, hodd]
        rw [pow_add, pow_one, pow_mul, sq]; ring
      have hy : (y * y) ^ (k / 2) * (yn * y) = y ^ k * yn := by
        conv_rhs => rw [hk_eq, hodd]
        rw [pow_add, pow_one, pow_mul, sq]; ring
      rwa [hx, hy] at hrec
    · have hk2 : k / 2 < 2 ^ fuel := by rw [pow_succ'] at hk; omega
      have hsq : (x * x) * Q ≤ mulUp Q base base * (y * y) := mulUp_spec hQ hb hb
      have hk_eq : k = 2 * (k / 2) + k % 2 := by omega
      have hrec := powUpAux_spec hQ fuel (k / 2) (mulUp Q base base) acc
        (x * x) (y * y) xn yn hk2 hsq hacc
      have heven : k % 2 = 0 := by omega
      have hx : (x * x) ^ (k / 2) * xn = x ^ k * xn := by
        conv_rhs => rw [hk_eq, heven]
        rw [add_zero, pow_mul, sq]
      have hy : (y * y) ^ (k / 2) * yn = y ^ k * yn := by
        conv_rhs => rw [hk_eq, heven]
        rw [add_zero, pow_mul, sq]
      rwa [hx, hy] at hrec

private lemma powDnAux_spec {Q : ℕ} (hQ : 0 < Q) :
    ∀ fuel k base acc x y xn yn,
      k < 2 ^ fuel →
      base * y ≤ x * Q →
      acc * yn ≤ xn * Q →
      powDnAux Q fuel k base acc * (y ^ k * yn) ≤ (x ^ k * xn) * Q
  | 0, k, _, acc, x, y, xn, yn, hk, _, hacc => by
    have : k = 0 := by omega
    subst this
    simpa [powDnAux] using hacc
  | fuel + 1, k, base, acc, x, y, xn, yn, hk, hb, hacc => by
    unfold powDnAux
    split_ifs with h0 hodd
    · subst h0; simpa using hacc
    · have hk2 : k / 2 < 2 ^ fuel := by rw [pow_succ'] at hk; omega
      have hsq : mulDn Q base base * (y * y) ≤ (x * x) * Q := mulDn_spec hQ hb hb
      have hk_eq : k = 2 * (k / 2) + k % 2 := by omega
      have hacc' : mulDn Q acc base * (yn * y) ≤ (xn * x) * Q := mulDn_spec hQ hacc hb
      have hrec := powDnAux_spec hQ fuel (k / 2) (mulDn Q base base) (mulDn Q acc base)
        (x * x) (y * y) (xn * x) (yn * y) hk2 hsq hacc'
      have hx : (x * x) ^ (k / 2) * (xn * x) = x ^ k * xn := by
        conv_rhs => rw [hk_eq, hodd]
        rw [pow_add, pow_one, pow_mul, sq]; ring
      have hy : (y * y) ^ (k / 2) * (yn * y) = y ^ k * yn := by
        conv_rhs => rw [hk_eq, hodd]
        rw [pow_add, pow_one, pow_mul, sq]; ring
      rwa [hx, hy] at hrec
    · have hk2 : k / 2 < 2 ^ fuel := by rw [pow_succ'] at hk; omega
      have hsq : mulDn Q base base * (y * y) ≤ (x * x) * Q := mulDn_spec hQ hb hb
      have hk_eq : k = 2 * (k / 2) + k % 2 := by omega
      have hrec := powDnAux_spec hQ fuel (k / 2) (mulDn Q base base) acc
        (x * x) (y * y) xn yn hk2 hsq hacc
      have heven : k % 2 = 0 := by omega
      have hx : (x * x) ^ (k / 2) * xn = x ^ k * xn := by
        conv_rhs => rw [hk_eq, heven]
        rw [add_zero, pow_mul, sq]
      have hy : (y * y) ^ (k / 2) * yn = y ^ k * yn := by
        conv_rhs => rw [hk_eq, heven]
        rw [add_zero, pow_mul, sq]
      rwa [hx, hy] at hrec

private lemma powUp_bound {Q k x y m : ℕ} (hQ : 0 < Q) (hy : 0 < y) (hk : k < 2 ^ 13)
    (h : powUpAux Q 13 k ((x * Q + y - 1) / y) Q ≤ m * Q) :
    x ^ k ≤ m * y ^ k := by
  have hb : x * Q ≤ ((x * Q + y - 1) / y) * y := ceil_div_mul_le hy
  have hspec := powUpAux_spec hQ 13 k ((x * Q + y - 1) / y) Q x y 1 1 hk hb (by simp)
  have h1 : x ^ k * Q ≤ (m * y ^ k) * Q := by
    calc x ^ k * Q = (x ^ k * 1) * Q := by simp
      _ ≤ powUpAux Q 13 k ((x * Q + y - 1) / y) Q * (y ^ k * 1) := hspec
      _ = powUpAux Q 13 k ((x * Q + y - 1) / y) Q * y ^ k := by simp
      _ ≤ (m * Q) * y ^ k := Nat.mul_le_mul_right _ h
      _ = (m * y ^ k) * Q := by ring
  exact Nat.le_of_mul_le_mul_right h1 hQ

private lemma powDn_bound {Q k x y m : ℕ} (hQ : 0 < Q) (hk : k < 2 ^ 13)
    (h : m * Q ≤ powDnAux Q 13 k ((x * Q) / y) Q) :
    m * y ^ k ≤ x ^ k := by
  have hb : ((x * Q) / y) * y ≤ x * Q := by
    rw [mul_comm]; exact Nat.mul_div_le (x * Q) y
  have hspec := powDnAux_spec hQ 13 k ((x * Q) / y) Q x y 1 1 hk hb (by simp)
  have h1 : m * y ^ k * Q ≤ x ^ k * Q := by
    calc m * y ^ k * Q = (m * Q) * y ^ k := by ring
      _ ≤ powDnAux Q 13 k ((x * Q) / y) Q * y ^ k := Nat.mul_le_mul_right _ h
      _ = powDnAux Q 13 k ((x * Q) / y) Q * (y ^ k * 1) := by simp
      _ ≤ (x ^ k * 1) * Q := hspec
      _ = x ^ k * Q := by simp
  exact Nat.le_of_mul_le_mul_right h1 hQ

/-! ### Unimodal Lagrange optimality for each prime -/

private def sppFast (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sppFast p e * p + 1

private lemma sppFast_eq (p e : ℕ) : sppFast p e = spp p e := by
  induction e with
  | zero => simp [sppFast, spp]
  | succ e ih =>
    simp only [sppFast, ih, spp]
    rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp [pow_succ, add_comm]

private lemma lagrange_step_mono (b : ℕ) {p e : ℕ} (hp : 2 ≤ p)
    (h : spp p (e + 1) ^ b ≤ p * (p * spp p e) ^ b) :
    spp p (e + 2) ^ b ≤ p * (p * spp p (e + 1)) ^ b := by
  have hlc := spp_log_concave p e hp
  have hpos : 0 < spp p e ^ b := Nat.pow_pos (spp_pos p e)
  suffices hmul : spp p (e + 2) ^ b * spp p e ^ b ≤ (p * (p * spp p (e + 1)) ^ b) * spp p e ^ b by
    exact Nat.le_of_mul_le_mul_right hmul hpos
  calc spp p (e + 2) ^ b * spp p e ^ b
      = (spp p (e + 2) * spp p e) ^ b := (mul_pow _ _ _).symm
    _ ≤ (spp p (e + 1) ^ 2) ^ b := Nat.pow_le_pow_left hlc b
    _ = spp p (e + 1) ^ b * spp p (e + 1) ^ b := by rw [sq, mul_pow]
    _ ≤ spp p (e + 1) ^ b * (p * (p * spp p e) ^ b) := Nat.mul_le_mul_left _ h
    _ = (p * (p * spp p (e + 1)) ^ b) * spp p e ^ b := by
        simp only [mul_pow]; ring

private lemma lagrange_step_anti (b : ℕ) {p e : ℕ} (hp : 2 ≤ p)
    (h : p * (p * spp p e) ^ b ≤ spp p (e + 1) ^ b) :
    ∀ k ≤ e, p * (p * spp p k) ^ b ≤ spp p (k + 1) ^ b := by
  induction e with
  | zero =>
    intro k hk
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [this]; exact h
  | succ e ih =>
    intro k hk
    by_cases heq : k = e + 1
    · rw [heq]; exact h
    · apply ih _ k (by omega)
      have hlc := spp_log_concave p e hp
      have hpos : 0 < spp p (e + 1) ^ b := Nat.pow_pos (spp_pos p (e + 1))
      suffices hmul : (p * (p * spp p e) ^ b) * spp p (e + 1) ^ b ≤
          spp p (e + 1) ^ b * spp p (e + 1) ^ b by
        exact Nat.le_of_mul_le_mul_right hmul hpos
      calc (p * (p * spp p e) ^ b) * spp p (e + 1) ^ b
          = (p * (p * spp p (e + 1)) ^ b) * spp p e ^ b := by simp only [mul_pow]; ring
        _ ≤ spp p (e + 2) ^ b * spp p e ^ b := Nat.mul_le_mul_right _ h
        _ = (spp p (e + 2) * spp p e) ^ b := (mul_pow _ _ _).symm
        _ ≤ (spp p (e + 1) ^ 2) ^ b := Nat.pow_le_pow_left hlc b
        _ = spp p (e + 1) ^ b * spp p (e + 1) ^ b := by rw [sq, mul_pow]

private lemma lagrange_opt_of_steps (b : ℕ) {p e0 : ℕ} (hp : 2 ≤ p)
    (hup : spp p (e0 + 1) ^ b ≤ p * (p * spp p e0) ^ b)
    (hdn : e0 = 0 ∨ p * (p * spp p (e0 - 1)) ^ b ≤ spp p e0 ^ b) :
    ∀ e : ℕ, spp p e ^ b * p ^ (e0 * (b + 1)) ≤ spp p e0 ^ b * p ^ (e * (b + 1)) := by
  have hup_all : ∀ k, e0 ≤ k → spp p (k + 1) ^ b ≤ p * (p * spp p k) ^ b := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hup
    | succ k _ ih => exact lagrange_step_mono b hp ih
  intro e
  rcases le_or_gt e0 e with hge | hlt
  · induction e, hge using Nat.le_induction with
    | base => exact le_rfl
    | succ e he ih =>
      have hstep := hup_all e he
      have hpow_step : p ^ ((e + 1) * (b + 1)) = p ^ (e * (b + 1)) * (p * p ^ b) := by
        rw [Nat.succ_mul, pow_add, pow_succ']
      have hpos : 0 < spp p e ^ b := Nat.pow_pos (spp_pos p e)
      suffices hmul : spp p (e + 1) ^ b * p ^ (e0 * (b + 1)) * spp p e ^ b ≤
          spp p e0 ^ b * p ^ ((e + 1) * (b + 1)) * spp p e ^ b by
        exact Nat.le_of_mul_le_mul_right hmul hpos
      calc spp p (e + 1) ^ b * p ^ (e0 * (b + 1)) * spp p e ^ b
          = spp p (e + 1) ^ b * (spp p e ^ b * p ^ (e0 * (b + 1))) := by ring
        _ ≤ (p * (p * spp p e) ^ b) * (spp p e0 ^ b * p ^ (e * (b + 1))) :=
            Nat.mul_le_mul hstep ih
        _ = spp p e0 ^ b * (p ^ (e * (b + 1)) * (p * p ^ b)) * spp p e ^ b := by
            simp only [mul_pow]; ring
        _ = spp p e0 ^ b * p ^ ((e + 1) * (b + 1)) * spp p e ^ b := by rw [← hpow_step]
  · rcases hdn with rfl | hdn'
    · omega
    · have hdn_all := lagrange_step_anti b hp
        (show p * (p * spp p (e0 - 1)) ^ b ≤ spp p ((e0 - 1) + 1) ^ b by
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ e0)])
      have haux : ∀ d, e + d ≤ e0 →
          spp p e ^ b * p ^ ((e + d) * (b + 1)) ≤ spp p (e + d) ^ b * p ^ (e * (b + 1)) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
          have hstep := hdn_all (e + d) (by omega)
          have hstep' : p * (p * spp p (e + d)) ^ b ≤ spp p (e + d + 1) ^ b := by
            convert hstep using 2
          have hpow_step : p ^ ((e + (d + 1)) * (b + 1)) = p ^ ((e + d) * (b + 1)) * (p * p ^ b) := by
            rw [show e + (d + 1) = (e + d) + 1 by omega, Nat.succ_mul, pow_add, pow_succ']
          have hpos : 0 < spp p (e + d) ^ b := Nat.pow_pos (spp_pos p (e + d))
          suffices hmul : spp p e ^ b * p ^ ((e + (d + 1)) * (b + 1)) * spp p (e + d) ^ b ≤
              spp p (e + (d + 1)) ^ b * p ^ (e * (b + 1)) * spp p (e + d) ^ b by
            exact Nat.le_of_mul_le_mul_right hmul hpos
          calc spp p e ^ b * p ^ ((e + (d + 1)) * (b + 1)) * spp p (e + d) ^ b
              = (spp p e ^ b * p ^ ((e + d) * (b + 1))) * (p * (p * spp p (e + d)) ^ b) := by
                rw [hpow_step]; simp only [mul_pow]; ring
            _ ≤ (spp p (e + d) ^ b * p ^ (e * (b + 1))) * spp p (e + d + 1) ^ b :=
                Nat.mul_le_mul (ih (by omega)) hstep'
            _ = spp p (e + (d + 1)) ^ b * p ^ (e * (b + 1)) * spp p (e + d) ^ b := by
                rw [show e + (d + 1) = e + d + 1 by omega]; ring
      have hres := haux (e0 - e) (by omega)
      rwa [Nat.add_sub_of_le (le_of_lt hlt)] at hres

private def checkUpPair (pe : ℕ × ℕ) : Bool :=
  let p := pe.1
  let e0 := pe.2
  let a := sppFast p (e0 + 1)
  let c := p * sppFast p e0
  let u := (a * Q64 + c - 1) / c
  powUpAux Q64 13 b u Q64 ≤ p * Q64

private def checkDnPair (pe : ℕ × ℕ) : Bool :=
  let p := pe.1
  let e0 := pe.2
  let a := sppFast p e0
  let c := p * sppFast p (e0 - 1)
  let d := (a * Q64) / c
  p * Q64 ≤ powDnAux Q64 13 b d Q64

private lemma all_checkUp : exps.all checkUpPair = true := by decide +kernel
private lemma all_checkDn : exps.all checkDnPair = true := by decide +kernel

private lemma exps_opt {p e0 : ℕ} (hmem : (p, e0) ∈ exps) (hp : 2 ≤ p) :
    ∀ e : ℕ, spp p e ^ b * p ^ (e0 * (b + 1)) ≤ spp p e0 ^ b * p ^ (e * (b + 1)) := by
  have hQ : 0 < Q64 := by unfold Q64; positivity
  have hk : b < 2 ^ 13 := by decide +kernel
  have hup_b := List.all_eq_true.mp all_checkUp (p, e0) hmem
  have hdn_b := List.all_eq_true.mp all_checkDn (p, e0) hmem
  simp only [checkUpPair, decide_eq_true_eq, sppFast_eq] at hup_b
  simp only [checkDnPair, decide_eq_true_eq, sppFast_eq] at hdn_b
  have hup : spp p (e0 + 1) ^ b ≤ p * (p * spp p e0) ^ b :=
    powUp_bound hQ (Nat.mul_pos (by omega) (spp_pos p e0)) hk hup_b
  have hdn : p * (p * spp p (e0 - 1)) ^ b ≤ spp p e0 ^ b :=
    powDn_bound hQ hk hdn_b
  exact lagrange_opt_of_steps b hp hup (Or.inr hdn)

/-! ### Tail bound for primes `p ≥ 167` -/

private lemma check_tail_673 :
    powUpAux Q64 13 b ((673 * Q64 + 672 - 1) / 672) Q64 ≤ 673 * Q64 := by decide +kernel

private lemma tail_opt {p : ℕ} (hp : 673 ≤ p) :
    ∀ e : ℕ, spp p e ^ b ≤ p ^ (e * (b + 1)) := by
  have hQ : 0 < Q64 := by unfold Q64; positivity
  have h167 : (673 : ℕ) ^ b ≤ 673 * (672 : ℕ) ^ b :=
    powUp_bound hQ (by omega) (by decide +kernel) check_tail_673
  have hpb : p ^ b ≤ p * (p - 1) ^ b := by
    have hmono : p * 672 ≤ 673 * (p - 1) := by omega
    have hpow : p ^ b * 672 ^ b ≤ 673 ^ b * (p - 1) ^ b := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left hmono b
    have hpos : 0 < 672 ^ b := Nat.pow_pos (by omega)
    suffices hmul : p ^ b * 672 ^ b ≤ (p * (p - 1) ^ b) * 672 ^ b by
      exact Nat.le_of_mul_le_mul_right hmul hpos
    calc p ^ b * 672 ^ b ≤ 673 ^ b * (p - 1) ^ b := hpow
      _ ≤ (673 * 672 ^ b) * (p - 1) ^ b := Nat.mul_le_mul_right _ h167
      _ = (673 * (p - 1) ^ b) * 672 ^ b := by ring
      _ ≤ (p * (p - 1) ^ b) * 672 ^ b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
  intro e
  cases e with
  | zero => simp [spp]
  | succ e =>
    have hlt := le_of_lt (spp_mul_pred_lt p (e + 1) (by omega))
    have hpos : 0 < (p - 1) ^ b := Nat.pow_pos (by omega)
    suffices hmul : spp p (e + 1) ^ b * (p - 1) ^ b ≤ p ^ ((e + 1) * (b + 1)) * (p - 1) ^ b by
      exact Nat.le_of_mul_le_mul_right hmul hpos
    calc spp p (e + 1) ^ b * (p - 1) ^ b
        = (spp p (e + 1) * (p - 1)) ^ b := (mul_pow _ _ _).symm
      _ ≤ (p * p ^ (e + 1)) ^ b := Nat.pow_le_pow_left hlt b
      _ = p ^ b * p ^ ((e + 1) * b) := by rw [mul_pow, ← pow_mul]
      _ ≤ (p * (p - 1) ^ b) * p ^ ((e + 1) * b) := Nat.mul_le_mul_right _ hpb
      _ ≤ (p ^ (e + 1) * (p - 1) ^ b) * p ^ ((e + 1) * b) := by
          have : p ^ 1 ≤ p ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          simp only [pow_one] at this
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      _ = p ^ ((e + 1) * (b + 1)) * (p - 1) ^ b := by
          rw [Nat.mul_succ, pow_add]; ring

/-! ### Prime list properties -/

private lemma primes121_nodup : primes121.Nodup := by decide +kernel
private lemma primes115_sorted : primes115.Pairwise (· < ·) := by decide +kernel
private lemma primes115_length : primes115.length = 115 := by decide +kernel
private lemma primes115_head : primes115[0]'(by decide +kernel) = 2 := by decide +kernel
private lemma primes115_ge_two : primes115.all (fun q => decide (2 ≤ q)) = true := by decide +kernel
private lemma primes115_le_631 : primes115.all (fun q => decide (q ≤ 631)) = true := by decide +kernel
private lemma exps_ge_two : exps.all (fun pe => decide (2 ≤ pe.1)) = true := by decide +kernel

private def noPrimeGap (L : List ℕ) (M : ℕ) : Bool :=
  (List.range M).all fun m =>
    m < 2 || L.contains m || [2, 3, 5, 7, 11, 13, 17, 19, 23].any (fun d => decide (d < m) && decide (m % d = 0))

private lemma noPrimeGap_673 : noPrimeGap primes121 673 = true := by decide +kernel

private lemma prime_mem_primes121 {p : ℕ} (hp : p.Prime) (hle : p < 673) : p ∈ primes121 := by
  have h := List.all_eq_true.mp noPrimeGap_673 p (List.mem_range.mpr hle)
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true] at h
  rcases h with (h2 | hmem) | ⟨d, hd_mem, hd_lt, hd_dvd⟩
  · exfalso; have := hp.two_le; omega
  · exact hmem
  · exfalso
    have hd_pos : d ≠ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem; omega
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd_dvd) with rfl | rfl <;> omega

private lemma prime_mem_primes115 {p : ℕ} (hp : p.Prime) (hle : p ≤ 631) : p ∈ primes115 := by
  have hmem := prime_mem_primes121 hp (by omega)
  have hdrop : (primes121.drop 115).all (fun q => decide (641 ≤ q)) = true := by decide +kernel
  rw [← List.take_append_drop 115 primes121] at hmem
  rcases List.mem_append.mp hmem with h | h
  · exact h
  · exfalso
    have := List.all_eq_true.mp hdrop p h
    simp only [decide_eq_true_eq] at this
    omega

/-! ### Part 1: At least 116 distinct prime factors -/

private lemma ratio_mul_le {a b : ℕ} (hb : 2 ≤ b) (hab : b ≤ a) :
    a * (b - 1) ≤ b * (a - 1) := by
  zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
  nlinarith

private lemma sorted_prime_ge_primes115 (L : List ℕ) (hlen : L.length ≤ primes115.length)
    (hsort : L.Pairwise (· < ·)) (hpr : ∀ p ∈ L, p.Prime) :
    ∀ (i : ℕ) (hi : i < L.length),
      primes115[i]'(lt_of_lt_of_le hi hlen) ≤ L[i]'hi := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [primes115_head]
    exact (hpr (L[0]'hi) (List.getElem_mem hi)).two_le
  | succ i ih =>
    intro hi
    have hi' : i < L.length := by omega
    have hprev := ih hi'
    have hlt_L : L[i]'hi' < L[i + 1]'hi := List.pairwise_iff_getElem.mp hsort i (i + 1) hi' hi (by omega)
    by_contra hcon
    push Not at hcon
    have hbound : primes115[i + 1]'(lt_of_lt_of_le hi hlen) ≤ 631 := by
      have := List.all_eq_true.mp primes115_le_631 _ (List.getElem_mem (lt_of_lt_of_le hi hlen))
      simpa using this
    have hmem : L[i + 1]'hi ∈ primes115 :=
      prime_mem_primes115 (hpr _ (List.getElem_mem hi)) (by omega)
    obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem hmem
    have h1 : primes115[i]'(lt_of_lt_of_le hi' hlen) < primes115[t]'ht := by
      rw [hteq]; exact lt_of_le_of_lt hprev hlt_L
    have h2 : primes115[t]'ht < primes115[i + 1]'(lt_of_lt_of_le hi hlen) := by
      rw [hteq]; exact hcon
    have hit : i < t := by
      by_contra hc; push Not at hc
      rcases eq_or_lt_of_le hc with rfl | hgt
      · exact lt_irrefl _ h1
      · have := List.pairwise_iff_getElem.mp primes115_sorted t i ht (lt_of_lt_of_le hi' hlen) hgt
        omega
    have hti : t < i + 1 := by
      by_contra hc; push Not at hc
      rcases eq_or_lt_of_le hc with rfl | hgt
      · exact lt_irrefl _ h2
      · have := List.pairwise_iff_getElem.mp primes115_sorted (i + 1) t (lt_of_lt_of_le hi hlen) ht hgt
        omega
    omega

private lemma prod_ratio_le_of_pointwise :
    ∀ (A B : List ℕ) (hlen : A.length = B.length),
      (∀ i (hi : i < A.length), 2 ≤ A[i]'hi ∧ A[i]'hi ≤ B[i]'(hlen ▸ hi)) →
      B.prod * (A.map (· - 1)).prod ≤ A.prod * (B.map (· - 1)).prod
  | [], [], _, _ => by simp
  | a :: as, b :: bs, hlen, hpt => by
    have hlen' : as.length = bs.length := by simpa using hlen
    have h0 := hpt 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hrest := prod_ratio_le_of_pointwise as bs hlen' (fun i hi => by
      have := hpt (i + 1) (by simp; omega)
      simpa using this)
    have hhead : b * (a - 1) ≤ a * (b - 1) := ratio_mul_le h0.1 h0.2
    simp only [List.map_cons, List.prod_cons]
    calc (b * bs.prod) * ((a - 1) * (as.map (· - 1)).prod)
        = (b * (a - 1)) * (bs.prod * (as.map (· - 1)).prod) := by ring
      _ ≤ (a * (b - 1)) * (as.prod * (bs.map (· - 1)).prod) := Nat.mul_le_mul hhead hrest
      _ = (a * as.prod) * ((b - 1) * (bs.map (· - 1)).prod) := by ring

private lemma list_prod_pred_le : ∀ (L : List ℕ), (L.map (· - 1)).prod ≤ L.prod
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.sub_le x 1) (list_prod_pred_le xs)

private lemma take_ratio_le (L : List ℕ) (k : ℕ) :
    (L.take k).prod * (L.map (· - 1)).prod ≤ L.prod * ((L.take k).map (· - 1)).prod := by
  have h1 : (L.map (· - 1)).prod = ((L.take k).map (· - 1)).prod * ((L.drop k).map (· - 1)).prod := by
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  have h2 : L.prod = (L.take k).prod * (L.drop k).prod := by
    rw [← List.prod_append, List.take_append_drop]
  rw [h1, h2]
  calc (L.take k).prod * (((L.take k).map (· - 1)).prod * ((L.drop k).map (· - 1)).prod)
      = ((L.take k).prod * ((L.take k).map (· - 1)).prod) * ((L.drop k).map (· - 1)).prod := by ring
    _ ≤ ((L.take k).prod * ((L.take k).map (· - 1)).prod) * (L.drop k).prod :=
        Nat.mul_le_mul_left _ (list_prod_pred_le (L.drop k))
    _ = ((L.take k).prod * (L.drop k).prod) * ((L.take k).map (· - 1)).prod := by ring

private lemma primes115_ratio_le :
    7 * primes115.prod ≤ 81 * (primes115.map (· - 1)).prod := by decide +kernel

private lemma sigma_mul_pred_lt_mul_prod {n : ℕ} (hn : 2 ≤ n) :
    σ 1 n * (∏ p ∈ n.primeFactors, (p - 1)) < n * (∏ p ∈ n.primeFactors, p) := by
  have hne : n.primeFactors.Nonempty := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
  have hsigma := sigma_eq_prod_primeFactors (by omega : n ≠ 0)
  have hn_eq := nat_eq_prod_primeFactors (by omega : n ≠ 0)
  calc σ 1 n * (∏ p ∈ n.primeFactors, (p - 1))
      = (∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p)) * (∏ p ∈ n.primeFactors, (p - 1)) := by
        rw [hsigma]
    _ = ∏ p ∈ n.primeFactors, (σ 1 (p ^ n.factorization p) * (p - 1)) :=
        (Finset.prod_mul_distrib).symm
    _ < ∏ p ∈ n.primeFactors, (p ^ n.factorization p * p) := by
        refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hne
        · intro p hp
          have hp' := Nat.prime_of_mem_primeFactors hp
          rw [sigma_prime_pow_eq_spp hp']
          exact Nat.mul_pos (spp_pos _ _) (by have := hp'.two_le; omega)
        · intro p hp
          have hp' := Nat.prime_of_mem_primeFactors hp
          rw [sigma_prime_pow_eq_spp hp', mul_comm (p ^ n.factorization p) p]
          exact spp_mul_pred_lt p (n.factorization p) (by have := hp'.two_le; omega)
    _ = (∏ p ∈ n.primeFactors, p ^ n.factorization p) * (∏ p ∈ n.primeFactors, p) :=
        Finset.prod_mul_distrib
    _ = n * (∏ p ∈ n.primeFactors, p) := by rw [← hn_eq]

private lemma card_primeFactors_ge_116 {n : ℕ} (hn : 2 ≤ n) (h81 : 81 * n ≤ 7 * σ 1 n) :
    116 ≤ n.primeFactors.card := by
  by_contra hlt
  push Not at hlt
  have hcard : n.primeFactors.card ≤ 115 := by omega
  let L := n.primeFactors.sort (· ≤ ·)
  have hLlen : L.length = n.primeFactors.card := Finset.length_sort _
  have hLmem : ∀ p ∈ L, p ∈ n.primeFactors := fun p hp => (Finset.mem_sort _).mp hp
  have hLpr : ∀ p ∈ L, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hLmem p hp)
  have hLsort : L.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort n.primeFactors (· ≤ ·)
    have hnd := Finset.sort_nodup n.primeFactors (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
      have h2 := (List.nodup_iff_injective_getElem.mp hnd).ne
        (by intro heq; simp only [Fin.mk.injEq] at heq; omega : (⟨i, hi⟩ : Fin L.length) ≠ ⟨j, hj⟩)
      exact lt_of_le_of_ne h1 (by simpa using h2)
  have hLge := sorted_prime_ge_primes115 L (by rw [hLlen, primes115_length]; exact hcard) hLsort hLpr
  have hprod_p : L.prod = ∏ p ∈ n.primeFactors, p := by
    have h1 := List.prod_toFinset id (Finset.sort_nodup n.primeFactors (· ≤ ·))
    simp only [List.map_id_fun, id_eq] at h1
    rw [← h1]
    congr 1; ext p; simp
  have hprod_pm1 : (L.map (· - 1)).prod = ∏ p ∈ n.primeFactors, (p - 1) := by
    have h1 := List.prod_toFinset (· - 1) (Finset.sort_nodup n.primeFactors (· ≤ ·))
    rw [← h1]
    congr 1; ext p; simp
  have h1 : σ 1 n * (L.map (· - 1)).prod < n * L.prod := by
    rw [hprod_p, hprod_pm1]; exact sigma_mul_pred_lt_mul_prod hn
  have h2 : L.prod * ((primes115.take L.length).map (· - 1)).prod ≤
      (primes115.take L.length).prod * (L.map (· - 1)).prod := by
    refine prod_ratio_le_of_pointwise (primes115.take L.length) L
      (by rw [List.length_take, min_eq_left (by rw [hLlen, primes115_length]; exact hcard)]) ?_
    intro i hi
    have hiL : i < L.length := by
      rw [List.length_take, min_eq_left (by rw [hLlen, primes115_length]; exact hcard)] at hi
      exact hi
    have hi115 : i < primes115.length := by rw [primes115_length]; omega
    rw [List.getElem_take]
    refine ⟨?_, hLge i hiL⟩
    have := List.all_eq_true.mp primes115_ge_two (primes115[i]'hi115) (List.getElem_mem hi115)
    simpa using this
  have h3 : (primes115.take L.length).prod * (primes115.map (· - 1)).prod ≤
      primes115.prod * ((primes115.take L.length).map (· - 1)).prod := take_ratio_le primes115 L.length
  have hpos_t : 0 < ((primes115.take L.length).map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have := List.all_eq_true.mp primes115_ge_two p (List.mem_of_mem_take hp)
    simp only [decide_eq_true_eq] at this; omega
  have hpos_115 : 0 < (primes115.map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have := List.all_eq_true.mp primes115_ge_two p hp
    simp only [decide_eq_true_eq] at this; omega
  have h81L : 7 * L.prod ≤ 81 * (L.map (· - 1)).prod := by
    have hmul : (7 * L.prod) * ((primes115.take L.length).map (· - 1)).prod * (primes115.map (· - 1)).prod ≤
        (81 * (L.map (· - 1)).prod) * ((primes115.take L.length).map (· - 1)).prod * (primes115.map (· - 1)).prod := by
      calc (7 * L.prod) * ((primes115.take L.length).map (· - 1)).prod * (primes115.map (· - 1)).prod
          = 7 * (L.prod * ((primes115.take L.length).map (· - 1)).prod) * (primes115.map (· - 1)).prod := by ring
        _ ≤ 7 * ((primes115.take L.length).prod * (L.map (· - 1)).prod) * (primes115.map (· - 1)).prod :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 h2)
        _ = 7 * ((primes115.take L.length).prod * (primes115.map (· - 1)).prod) * (L.map (· - 1)).prod := by ring
        _ ≤ 7 * (primes115.prod * ((primes115.take L.length).map (· - 1)).prod) * (L.map (· - 1)).prod :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 h3)
        _ = (7 * primes115.prod) * ((primes115.take L.length).map (· - 1)).prod * (L.map (· - 1)).prod := by ring
        _ ≤ (81 * (primes115.map (· - 1)).prod) * ((primes115.take L.length).map (· - 1)).prod * (L.map (· - 1)).prod :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ primes115_ratio_le)
        _ = (81 * (L.map (· - 1)).prod) * ((primes115.take L.length).map (· - 1)).prod * (primes115.map (· - 1)).prod := by ring
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hmul hpos_115) hpos_t
  have : 81 * n * (L.map (· - 1)).prod < 81 * n * (L.map (· - 1)).prod := by
    calc 81 * n * (L.map (· - 1)).prod
        ≤ (7 * σ 1 n) * (L.map (· - 1)).prod := Nat.mul_le_mul_right _ h81
      _ = 7 * (σ 1 n * (L.map (· - 1)).prod) := by ring
      _ < 7 * (n * L.prod) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = n * (7 * L.prod) := by ring
      _ ≤ n * (81 * (L.map (· - 1)).prod) := Nat.mul_le_mul_left _ h81L
      _ = 81 * n * (L.map (· - 1)).prod := by ring
  exact lt_irrefl _ this

/-! ### Part 2: Size lower bound via `λ = 1 / 833` -/

private def S0 : ℕ := (exps.map fun pe => sppFast pe.1 pe.2).prod
private def N0 : ℕ := (exps.map fun pe => pe.1 ^ pe.2).prod

private lemma S0_pos : 0 < S0 := by decide +kernel
private lemma N0_pos : 0 < N0 := by decide +kernel

private lemma final_pow_check :
    powUpAux Q64 13 b ((7 * S0 * Q64 + 81 * N0 - 1) / (81 * N0)) Q64 * target < Q64 * N0 := by
  decide +kernel

private lemma S0_pow_target_lt : (7 * S0) ^ b * target < 81 ^ b * N0 ^ (b + 1) := by
  have hQ : 0 < Q64 := by unfold Q64; positivity
  have hb : (7 * S0) * Q64 ≤ (((7 * S0) * Q64 + 81 * N0 - 1) / (81 * N0)) * (81 * N0) :=
    ceil_div_mul_le (Nat.mul_pos (by omega) N0_pos)
  have hspec := powUpAux_spec hQ 13 b (((7 * S0) * Q64 + 81 * N0 - 1) / (81 * N0)) Q64
    (7 * S0) (81 * N0) 1 1 (by decide +kernel) hb (by simp)
  have h1 : (7 * S0) ^ b * Q64 ≤
      powUpAux Q64 13 b (((7 * S0) * Q64 + 81 * N0 - 1) / (81 * N0)) Q64 * (81 * N0) ^ b := by
    simpa using hspec
  have hmul : (7 * S0) ^ b * target * Q64 < 81 ^ b * N0 ^ (b + 1) * Q64 := by
    calc (7 * S0) ^ b * target * Q64
        = ((7 * S0) ^ b * Q64) * target := by ring
      _ ≤ (powUpAux Q64 13 b (((7 * S0) * Q64 + 81 * N0 - 1) / (81 * N0)) Q64 * (81 * N0) ^ b) * target :=
          Nat.mul_le_mul_right _ h1
      _ = (powUpAux Q64 13 b (((7 * S0) * Q64 + 81 * N0 - 1) / (81 * N0)) Q64 * target) * (81 * N0) ^ b := by ring
      _ < (Q64 * N0) * (81 * N0) ^ b :=
          Nat.mul_lt_mul_of_pos_right final_pow_check (Nat.pow_pos (Nat.mul_pos (by omega) N0_pos))
      _ = 81 ^ b * N0 ^ (b + 1) * Q64 := by
          rw [mul_pow, pow_succ']; ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma list_prod_eq_finset_prod (L : List (ℕ × ℕ)) (hnd : (L.map Prod.fst).Nodup)
    (f : ℕ → ℕ → ℕ) :
    (L.map fun pe => f pe.1 pe.2).prod =
      ∏ p ∈ (L.map Prod.fst).toFinset,
        f p ((L.find? (fun pe => pe.1 == p)).map Prod.snd |>.getD 0) := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.toFinset_cons] at hnd ⊢
    obtain ⟨hnot, htl_nd⟩ := hnd
    rw [List.prod_cons, Finset.prod_insert (by simpa using hnot)]
    congr 1
    · simp
    · rw [ih htl_nd]
      apply Finset.prod_congr rfl
      intro p hp
      have hne : hd.1 ≠ p := fun heq => hnot (heq ▸ List.mem_toFinset.mp hp)
      simp [beq_false_of_ne hne]

private lemma lagrange_global_bound_gen (B : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h_exps : ∀ {p e0 : ℕ}, (p, e0) ∈ exps → 2 ≤ p →
      ∀ e : ℕ, spp p e ^ B * p ^ (e0 * (B + 1)) ≤ spp p e0 ^ B * p ^ (e * (B + 1)))
    (h_tail : ∀ {p : ℕ}, 673 ≤ p → ∀ e : ℕ, spp p e ^ B ≤ p ^ (e * (B + 1))) :
    σ 1 n ^ B * N0 ^ (B + 1) ≤ S0 ^ B * n ^ (B + 1) := by
  let eOf : ℕ → ℕ := fun p => (exps.find? (fun pe => pe.1 == p)).map Prod.snd |>.getD 0
  have hS0 : S0 = ∏ p ∈ primes121.toFinset, spp p (eOf p) := by
    have h := list_prod_eq_finset_prod exps primes121_nodup spp
    have heq_map : (exps.map fun pe => sppFast pe.1 pe.2) = (exps.map fun pe => spp pe.1 pe.2) :=
      List.map_congr_left fun pe _ => sppFast_eq pe.1 pe.2
    rw [show S0 = (exps.map fun pe => sppFast pe.1 pe.2).prod from rfl, heq_map, h]
    rw [show primes121 = exps.map Prod.fst from rfl]
  have hN0 : N0 = ∏ p ∈ primes121.toFinset, p ^ (eOf p) := by
    rw [show primes121 = exps.map Prod.fst from rfl]
    exact list_prod_eq_finset_prod exps primes121_nodup (fun p e => p ^ e)
  let U : Finset ℕ := n.primeFactors ∪ primes121.toFinset
  have hsig_U : σ 1 n = ∏ p ∈ U, spp p (n.factorization p) := by
    have h1 : σ 1 n = ∏ p ∈ n.primeFactors, spp p (n.factorization p) := by
      rw [sigma_eq_prod_primeFactors (by omega : n ≠ 0)]
      exact Finset.prod_congr rfl fun p hp =>
        sigma_prime_pow_eq_spp (Nat.prime_of_mem_primeFactors hp) _
    rw [h1]
    exact Finset.prod_subset Finset.subset_union_left fun p _ hnot => by
      have : n.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hnot
      simp [this, spp]
  have hn_U : n = ∏ p ∈ U, p ^ (n.factorization p) := by
    conv_lhs => rw [nat_eq_prod_primeFactors (by omega : n ≠ 0)]
    exact Finset.prod_subset Finset.subset_union_left fun p _ hnot => by
      have : n.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hnot
      simp [this]
  have hfind_none : ∀ p, p ∉ primes121 → exps.find? (fun pe => pe.1 == p) = none := by
    intro p hnot
    rw [List.find?_eq_none]
    intro pe hpe
    simp only [beq_iff_eq]
    intro heq
    exact hnot (List.mem_map.mpr ⟨pe, hpe, heq⟩)
  have hS0_U : S0 = ∏ p ∈ U, spp p (eOf p) := by
    rw [hS0]
    exact Finset.prod_subset Finset.subset_union_right fun p _ hnot => by
      simp [eOf, hfind_none p (fun hm => hnot (List.mem_toFinset.mpr hm)), spp]
  have hN0_U : N0 = ∏ p ∈ U, p ^ (eOf p) := by
    rw [hN0]
    exact Finset.prod_subset Finset.subset_union_right fun p _ hnot => by
      simp [eOf, hfind_none p (fun hm => hnot (List.mem_toFinset.mpr hm))]
  calc σ 1 n ^ B * N0 ^ (B + 1)
      = (∏ p ∈ U, spp p (n.factorization p)) ^ B * (∏ p ∈ U, p ^ (eOf p)) ^ (B + 1) := by
          rw [hsig_U, hN0_U]
    _ = ∏ p ∈ U, (spp p (n.factorization p) ^ B * p ^ (eOf p * (B + 1))) := by
          rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun p _ => by rw [pow_mul]
    _ ≤ ∏ p ∈ U, (spp p (eOf p) ^ B * p ^ (n.factorization p * (B + 1))) := by
          apply Finset.prod_le_prod'
          intro p hpU
          by_cases hmem : p ∈ primes121
          · obtain ⟨pe, hpe, hpe1⟩ := List.mem_map.mp hmem
            have hfind : exps.find? (fun x => x.1 == p) = some pe := by
              have huniq : ∀ (L : List (ℕ × ℕ)), (L.map Prod.fst).Nodup → ∀ q ∈ L,
                  q.1 = p → L.find? (fun x => x.1 == p) = some q := by
                intro L hnd q hq hq1
                induction L with
                | nil => cases hq
                | cons hd tl ih =>
                  simp only [List.map_cons, List.nodup_cons] at hnd
                  simp only [List.find?_cons]
                  rcases List.mem_cons.mp hq with rfl | hq_tl
                  · simp [hq1]
                  · have hne : hd.1 ≠ p := fun heq => hnd.1 (heq ▸ hq1 ▸ List.mem_map_of_mem hq_tl)
                    simp [beq_false_of_ne hne, ih hnd.2 hq_tl]
              exact huniq exps primes121_nodup pe hpe hpe1
            have heOf : eOf p = pe.2 := by simp [eOf, hfind]
            rw [heOf]
            rcases pe with ⟨pa, ea⟩
            dsimp only at hpe1 heOf ⊢
            have hp2 : 2 ≤ pa := by simpa using List.all_eq_true.mp exps_ge_two (pa, ea) hpe
            subst hpe1
            exact h_exps hpe hp2 (n.factorization pa)
          · have hpr : p.Prime := by
              rcases Finset.mem_union.mp hpU with hpf | hp38
              · exact Nat.prime_of_mem_primeFactors hpf
              · exact absurd (List.mem_toFinset.mp hp38) hmem
            have hge673 : 673 ≤ p := by
              by_contra hlt; push Not at hlt
              exact hmem (prime_mem_primes121 hpr hlt)
            have heOf : eOf p = 0 := by simp [eOf, hfind_none p hmem]
            have hspp0 : spp p 0 = 1 := by simp [spp]
            rw [heOf, zero_mul, pow_zero, mul_one, hspp0, one_pow, one_mul]
            exact h_tail hge673 (n.factorization p)
    _ = (∏ p ∈ U, spp p (eOf p)) ^ B * (∏ p ∈ U, p ^ (n.factorization p)) ^ (B + 1) := by
          rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun p _ => by rw [pow_mul]
    _ = S0 ^ B * n ^ (B + 1) := by rw [← hS0_U, ← hn_U]

private lemma lagrange_global_bound {n : ℕ} (hn : 2 ≤ n) :
    σ 1 n ^ b * N0 ^ (b + 1) ≤ S0 ^ b * n ^ (b + 1) :=
  lagrange_global_bound_gen b hn (fun hmem hp => exps_opt hmem hp) (fun hp => tail_opt hp)

private lemma mul_pow_cancel_lemma (B S0 N0 target n sig : ℕ)
    (hn_pos : 0 < n) (h81 : 81 * n ≤ 7 * sig)
    (hglob : sig ^ B * N0 ^ (B + 1) ≤ S0 ^ B * n ^ (B + 1))
    (hfin : (7 * S0) ^ B * target < 81 ^ B * N0 ^ (B + 1)) :
    target < n := by
  have h81pow : 81 ^ B * n ^ B ≤ 7 ^ B * sig ^ B := by
    rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left h81 _
  have hcancel : 81 ^ B * N0 ^ (B + 1) ≤ (7 * S0) ^ B * n := by
    have hpos : 0 < n ^ B := Nat.pow_pos hn_pos
    suffices hmul : 81 ^ B * N0 ^ (B + 1) * n ^ B ≤ (7 * S0) ^ B * n * n ^ B by
      exact Nat.le_of_mul_le_mul_right hmul hpos
    calc 81 ^ B * N0 ^ (B + 1) * n ^ B
        = (81 ^ B * n ^ B) * N0 ^ (B + 1) := by ring
      _ ≤ (7 ^ B * sig ^ B) * N0 ^ (B + 1) := Nat.mul_le_mul_right _ h81pow
      _ = 7 ^ B * (sig ^ B * N0 ^ (B + 1)) := by ring
      _ ≤ 7 ^ B * (S0 ^ B * n ^ (B + 1)) := Nat.mul_le_mul_left _ hglob
      _ = (7 * S0) ^ B * n * n ^ B := by rw [mul_pow, pow_succ']; ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hfin hcancel)

end OMAIntAbundH4R1H1

theorem OMA.solution : OMA.R_integral_abundancy_quotient_consecutive_integers_R1_H4_R1.H1 := by
  intro n hn h81
  exact ⟨OMAIntAbundH4R1H1.mul_pow_cancel_lemma
      OMAIntAbundH4R1H1.b OMAIntAbundH4R1H1.S0 OMAIntAbundH4R1H1.N0
      OMAIntAbundH4R1H1.target n (σ 1 n)
      (by omega) h81
      (OMAIntAbundH4R1H1.lagrange_global_bound hn)
      OMAIntAbundH4R1H1.S0_pow_target_lt,
    OMAIntAbundH4R1H1.card_primeFactors_ge_116 hn h81⟩
