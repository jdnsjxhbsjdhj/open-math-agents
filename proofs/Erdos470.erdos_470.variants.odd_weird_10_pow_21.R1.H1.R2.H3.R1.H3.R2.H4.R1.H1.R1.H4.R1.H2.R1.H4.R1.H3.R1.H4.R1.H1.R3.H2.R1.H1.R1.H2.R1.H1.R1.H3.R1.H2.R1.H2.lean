import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
# Erdős Problem #470 (`odd_weird_10_pow_21`) — Cutoff-295 `H2` Closure

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2`:
`closes [(3, 2, true), (5, 2, true), (11, 2, false), (103, 1, false)] 295 4 (10 ^ 21)`.

## Attribution
- Erdős Problem #470 (odd weird numbers).
- Wenjie Fang, *Odd weird numbers up to 10^21* (2022, arXiv:2207.12906).
- Defining upstream reduction (`main 982f1a760e35`, blob `0dfc2621d8ddf05666fd9a129fdff2005e290b7c`).
- Reuses certified interval-seed lifting, 9-divisor `11`-power lifting, and bucketed small-excess
  kernel certificates from earlier accepted Erdős #470 proofs (cutoff-81 / cutoff-91).
-/

namespace Erdos470Cutoff295H2

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Divisor-sum arithmetic, parity, and unconditional prefix/tail bounds -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_zero (p : ℕ) : sigmaPE p 0 = 1 := rfl
private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = 1 + p := by simp [sigmaPE]
private lemma sigmaPE_two (p : ℕ) : sigmaPE p 2 = 1 + p + p ^ 2 := by simp [sigmaPE]

private lemma sigmaPE_succ_eq (p e : ℕ) : sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    have h1 : sigmaPE p (k + 2) = sigmaPE p (k + 1) + p ^ (k + 2) := rfl
    have h2 : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    calc sigmaPE p (k + 2) = sigmaPE p (k + 1) + p ^ (k + 2) := h1
      _ = (1 + p * sigmaPE p k) + p * p ^ (k + 1) := by rw [ih, pow_succ']
      _ = 1 + p * (sigmaPE p k + p ^ (k + 1)) := by ring
      _ = 1 + p * sigmaPE p (k + 1) := by rw [h2]

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    have : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    omega

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ k =>
    have : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    omega

private lemma sigmaPE_even_of_odd_odd {p e : ℕ} (hp : Odd p) (he : Odd e) :
    2 ∣ sigmaPE p e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero =>
    rw [show 2 * 0 + 1 = 1 by rfl, sigmaPE_one]
    rcases hp with ⟨m, rfl⟩
    exact ⟨m + 1, by ring⟩
  | succ m ih =>
    have hstep : sigmaPE p (2 * (m + 1) + 1) =
        sigmaPE p (2 * m + 1) + p ^ (2 * m + 2) + p ^ (2 * m + 3) := rfl
    rw [hstep]
    have h1 : Odd (p ^ (2 * m + 2)) := hp.pow
    have h2 : Odd (p ^ (2 * m + 3)) := hp.pow
    rcases ih with ⟨a, ha⟩
    rcases h1 with ⟨b, hb⟩
    rcases h2 with ⟨c, hc⟩
    exact ⟨a + b + c + 1, by omega⟩

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rfl

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    have hstep : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    rw [hstep, mul_add]
    have hpow : p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
    have hmul : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p * p ^ (k + 1) := by
      have : p - 1 + 1 = p := by omega
      calc (p - 1) * p ^ (k + 1) + p ^ (k + 1)
          = (p - 1 + 1) * p ^ (k + 1) := by ring
        _ = p * p ^ (k + 1) := by rw [this]
    omega

private lemma sigmaPE_mul_sub_le_of_le {b p : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    (b - 1) * sigmaPE p e < b * p ^ e := by
  have hp2 : 2 ≤ p := le_trans hb hbp
  have h1 : (p - 1) * sigmaPE p e < p * p ^ e := sigmaPE_mul_sub_lt hp2 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    zify [show 1 ≤ b by omega, show 1 ≤ p by omega]; nlinarith
  have h3 : (b - 1) * sigmaPE p e * p < b * p ^ e * p := by
    calc (b - 1) * sigmaPE p e * p
        = ((b - 1) * p) * sigmaPE p e := by ring
      _ ≤ (b * (p - 1)) * sigmaPE p e := Nat.mul_le_mul_right _ h2
      _ = b * ((p - 1) * sigmaPE p e) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = b * p ^ e * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sigmaPE_mul_ge_succ (p : ℕ) {e : ℕ} (he : 1 ≤ e) :
    p ^ (e - 1) * (p + 1) ≤ sigmaPE p e := by
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]
  have h1 : p ^ m ≤ sigmaPE p m := sigmaPE_ge_pow p m
  have h2 : sigmaPE p (m + 1) = sigmaPE p m + p ^ (m + 1) := rfl
  rw [h2, pow_succ]
  nlinarith

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * ∑ d ∈ b.divisors, d := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hgt : ∀ x ∈ l, p < x.1) (hprimes : ∀ x ∈ l, x.1.Prime) :
    Nat.Coprime p ((l.map fun (q, a) => q ^ a).prod) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd_p : hd.1.Prime := hprimes hd List.mem_cons_self
    have hne : p ≠ hd.1 := ne_of_lt (hgt hd List.mem_cons_self)
    have hcop1 : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd_p).mpr hne).pow_right hd.2
    exact hcop1.mul_right (ih (fun x hx => hgt x (List.mem_cons_of_mem _ hx))
      (fun x hx => hprimes x (List.mem_cons_of_mem _ hx)))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ ((l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod).divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hpr, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hpr (p, e) List.mem_cons_self
    have hgt : ∀ x ∈ tl, p < x.1 := (List.pairwise_cons.mp hpw).1
    have hpr_tl : ∀ x ∈ tl, x.1.Prime := fun x hx => hpr x (List.mem_cons_of_mem _ hx)
    have hpw_tl : tl.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp hpw).2
    have hcop : Nat.Coprime (p ^ e) ((tl.map fun (q, a) => q ^ a).prod) :=
      (coprime_prod_prime_pow hp hgt hpr_tl).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl hpr_tl hpw_tl]

private lemma mul_lt_mul_pos {a b c d : ℕ} (h1 : a < b) (h2 : c < d) (hb : 0 < b) (hc : 0 < c) :
    a * c < b * d :=
  lt_trans (Nat.mul_lt_mul_of_pos_right h1 hc) (Nat.mul_lt_mul_of_pos_left h2 hb)

private lemma prime_ge_307 {p : ℕ} (hp : p.Prime) (h : 295 ≤ p) : 307 ≤ p := by
  by_contra hlt
  have hcases : p = 295 ∨ p = 296 ∨ p = 297 ∨ p = 298 ∨ p = 299 ∨ p = 300 ∨
      p = 301 ∨ p = 302 ∨ p = 303 ∨ p = 304 ∨ p = 305 ∨ p = 306 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hp

private lemma prime_ge_311 {p : ℕ} (hp : p.Prime) (h : 309 ≤ p) : 311 ≤ p := by
  by_contra hlt
  have hcases : p = 309 ∨ p = 310 := by omega
  rcases hcases with rfl | rfl <;> norm_num at hp

private lemma prime_ge_317 {p : ℕ} (hp : p.Prime) (h : 315 ≤ p) : 317 ≤ p := by
  by_contra hlt
  have hcases : p = 315 ∨ p = 316 := by omega
  rcases hcases with rfl | rfl <;> norm_num at hp

private lemma sigma_B_lt (e11 e103 : ℕ) :
    229500 * (403 * sigmaPE 11 e11 * sigmaPE 103 e103) <
    456599 * (225 * 11 ^ e11 * 103 ^ e103) := by
  have h11 : 10 * sigmaPE 11 e11 < 11 * 11 ^ e11 := by simpa using sigmaPE_mul_sub_lt (p := 11) (by omega) e11
  have h103 : 102 * sigmaPE 103 e103 < 103 * 103 ^ e103 := by simpa using sigmaPE_mul_sub_lt (p := 103) (by omega) e103
  have h1 := mul_lt_mul_pos h11 h103 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have h2 := Nat.mul_lt_mul_of_pos_right h1 (show 0 < 225 * 403 by omega)
  calc 229500 * (403 * sigmaPE 11 e11 * sigmaPE 103 e103)
      = ((10 * sigmaPE 11 e11) * (102 * sigmaPE 103 e103)) * (225 * 403) := by ring
    _ < ((11 * 11 ^ e11) * (103 * 103 ^ e103)) * (225 * 403) := h2
    _ = 456599 * (225 * 11 ^ e11 * 103 ^ e103) := by ring

private lemma sigma_mul_10_lt_21n {B sB p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hBpos : 0 < B)
    (hB_lt : 229500 * sB < 456599 * B)
    (hp1 : 307 ≤ p1) (hp2 : 311 ≤ p2) (hp3 : 313 ≤ p3) (hp4 : 317 ≤ p4) :
    10 * (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
    21 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have h1 := sigmaPE_mul_sub_le_of_le (b := 307) (by omega) hp1 a1
  have h2 := sigmaPE_mul_sub_le_of_le (b := 311) (by omega) hp2 a2
  have h3 := sigmaPE_mul_sub_le_of_le (b := 313) (by omega) hp3 a3
  have h4 := sigmaPE_mul_sub_le_of_le (b := 317) (by omega) hp4 a4
  have h12 := mul_lt_mul_pos h1 h2 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have h123 := mul_lt_mul_pos h12 h3 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have h1234 := mul_lt_mul_pos h123 h4 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have hAll := mul_lt_mul_pos hB_lt h1234 (by positivity)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
      (Nat.mul_pos (by omega) (sigmaPE_pos _ _)))
      (Nat.mul_pos (by omega) (sigmaPE_pos _ _)))
      (Nat.mul_pos (by omega) (sigmaPE_pos _ _)))
  have hconst : 10 * (456599 * 307 * 311 * 313 * 317) ≤ 21 * (229500 * 306 * 310 * 312 * 316) := by decide
  have hmul : (229500 * 306 * 310 * 312 * 316) * (10 * (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) <
      (229500 * 306 * 310 * 312 * 316) * (21 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    calc (229500 * 306 * 310 * 312 * 316) * (10 * (sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4))
        = 10 * ((229500 * sB) * ((((306 * sigmaPE p1 a1) * (310 * sigmaPE p2 a2)) * (312 * sigmaPE p3 a3)) * (316 * sigmaPE p4 a4))) := by ring
      _ < 10 * ((456599 * B) * ((((307 * p1 ^ a1) * (311 * p2 ^ a2)) * (313 * p3 ^ a3)) * (317 * p4 ^ a4))) :=
          Nat.mul_lt_mul_of_pos_left hAll (by omega)
      _ = (10 * (456599 * 307 * 311 * 313 * 317)) * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
      _ ≤ (21 * (229500 * 306 * 310 * 312 * 316)) * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul_right _ hconst
      _ = (229500 * 306 * 310 * 312 * 316) * (21 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma p1_le_759_uncond {B sB p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hBpos : 0 < B)
    (hB_lt : 229500 * sB < 456599 * B)
    (hp1_odd : Odd p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 ≤ 759 := by
  by_contra hgt
  rcases hp1_odd with ⟨m, rfl⟩
  have h1 : 761 ≤ 2 * m + 1 := by omega
  have h2 : 763 ≤ p2 := by omega
  have h3 : 765 ≤ p3 := by omega
  have h4 : 767 ≤ p4 := by omega
  have s1 := sigmaPE_mul_sub_le_of_le (b := 761) (by omega) h1 a1
  have s2 := sigmaPE_mul_sub_le_of_le (b := 763) (by omega) h2 a2
  have s3 := sigmaPE_mul_sub_le_of_le (b := 765) (by omega) h3 a3
  have s4 := sigmaPE_mul_sub_le_of_le (b := 767) (by omega) h4 a4
  have s12 := mul_lt_mul_pos s1 s2 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have s123 := mul_lt_mul_pos s12 s3 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have s1234 := mul_lt_mul_pos s123 s4 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have sAll := mul_lt_mul_pos hB_lt s1234 (by positivity)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
      (Nat.mul_pos (by omega) (sigmaPE_pos _ _)))
      (Nat.mul_pos (by omega) (sigmaPE_pos _ _)))
      (Nat.mul_pos (by omega) (sigmaPE_pos _ _)))
  have hconst : 456599 * 761 * 763 * 765 * 767 ≤ 2 * 229500 * 760 * 762 * 764 * 766 := by decide
  have hcontr : (229500 * 760 * 762 * 764 * 766) * (2 * (B * (2 * m + 1) ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) <
      (229500 * 760 * 762 * 764 * 766) * (2 * (B * (2 * m + 1) ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by
    calc (229500 * 760 * 762 * 764 * 766) * (2 * (B * (2 * m + 1) ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
        < (229500 * 760 * 762 * 764 * 766) * (sB * sigmaPE (2 * m + 1) a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :=
          Nat.mul_lt_mul_of_pos_left hAb (by omega)
      _ = (229500 * sB) * ((((760 * sigmaPE (2 * m + 1) a1) * (762 * sigmaPE p2 a2)) * (764 * sigmaPE p3 a3)) * (766 * sigmaPE p4 a4)) := by ring
      _ < (456599 * B) * ((((761 * (2 * m + 1) ^ a1) * (763 * p2 ^ a2)) * (765 * p3 ^ a3)) * (767 * p4 ^ a4)) := sAll
      _ = (456599 * 761 * 763 * 765 * 767) * (B * (2 * m + 1) ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
      _ ≤ (2 * 229500 * 760 * 762 * 764 * 766) * (B * (2 * m + 1) ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul_right _ hconst
      _ = (229500 * 760 * 762 * 764 * 766) * (2 * (B * (2 * m + 1) ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
  exact lt_irrefl _ hcontr

private lemma abund_lo_strict2 {M sM lo p1 a1 p2 a2 : ℕ}
    (hlo : 2 ≤ lo) (h1 : lo ≤ p1) (h12 : p1 + 2 ≤ p2) (hsM : 0 < sM)
    (hAb : 2 * (M * p1 ^ a1 * p2 ^ a2) < sM * sigmaPE p1 a1 * sigmaPE p2 a2) :
    2 * M * (lo - 1) * (lo + 1) < sM * lo * (lo + 2) := by
  have hlo1 : 0 < lo - 1 := by omega
  have hlo0 : 0 < lo := by omega
  have hp1p : 0 < p1 := by omega
  have hp2p : 0 < p2 := by omega
  have h2 : lo + 2 ≤ p2 := by omega
  have s1 := sigmaPE_mul_sub_le_of_le hlo h1 a1
  have s2 := sigmaPE_mul_sub_le_of_le (b := lo + 2) (by omega) h2 a2
  have s12 := mul_lt_mul_pos s1 s2 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have hsub : lo + 2 - 1 = lo + 1 := by omega
  rw [hsub] at s12
  have hfin : (2 * M * (lo - 1) * (lo + 1)) * (p1 ^ a1 * p2 ^ a2) <
      (sM * lo * (lo + 2)) * (p1 ^ a1 * p2 ^ a2) := by
    calc (2 * M * (lo - 1) * (lo + 1)) * (p1 ^ a1 * p2 ^ a2)
        = ((lo - 1) * (lo + 1)) * (2 * (M * p1 ^ a1 * p2 ^ a2)) := by ring
      _ < ((lo - 1) * (lo + 1)) * (sM * sigmaPE p1 a1 * sigmaPE p2 a2) :=
          Nat.mul_lt_mul_of_pos_left hAb (by positivity)
      _ = sM * (((lo - 1) * sigmaPE p1 a1) * ((lo + 1) * sigmaPE p2 a2)) := by ring
      _ < sM * ((lo * p1 ^ a1) * ((lo + 2) * p2 ^ a2)) := Nat.mul_lt_mul_of_pos_left s12 hsM
      _ = (sM * lo * (lo + 2)) * (p1 ^ a1 * p2 ^ a2) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfin

private lemma abund_lo_strict3 {M sM lo p1 a1 p2 a2 p3 a3 : ℕ}
    (hlo : 2 ≤ lo) (h1 : lo ≤ p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (hsM : 0 < sM)
    (hAb : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    2 * M * (lo - 1) * (lo + 1) * (lo + 3) < sM * lo * (lo + 2) * (lo + 4) := by
  have hlo1 : 0 < lo - 1 := by omega
  have hlo0 : 0 < lo := by omega
  have hp1p : 0 < p1 := by omega
  have hp2p : 0 < p2 := by omega
  have hp3p : 0 < p3 := by omega
  have h2 : lo + 2 ≤ p2 := by omega
  have h3 : lo + 4 ≤ p3 := by omega
  have s1 := sigmaPE_mul_sub_le_of_le hlo h1 a1
  have s2 := sigmaPE_mul_sub_le_of_le (b := lo + 2) (by omega) h2 a2
  have s3 := sigmaPE_mul_sub_le_of_le (b := lo + 4) (by omega) h3 a3
  have s12 := mul_lt_mul_pos s1 s2 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have s123 := mul_lt_mul_pos s12 s3 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have hsub2 : lo + 2 - 1 = lo + 1 := by omega
  have hsub4 : lo + 4 - 1 = lo + 3 := by omega
  rw [hsub2, hsub4] at s123
  have hfin : (2 * M * (lo - 1) * (lo + 1) * (lo + 3)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      (sM * lo * (lo + 2) * (lo + 4)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    calc (2 * M * (lo - 1) * (lo + 1) * (lo + 3)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
        = ((lo - 1) * (lo + 1) * (lo + 3)) * (2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) := by ring
      _ < ((lo - 1) * (lo + 1) * (lo + 3)) * (sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :=
          Nat.mul_lt_mul_of_pos_left hAb (by positivity)
      _ = sM * ((((lo - 1) * sigmaPE p1 a1) * ((lo + 1) * sigmaPE p2 a2)) * ((lo + 3) * sigmaPE p3 a3)) := by ring
      _ < sM * (((lo * p1 ^ a1) * ((lo + 2) * p2 ^ a2)) * ((lo + 4) * p3 ^ a3)) :=
          Nat.mul_lt_mul_of_pos_left s123 hsM
      _ = (sM * lo * (lo + 2) * (lo + 4)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfin

private lemma abund_lo_strict4 {M sM lo p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hlo : 2 ≤ lo) (h1 : lo ≤ p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (hsM : 0 < sM)
    (hAb : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) < sM * lo * (lo + 2) * (lo + 4) * (lo + 6) := by
  have hlo1 : 0 < lo - 1 := by omega
  have hlo0 : 0 < lo := by omega
  have hp1p : 0 < p1 := by omega
  have hp2p : 0 < p2 := by omega
  have hp3p : 0 < p3 := by omega
  have hp4p : 0 < p4 := by omega
  have h2 : lo + 2 ≤ p2 := by omega
  have h3 : lo + 4 ≤ p3 := by omega
  have h4 : lo + 6 ≤ p4 := by omega
  have s1 := sigmaPE_mul_sub_le_of_le hlo h1 a1
  have s2 := sigmaPE_mul_sub_le_of_le (b := lo + 2) (by omega) h2 a2
  have s3 := sigmaPE_mul_sub_le_of_le (b := lo + 4) (by omega) h3 a3
  have s4 := sigmaPE_mul_sub_le_of_le (b := lo + 6) (by omega) h4 a4
  have s12 := mul_lt_mul_pos s1 s2 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have s123 := mul_lt_mul_pos s12 s3 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have s1234 := mul_lt_mul_pos s123 s4 (by positivity) (Nat.mul_pos (by omega) (sigmaPE_pos _ _))
  have hsub2 : lo + 2 - 1 = lo + 1 := by omega
  have hsub4 : lo + 4 - 1 = lo + 3 := by omega
  have hsub6 : lo + 6 - 1 = lo + 5 := by omega
  rw [hsub2, hsub4, hsub6] at s1234
  have hfin : (2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      (sM * lo * (lo + 2) * (lo + 4) * (lo + 6)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
    calc (2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
        = ((lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)) * (2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) := by ring
      _ < ((lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)) * (sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :=
          Nat.mul_lt_mul_of_pos_left hAb (by positivity)
      _ = sM * (((((lo - 1) * sigmaPE p1 a1) * ((lo + 1) * sigmaPE p2 a2)) * ((lo + 3) * sigmaPE p3 a3)) * ((lo + 5) * sigmaPE p4 a4)) := by ring
      _ < sM * ((((lo * p1 ^ a1) * ((lo + 2) * p2 ^ a2)) * ((lo + 4) * p3 ^ a3)) * ((lo + 6) * p4 ^ a4)) :=
          Nat.mul_lt_mul_of_pos_left s1234 hsM
      _ = (sM * lo * (lo + 2) * (lo + 4) * (lo + 6)) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfin

/- ### Part 2: Certified 26-divisor seed `27225`, `lift_pow11`, 5-prime lift, and `Δ ≥ 23` closure -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (acc : List (ℕ × ℕ)) (iv : ℕ × ℕ) : List (ℕ × ℕ) :=
  match acc with
  | [] => [iv]
  | (a, b) :: rest =>
    if iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {acc : List (ℕ × ℕ)} {iv : ℕ × ℕ}
    (hacc : ValidIvs S acc)
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t) :
    ValidIvs S (pushIv acc iv) := by
  cases acc with
  | nil =>
    intro j hj
    simp only [pushIv, List.mem_singleton] at hj
    subst hj; exact hiv
  | cons hd rest =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with hle
    · intro j hj t ht1 ht2
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hmem
      · by_cases htb : t ≤ b
        · exact hacc (a, b) List.mem_cons_self t ht1 htb
        · have ht_iv1 : iv.1 ≤ t := by omega
          have ht_iv2 : t ≤ iv.2 := by omega
          exact hiv t ht_iv1 ht_iv2
      · exact hacc j (List.mem_cons_of_mem _ hmem) t ht1 ht2
    · intro j hj t ht1 ht2
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hmem
      · exact hiv t ht1 ht2
      · exact hacc j (List.mem_cons.mpr hmem) t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _, acc => acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv acc y)
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv acc x)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv acc x)
    else mergeIvsRev fuel (x :: xs) ys (pushIv acc y)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, _, _, _, _, _, hacc => hacc
  | _ + 1, [], [], _, _, _, hacc => hacc
  | fuel + 1, [], y :: ys, acc, hxs, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv acc y) hxs
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv hacc (hys y List.mem_cons_self))
  | fuel + 1, x :: xs, [], acc, hxs, hys, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv acc x)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
      (validIvs_pushIv hacc (hxs x List.mem_cons_self))
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv acc x)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv hacc (hxs x List.mem_cons_self))
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv acc y)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv hacc (hys y List.mem_cons_self))

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  let shifted := ivs.map (fun iv => (iv.1 + x, iv.2 + x))
  (mergeIvsRev (ivs.length + shifted.length + 1) ivs shifted []).reverse

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (hvalid : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  have h1 : ValidIvs (insert x S) ivs := by
    intro iv hiv t ht1 ht2
    obtain ⟨T, hT, hsum⟩ := hvalid iv hiv t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hsum⟩
  have h2 : ValidIvs (insert x S) (ivs.map fun iv => (iv.1 + x, iv.2 + x)) := by
    intro iv hiv t ht1 ht2
    obtain ⟨iv0, hiv0, rfl⟩ := List.mem_map.mp hiv
    obtain ⟨T, hT, hsum⟩ := hvalid iv0 hiv0 (t - x) (by omega) (by omega)
    have hxT : x ∉ T := fun h => hx (hT h)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hxT, hsum]; omega
  have hnil : ValidIvs (insert x S) [] := fun _ h => absurd h (List.not_mem_nil)
  have hm := validIvs_mergeIvsRev (ivs.length + (ivs.map fun iv => (iv.1 + x, iv.2 + x)).length + 1)
    ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x)) [] h1 h2 hnil
  intro iv hiv
  exact hm iv (List.mem_reverse.mp hiv)

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs :
    ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private def checkSeed (B sumB : ℕ) (L : List ℕ) : Bool :=
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (B % d = 0) && decide (d < B)) &&
  decide (L.sum = sumB) &&
  ivs.any (fun iv => decide (iv.1 ≤ 23) && decide (sumB - 23 ≤ iv.2))

private lemma seed_sound {B sumB : ℕ} {L : List ℕ} (h : checkSeed B sumB L = true) :
    (∀ d ∈ L.toFinset, d ∣ B ∧ d < B) ∧
    ∑ d ∈ L.toFinset, d = sumB ∧
    ∀ t, 23 ≤ t → t ≤ sumB - 23 → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = t := by
  simp only [checkSeed, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hnd_b, hdvd_b⟩, hsum_eq⟩, ⟨iv, hiv_mem, hiv_lo, hiv_hi⟩⟩
  have hnd : L.Nodup := nodup_of_nodupBool hnd_b
  have hvalid := validIvs_subsetSumIvs L hnd
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have hmem : d ∈ L := List.mem_toFinset.mp hd
    have hpair := hdvd_b d hmem
    exact ⟨Nat.dvd_of_mod_eq_zero hpair.1, hpair.2⟩
  · rw [List.sum_toFinset _ hnd]; simpa using hsum_eq
  · intro t ht1 ht2
    exact hvalid iv hiv_mem t (le_trans hiv_lo ht1) (le_trans ht2 hiv_hi)

-- Stored descending so structural recursion in `subsetSumIvs` folds ascending (peak ≤ 7 intervals).
private def divs27225 : List ℕ :=
[
  9075, 5445, 3025, 2475, 1815, 1089, 825, 605, 495, 363, 275, 225, 165,
  121, 99, 75, 55, 45, 33, 25, 15, 11, 9, 5, 3, 1
]

private lemma seed_27225_ok : checkSeed 27225 26374 divs27225 = true := by decide +kernel

private lemma cov_insert_le {A : Finset ℕ} {L x : ℕ}
    (hx : x ∉ A)
    (hle : x + 2 * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ (∑ d ∈ insert x A, d) - L → ∃ T ⊆ insert x A, ∑ d ∈ T, d = t := by
  rw [Finset.sum_insert hx]
  intro t ht1 ht2
  by_cases hlow : t ≤ (∑ d ∈ A, d) - L
  · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x A), hs⟩
  · have htx_lo : L ≤ t - x := by omega
    have htx_hi : t - x ≤ (∑ d ∈ A, d) - L := by omega
    obtain ⟨T, hT, hs⟩ := hcov (t - x) htx_lo htx_hi
    have hxT : x ∉ T := fun h => hx (hT h)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hxT, hs]; omega

private lemma lift_pow11 (k : ℕ) :
    ∃ A : Finset ℕ,
      A ⊆ (225 * 11 ^ (2 + k)).properDivisors ∧
      26374 * (225 * 11 ^ (2 + k)) ≤ 27225 * (∑ d ∈ A, d) ∧
      ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A, d) - 23 → ∃ T ⊆ A, ∑ d ∈ T, d = t := by
  induction k with
  | zero =>
    obtain ⟨hel, hsum, hcov⟩ := seed_sound seed_27225_ok
    refine ⟨divs27225.toFinset, ?_, ?_, ?_⟩
    · intro d hd
      rw [Nat.mem_properDivisors]
      have h := hel d hd
      simpa using h
    · rw [hsum]; norm_num
    · rw [hsum]; exact hcov
  | succ m ih =>
    obtain ⟨Am, hAm_sub, hAm_rat, hAm_cov⟩ := ih
    set e := 2 + m
    have he_ge2 : 2 ≤ e := by omega
    have h11e_ge : 121 ≤ 11 ^ e := by
      calc 121 = 11 ^ 2 := by norm_num
        _ ≤ 11 ^ e := Nat.pow_le_pow_right (by omega) he_ge2
    have hpow_succ : 2 + (m + 1) = e + 1 := by omega
    have hpow_mul : 11 ^ (e + 1) = 11 * 11 ^ e := by rw [pow_succ']
    have hnot_11dvd_225 : ¬ 11 ∣ 225 := by decide
    have hnot_11pow : ¬ 11 ^ (e + 1) ∣ 225 * 11 ^ e := by
      intro hdvd
      rw [hpow_mul] at hdvd
      have hdvd' : 11 ^ e * 11 ∣ 11 ^ e * 225 := by simpa [mul_comm] using hdvd
      exact hnot_11dvd_225 ((mul_dvd_mul_iff_left (by positivity : (11 ^ e : ℕ) ≠ 0)).mp hdvd')
    have not_mem_Am : ∀ c : ℕ, c * 11 ^ (e + 1) ∉ Am := by
      intro c hmem
      have hdvd : c * 11 ^ (e + 1) ∣ 225 * 11 ^ e := (Nat.mem_properDivisors.mp (hAm_sub hmem)).1
      exact hnot_11pow (dvd_trans (dvd_mul_left _ c) hdvd)
    have top_not_Am : 225 * 11 ^ e ∉ Am := fun h => (Nat.mem_properDivisors.mp (hAm_sub h)).2.ne rfl
    have ne_mul : ∀ a b : ℕ, a ≠ b → a * 11 ^ (e + 1) ≠ b * 11 ^ (e + 1) := by
      intro a b hab heq
      exact hab (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 11 ^ (e + 1)) heq)
    have ne_top : ∀ c : ℕ, 225 * 11 ^ e ≠ c * 11 ^ (e + 1) := by
      intro c heq
      exact hnot_11pow ⟨c, by rw [heq, mul_comm]⟩
    -- Insert the 9 new proper divisors in 9 clean `cov_insert_le` steps
    set x1 := 1 * 11 ^ (e + 1)
    set x3 := 3 * 11 ^ (e + 1)
    set x5 := 5 * 11 ^ (e + 1)
    set x9 := 9 * 11 ^ (e + 1)
    set x15 := 15 * 11 ^ (e + 1)
    set xt := 225 * 11 ^ e
    set x25 := 25 * 11 ^ (e + 1)
    set x45 := 45 * 11 ^ (e + 1)
    set x75 := 75 * 11 ^ (e + 1)
    have hAm_ge : 217 * 11 ^ e ≤ ∑ d ∈ Am, d := by dsimp only [xt] at hAm_rat; omega
    have hnot1 : x1 ∉ Am := not_mem_Am 1
    set A1 := insert x1 Am
    have hS1 : ∑ d ∈ A1, d = (∑ d ∈ Am, d) + 11 * 11 ^ e := by
      rw [Finset.sum_insert hnot1]; dsimp only [x1]; rw [hpow_mul]; ring
    have hC1 : ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A1, d) - 23 → ∃ T ⊆ A1, ∑ d ∈ T, d = t :=
      cov_insert_le hnot1 (by dsimp only [x1]; rw [hpow_mul]; nlinarith) hAm_cov
    have hnot3 : x3 ∉ A1 := by
      simp only [A1, Finset.mem_insert, not_or]
      exact ⟨ne_mul 3 1 (by omega), not_mem_Am 3⟩
    set A2 := insert x3 A1
    have hS2 : ∑ d ∈ A2, d = (∑ d ∈ Am, d) + 44 * 11 ^ e := by
      rw [Finset.sum_insert hnot3, hS1]; dsimp only [x3]; rw [hpow_mul]; ring
    have hC2 : ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A2, d) - 23 → ∃ T ⊆ A2, ∑ d ∈ T, d = t :=
      cov_insert_le hnot3 (by rw [hS1]; dsimp only [x3]; rw [hpow_mul]; nlinarith) hC1
    have hnot5 : x5 ∉ A2 := by
      simp only [A2, A1, Finset.mem_insert, not_or]
      exact ⟨ne_mul 5 3 (by omega), ne_mul 5 1 (by omega), not_mem_Am 5⟩
    set A3 := insert x5 A2
    have hS3 : ∑ d ∈ A3, d = (∑ d ∈ Am, d) + 99 * 11 ^ e := by
      rw [Finset.sum_insert hnot5, hS2]; dsimp only [x5]; rw [hpow_mul]; ring
    have hC3 : ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A3, d) - 23 → ∃ T ⊆ A3, ∑ d ∈ T, d = t :=
      cov_insert_le hnot5 (by rw [hS2]; dsimp only [x5]; rw [hpow_mul]; nlinarith) hC2
    have hnot9 : x9 ∉ A3 := by
      simp only [A3, A2, A1, Finset.mem_insert, not_or]
      exact ⟨ne_mul 9 5 (by omega), ne_mul 9 3 (by omega), ne_mul 9 1 (by omega), not_mem_Am 9⟩
    set A4 := insert x9 A3
    have hS4 : ∑ d ∈ A4, d = (∑ d ∈ Am, d) + 198 * 11 ^ e := by
      rw [Finset.sum_insert hnot9, hS3]; dsimp only [x9]; rw [hpow_mul]; ring
    have hC4 : ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A4, d) - 23 → ∃ T ⊆ A4, ∑ d ∈ T, d = t :=
      cov_insert_le hnot9 (by rw [hS3]; dsimp only [x9]; rw [hpow_mul]; nlinarith) hC3
    have hnot15 : x15 ∉ A4 := by
      simp only [A4, A3, A2, A1, Finset.mem_insert, not_or]
      exact ⟨ne_mul 15 9 (by omega), ne_mul 15 5 (by omega), ne_mul 15 3 (by omega), ne_mul 15 1 (by omega), not_mem_Am 15⟩
    set A5 := insert x15 A4
    have hS5 : ∑ d ∈ A5, d = (∑ d ∈ Am, d) + 363 * 11 ^ e := by
      rw [Finset.sum_insert hnot15, hS4]; dsimp only [x15]; rw [hpow_mul]; ring
    have hC5 : ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A5, d) - 23 → ∃ T ⊆ A5, ∑ d ∈ T, d = t :=
      cov_insert_le hnot15 (by rw [hS4]; dsimp only [x15]; rw [hpow_mul]; nlinarith) hC4
    have hnott : xt ∉ A5 := by
      simp only [A5, A4, A3, A2, A1, Finset.mem_insert, not_or]
      exact ⟨ne_top 15, ne_top 9, ne_top 5, ne_top 3, ne_top 1, top_not_Am⟩
    set A6 := insert xt A5
    have hS6 : ∑ d ∈ A6, d = (∑ d ∈ Am, d) + 588 * 11 ^ e := by
      rw [Finset.sum_insert hnott, hS5]; dsimp only [xt]; ring
    have hC6 : ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A6, d) - 23 → ∃ T ⊆ A6, ∑ d ∈ T, d = t :=
      cov_insert_le hnott (by rw [hS5]; dsimp only [xt]; nlinarith) hC5
    have hnot25 : x25 ∉ A6 := by
      simp only [A6, A5, A4, A3, A2, A1, Finset.mem_insert, not_or]
      exact ⟨(ne_top 25).symm, ne_mul 25 15 (by omega), ne_mul 25 9 (by omega), ne_mul 25 5 (by omega), ne_mul 25 3 (by omega), ne_mul 25 1 (by omega), not_mem_Am 25⟩
    set A7 := insert x25 A6
    have hS7 : ∑ d ∈ A7, d = (∑ d ∈ Am, d) + 863 * 11 ^ e := by
      rw [Finset.sum_insert hnot25, hS6]; dsimp only [x25]; rw [hpow_mul]; ring
    have hC7 : ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A7, d) - 23 → ∃ T ⊆ A7, ∑ d ∈ T, d = t :=
      cov_insert_le hnot25 (by rw [hS6]; dsimp only [x25]; rw [hpow_mul]; nlinarith) hC6
    have hnot45 : x45 ∉ A7 := by
      simp only [A7, A6, A5, A4, A3, A2, A1, Finset.mem_insert, not_or]
      exact ⟨ne_mul 45 25 (by omega), (ne_top 45).symm, ne_mul 45 15 (by omega), ne_mul 45 9 (by omega), ne_mul 45 5 (by omega), ne_mul 45 3 (by omega), ne_mul 45 1 (by omega), not_mem_Am 45⟩
    set A8 := insert x45 A7
    have hS8 : ∑ d ∈ A8, d = (∑ d ∈ Am, d) + 1358 * 11 ^ e := by
      rw [Finset.sum_insert hnot45, hS7]; dsimp only [x45]; rw [hpow_mul]; ring
    have hC8 : ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A8, d) - 23 → ∃ T ⊆ A8, ∑ d ∈ T, d = t :=
      cov_insert_le hnot45 (by rw [hS7]; dsimp only [x45]; rw [hpow_mul]; nlinarith) hC7
    have hnot75 : x75 ∉ A8 := by
      simp only [A8, A7, A6, A5, A4, A3, A2, A1, Finset.mem_insert, not_or]
      exact ⟨ne_mul 75 45 (by omega), ne_mul 75 25 (by omega), (ne_top 75).symm, ne_mul 75 15 (by omega), ne_mul 75 9 (by omega), ne_mul 75 5 (by omega), ne_mul 75 3 (by omega), ne_mul 75 1 (by omega), not_mem_Am 75⟩
    set A9 := insert x75 A8
    have hS9 : ∑ d ∈ A9, d = (∑ d ∈ Am, d) + 2183 * 11 ^ e := by
      rw [Finset.sum_insert hnot75, hS8]; dsimp only [x75]; rw [hpow_mul]; ring
    have hC9 : ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A9, d) - 23 → ∃ T ⊆ A9, ∑ d ∈ T, d = t :=
      cov_insert_le hnot75 (by rw [hS8]; dsimp only [x75]; rw [hpow_mul]; nlinarith) hC8
    refine ⟨A9, ?_, ?_, hC9⟩
    · intro d hd
      rw [hpow_succ, Nat.mem_properDivisors]
      simp only [A9, A8, A7, A6, A5, A4, A3, A2, A1, Finset.mem_insert] at hd
      have hpos : 0 < 11 ^ (e + 1) := by positivity
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hAm_d
      · exact ⟨Nat.mul_dvd_mul_right (by decide : 75 ∣ 225) _, Nat.mul_lt_mul_of_pos_right (by omega) hpos⟩
      · exact ⟨Nat.mul_dvd_mul_right (by decide : 45 ∣ 225) _, Nat.mul_lt_mul_of_pos_right (by omega) hpos⟩
      · exact ⟨Nat.mul_dvd_mul_right (by decide : 25 ∣ 225) _, Nat.mul_lt_mul_of_pos_right (by omega) hpos⟩
      · refine ⟨⟨11, by dsimp only [xt]; rw [hpow_mul]; ring⟩, ?_⟩
        dsimp only [xt]; rw [hpow_mul]; nlinarith
      · exact ⟨Nat.mul_dvd_mul_right (by decide : 15 ∣ 225) _, Nat.mul_lt_mul_of_pos_right (by omega) hpos⟩
      · exact ⟨Nat.mul_dvd_mul_right (by decide : 9 ∣ 225) _, Nat.mul_lt_mul_of_pos_right (by omega) hpos⟩
      · exact ⟨Nat.mul_dvd_mul_right (by decide : 5 ∣ 225) _, Nat.mul_lt_mul_of_pos_right (by omega) hpos⟩
      · exact ⟨Nat.mul_dvd_mul_right (by decide : 3 ∣ 225) _, Nat.mul_lt_mul_of_pos_right (by omega) hpos⟩
      · exact ⟨Nat.mul_dvd_mul_right (by decide : 1 ∣ 225) _, Nat.mul_lt_mul_of_pos_right (by omega) hpos⟩
      · have hA' := Nat.mem_properDivisors.mp (hAm_sub hAm_d)
        refine ⟨dvd_trans hA'.1 ⟨11, by rw [hpow_mul]; ring⟩, ?_⟩
        dsimp only [xt] at hA'; rw [hpow_mul]; nlinarith
    · rw [hpow_succ, hpow_mul, hS9]; dsimp only [xt] at hAm_rat; nlinarith

private lemma symCov_mul_prime_disjoint {U A : Finset ℕ} {L q : ℕ}
    (hL : 0 < L) (hq : 2 ≤ q)
    (hndvd : ∀ u ∈ U, ¬ q ∣ u)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ U, d) + 1)
    (h2L_A : 2 * L ≤ ∑ d ∈ A, d)
    (hU : ∀ t, L ≤ t → t ≤ (∑ d ∈ U, d) - L → ∃ T ⊆ U, ∑ d ∈ T, d = t)
    (hA : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∈ U ∨ ∃ x ∈ A, d = x * q) ∧
      ∑ d ∈ A', d = (∑ d ∈ U, d) + q * (∑ d ∈ A, d) ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ U, d) + q * (∑ d ∈ A, d) - L → ∃ T ⊆ A', ∑ d ∈ T, d = t := by
  set SU := ∑ d ∈ U, d
  set SA := ∑ d ∈ A, d
  let img := A.image (· * q)
  have hdisj : Disjoint U img := by
    rw [Finset.disjoint_left]
    intro d hd himg
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
    exact hndvd (y * q) hd (dvd_mul_left q y)
  have hinj : ∀ x ∈ A, ∀ y ∈ A, x * q = y * q → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
  have himg_sum : ∑ d ∈ img, d = q * SA := by
    rw [Finset.sum_image hinj, ← Finset.sum_mul]; dsimp only [SA]; ring
  refine ⟨U ∪ img, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hdU | hdI
    · exact Or.inl hdU
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
      exact Or.inr ⟨y, hy, rfl⟩
  · rw [Finset.sum_union hdisj, himg_sum]
  · intro t ht1 ht2
    by_cases hlow : t ≤ SU - L
    · obtain ⟨T, hT, hs⟩ := hU t ht1 hlow
      exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
    · by_cases hmid : t ≤ q * (SA - L) + (SU - L)
      · have hqL : q * L + L ≤ t := by omega
        set a := min (SA - L) ((t - L) / q)
        have ha_lo : L ≤ a := by
          apply le_min (by omega)
          rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
          have : L * q = q * L := Nat.mul_comm L q
          omega
        have ha_hi : a ≤ SA - L := min_le_left _ _
        have hqa_le : q * a ≤ t - L := by
          have hdiv : a ≤ (t - L) / q := min_le_right _ _
          exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (t - L) q)
        set r := t - q * a
        have hr_lo : L ≤ r := by omega
        have hr_hi : r ≤ SU - L := by
          by_cases hcmp : (t - L) / q ≤ SA - L
          · have ha_eq : a = (t - L) / q := min_eq_right hcmp
            have hmod : t - L = q * ((t - L) / q) + (t - L) % q := (Nat.div_add_mod (t - L) q).symm
            have hrem : (t - L) % q < q := Nat.mod_lt _ (by omega)
            have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [ha_eq]; omega
            have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL
            omega
          · have ha_eq : a = SA - L := min_eq_left (by omega)
            dsimp only [r]; rw [ha_eq]; omega
        obtain ⟨T1, hT1, hs1⟩ := hU r hr_lo hr_hi
        obtain ⟨T2, hT2, hs2⟩ := hA a ha_lo ha_hi
        let T2' := T2.image (· * q)
        have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
        have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
        have hT2'_sum : ∑ d ∈ T2', d = q * a := by
          rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
            ← Finset.sum_mul, hs2]; ring
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
      · have hqSA_add : q * (SA - L) + q * L = q * SA := by
          rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ SA)]
        have ht_ge : q * SA + L ≤ t := by omega
        have hr_lo : L ≤ t - q * SA := by omega
        have hr_hi : t - q * SA ≤ SU - L := by omega
        obtain ⟨T1, hT1, hs1⟩ := hU (t - q * SA) hr_lo hr_hi
        have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
        refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, fun d hd => ⟨d, hd, 0, le_refl 0, by simp⟩, by simp [sigmaPE, S], ?_⟩
    simpa [sigmaPE, S] using hcov
  | succ m ih =>
    obtain ⟨Bm, hBm_el, hBm_sum, hBm_cov⟩ := ih
    have hBm_2L : 2 * L ≤ ∑ d ∈ Bm, d := by
      rw [hBm_sum]
      have : 1 ≤ sigmaPE p m := sigmaPE_pos p m
      nlinarith
    obtain ⟨B, hB_el, hB_sum, hB_cov⟩ :=
      symCov_mul_prime_disjoint hL hp hndvd hstep hBm_2L hcov (by rw [hBm_sum]; exact hBm_cov)
    have hsum_eq : S + p * (S * sigmaPE p m) = S * sigmaPE p (m + 1) := by
      rw [sigmaPE_succ_eq]; ring
    refine ⟨B, ?_, ?_, ?_⟩
    · intro d hd
      rcases hB_el d hd with hdA | ⟨x, hxBm, rfl⟩
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hyA, j, hj, rfl⟩ := hBm_el x hxBm
        exact ⟨y, hyA, j + 1, by omega, by rw [pow_succ]; ring⟩
    · rw [hB_sum, hBm_sum]; exact hsum_eq
    · rw [hBm_sum, hsum_eq] at hB_cov; exact hB_cov

private lemma lift_step_prime_pow {M p a : ℕ} {A : Finset ℕ}
    (hp : 2 ≤ p) (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hA_sub : A ⊆ M.properDivisors)
    (hA_rat : 26374 * M ≤ 27225 * (∑ d ∈ A, d))
    (hstep : 2 * 23 + p * 23 ≤ (∑ d ∈ A, d) + 1)
    (hA_cov : ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A, d) - 23 → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∃ A' : Finset ℕ,
      A' ⊆ (M * p ^ a).properDivisors ∧
      26374 * (M * p ^ a) ≤ 27225 * (∑ d ∈ A', d) ∧
      ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A', d) - 23 → ∃ T ⊆ A', ∑ d ∈ T, d = t := by
  obtain ⟨B, hB_el, hB_sum, hB_cov⟩ := cover_mul_prime_pow_sym (L := 23) (by omega) hp hndvd hstep hA_cov a
  refine ⟨B, ?_, ?_, ?_⟩
  · intro d hd
    rw [Nat.mem_properDivisors]
    obtain ⟨x, hxA, j, hj, rfl⟩ := hB_el d hd
    have hx' := Nat.mem_properDivisors.mp (hA_sub hxA)
    have hjd : p ^ j ∣ p ^ a := Nat.pow_dvd_pow p hj
    have hjle : p ^ j ≤ p ^ a := Nat.pow_le_pow_right (by omega) hj
    have hjpos : 0 < p ^ j := pow_pos (by omega) j
    exact ⟨Nat.mul_dvd_mul hx'.1 hjd,
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx'.2 hjpos) (Nat.mul_le_mul_left M hjle)⟩
  · rw [hB_sum]
    have hpg := sigmaPE_ge_pow p a
    calc 26374 * (M * p ^ a) = (26374 * M) * p ^ a := by ring
      _ ≤ (27225 * (∑ d ∈ A, d)) * sigmaPE p a := Nat.mul_le_mul hA_rat hpg
      _ = 27225 * ((∑ d ∈ A, d) * sigmaPE p a) := by ring
  · rw [hB_sum]; exact hB_cov

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsum_add : (∑ d ∈ n.properDivisors \ T, d) + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  omega

private lemma close_ge23 {e11 e103 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (he11 : 2 ≤ e11) (he103 : 1 ≤ e103)
    (hp1_307 : 307 ≤ p1) (hp1_le759 : p1 ≤ 759) (hp1_p : p1.Prime) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_311 : 311 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_313 : 313 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_317 : 317 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hn_lt : 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hsum_eq : ∑ d ∈ (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hAb : 2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (h10_lt : 10 * (403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      21 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hge23 : 23 ≤ 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
      2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) :
    (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Pseudoperfect := by
  set M0 := 225 * 11 ^ e11
  set B := M0 * 103 ^ e103
  set M1 := B * p1 ^ a1
  set M2 := M1 * p2 ^ a2
  set M3 := M2 * p3 ^ a3
  set n := M3 * p4 ^ a4
  have hM0_ge : 27225 ≤ M0 := by
    have : 121 ≤ 11 ^ e11 := le_trans (by norm_num : 121 ≤ 11 ^ 2) (Nat.pow_le_pow_right (by omega) he11)
    exact le_trans (by decide : 27225 ≤ 225 * 121) (Nat.mul_le_mul_left 225 this)
  have h103_ge : 103 ≤ 103 ^ e103 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 103) he103
  have hp1a_ge : 307 ≤ p1 ^ a1 := le_trans hp1_307 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2a_ge : 311 ≤ p2 ^ a2 := le_trans hp2_311 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3a_ge : 313 ≤ p3 ^ a3 := le_trans hp3_313 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4a_ge : 317 ≤ p4 ^ a4 := le_trans hp4_317 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hB_ge : 2804175 ≤ B := le_trans (by decide : 2804175 ≤ 27225 * 103) (Nat.mul_le_mul hM0_ge h103_ge)
  have hM1_ge : 860881725 ≤ M1 := le_trans (by decide : 860881725 ≤ 2804175 * 307) (Nat.mul_le_mul hB_ge hp1a_ge)
  have hM2_ge : 267734216475 ≤ M2 := le_trans (by decide : 267734216475 ≤ 860881725 * 311) (Nat.mul_le_mul hM1_ge hp2a_ge)
  have hM3_ge : 83800809756675 ≤ M3 := le_trans (by decide : 83800809756675 ≤ 267734216475 * 313) (Nat.mul_le_mul hM2_ge hp3a_ge)
  -- Step 0: lift_pow11 gives A0 ⊆ M0.properDivisors
  obtain ⟨A0, hA0_sub, hA0_rat, hA0_cov⟩ := lift_pow11 (e11 - 2)
  have h2e11 : 2 + (e11 - 2) = e11 := by omega
  rw [h2e11] at hA0_sub hA0_rat
  have hA0_rat' : 26374 * M0 ≤ 27225 * (∑ d ∈ A0, d) := hA0_rat
  have hcop_M0 : ∀ q : ℕ, q.Prime → 103 ≤ q → Nat.Coprime M0 q := by
    intro q hq hq103
    dsimp only [M0]
    have c225 : Nat.Coprime 225 q := show Nat.Coprime (3 ^ 2 * 5 ^ 2) q from
      (((Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)).pow_left 2).mul_left
        (((Nat.coprime_primes (by decide : Nat.Prime 5) hq).mpr (by omega)).pow_left 2)
    have c11 : Nat.Coprime (11 ^ e11) q :=
      ((Nat.coprime_primes (by decide : Nat.Prime 11) hq).mpr (by omega)).pow_left _
    exact c225.mul_left c11
  have ndvd_of_cop : ∀ {X q : ℕ} {S : Finset ℕ}, S ⊆ X.properDivisors → Nat.Coprime X q → 2 ≤ q → ∀ d ∈ S, ¬ q ∣ d := by
    intro X q S hS hcop hq2 d hd hqd
    have hqX : q ∣ X := dvd_trans hqd (Nat.mem_properDivisors.mp (hS hd)).1
    have hq1 : q ∣ 1 := hcop.symm.dvd_of_dvd_mul_left (by simpa using hqX)
    exact absurd (Nat.le_of_dvd (by omega) hq1) (by omega)
  -- Step 1: lift by 103^e103
  obtain ⟨AB, hAB_sub, hAB_rat, hAB_cov⟩ := lift_step_prime_pow (a := e103) (by omega)
    (ndvd_of_cop hA0_sub (hcop_M0 103 (by decide) (le_refl _)) (by omega))
    hA0_sub hA0_rat' (by omega) hA0_cov
  have hAB_rat' : 26374 * B ≤ 27225 * (∑ d ∈ AB, d) := hAB_rat
  -- Step 2: lift by p1^a1
  have hcop_Bp1 : Nat.Coprime B p1 :=
    (hcop_M0 p1 hp1_p (by omega)).mul_left (((Nat.coprime_primes (by decide : Nat.Prime 103) hp1_p).mpr (by omega)).pow_left _)
  obtain ⟨AM1, hAM1_sub, hAM1_rat, hAM1_cov⟩ := lift_step_prime_pow (a := a1) (by omega)
    (ndvd_of_cop hAB_sub hcop_Bp1 (by omega)) hAB_sub hAB_rat' (by omega) hAB_cov
  have hAM1_rat' : 26374 * M1 ≤ 27225 * (∑ d ∈ AM1, d) := hAM1_rat
  -- Step 3: lift by p2^a2 (bound p2 from M1 * p2 * 313 * 317 < LIMIT)
  have hp2_ub : p2 ≤ 11707207 := by
    by_contra hgt
    have h2a : 11707208 ≤ p2 ^ a2 := le_trans (by omega : 11707208 ≤ p2) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
    have hlb : LIMIT ≤ M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      le_trans (by decide : LIMIT ≤ 860881725 * 11707208 * 313 * 317)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM1_ge h2a) hp3a_ge) hp4a_ge)
    exact not_lt_of_ge hlb hn_lt
  have hcop_M1p2 : Nat.Coprime M1 p2 :=
    ((hcop_M0 p2 hp2_p (by omega)).mul_left
      (((Nat.coprime_primes (by decide : Nat.Prime 103) hp2_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp1_p hp2_p).mpr (by omega)).pow_left _)
  obtain ⟨AM2, hAM2_sub, hAM2_rat, hAM2_cov⟩ := lift_step_prime_pow (a := a2) (by omega)
    (ndvd_of_cop hAM1_sub hcop_M1p2 (by omega)) hAM1_sub hAM1_rat' (by omega) hAM1_cov
  have hAM2_rat' : 26374 * M2 ≤ 27225 * (∑ d ∈ AM2, d) := hAM2_rat
  -- Step 4: lift by p3^a3
  have hp3_ub : p3 ≤ 11782484 := by
    by_contra hgt
    have h3a : 11782485 ≤ p3 ^ a3 := le_trans (by omega : 11782485 ≤ p3) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
    have hlb : LIMIT ≤ M2 * p3 ^ a3 * p4 ^ a4 :=
      le_trans (by decide : LIMIT ≤ 267734216475 * 11782485 * 317)
        (Nat.mul_le_mul (Nat.mul_le_mul hM2_ge h3a) hp4a_ge)
    exact not_lt_of_ge hlb hn_lt
  have hcop_M2p3 : Nat.Coprime M2 p3 :=
    (((hcop_M0 p3 hp3_p (by omega)).mul_left
      (((Nat.coprime_primes (by decide : Nat.Prime 103) hp3_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp1_p hp3_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp2_p hp3_p).mpr (by omega)).pow_left _)
  obtain ⟨AM3, hAM3_sub, hAM3_rat, hAM3_cov⟩ := lift_step_prime_pow (a := a3) (by omega)
    (ndvd_of_cop hAM2_sub hcop_M2p3 (by omega)) hAM2_sub hAM2_rat' (by omega) hAM2_cov
  have hAM3_rat' : 26374 * M3 ≤ 27225 * (∑ d ∈ AM3, d) := hAM3_rat
  -- Step 5: lift by p4^a4
  have hp4_ub : p4 ≤ 11933059 := by
    by_contra hgt
    have h4a : 11933060 ≤ p4 ^ a4 := le_trans (by omega : 11933060 ≤ p4) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
    have hlb : LIMIT ≤ M3 * p4 ^ a4 :=
      le_trans (by decide : LIMIT ≤ 83800809756675 * 11933060) (Nat.mul_le_mul hM3_ge h4a)
    exact not_lt_of_ge hlb hn_lt
  have hcop_M3p4 : Nat.Coprime M3 p4 :=
    ((((hcop_M0 p4 hp4_p (by omega)).mul_left
      (((Nat.coprime_primes (by decide : Nat.Prime 103) hp4_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp1_p hp4_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp2_p hp4_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp3_p hp4_p).mpr (by omega)).pow_left _)
  obtain ⟨An, hAn_sub, hAn_rat, hAn_cov⟩ := lift_step_prime_pow (a := a4) (by omega)
    (ndvd_of_cop hAM3_sub hcop_M3p4 (by omega)) hAM3_sub hAM3_rat' (by omega) hAM3_cov
  have hn_ge : 83800809756675 ≤ n := le_trans hM3_ge (Nat.le_mul_of_pos_right M3 (pow_pos (by omega) a4))
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hΔ_ge23 : 23 ≤ Δ := by dsimp only [Δ]; rw [hsum_eq]; exact hge23
  have hΔ_le : Δ ≤ (∑ d ∈ An, d) - 23 := by
    have hΔ_ub : 10 * Δ < n := by
      dsimp only [Δ]; rw [hsum_eq]; dsimp only [n, M3, M2, M1, B, M0] at h10_lt hAb ⊢; omega
    have hAn_rat' : 26374 * n ≤ 27225 * (∑ d ∈ An, d) := hAn_rat
    omega
  obtain ⟨T, hT, hTsum⟩ := hAn_cov Δ hΔ_ge23 hΔ_le
  exact pseudoperfect_of_complement (by omega) (by rw [hsum_eq]; exact hAb)
    (Finset.Subset.trans hT hAn_sub) hTsum

/- ### Part 3: `Δ ∈ {2, 22}` modular exclusions, unique `p4` for `a4 = 2`, and 6-pattern kernel check -/

private def badMod (s : ℕ) : Bool :=
  s % 3 == 0 || s % 5 == 0 || s % 103 == 0

private lemma dvd_delta_of_dvd {n s Δ q : ℕ}
    (hDelta : s = 2 * n + Δ) (hqn : q ∣ n) (hqs : q ∣ s) : q ∣ Δ :=
  (Nat.dvd_add_right (dvd_mul_of_dvd_right hqn 2)).mp (hDelta ▸ hqs)

private lemma not_badMod_of_dvd_sigma {n s x Δ : ℕ}
    (hDelta : s = 2 * n + Δ) (hΔ : Δ = 2 ∨ Δ = 22)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h103 : 103 ∣ n)
    (hx : x ∣ s) : badMod x = false := by
  by_contra h
  have ht : badMod x = true := by cases hb : badMod x <;> simp_all
  simp only [badMod, Bool.or_eq_true, beq_iff_eq, or_assoc] at ht
  rcases ht with h1 | h2 | h3'
  · have hd := dvd_delta_of_dvd hDelta h3 (dvd_trans (Nat.dvd_of_mod_eq_zero h1) hx)
    rcases hΔ with rfl | rfl <;> exact absurd hd (by decide)
  · have hd := dvd_delta_of_dvd hDelta h5 (dvd_trans (Nat.dvd_of_mod_eq_zero h2) hx)
    rcases hΔ with rfl | rfl <;> exact absurd hd (by decide)
  · have hd := dvd_delta_of_dvd hDelta h103 (dvd_trans (Nat.dvd_of_mod_eq_zero h3') hx)
    rcases hΔ with rfl | rfl <;> exact absurd hd (by decide)

private def smallOddPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def hasSmallDiv (n : ℕ) : Bool :=
  smallOddPrimes.any (fun p => n != p && n % p == 0)

private lemma prime_hasSmallDiv_false {p : ℕ} (hp : p.Prime) : hasSmallDiv p = false := by
  by_contra h
  have ht : hasSmallDiv p = true := by cases hb : hasSmallDiv p <;> simp_all
  simp only [hasSmallDiv, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ht
  obtain ⟨q, hq_mem, hne, hmod⟩ := ht
  have hqp : q.Prime := by
    have hall : smallOddPrimes.all (fun x => decide x.Prime) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hall q hq_mem)
  exact hne ((Nat.prime_dvd_prime_iff_eq hqp hp).mp (Nat.dvd_of_mod_eq_zero hmod)).symm

private def pow12 (p a : ℕ) : ℕ := if a == 1 then p else p * p
private def sig12 (p a : ℕ) : ℕ := if a == 1 then p + 1 else p * p + p + 1

private lemma pow12_eq (p a : ℕ) (ha : a = 1 ∨ a = 2) : pow12 p a = p ^ a := by
  rcases ha with rfl | rfl
  · simp [pow12]
  · simp [pow12, sq]

private lemma sig12_eq (p a : ℕ) (ha : a = 1 ∨ a = 2) : sig12 p a = sigmaPE p a := by
  rcases ha with rfl | rfl
  · simp [sig12, sigmaPE_one]; omega
  · simp [sig12, sigmaPE_two, sq]; ring

private def checkOddCoverMod (a : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | n + 1, cur, ps =>
    if hasSmallDiv cur || badMod (sig12 cur a) then checkOddCoverMod a n (cur + 2) ps
    else match ps with
      | [] => false
      | p :: rest => (cur == p) && checkOddCoverMod a n (cur + 2) rest

private lemma mem_of_checkOddCoverMod {a : ℕ} :
    ∀ {n cur : ℕ} {ps : List ℕ},
      checkOddCoverMod a n cur ps = true →
      ∀ {k : ℕ}, k < n →
        hasSmallDiv (cur + 2 * k) = false →
        badMod (sig12 (cur + 2 * k) a) = false →
        cur + 2 * k ∈ ps
  | 0, _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, cur, ps, hck, k, hk, hnd, hbm => by
    unfold checkOddCoverMod at hck
    by_cases hskip : (hasSmallDiv cur || badMod (sig12 cur a)) = true
    · simp only [hskip, ↓reduceIte] at hck
      cases k with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero] at hnd hbm
        rw [hnd, hbm] at hskip; cases hskip
      | succ k' =>
        have heq : cur + 2 * (k' + 1) = (cur + 2) + 2 * k' := by omega
        rw [heq] at hnd hbm ⊢
        exact mem_of_checkOddCoverMod hck (by omega) hnd hbm
    · have hf : (hasSmallDiv cur || badMod (sig12 cur a)) = false := by
        cases hb : (hasSmallDiv cur || badMod (sig12 cur a)) <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hck
      cases ps with
      | nil => simp at hck
      | cons p rest =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hck
        rcases hck with ⟨rfl, hrest⟩
        cases k with
        | zero => simp
        | succ k' =>
          have heq : cur + 2 * (k' + 1) = (cur + 2) + 2 * k' := by omega
          rw [heq] at hnd hbm ⊢
          exact List.mem_cons_of_mem _ (mem_of_checkOddCoverMod hrest (by omega) hnd hbm)

private lemma mem_bucket_of_bounds {a n lo hi p : ℕ} {ps : List ℕ}
    (hcov : checkOddCoverMod a n lo ps = true)
    (hp_odd : Odd p) (hp_nd : hasSmallDiv p = false) (hp_bm : badMod (sig12 p a) = false)
    (hlo_odd : lo % 2 = 1) (hn_eq : lo + 2 * n = hi + 2)
    (hlo : lo ≤ p) (hhi : p ≤ hi) :
    p ∈ ps := by
  rcases hp_odd with ⟨m, rfl⟩
  set k := (2 * m + 1 - lo) / 2
  have hk_eq : lo + 2 * k = 2 * m + 1 := by omega
  have hk_lt : k < n := by omega
  rw [← hk_eq] at hp_nd hp_bm ⊢
  exact mem_of_checkOddCoverMod hcov hk_lt hp_nd hp_bm

private def checkM3_a1 (M3 sM3 p3 : ℕ) : Bool :=
  if LIMIT ≤ M3 * (p3 + 2) then true
  else if 2 * M3 ≤ sM3 then true
  else
    let D := 2 * M3 - sM3
    if sM3 ≤ D * (p3 + 2) then true
    else
      ((sM3 - 2) % D != 0 || ((sM3 - 2) / D < p3 + 2 || LIMIT ≤ M3 * ((sM3 - 2) / D))) &&
      ((sM3 - 22) % D != 0 || ((sM3 - 22) / D < p3 + 2 || LIMIT ≤ M3 * ((sM3 - 22) / D)))

private lemma checkM3_a1_sound {M3 sM3 p3 p4 Δ : ℕ}
    (hck : checkM3_a1 M3 sM3 p3 = true)
    (hp34 : p3 + 2 ≤ p4) (hsM3_gt22 : 22 < sM3)
    (hn_lt : M3 * p4 < LIMIT) (hM3_def : sM3 < 2 * M3)
    (hDelta : sM3 * (p4 + 1) = 2 * M3 * p4 + Δ)
    (hΔ : Δ = 2 ∨ Δ = 22) :
    False := by
  have hnot1 : ¬ (LIMIT ≤ M3 * (p3 + 2)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul_left M3 hp34) hn_lt)
  have hnot2 : ¬ (2 * M3 ≤ sM3) := not_le.mpr hM3_def
  set D := 2 * M3 - sM3
  have hD_pos : 0 < D := by omega
  have hD_eq : D * p4 = sM3 - Δ := by
    have hmul : D * p4 + sM3 * p4 = 2 * M3 * p4 := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hM3_def)]
    have hmul2 : sM3 * (p4 + 1) = sM3 * p4 + sM3 := by ring
    omega
  have hΔ_pos : 0 < Δ := by rcases hΔ with rfl | rfl <;> omega
  have hnot3 : ¬ (sM3 ≤ D * (p3 + 2)) := by
    have : D * (p3 + 2) ≤ D * p4 := Nat.mul_le_mul_left D hp34
    omega
  unfold checkM3_a1 at hck
  simp only [hnot1, hnot2, ↓reduceIte] at hck
  change (if sM3 ≤ D * (p3 + 2) then true else
    ((sM3 - 2) % D != 0 || ((sM3 - 2) / D < p3 + 2 || LIMIT ≤ M3 * ((sM3 - 2) / D))) &&
    ((sM3 - 22) % D != 0 || ((sM3 - 22) / D < p3 + 2 || LIMIT ≤ M3 * ((sM3 - 22) / D)))) = true at hck
  simp only [hnot3, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, decide_eq_true_eq] at hck
  rcases hck with ⟨h2, h22⟩
  have hmod : (sM3 - Δ) % D = 0 := by
    rw [← hD_eq, Nat.mul_mod_right]
  have hdiv : (sM3 - Δ) / D = p4 := by
    rw [← hD_eq, Nat.mul_div_right _ hD_pos]
  rcases hΔ with rfl | rfl
  · rcases h2 with hne | hlt | hlim
    · exact hne hmod
    · rw [hdiv] at hlt; omega
    · rw [hdiv] at hlim; exact not_lt_of_ge hlim hn_lt
  · rcases h22 with hne | hlt | hlim
    · exact hne hmod
    · rw [hdiv] at hlt; omega
    · rw [hdiv] at hlim; exact not_lt_of_ge hlim hn_lt

private def checkM3_a2 (M3 sM3 p3 : ℕ) : Bool :=
  if LIMIT ≤ M3 * (p3 + 2) * (p3 + 2) then true
  else if 2 * M3 ≤ sM3 then true
  else if sM3 * (p3 + 2) ≤ 2 * M3 * (p3 + 1) then true
  else
    let D := 2 * M3 - sM3
    let p4 := sM3 / D + 1
    if p4 < p3 + 2 then true
    else if LIMIT ≤ M3 * (p4 * p4) then true
    else
      let lhs := sM3 * (p4 * p4 + p4 + 1)
      let rhs := 2 * M3 * (p4 * p4)
      lhs != rhs + 2 && lhs != rhs + 22

private lemma checkM3_a2_sound {M3 sM3 p3 p4 Δ : ℕ}
    (hck : checkM3_a2 M3 sM3 p3 = true)
    (hp34 : p3 + 2 ≤ p4) (hsM3_gt22 : 22 < sM3)
    (hn_lt : M3 * p4 ^ 2 < LIMIT) (hM3_def : sM3 < 2 * M3)
    (hM3p4_def : sM3 * (p4 + 1) < 2 * (M3 * p4))
    (hDelta : sM3 * sigmaPE p4 2 = 2 * (M3 * p4 ^ 2) + Δ)
    (hΔ : Δ = 2 ∨ Δ = 22) :
    False := by
  have hΔ_pos : 0 < Δ := by rcases hΔ with rfl | rfl <;> omega
  have hnot1 : ¬ (LIMIT ≤ M3 * (p3 + 2) * (p3 + 2)) := by
    have hsq : (p3 + 2) * (p3 + 2) ≤ p4 ^ 2 := by rw [sq]; exact Nat.mul_le_mul hp34 hp34
    have hle : M3 * (p3 + 2) * (p3 + 2) ≤ M3 * p4 ^ 2 := by
      calc M3 * (p3 + 2) * (p3 + 2) = M3 * ((p3 + 2) * (p3 + 2)) := by ring
        _ ≤ M3 * p4 ^ 2 := Nat.mul_le_mul_left M3 hsq
    exact not_le.mpr (lt_of_le_of_lt hle hn_lt)
  have hnot2 : ¬ (2 * M3 ≤ sM3) := not_le.mpr hM3_def
  have hAb : 2 * (M3 * p4 ^ 2) < sM3 * sigmaPE p4 2 := by omega
  have hnot3 : ¬ (sM3 * (p3 + 2) ≤ 2 * M3 * (p3 + 1)) := by
    have hsub := sigmaPE_mul_sub_le_of_le (b := p3 + 2) (by omega) hp34 2
    have heq : p3 + 2 - 1 = p3 + 1 := by omega
    rw [heq] at hsub
    have hfin : (2 * M3 * (p3 + 1)) * p4 ^ 2 < (sM3 * (p3 + 2)) * p4 ^ 2 := by
      calc (2 * M3 * (p3 + 1)) * p4 ^ 2 = (p3 + 1) * (2 * (M3 * p4 ^ 2)) := by ring
        _ < (p3 + 1) * (sM3 * sigmaPE p4 2) := Nat.mul_lt_mul_of_pos_left hAb (by omega)
        _ = sM3 * ((p3 + 1) * sigmaPE p4 2) := by ring
        _ < sM3 * ((p3 + 2) * p4 ^ 2) := Nat.mul_lt_mul_of_pos_left hsub (by omega)
        _ = (sM3 * (p3 + 2)) * p4 ^ 2 := by ring
    exact not_le.mpr (Nat.lt_of_mul_lt_mul_right hfin)
  set D := 2 * M3 - sM3
  have hD_pos : 0 < D := by omega
  have hD_lt : sM3 < D * p4 := by
    have hmul : D * p4 + sM3 * p4 = 2 * (M3 * p4) := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hM3_def), mul_assoc]
    have hexp : sM3 * (p4 + 1) = sM3 * p4 + sM3 := by ring
    rw [hexp] at hM3p4_def
    omega
  have hD_sq : D * (p4 * p4) + Δ = sM3 * p4 + sM3 := by
    have hmul : D * (p4 * p4) + sM3 * (p4 * p4) = 2 * (M3 * (p4 * p4)) := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hM3_def), mul_assoc]
    have hsig : sigmaPE p4 2 = p4 * p4 + p4 + 1 := by rw [sigmaPE_two, sq]; ring
    rw [hsig, sq] at hDelta
    have hexp : sM3 * (p4 * p4 + p4 + 1) = sM3 * (p4 * p4) + sM3 * p4 + sM3 := by ring
    rw [hexp] at hDelta
    omega
  have hp4_eq : p4 = sM3 / D + 1 := by
    have hdiv_le : D * (sM3 / D) ≤ sM3 := Nat.mul_div_le sM3 D
    have hdiv_lt : sM3 < D * (sM3 / D + 1) := by
      have h1 := Nat.div_add_mod sM3 D
      have h2 := Nat.mod_lt sM3 hD_pos
      rw [mul_add, mul_one]; omega
    have hge : sM3 / D + 1 ≤ p4 := by
      by_contra hlt
      have : p4 ≤ sM3 / D := by omega
      have : D * p4 ≤ D * (sM3 / D) := Nat.mul_le_mul_left D this
      omega
    have hle : p4 ≤ sM3 / D + 1 := by
      by_contra hgt
      have h2 : sM3 / D + 2 ≤ p4 := by omega
      have h3 : D * (sM3 / D + 1) + D ≤ D * p4 := by
        have := Nat.mul_le_mul_left D h2
        have heq : D * (sM3 / D + 2) = D * (sM3 / D + 1) + D := by ring
        omega
      have h4 : sM3 + D < D * p4 := by omega
      have h5 : (sM3 + D) * p4 < D * p4 * p4 := Nat.mul_lt_mul_of_pos_right h4 (by omega)
      rw [add_mul, mul_assoc] at h5
      omega
    omega
  unfold checkM3_a2 at hck
  simp only [hnot1, hnot2, hnot3, ↓reduceIte] at hck
  change (if sM3 / D + 1 < p3 + 2 then true
    else if LIMIT ≤ M3 * ((sM3 / D + 1) * (sM3 / D + 1)) then true
    else (sM3 * ((sM3 / D + 1) * (sM3 / D + 1) + (sM3 / D + 1) + 1) != 2 * M3 * ((sM3 / D + 1) * (sM3 / D + 1)) + 2) &&
         (sM3 * ((sM3 / D + 1) * (sM3 / D + 1) + (sM3 / D + 1) + 1) != 2 * M3 * ((sM3 / D + 1) * (sM3 / D + 1)) + 22)) = true at hck
  rw [← hp4_eq] at hck
  have hnot4 : ¬ (p4 < p3 + 2) := not_lt.mpr hp34
  have hnot5 : ¬ (LIMIT ≤ M3 * (p4 * p4)) := by
    rw [sq] at hn_lt; exact not_le.mpr hn_lt
  simp only [hnot4, hnot5, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hck
  have hsig : sigmaPE p4 2 = p4 * p4 + p4 + 1 := by rw [sigmaPE_two, sq]; ring
  rw [hsig, sq] at hDelta
  have hDelta' : sM3 * (p4 * p4 + p4 + 1) = 2 * M3 * (p4 * p4) + Δ := by
    rw [mul_assoc 2 M3 (p4 * p4)]; exact hDelta
  rcases hΔ with rfl | rfl
  · exact hck.1 hDelta'
  · exact hck.2 hDelta'

private def checkM3 (a4 M3 sM3 p3 : ℕ) : Bool :=
  if a4 == 1 then checkM3_a1 M3 sM3 p3 else checkM3_a2 M3 sM3 p3

private def checkP3Bucket (a3 a4 M2 sM2 p2 lo hi : ℕ) (ps : List ℕ) : Bool :=
  if hi < p2 + 2 then true
  else
    let lo' := max lo (p2 + 2)
    if LIMIT ≤ M2 * pow12 lo' a3 * pow12 (lo' + 2) a4 then true
    else if sM2 * lo' * (lo' + 2) ≤ 2 * M2 * (lo' - 1) * (lo' + 1) then true
    else if 2 * M2 * hi ≤ sM2 * (hi + 1) then true
    else ps.all (fun p3 =>
      if p3 < p2 + 2 then true
      else checkM3 a4 (M2 * pow12 p3 a3) (sM2 * sig12 p3 a3) p3)

private lemma checkP3Bucket_sound {a3 a4 M2 sM2 p2 lo hi p3 p4 Δ : ℕ} {ps : List ℕ}
    (hck : checkP3Bucket a3 a4 M2 sM2 p2 lo hi ps = true)
    (ha3 : a3 = 1 ∨ a3 = 2) (ha4 : a4 = 1 ∨ a4 = 2)
    (hp3_mem : p3 ∈ ps)
    (hlo2 : 2 ≤ lo) (hlo_le : lo ≤ p3) (hp3_le : p3 ≤ hi)
    (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hsM2_gt22 : 22 < sM2)
    (hn_lt : M2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hM3_def : sM2 * sigmaPE p3 a3 < 2 * (M2 * p3 ^ a3))
    (hM3p4_def : a4 = 2 → sM2 * sigmaPE p3 a3 * (p4 + 1) < 2 * (M2 * p3 ^ a3 * p4))
    (hDelta : sM2 * sigmaPE p3 a3 * sigmaPE p4 a4 = 2 * (M2 * p3 ^ a3 * p4 ^ a4) + Δ)
    (hΔ : Δ = 2 ∨ Δ = 22) :
    False := by
  have hΔ_pos : 0 < Δ := by rcases hΔ with rfl | rfl <;> omega
  have hhi_pos : 0 < hi := by omega
  have hp3_pos : 0 < p3 := by omega
  have ha3_ge1 : 1 ≤ a3 := by rcases ha3 with rfl | rfl <;> omega
  have hnot_hi : ¬ (hi < p2 + 2) := not_lt.mpr (le_trans hp23 hp3_le)
  set lo' := max lo (p2 + 2)
  have hlo'_ge2 : 2 ≤ lo' := le_trans hlo2 (le_max_left lo (p2 + 2))
  have hlo'_le : lo' ≤ p3 := max_le hlo_le hp23
  have hlo'_pow3 : pow12 lo' a3 ≤ p3 ^ a3 := by
    rw [pow12_eq lo' a3 ha3]; exact Nat.pow_le_pow_left hlo'_le a3
  have hlo'_pow4 : pow12 (lo' + 2) a4 ≤ p4 ^ a4 := by
    rw [pow12_eq (lo' + 2) a4 ha4]; exact Nat.pow_le_pow_left (by omega) a4
  have hnot_lim : ¬ (LIMIT ≤ M2 * pow12 lo' a3 * pow12 (lo' + 2) a4) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M2 hlo'_pow3) hlo'_pow4) hn_lt)
  have hAb : 2 * (M2 * p3 ^ a3 * p4 ^ a4) < sM2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by omega
  have hnot_ab : ¬ (sM2 * lo' * (lo' + 2) ≤ 2 * M2 * (lo' - 1) * (lo' + 1)) :=
    not_le.mpr (abund_lo_strict2 hlo'_ge2 hlo'_le hp34 (by omega) hAb)
  have hnot_def : ¬ (2 * M2 * hi ≤ sM2 * (hi + 1)) := by
    intro hle
    have hmul1 : p3 * (hi + 1) ≤ (p3 + 1) * hi := by nlinarith
    have hsig : p3 ^ (a3 - 1) * (p3 + 1) ≤ sigmaPE p3 a3 := sigmaPE_mul_ge_succ p3 ha3_ge1
    have hp3_split : p3 ^ a3 = p3 ^ (a3 - 1) * p3 := by
      rcases ha3 with rfl | rfl <;> simp [sq]
    have hcontr : 2 * (M2 * p3 ^ a3) * hi ≤ (sM2 * sigmaPE p3 a3) * hi := by
      calc 2 * (M2 * p3 ^ a3) * hi
          = (2 * M2 * hi) * p3 ^ a3 := by ring
        _ ≤ (sM2 * (hi + 1)) * p3 ^ a3 := Nat.mul_le_mul_right _ hle
        _ = sM2 * (p3 ^ (a3 - 1) * (p3 * (hi + 1))) := by rw [hp3_split]; ring
        _ ≤ sM2 * (p3 ^ (a3 - 1) * ((p3 + 1) * hi)) :=
            Nat.mul_le_mul_left sM2 (Nat.mul_le_mul_left _ hmul1)
        _ = sM2 * (p3 ^ (a3 - 1) * (p3 + 1)) * hi := by ring
        _ ≤ sM2 * sigmaPE p3 a3 * hi := Nat.mul_le_mul_right hi (Nat.mul_le_mul_left sM2 hsig)
    exact not_lt_of_ge (Nat.le_of_mul_le_mul_right hcontr hhi_pos) hM3_def
  unfold checkP3Bucket at hck
  simp only [hnot_hi, ↓reduceIte] at hck
  change (if LIMIT ≤ M2 * pow12 lo' a3 * pow12 (lo' + 2) a4 then true
    else if sM2 * lo' * (lo' + 2) ≤ 2 * M2 * (lo' - 1) * (lo' + 1) then true
    else if 2 * M2 * hi ≤ sM2 * (hi + 1) then true
    else ps.all _) = true at hck
  simp only [hnot_lim, hnot_ab, hnot_def, ↓reduceIte, List.all_eq_true] at hck
  have hp3_ck := hck p3 hp3_mem
  have hnot_lt : ¬ (p3 < p2 + 2) := not_lt.mpr hp23
  simp only [hnot_lt, ↓reduceIte] at hp3_ck
  rw [pow12_eq p3 a3 ha3, sig12_eq p3 a3 ha3] at hp3_ck
  have hsM3_gt22 : 22 < sM2 * sigmaPE p3 a3 :=
    lt_of_lt_of_le hsM2_gt22 (Nat.le_mul_of_pos_right sM2 (sigmaPE_pos p3 a3))
  rcases ha4 with rfl | rfl
  · unfold checkM3 at hp3_ck
    simp only [beq_self_eq_true, ↓reduceIte] at hp3_ck
    have hDelta1 : sM2 * sigmaPE p3 a3 * (p4 + 1) = 2 * (M2 * p3 ^ a3) * p4 + Δ := by
      rw [sigmaPE_one, pow_one] at hDelta; linarith
    exact checkM3_a1_sound hp3_ck hp34 hsM3_gt22 (by simpa [pow_one] using hn_lt) hM3_def hDelta1 hΔ
  · unfold checkM3 at hp3_ck
    simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hp3_ck
    exact checkM3_a2_sound hp3_ck hp34 hsM3_gt22 hn_lt hM3_def (hM3p4_def rfl) hDelta hΔ

-- Candidate lists & verified odd-cover certificates
private def L1_61 : List ℕ :=
[
  307, 313, 331, 337, 367, 373
]
private def L2_61 : List ℕ :=
[
  313, 331, 337, 367, 373, 397, 421
]
private def L1_a1 : List ℕ :=
[
  307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541,
  547, 571, 577, 601, 607, 613, 631, 643
]
private def L1_a2 : List ℕ :=
[
  311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467,
  479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599, 617, 641, 647,
  653
]
private def L2_a1 : List ℕ :=
[
  313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547,
  571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757,
  787, 811, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051
]
private def L2_a2 : List ℕ :=
[
  311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467,
  479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599, 617, 641, 647,
  653, 659, 677, 683, 701, 719, 743, 761, 773, 797, 809, 821, 827, 839,
  857, 863, 881, 887, 911, 929, 941, 947, 953, 971, 977, 1013, 1019, 1031,
  1049
]

private def b3_a1_1 : List ℕ :=
[
  313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487
]
private def b3_a1_2 : List ℕ :=
[
  523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727,
  733, 751, 757, 787, 811, 853, 877, 883
]
private def b3_a1_3 : List ℕ :=
[
  907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153,
  1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453,
  1471
]
private def b3_a1_4 : List ℕ :=
[
  1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753,
  1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053,
  2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341,
  2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647,
  2671, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917,
  2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163
]
private def b3_a1_5 : List ℕ :=
[
  3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433,
  3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583, 3607, 3613, 3631, 3637, 3643, 3673,
  3691, 3697, 3727, 3733, 3793, 3823, 3847, 3853, 3877, 3907, 3931, 3943, 3967, 4003,
  4021, 4027, 4051, 4057, 4093, 4111, 4153, 4177, 4201, 4231, 4243, 4261, 4273, 4297,
  4327, 4357, 4363, 4423, 4441, 4447, 4483, 4507, 4513, 4561, 4567, 4591, 4597, 4603,
  4621, 4651, 4657, 4663, 4723, 4783, 4801, 4813, 4831, 4861, 4891, 4903, 4933, 4951,
  4957, 4987, 4993, 5011, 5023, 5041, 5077, 5101, 5107, 5113, 5167, 5197, 5227, 5233,
  5281, 5293, 5323, 5347, 5407, 5413, 5431, 5437, 5443, 5503, 5521, 5527, 5557, 5563,
  5581, 5623, 5641, 5647, 5653, 5683, 5701, 5737, 5743, 5791, 5821, 5827, 5851, 5857,
  5881, 5893, 5923, 5953, 6007, 6037, 6043, 6067, 6073, 6091, 6121, 6133, 6151, 6163,
  6211, 6217, 6241, 6247, 6271, 6277, 6301, 6337, 6343, 6361, 6367, 6373, 6397
]
private def b3_a1_6 : List ℕ :=
[
  6421, 6427, 6451, 6481, 6547, 6553, 6571, 6577, 6607, 6637, 6661, 6673, 6691, 6703,
  6733, 6763, 6781, 6793, 6823, 6841, 6871, 6883, 6901, 6907, 6961, 6967, 6991, 6997,
  7027, 7057, 7081, 7171, 7177, 7207, 7213, 7237, 7243, 7297, 7303, 7321, 7333, 7351,
  7387, 7393, 7411, 7417, 7477, 7507, 7537, 7561, 7573, 7591, 7597, 7603, 7663, 7681,
  7687, 7717, 7723, 7741, 7753, 7867, 7873, 7921, 7927, 7933, 7951, 7957, 7963, 7993,
  8011, 8017, 8023, 8053, 8101, 8137, 8161, 8167, 8191, 8221, 8233, 8263, 8287, 8293,
  8311, 8317, 8353, 8377, 8383, 8431, 8443, 8461, 8467, 8521, 8527, 8563, 8581, 8611,
  8623, 8641, 8647, 8677, 8707, 8713, 8731, 8737, 8761, 8803, 8821, 8863, 8881, 8887,
  8893, 8923, 8941, 8971, 9001, 9007, 9013, 9043, 9067, 9091, 9103, 9127, 9133, 9151,
  9157, 9181, 9187, 9241, 9271, 9277, 9283, 9301, 9313, 9337, 9343, 9391, 9397, 9403,
  9421, 9433, 9463, 9511, 9523, 9547, 9601, 9613, 9631, 9643, 9661, 9697, 9721, 9727,
  9733, 9781, 9787, 9811, 9817, 9871, 9883, 9901, 9907, 9931, 9967, 9973, 9991, 10033,
  10057, 10111, 10117, 10141, 10147, 10177, 10201, 10243, 10267, 10273, 10303, 10321, 10333, 10357,
  10453, 10477, 10501, 10513, 10531, 10567, 10573, 10597, 10627, 10651, 10657, 10663, 10687, 10723,
  10753, 10771, 10807, 10831, 10837, 10861, 10867, 10873, 10891, 10903, 10921, 10957, 10981, 10987,
  10993, 11023, 11047, 11071, 11083, 11113, 11131, 11161, 11173, 11197, 11227, 11251, 11257, 11287,
  11311, 11317, 11353, 11371, 11383, 11413, 11437, 11443, 11461, 11467, 11491, 11497, 11503, 11527,
  11551, 11587, 11593, 11617, 11677, 11701, 11731, 11743, 11821, 11827, 11833, 11857, 11863, 11881,
  11887, 11923, 11941, 11953, 11971
]
private def b3_a1_7 : List ℕ :=
[
  12007, 12037, 12043, 12073, 12091, 12097, 12127, 12157, 12163, 12193, 12211, 12241, 12253, 12277,
  12283, 12301, 12343, 12367, 12373, 12391, 12403, 12421, 12433, 12451, 12457, 12487, 12511, 12517,
  12541, 12547, 12553, 12577, 12583, 12601, 12613, 12637, 12697, 12703, 12721, 12757, 12763, 12781,
  12823, 12841, 12853, 12877, 12907, 12931, 12967, 12973, 13003, 13033, 13063, 13081, 13093, 13147,
  13171, 13177, 13213, 13231, 13261, 13267, 13291, 13297, 13327, 13333, 13381, 13411, 13417, 13441,
  13477, 13483, 13513, 13537, 13561, 13567, 13591, 13597, 13627, 13633, 13681, 13687, 13693, 13711,
  13723, 13807, 13831, 13837, 13843, 13861, 13873, 13903, 13921, 13933, 13963, 13987, 14011, 14017,
  14071, 14083, 14107, 14137, 14143, 14173, 14197, 14221, 14251, 14281, 14293, 14317, 14323, 14341,
  14347, 14401, 14407, 14431, 14437, 14461, 14503, 14527, 14533, 14551, 14557, 14563, 14593, 14647,
  14653, 14683, 14713, 14731, 14737, 14767, 14797, 14803, 14821, 14827, 14851, 14857, 14863, 14887,
  14923, 14941, 14947, 14983, 15013, 15031, 15061, 15073, 15091, 15121, 15151, 15187, 15193, 15217,
  15241, 15247, 15271, 15277, 15307, 15313, 15331, 15343, 15361, 15373, 15391, 15397, 15403, 15427,
  15451, 15481, 15493, 15511, 15541, 15553, 15583, 15601, 15607, 15643, 15661, 15667, 15721, 15727,
  15733, 15787, 15811, 15817, 15823, 15853, 15877, 15901, 15907, 15913, 15931, 15937, 15943, 15973,
  15991, 16033, 16057, 16063, 16087, 16111, 16117, 16141, 16147, 16171, 16183, 16231, 16267, 16333,
  16351, 16363, 16381, 16411, 16417, 16447, 16453, 16477, 16543, 16561, 16567, 16573, 16603, 16633,
  16651, 16657, 16693, 16717, 16741, 16747, 16831, 16837, 16843, 16867, 16903, 16921, 16927, 16963,
  16981, 16987, 16993, 17011, 17041, 17047, 17053, 17077, 17107, 17113, 17137, 17161, 17167, 17191,
  17203, 17257, 17293, 17317, 17341, 17377, 17383, 17401, 17431, 17443, 17467, 17473, 17491, 17497,
  17533, 17551, 17557, 17581, 17593, 17617, 17623, 17653, 17683, 17707, 17713, 17737, 17761, 17767,
  17791, 17821, 17827, 17851, 17863, 17881, 17911, 17923, 17947, 17971, 17977, 18013
]
private def b3_a2_1 : List ℕ :=
[
  311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467,
  479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599, 617, 641, 647,
  653, 659, 677, 683, 701, 719, 743, 761, 773, 797
]
private def b3_a2_2 : List ℕ :=
[
  809, 821, 827, 839, 857, 863, 881, 887, 911, 929, 941, 947, 953, 971,
  977, 1013, 1019, 1031, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187,
  1193, 1217, 1223, 1229, 1259, 1277, 1283, 1289, 1301, 1307, 1319, 1361, 1367, 1373,
  1409, 1427, 1433, 1439, 1451
]

private lemma L1_61_cov : checkOddCoverMod 1 43 307 L1_61 = true := by decide +kernel
private lemma L2_61_cov : checkOddCoverMod 1 59 311 L2_61 = true := by decide +kernel
private lemma L1_a1_cov : checkOddCoverMod 1 174 307 L1_a1 = true := by decide +kernel
private lemma L1_a2_cov : checkOddCoverMod 2 174 307 L1_a2 = true := by decide +kernel
private lemma L2_a1_cov : checkOddCoverMod 1 373 311 L2_a1 = true := by decide +kernel
private lemma L2_a2_cov : checkOddCoverMod 2 373 311 L2_a2 = true := by decide +kernel

private lemma b3_a1_1_cov : checkOddCoverMod 1 97 311 b3_a1_1 = true := by decide +kernel
private lemma b3_a1_2_cov : checkOddCoverMod 1 198 505 b3_a1_2 = true := by decide +kernel
private lemma b3_a1_3_cov : checkOddCoverMod 1 286 901 b3_a1_3 = true := by decide +kernel
private lemma b3_a1_4_cov : checkOddCoverMod 1 848 1473 b3_a1_4 = true := by decide +kernel
private lemma b3_a1_5_cov : checkOddCoverMod 1 1616 3169 b3_a1_5 = true := by decide +kernel
private lemma b3_a1_6_cov : checkOddCoverMod 1 2800 6401 b3_a1_6 = true := by decide +kernel
private lemma b3_a1_7_cov : checkOddCoverMod 1 3011 12001 b3_a1_7 = true := by decide +kernel
private lemma b3_a2_1_cov : checkOddCoverMod 2 245 311 b3_a2_1 = true := by decide +kernel
private lemma b3_a2_2_cov : checkOddCoverMod 2 336 801 b3_a2_2 = true := by decide +kernel

private def checkPat (B sB a1 a2 a3 a4 p2Stop p3Stop : ℕ)
    (L1 L2 : List ℕ) (p3Bs : List (ℕ × ℕ × List ℕ)) : Bool :=
  L1.all (fun p1 =>
    let M1 := B * pow12 p1 a1
    let sM1 := sB * sig12 p1 a1
    if LIMIT ≤ M1 * pow12 (p1 + 2) a2 * pow12 (p1 + 4) a3 * pow12 (p1 + 6) a4 then true
    else if 2 * M1 ≤ sM1 then true
    else if sM1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * M1 * (p1 + 1) * (p1 + 3) * (p1 + 5) then true
    else
      (decide (LIMIT ≤ M1 * pow12 p2Stop a2 * pow12 (p2Stop + 2) a3 * pow12 (p2Stop + 4) a4) ||
       decide (sM1 * p2Stop * (p2Stop + 2) * (p2Stop + 4) ≤ 2 * M1 * (p2Stop - 1) * (p2Stop + 1) * (p2Stop + 3))) &&
      L2.all (fun p2 =>
        if p2 < p1 + 2 then true
        else
          let M2 := M1 * pow12 p2 a2
          let sM2 := sM1 * sig12 p2 a2
          if LIMIT ≤ M2 * pow12 (p2 + 2) a3 * pow12 (p2 + 4) a4 then true
          else if 2 * M2 ≤ sM2 then true
          else if sM2 * (p2 + 2) * (p2 + 4) ≤ 2 * M2 * (p2 + 1) * (p2 + 3) then true
          else
            (decide (LIMIT ≤ M2 * pow12 p3Stop a3 * pow12 (p3Stop + 2) a4) ||
             decide (sM2 * p3Stop * (p3Stop + 2) ≤ 2 * M2 * (p3Stop - 1) * (p3Stop + 1))) &&
            p3Bs.all (fun b => checkP3Bucket a3 a4 M2 sM2 p2 b.1 b.2.1 b.2.2)))

private lemma checkPat_sound {B sB a1 a2 a3 a4 p2Stop p3Stop p1 p2 p3 p4 Δ : ℕ}
    {L1 L2 : List ℕ} {p3Bs : List (ℕ × ℕ × List ℕ)}
    (hck : checkPat B sB a1 a2 a3 a4 p2Stop p3Stop L1 L2 p3Bs = true)
    (ha1 : a1 = 1 ∨ a1 = 2) (ha2 : a2 = 1 ∨ a2 = 2) (ha3 : a3 = 1 ∨ a3 = 2) (ha4 : a4 = 1 ∨ a4 = 2)
    (hp1_mem : p1 ∈ L1) (hp2_mem_of : p2 ≤ p2Stop - 2 → p2 ∈ L2)
    (hp2Stop_odd : p2Stop % 2 = 1) (hp2Stop_ge : 2 ≤ p2Stop)
    (hp3Stop_odd : p3Stop % 2 = 1) (hp3Stop_ge : 2 ≤ p3Stop)
    (hp3_bucket : p3 ≤ p3Stop - 2 → ∃ b ∈ p3Bs, 2 ≤ b.1 ∧ b.1 ≤ p3 ∧ p3 ≤ b.2.1 ∧ p3 ∈ b.2.2)
    (hp1_ge : 307 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp2_odd : Odd p2)
    (hp23 : p2 + 2 ≤ p3) (hp3_odd : Odd p3) (hp34 : p3 + 2 ≤ p4)
    (hsB_gt22 : 22 < sB)
    (hn_lt : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hM1_def : sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1))
    (hM2_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2))
    (hM3_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hM3p4_def : a4 = 2 → sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4))
    (hDelta : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ)
    (hΔ : Δ = 2 ∨ Δ = 22) :
    False := by
  have hΔ_pos : 0 < Δ := by rcases hΔ with rfl | rfl <;> omega
  have hAb : 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by omega
  unfold checkPat at hck
  rw [List.all_eq_true] at hck
  have h1 := hck p1 hp1_mem
  rw [pow12_eq p1 a1 ha1, sig12_eq p1 a1 ha1] at h1
  set M1 := B * p1 ^ a1
  set sM1 := sB * sigmaPE p1 a1
  have hsM1_gt22 : 22 < sM1 := lt_of_lt_of_le hsB_gt22 (Nat.le_mul_of_pos_right sB (sigmaPE_pos p1 a1))
  have hnot_m1_lim : ¬ (LIMIT ≤ M1 * pow12 (p1 + 2) a2 * pow12 (p1 + 4) a3 * pow12 (p1 + 6) a4) := by
    rw [pow12_eq _ a2 ha2, pow12_eq _ a3 ha3, pow12_eq _ a4 ha4]
    have c2 : (p1 + 2) ^ a2 ≤ p2 ^ a2 := Nat.pow_le_pow_left hp12 a2
    have c3 : (p1 + 4) ^ a3 ≤ p3 ^ a3 := Nat.pow_le_pow_left (by omega) a3
    have c4 : (p1 + 6) ^ a4 ≤ p4 ^ a4 := Nat.pow_le_pow_left (by omega) a4
    exact not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 c2) c3) c4) hn_lt)
  have hnot_m1_def : ¬ (2 * M1 ≤ sM1) := not_le.mpr hM1_def
  have hnot_m1_ab : ¬ (sM1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * M1 * (p1 + 1) * (p1 + 3) * (p1 + 5)) := by
    have hstr := abund_lo_strict3 (lo := p1 + 2) (by omega) hp12 hp23 hp34 (by omega) hAb
    have e1 : p1 + 2 - 1 = p1 + 1 := by omega
    have e2 : p1 + 2 + 1 = p1 + 3 := by omega
    have e3 : p1 + 2 + 2 = p1 + 4 := by omega
    have e4 : p1 + 2 + 3 = p1 + 5 := by omega
    have e5 : p1 + 2 + 4 = p1 + 6 := by omega
    rw [e1, e2, e3, e4, e5] at hstr
    exact not_le.mpr hstr
  simp only [hnot_m1_lim, hnot_m1_def, hnot_m1_ab, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h1
  rcases h1 with ⟨hcap2, hall2⟩
  have hp2_le : p2 ≤ p2Stop - 2 := by
    by_contra hgt
    rcases hp2_odd with ⟨m, hm⟩
    have hlo : p2Stop ≤ p2 := by omega
    rcases hcap2 with hlim | hab
    · rw [pow12_eq _ a2 ha2, pow12_eq _ a3 ha3, pow12_eq _ a4 ha4] at hlim
      have c2 : p2Stop ^ a2 ≤ p2 ^ a2 := Nat.pow_le_pow_left hlo a2
      have c3 : (p2Stop + 2) ^ a3 ≤ p3 ^ a3 := Nat.pow_le_pow_left (by omega) a3
      have c4 : (p2Stop + 4) ^ a4 ≤ p4 ^ a4 := Nat.pow_le_pow_left (by omega) a4
      exact not_lt_of_ge hlim (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 c2) c3) c4) hn_lt)
    · have hstr := abund_lo_strict3 hp2Stop_ge hlo hp23 hp34 (by omega) hAb
      exact not_lt_of_ge hab hstr
  have h2 := hall2 p2 (hp2_mem_of hp2_le)
  have hnot_lt2 : ¬ (p2 < p1 + 2) := not_lt.mpr hp12
  simp only [hnot_lt2, ↓reduceIte] at h2
  rw [pow12_eq p2 a2 ha2, sig12_eq p2 a2 ha2] at h2
  set M2 := M1 * p2 ^ a2
  set sM2 := sM1 * sigmaPE p2 a2
  have hsM2_gt22 : 22 < sM2 := lt_of_lt_of_le hsM1_gt22 (Nat.le_mul_of_pos_right sM1 (sigmaPE_pos p2 a2))
  have hnot_m2_lim : ¬ (LIMIT ≤ M2 * pow12 (p2 + 2) a3 * pow12 (p2 + 4) a4) := by
    rw [pow12_eq _ a3 ha3, pow12_eq _ a4 ha4]
    have c3 : (p2 + 2) ^ a3 ≤ p3 ^ a3 := Nat.pow_le_pow_left hp23 a3
    have c4 : (p2 + 4) ^ a4 ≤ p4 ^ a4 := Nat.pow_le_pow_left (by omega) a4
    exact not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M2 c3) c4) hn_lt)
  have hnot_m2_def : ¬ (2 * M2 ≤ sM2) := not_le.mpr hM2_def
  have hnot_m2_ab : ¬ (sM2 * (p2 + 2) * (p2 + 4) ≤ 2 * M2 * (p2 + 1) * (p2 + 3)) := by
    have hstr := abund_lo_strict2 (lo := p2 + 2) (by omega) hp23 hp34 (by omega) hAb
    have e1 : p2 + 2 - 1 = p2 + 1 := by omega
    have e2 : p2 + 2 + 1 = p2 + 3 := by omega
    have e3 : p2 + 2 + 2 = p2 + 4 := by omega
    rw [e1, e2, e3] at hstr
    exact not_le.mpr hstr
  simp only [hnot_m2_lim, hnot_m2_def, hnot_m2_ab, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h2
  rcases h2 with ⟨hcap3, hall3⟩
  have hp3_le : p3 ≤ p3Stop - 2 := by
    by_contra hgt
    rcases hp3_odd with ⟨m, hm⟩
    have hlo : p3Stop ≤ p3 := by omega
    rcases hcap3 with hlim | hab
    · rw [pow12_eq _ a3 ha3, pow12_eq _ a4 ha4] at hlim
      have c3 : p3Stop ^ a3 ≤ p3 ^ a3 := Nat.pow_le_pow_left hlo a3
      have c4 : (p3Stop + 2) ^ a4 ≤ p4 ^ a4 := Nat.pow_le_pow_left (by omega) a4
      exact not_lt_of_ge hlim (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M2 c3) c4) hn_lt)
    · have hstr := abund_lo_strict2 hp3Stop_ge hlo hp34 (by omega) hAb
      exact not_lt_of_ge hab hstr
  obtain ⟨b, hb_mem, hb_lo2, hb_lo_le, hb_hi_le, hp3_in⟩ := hp3_bucket hp3_le
  exact checkP3Bucket_sound (hall3 b hb_mem) ha3 ha4 hp3_in hb_lo2 hb_lo_le hb_hi_le hp23 hp34
    hsM2_gt22 hn_lt hM3_def hM3p4_def hDelta hΔ

-- The 6 finite pattern checks (all fast `decide +kernel`)
private def p3Bs_61 : List (ℕ × ℕ × List ℕ) :=
  [(311, 503, b3_a1_1)]

private def p3Bs_1111 : List (ℕ × ℕ × List ℕ) :=
  [(311, 503, b3_a1_1), (505, 899, b3_a1_2), (901, 1471, b3_a1_3), (1473, 3167, b3_a1_4),
   (3169, 6399, b3_a1_5), (6401, 11999, b3_a1_6), (12001, 18021, b3_a1_7)]

private def p3Bs_3167 : List (ℕ × ℕ × List ℕ) :=
  [(311, 503, b3_a1_1), (505, 899, b3_a1_2), (901, 1471, b3_a1_3), (1473, 3167, b3_a1_4)]

private def p3Bs_1471_a1 : List (ℕ × ℕ × List ℕ) :=
  [(311, 503, b3_a1_1), (505, 899, b3_a1_2), (901, 1471, b3_a1_3)]

private def p3Bs_1471_a2 : List (ℕ × ℕ × List ℕ) :=
  [(311, 799, b3_a2_1), (801, 1471, b3_a2_2)]

private lemma chk_6_1 :
    checkPat 41055926175 81674626904 1 1 1 1 429 505 L1_61 L2_61 p3Bs_61 = true := by decide +kernel
private lemma chk_1111 :
    checkPat 2804175 5574296 1 1 1 1 1057 18023 L1_a1 L2_a1 p3Bs_1111 = true := by decide +kernel
private lemma chk_2111 :
    checkPat 2804175 5574296 2 1 1 1 1057 3169 L1_a2 L2_a1 p3Bs_3167 = true := by decide +kernel
private lemma chk_1211 :
    checkPat 2804175 5574296 1 2 1 1 1057 3169 L1_a1 L2_a2 p3Bs_3167 = true := by decide +kernel
private lemma chk_1121 :
    checkPat 2804175 5574296 1 1 2 1 1057 1473 L1_a1 L2_a1 p3Bs_1471_a2 = true := by decide +kernel
private lemma chk_1112 :
    checkPat 2804175 5574296 1 1 1 2 1057 1473 L1_a1 L2_a1 p3Bs_1471_a1 = true := by decide +kernel

private lemma close_bad_delta {e11 e103 p1 a1 p2 a2 p3 a3 p4 a4 Δ : ℕ}
    (he11 : 2 ≤ e11) (he103 : 1 ≤ e103)
    (hp1_307 : 307 ≤ p1) (hp1_p : p1.Prime) (hp1_odd : Odd p1) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_311 : 311 ≤ p2) (hp2_p : p2.Prime) (hp2_odd : Odd p2) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_313 : 313 ≤ p3) (hp3_p : p3.Prime) (hp3_odd : Odd p3) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_317 : 317 ≤ p4) (ha4 : 1 ≤ a4)
    (hn_lt : 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hM1_def : 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 <
      2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1))
    (hM2_def : 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2))
    (hM3_def : 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hM3p4_def : a4 = 2 → 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
      2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4))
    (hDelta : 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ)
    (hΔ : Δ = 2 ∨ Δ = 22) :
    False := by
  have h11g : 121 ≤ 11 ^ e11 := le_trans (by norm_num : 121 ≤ 11 ^ 2) (Nat.pow_le_pow_right (by omega) he11)
  have h103g : 103 ≤ 103 ^ e103 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 103) he103
  have hp1g : 307 ≤ p1 ^ a1 := le_trans hp1_307 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 311 ≤ p2 ^ a2 := le_trans hp2_311 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 313 ≤ p3 ^ a3 := le_trans hp3_313 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 317 ≤ p4 ^ a4 := le_trans hp4_317 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  -- Bound e11 ≤ 6 and e103 ≤ 3
  have he11_le : e11 ≤ 6 := by
    by_contra hgt
    have hpow : 11 ^ 7 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 := Nat.mul_le_mul_left 225 hpow
    have h2 := Nat.mul_le_mul h1 h103g
    have h3 := Nat.mul_le_mul h2 hp1g
    have h4 := Nat.mul_le_mul h3 hp2g
    have h5 := Nat.mul_le_mul h4 hp3g
    have h6 := Nat.mul_le_mul h5 hp4g
    have hlim : LIMIT ≤ 225 * 11 ^ 7 * 103 * 307 * 311 * 313 * 317 := by decide
    exact not_lt_of_ge (le_trans hlim h6) hn_lt
  have he103_le : e103 ≤ 3 := by
    by_contra hgt
    have hpow : 103 ^ 4 ≤ 103 ^ e103 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 := Nat.mul_le_mul_left 225 h11g
    have h2 := Nat.mul_le_mul h1 hpow
    have h3 := Nat.mul_le_mul h2 hp1g
    have h4 := Nat.mul_le_mul h3 hp2g
    have h5 := Nat.mul_le_mul h4 hp3g
    have h6 := Nat.mul_le_mul h5 hp4g
    have hlim : LIMIT ≤ 225 * 121 * 103 ^ 4 * 307 * 311 * 313 * 317 := by decide
    exact not_lt_of_ge (le_trans hlim h6) hn_lt
  -- Divisibility of n by 3, 5, 103
  have h3_n : 3 ∣ 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 225) _) _) _) _) _) _
  have h5_n : 5 ∣ 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 5 ∣ 225) _) _) _) _) _) _
  have h103_n : 103 ∣ 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 103 (by omega)) _) _) _) _) _
  have hbm_B : badMod (403 * sigmaPE 11 e11 * sigmaPE 103 e103) = false :=
    not_badMod_of_dvd_sigma hDelta hΔ h3_n h5_n h103_n
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  have hbm1 : badMod (sigmaPE p1 a1) = false :=
    not_badMod_of_dvd_sigma hDelta hΔ h3_n h5_n h103_n
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _)
  have hbm2 : badMod (sigmaPE p2 a2) = false :=
    not_badMod_of_dvd_sigma hDelta hΔ h3_n h5_n h103_n
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _)
  have hbm3 : badMod (sigmaPE p3 a3) = false :=
    not_badMod_of_dvd_sigma hDelta hΔ h3_n h5_n h103_n
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _)
  have hp1_nd : hasSmallDiv p1 = false := prime_hasSmallDiv_false hp1_p
  have hp2_nd : hasSmallDiv p2 = false := prime_hasSmallDiv_false hp2_p
  have hp3_nd : hasSmallDiv p3 = false := prime_hasSmallDiv_false hp3_p
  -- Eliminate all (e11, e103) except (2, 1) and (6, 1)
  have hB_cases : (e11 = 2 ∧ e103 = 1) ∨ (e11 = 6 ∧ e103 = 1) := by
    have hlt_min : 225 * 11 ^ e11 * 103 ^ e103 * 307 * 311 * 313 * 317 < LIMIT := by
      have h1 := Nat.mul_le_mul_left (225 * 11 ^ e11 * 103 ^ e103) hp1g
      have h2 := Nat.mul_le_mul h1 hp2g
      have h3 := Nat.mul_le_mul h2 hp3g
      have h4 := Nat.mul_le_mul h3 hp4g
      exact lt_of_le_of_lt h4 hn_lt
    interval_cases e11 <;> interval_cases e103
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd hbm_B (by decide)
    · exact absurd hbm_B (by decide)
    · exact absurd hbm_B (by decide)
    · exact absurd hbm_B (by decide)
    · exact absurd hlt_min (by decide)
    · exact absurd hbm_B (by decide)
    · exact absurd hbm_B (by decide)
    · exact absurd hlt_min (by decide)
    · exact absurd hbm_B (by decide)
    · exact absurd hlt_min (by decide)
    · exact absurd hlt_min (by decide)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd hlt_min (by decide)
    · exact absurd hlt_min (by decide)
  rcases hB_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case (e11, e103) = (2, 1): B = 2804175, sB = 5574296
    have hB_eq : 225 * 11 ^ 2 * 103 ^ 1 = 2804175 := by decide
    have hsB_eq : 403 * sigmaPE 11 2 * sigmaPE 103 1 = 5574296 := by decide
    rw [hB_eq] at hn_lt hM1_def hM2_def hM3_def hM3p4_def hDelta
    rw [hsB_eq] at hM1_def hM2_def hM3_def hM3p4_def hDelta
    -- Bound each a_i ≤ 2 and at most one a_i = 2
    have ha1_le : a1 ≤ 2 := by
      by_contra hgt
      have hpow : 307 ^ 3 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ a1)) (Nat.pow_le_pow_left hp1_307 a1)
      have h1 := Nat.mul_le_mul_left 2804175 hpow
      have h2 := Nat.mul_le_mul h1 hp2g
      have h3 := Nat.mul_le_mul h2 hp3g
      have h4 := Nat.mul_le_mul h3 hp4g
      exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 2804175 * 307 ^ 3 * 311 * 313 * 317) h4) hn_lt
    have ha2_le : a2 ≤ 2 := by
      by_contra hgt
      have hpow : 311 ^ 3 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ a2)) (Nat.pow_le_pow_left hp2_311 a2)
      have h1 := Nat.mul_le_mul_left 2804175 hp1g
      have h2 := Nat.mul_le_mul h1 hpow
      have h3 := Nat.mul_le_mul h2 hp3g
      have h4 := Nat.mul_le_mul h3 hp4g
      exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 2804175 * 307 * 311 ^ 3 * 313 * 317) h4) hn_lt
    have ha3_le : a3 ≤ 2 := by
      by_contra hgt
      have hpow : 313 ^ 3 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ a3)) (Nat.pow_le_pow_left hp3_313 a3)
      have h1 := Nat.mul_le_mul_left 2804175 hp1g
      have h2 := Nat.mul_le_mul h1 hp2g
      have h3 := Nat.mul_le_mul h2 hpow
      have h4 := Nat.mul_le_mul h3 hp4g
      exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 2804175 * 307 * 311 * 313 ^ 3 * 317) h4) hn_lt
    have ha4_le : a4 ≤ 2 := by
      by_contra hgt
      have hpow : 317 ^ 3 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ a4)) (Nat.pow_le_pow_left hp4_317 a4)
      have h1 := Nat.mul_le_mul_left 2804175 hp1g
      have h2 := Nat.mul_le_mul h1 hp2g
      have h3 := Nat.mul_le_mul h2 hp3g
      have h4 := Nat.mul_le_mul h3 hpow
      exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 2804175 * 307 * 311 * 313 * 317 ^ 3) h4) hn_lt
    have hnot_two2 : a1 + a2 + a3 + a4 ≤ 5 := by
      by_contra hgt
      have hpow : 307 ^ 6 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        have p1b : 307 ^ a1 ≤ p1 ^ a1 := Nat.pow_le_pow_left hp1_307 a1
        have p2b : 307 ^ a2 ≤ p2 ^ a2 := Nat.pow_le_pow_left (by omega) a2
        have p3b : 307 ^ a3 ≤ p3 ^ a3 := Nat.pow_le_pow_left (by omega) a3
        have p4b : 307 ^ a4 ≤ p4 ^ a4 := Nat.pow_le_pow_left (by omega) a4
        have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul p1b p2b) p3b) p4b
        have heq : 307 ^ a1 * 307 ^ a2 * 307 ^ a3 * 307 ^ a4 = 307 ^ (a1 + a2 + a3 + a4) := by
          simp only [pow_add]
        rw [heq] at hm
        exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : 6 ≤ a1 + a2 + a3 + a4)) hm
      have hmul : 2804175 * 307 ^ 6 ≤ 2804175 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        have := Nat.mul_le_mul_left 2804175 hpow; simpa [mul_assoc] using this
      exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 2804175 * 307 ^ 6) hmul) hn_lt
    have hAb : 2 * (2804175 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        5574296 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      have : 0 < Δ := by rcases hΔ with rfl | rfl <;> omega
      omega
    have hp1_le653 : p1 ≤ 653 := by
      by_contra hgt
      rcases hp1_odd with ⟨m, hm⟩
      have hlo : 655 ≤ p1 := by omega
      have hstr := abund_lo_strict4 (lo := 655) (by omega) hlo hp12 hp23 hp34 (by omega) hAb
      exact not_lt_of_ge (by decide : 5574296 * 655 * 657 * 659 * 661 ≤ 2 * 2804175 * 654 * 656 * 658 * 660) hstr
    -- Helper for p3 bucket lookup for a3 = 1
    have lookup_a1 : ∀ (hi : ℕ), badMod (sig12 p3 1) = false → p3 ≤ hi →
        (hi = 18021 → ∃ b ∈ p3Bs_1111, 2 ≤ b.1 ∧ b.1 ≤ p3 ∧ p3 ≤ b.2.1 ∧ p3 ∈ b.2.2) ∧
        (hi = 3167 → ∃ b ∈ p3Bs_3167, 2 ≤ b.1 ∧ b.1 ≤ p3 ∧ p3 ≤ b.2.1 ∧ p3 ∈ b.2.2) ∧
        (hi = 1471 → ∃ b ∈ p3Bs_1471_a1, 2 ≤ b.1 ∧ b.1 ≤ p3 ∧ p3 ≤ b.2.1 ∧ p3 ∈ b.2.2) := by
      intro hi hbm3_1 hp3_hi
      have h_b1 : p3 ≤ 503 → p3 ∈ b3_a1_1 := fun h =>
        mem_bucket_of_bounds b3_a1_1_cov hp3_odd hp3_nd hbm3_1 (by decide) (by decide) (by omega) h
      have h_b2 : 505 ≤ p3 → p3 ≤ 899 → p3 ∈ b3_a1_2 := fun h1 h2 =>
        mem_bucket_of_bounds b3_a1_2_cov hp3_odd hp3_nd hbm3_1 (by decide) (by decide) h1 h2
      have h_b3 : 901 ≤ p3 → p3 ≤ 1471 → p3 ∈ b3_a1_3 := fun h1 h2 =>
        mem_bucket_of_bounds b3_a1_3_cov hp3_odd hp3_nd hbm3_1 (by decide) (by decide) h1 h2
      have h_b4 : 1473 ≤ p3 → p3 ≤ 3167 → p3 ∈ b3_a1_4 := fun h1 h2 =>
        mem_bucket_of_bounds b3_a1_4_cov hp3_odd hp3_nd hbm3_1 (by decide) (by decide) h1 h2
      have h_b5 : 3169 ≤ p3 → p3 ≤ 6399 → p3 ∈ b3_a1_5 := fun h1 h2 =>
        mem_bucket_of_bounds b3_a1_5_cov hp3_odd hp3_nd hbm3_1 (by decide) (by decide) h1 h2
      have h_b6 : 6401 ≤ p3 → p3 ≤ 11999 → p3 ∈ b3_a1_6 := fun h1 h2 =>
        mem_bucket_of_bounds b3_a1_6_cov hp3_odd hp3_nd hbm3_1 (by decide) (by decide) h1 h2
      have h_b7 : 12001 ≤ p3 → p3 ≤ 18021 → p3 ∈ b3_a1_7 := fun h1 h2 =>
        mem_bucket_of_bounds b3_a1_7_cov hp3_odd hp3_nd hbm3_1 (by decide) (by decide) h1 h2
      rcases hp3_odd with ⟨m3, hm3⟩
      refine ⟨?_, ?_, ?_⟩
      · intro h18; subst h18
        by_cases c1 : p3 ≤ 503
        · exact ⟨(311, 503, b3_a1_1), by simp [p3Bs_1111], by omega, by omega, c1, h_b1 c1⟩
        · by_cases c2 : p3 ≤ 899
          · exact ⟨(505, 899, b3_a1_2), by simp [p3Bs_1111], by omega, by omega, c2, h_b2 (by omega) c2⟩
          · by_cases c3 : p3 ≤ 1471
            · exact ⟨(901, 1471, b3_a1_3), by simp [p3Bs_1111], by omega, by omega, c3, h_b3 (by omega) c3⟩
            · by_cases c4 : p3 ≤ 3167
              · exact ⟨(1473, 3167, b3_a1_4), by simp [p3Bs_1111], by omega, by omega, c4, h_b4 (by omega) c4⟩
              · by_cases c5 : p3 ≤ 6399
                · exact ⟨(3169, 6399, b3_a1_5), by simp [p3Bs_1111], by omega, by omega, c5, h_b5 (by omega) c5⟩
                · by_cases c6 : p3 ≤ 11999
                  · exact ⟨(6401, 11999, b3_a1_6), by simp [p3Bs_1111], by omega, by omega, c6, h_b6 (by omega) c6⟩
                  · exact ⟨(12001, 18021, b3_a1_7), by simp [p3Bs_1111], by omega, by omega, hp3_hi, h_b7 (by omega) hp3_hi⟩
      · intro h31; subst h31
        by_cases c1 : p3 ≤ 503
        · exact ⟨(311, 503, b3_a1_1), by simp [p3Bs_3167], by omega, by omega, c1, h_b1 c1⟩
        · by_cases c2 : p3 ≤ 899
          · exact ⟨(505, 899, b3_a1_2), by simp [p3Bs_3167], by omega, by omega, c2, h_b2 (by omega) c2⟩
          · by_cases c3 : p3 ≤ 1471
            · exact ⟨(901, 1471, b3_a1_3), by simp [p3Bs_3167], by omega, by omega, c3, h_b3 (by omega) c3⟩
            · exact ⟨(1473, 3167, b3_a1_4), by simp [p3Bs_3167], by omega, by omega, hp3_hi, h_b4 (by omega) hp3_hi⟩
      · intro h14; subst h14
        by_cases c1 : p3 ≤ 503
        · exact ⟨(311, 503, b3_a1_1), by simp [p3Bs_1471_a1], by omega, by omega, c1, h_b1 c1⟩
        · by_cases c2 : p3 ≤ 899
          · exact ⟨(505, 899, b3_a1_2), by simp [p3Bs_1471_a1], by omega, by omega, c2, h_b2 (by omega) c2⟩
          · exact ⟨(901, 1471, b3_a1_3), by simp [p3Bs_1471_a1], by omega, by omega, hp3_hi, h_b3 (by omega) hp3_hi⟩
    interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;> interval_cases a4 <;> (try omega)
    · -- (1, 1, 1, 1)
      rw [← sig12_eq p1 1 (Or.inl rfl)] at hbm1
      rw [← sig12_eq p2 1 (Or.inl rfl)] at hbm2
      rw [← sig12_eq p3 1 (Or.inl rfl)] at hbm3
      exact checkPat_sound chk_1111 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        (mem_bucket_of_bounds L1_a1_cov hp1_odd hp1_nd hbm1 (by decide) (by decide) hp1_307 hp1_le653)
        (fun h => mem_bucket_of_bounds L2_a1_cov hp2_odd hp2_nd hbm2 (by decide) (by decide) hp2_311 h)
        (by decide) (by decide) (by decide) (by decide)
        (fun h => (lookup_a1 18021 hbm3 h).1 rfl)
        hp1_307 hp12 hp2_odd hp23 hp3_odd hp34 (by omega) hn_lt hM1_def hM2_def hM3_def hM3p4_def hDelta hΔ
    · -- (1, 1, 1, 2)
      rw [← sig12_eq p1 1 (Or.inl rfl)] at hbm1
      rw [← sig12_eq p2 1 (Or.inl rfl)] at hbm2
      rw [← sig12_eq p3 1 (Or.inl rfl)] at hbm3
      exact checkPat_sound chk_1112 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
        (mem_bucket_of_bounds L1_a1_cov hp1_odd hp1_nd hbm1 (by decide) (by decide) hp1_307 hp1_le653)
        (fun h => mem_bucket_of_bounds L2_a1_cov hp2_odd hp2_nd hbm2 (by decide) (by decide) hp2_311 h)
        (by decide) (by decide) (by decide) (by decide)
        (fun h => (lookup_a1 1471 hbm3 h).2.2 rfl)
        hp1_307 hp12 hp2_odd hp23 hp3_odd hp34 (by omega) hn_lt hM1_def hM2_def hM3_def hM3p4_def hDelta hΔ
    · -- (1, 1, 2, 1)
      rw [← sig12_eq p1 1 (Or.inl rfl)] at hbm1
      rw [← sig12_eq p2 1 (Or.inl rfl)] at hbm2
      rw [← sig12_eq p3 2 (Or.inr rfl)] at hbm3
      exact checkPat_sound chk_1121 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
        (mem_bucket_of_bounds L1_a1_cov hp1_odd hp1_nd hbm1 (by decide) (by decide) hp1_307 hp1_le653)
        (fun h => mem_bucket_of_bounds L2_a1_cov hp2_odd hp2_nd hbm2 (by decide) (by decide) hp2_311 h)
        (by decide) (by decide) (by decide) (by decide)
        (fun h => by
          rcases hp3_odd with ⟨m3, hm3⟩
          by_cases c1 : p3 ≤ 799
          · exact ⟨(311, 799, b3_a2_1), by simp [p3Bs_1471_a2], by omega, by omega, c1,
              mem_bucket_of_bounds b3_a2_1_cov ⟨m3, hm3⟩ hp3_nd hbm3 (by decide) (by decide) (by omega) c1⟩
          · exact ⟨(801, 1471, b3_a2_2), by simp [p3Bs_1471_a2], by omega, by omega, h,
              mem_bucket_of_bounds b3_a2_2_cov ⟨m3, hm3⟩ hp3_nd hbm3 (by decide) (by decide) (by omega) h⟩)
        hp1_307 hp12 hp2_odd hp23 hp3_odd hp34 (by omega) hn_lt hM1_def hM2_def hM3_def hM3p4_def hDelta hΔ
    · -- (1, 2, 1, 1)
      rw [← sig12_eq p1 1 (Or.inl rfl)] at hbm1
      rw [← sig12_eq p2 2 (Or.inr rfl)] at hbm2
      rw [← sig12_eq p3 1 (Or.inl rfl)] at hbm3
      exact checkPat_sound chk_1211 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
        (mem_bucket_of_bounds L1_a1_cov hp1_odd hp1_nd hbm1 (by decide) (by decide) hp1_307 hp1_le653)
        (fun h => mem_bucket_of_bounds L2_a2_cov hp2_odd hp2_nd hbm2 (by decide) (by decide) hp2_311 h)
        (by decide) (by decide) (by decide) (by decide)
        (fun h => (lookup_a1 3167 hbm3 h).2.1 rfl)
        hp1_307 hp12 hp2_odd hp23 hp3_odd hp34 (by omega) hn_lt hM1_def hM2_def hM3_def hM3p4_def hDelta hΔ
    · -- (2, 1, 1, 1)
      rw [← sig12_eq p1 2 (Or.inr rfl)] at hbm1
      rw [← sig12_eq p2 1 (Or.inl rfl)] at hbm2
      rw [← sig12_eq p3 1 (Or.inl rfl)] at hbm3
      exact checkPat_sound chk_2111 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        (mem_bucket_of_bounds L1_a2_cov hp1_odd hp1_nd hbm1 (by decide) (by decide) hp1_307 hp1_le653)
        (fun h => mem_bucket_of_bounds L2_a1_cov hp2_odd hp2_nd hbm2 (by decide) (by decide) hp2_311 h)
        (by decide) (by decide) (by decide) (by decide)
        (fun h => (lookup_a1 3167 hbm3 h).2.1 rfl)
        hp1_307 hp12 hp2_odd hp23 hp3_odd hp34 (by omega) hn_lt hM1_def hM2_def hM3_def hM3p4_def hDelta hΔ
  · -- Case (e11, e103) = (6, 1): B = 41055926175, sB = 81674626904, forces a1=a2=a3=a4=1
    have hB_eq : 225 * 11 ^ 6 * 103 ^ 1 = 41055926175 := by decide
    have hsB_eq : 403 * sigmaPE 11 6 * sigmaPE 103 1 = 81674626904 := by decide
    rw [hB_eq] at hn_lt hM1_def hM2_def hM3_def hM3p4_def hDelta
    rw [hsB_eq] at hM1_def hM2_def hM3_def hM3p4_def hDelta
    have ha1_eq : a1 = 1 := by
      by_contra hne
      have hpow : 307 ^ 2 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ a1)) (Nat.pow_le_pow_left hp1_307 a1)
      have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 41055926175 hpow) hp2g) hp3g) hp4g
      exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 41055926175 * 307 ^ 2 * 311 * 313 * 317) h4) hn_lt
    have ha2_eq : a2 = 1 := by
      by_contra hne
      have hpow : 311 ^ 2 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ a2)) (Nat.pow_le_pow_left hp2_311 a2)
      have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 41055926175 hp1g) hpow) hp3g) hp4g
      exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 41055926175 * 307 * 311 ^ 2 * 313 * 317) h4) hn_lt
    have ha3_eq : a3 = 1 := by
      by_contra hne
      have hpow : 313 ^ 2 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ a3)) (Nat.pow_le_pow_left hp3_313 a3)
      have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 41055926175 hp1g) hp2g) hpow) hp4g
      exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 41055926175 * 307 * 311 * 313 ^ 2 * 317) h4) hn_lt
    have ha4_eq : a4 = 1 := by
      by_contra hne
      have hpow : 317 ^ 2 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ a4)) (Nat.pow_le_pow_left hp4_317 a4)
      have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 41055926175 hp1g) hp2g) hp3g) hpow
      exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 41055926175 * 307 * 311 * 313 * 317 ^ 2) h4) hn_lt
    subst ha1_eq; subst ha2_eq; subst ha3_eq; subst ha4_eq
    have hp1_le391 : p1 ≤ 391 := by
      by_contra hgt
      rcases hp1_odd with ⟨m, hm⟩
      have h1 : 393 ≤ p1 := by omega
      have h2 : 395 ≤ p2 := by omega
      have h3 : 397 ≤ p3 := by omega
      have h4 : 399 ≤ p4 := by omega
      have hlb : LIMIT ≤ 41055926175 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 * p4 ^ 1 := by
        simp only [pow_one]
        exact le_trans (by decide : LIMIT ≤ 41055926175 * 393 * 395 * 397 * 399)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 41055926175 h1) h2) h3) h4)
      exact not_lt_of_ge hlb hn_lt
    rw [← sig12_eq p1 1 (Or.inl rfl)] at hbm1
    rw [← sig12_eq p2 1 (Or.inl rfl)] at hbm2
    rw [← sig12_eq p3 1 (Or.inl rfl)] at hbm3
    exact checkPat_sound chk_6_1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (mem_bucket_of_bounds L1_61_cov hp1_odd hp1_nd hbm1 (by decide) (by decide) hp1_307 hp1_le391)
      (fun h => mem_bucket_of_bounds L2_61_cov hp2_odd hp2_nd hbm2 (by decide) (by decide) hp2_311 h)
      (by decide) (by decide) (by decide) (by decide)
      (fun h => ⟨(311, 503, b3_a1_1), by simp [p3Bs_61], by omega, by omega, h,
        mem_bucket_of_bounds b3_a1_1_cov hp3_odd hp3_nd hbm3 (by decide) (by decide) (by omega) h⟩)
      hp1_307 hp12 hp2_odd hp23 hp3_odd hp34 (by omega) hn_lt hM1_def hM2_def hM3_def hM3p4_def hDelta hΔ

/- ### Part 4: Extracting proper-divisor deficiencies and assembling `h2_proof` -/

private lemma extract_defs {e11 e103 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_307 : 307 ≤ p1) (hp1_p : p1.Prime) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hsum_eq : ∑ d ∈ (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hPrim : ∀ d ∈ (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors, d.Deficient) :
    (403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 <
      2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1)) ∧
    (403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2)) ∧
    (403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) ∧
    (a4 = 2 → 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
      2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4)) := by
  set B := 225 * 11 ^ e11 * 103 ^ e103
  set M1 := B * p1 ^ a1
  set M2 := M1 * p2 ^ a2
  set M3 := M2 * p3 ^ a3
  set n := M3 * p4 ^ a4
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hp1a_gt1 : 1 < p1 ^ a1 := one_lt_pow₀ (by omega) (by omega)
  have hp2a_gt1 : 1 < p2 ^ a2 := one_lt_pow₀ (by omega) (by omega)
  have hp3a_gt1 : 1 < p3 ^ a3 := one_lt_pow₀ (by omega) (by omega)
  have hp4a_gt1 : 1 < p4 ^ a4 := one_lt_pow₀ (by omega) (by omega)
  have cop_B : ∀ q : ℕ, q.Prime → 307 ≤ q → Nat.Coprime B q := by
    intro q hq hq307
    dsimp only [B]
    have c225 : Nat.Coprime 225 q := show Nat.Coprime (3 ^ 2 * 5 ^ 2) q from
      (((Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)).pow_left 2).mul_left
        (((Nat.coprime_primes (by decide : Nat.Prime 5) hq).mpr (by omega)).pow_left 2)
    have c11 : Nat.Coprime (11 ^ e11) q := ((Nat.coprime_primes (by decide : Nat.Prime 11) hq).mpr (by omega)).pow_left _
    have c103 : Nat.Coprime (103 ^ e103) q := ((Nat.coprime_primes (by decide : Nat.Prime 103) hq).mpr (by omega)).pow_left _
    exact (c225.mul_left c11).mul_left c103
  have hcop_M1p2 : Nat.Coprime M1 p2 :=
    (cop_B p2 hp2_p (by omega)).mul_left (((Nat.coprime_primes hp1_p hp2_p).mpr (by omega)).pow_left _)
  have hcop_M2p3 : Nat.Coprime M2 p3 :=
    ((cop_B p3 hp3_p (by omega)).mul_left (((Nat.coprime_primes hp1_p hp3_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp2_p hp3_p).mpr (by omega)).pow_left _)
  have hcop_M3p4 : Nat.Coprime M3 p4 :=
    (((cop_B p4 hp4_p (by omega)).mul_left (((Nat.coprime_primes hp1_p hp4_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp2_p hp4_p).mpr (by omega)).pow_left _)).mul_left
      (((Nat.coprime_primes hp3_p hp4_p).mpr (by omega)).pow_left _)
  have hM3_sum : ∑ d ∈ M3.divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have hmul := sum_divisors_mul_coprime (hcop_M3p4.pow_right a4)
    rw [hsum_eq, sum_divisors_prime_pow_eq_sigmaPE hp4_p a4] at hmul
    exact Nat.eq_of_mul_eq_mul_right (sigmaPE_pos p4 a4) hmul.symm
  have hM2_sum : ∑ d ∈ M2.divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    have hmul := sum_divisors_mul_coprime (hcop_M2p3.pow_right a3)
    rw [hM3_sum, sum_divisors_prime_pow_eq_sigmaPE hp3_p a3] at hmul
    exact Nat.eq_of_mul_eq_mul_right (sigmaPE_pos p3 a3) hmul.symm
  have hM1_sum : ∑ d ∈ M1.divisors, d =
      403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 := by
    have hmul := sum_divisors_mul_coprime (hcop_M1p2.pow_right a2)
    rw [hM2_sum, sum_divisors_prime_pow_eq_sigmaPE hp2_p a2] at hmul
    exact Nat.eq_of_mul_eq_mul_right (sigmaPE_pos p2 a2) hmul.symm
  have def_to_lt : ∀ d : ℕ, 0 < d → d.Deficient → ∑ x ∈ d.divisors, x < 2 * d := by
    intro d hd hdef
    rw [Nat.Deficient] at hdef
    have hsp : ∑ x ∈ d.divisors, x = (∑ x ∈ d.properDivisors, x) + d := by
      rw [← Nat.insert_self_properDivisors hd.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  have hM1_pos : 0 < M1 := Nat.mul_pos hB_pos (by omega)
  have hM2_pos : 0 < M2 := Nat.mul_pos hM1_pos (by omega)
  have hM3_pos : 0 < M3 := Nat.mul_pos hM2_pos (by omega)
  have hM1_mem : M1 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by dsimp only [n, M3, M2]; ring⟩, ?_⟩
    have hgt23 : 1 < p2 ^ a2 * p3 ^ a3 := lt_trans hp2a_gt1 (lt_mul_of_one_lt_right (by omega) hp3a_gt1)
    have hgt : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := lt_trans hgt23 (lt_mul_of_one_lt_right (by omega) hp4a_gt1)
    dsimp only [n, M3, M2]
    calc M1 = M1 * 1 := (mul_one M1).symm
      _ < M1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_lt_mul_of_pos_left hgt hM1_pos
      _ = M1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hM2_mem : M2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p3 ^ a3 * p4 ^ a4, by dsimp only [n, M3]; ring⟩, ?_⟩
    have hgt : 1 < p3 ^ a3 * p4 ^ a4 := lt_trans hp3a_gt1 (lt_mul_of_one_lt_right (by omega) hp4a_gt1)
    dsimp only [n, M3]
    calc M2 = M2 * 1 := (mul_one M2).symm
      _ < M2 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_lt_mul_of_pos_left hgt hM2_pos
      _ = M2 * p3 ^ a3 * p4 ^ a4 := by ring
  have hM3_mem : M3 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨⟨p4 ^ a4, rfl⟩, lt_mul_of_one_lt_right hM3_pos hp4a_gt1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := def_to_lt M1 hM1_pos (hPrim M1 hM1_mem); rwa [hM1_sum] at h
  · have h := def_to_lt M2 hM2_pos (hPrim M2 hM2_mem); rwa [hM2_sum] at h
  · have h := def_to_lt M3 hM3_pos (hPrim M3 hM3_mem); rwa [hM3_sum] at h
  · intro ha4_eq
    have hM3p4_mem : M3 * p4 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p4, by dsimp only [n]; rw [ha4_eq, sq]; ring⟩, ?_⟩
      dsimp only [n]; rw [ha4_eq, sq]
      calc M3 * p4 = (M3 * p4) * 1 := (mul_one _).symm
        _ < (M3 * p4) * p4 := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hM3_pos (by omega))
        _ = M3 * (p4 * p4) := by ring
    have hM3p4_sum : ∑ d ∈ (M3 * p4).divisors, d =
        403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) := by
      rw [sum_divisors_mul_coprime hcop_M3p4, hM3_sum]
      have hp4s : ∑ d ∈ p4.divisors, d = p4 + 1 := by
        have := sum_divisors_prime_pow_eq_sigmaPE hp4_p 1
        simp only [pow_one, sigmaPE_one] at this; omega
      rw [hp4s]
    have h := def_to_lt (M3 * p4) (Nat.mul_pos hM3_pos (by omega)) (hPrim (M3 * p4) hM3p4_mem)
    rwa [hM3p4_sum] at h

set_option maxHeartbeats 800000 in
private lemma h2_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', e11⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p103', e103⟩, xs4, h103, hxs4, rfl⟩
  rw [List.forall₂_nil_left_iff] at hxs4; subst hxs4
  rcases h3 with ⟨_, rfl, _, he3_ex⟩
  rcases h5 with ⟨_, rfl, _, he5_ex⟩
  rcases h11 with ⟨_, rfl, he11, _⟩
  rcases h103 with ⟨_, rfl, he103, _⟩
  dsimp only at he11 he103
  have he3_eq : e3 = 2 := (he3_ex rfl).symm
  have he5_eq : e5 = 2 := (he5_ex rfl).symm
  subst he3_eq; subst he5_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp only [List.foldr] at hys
    obtain ⟨hp1_295, _, hp1_p, hp1_odd, ha1, hp12, _, hp2_p, hp2_odd, ha2,
            hp23, _, hp3_p, hp3_odd, ha3, hp34, _, hp4_p, hp4_odd, ha4, _⟩ := hys
    have hsum_all := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    have hn_eq : n = 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, ← mul_assoc]
      have h225 : 3 ^ 2 * 5 ^ 2 = 225 := by norm_num
      rw [h225]
    have hsum_eq : ∑ d ∈ n.divisors, d =
        403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      have hs3 : sigmaPE 3 2 = 13 := by decide
      have hs5 : sigmaPE 5 2 = 31 := by decide
      have h403 : 13 * 31 = 403 := by norm_num
      dsimp only [n]
      rw [hsum_all]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        hs3, hs5, mul_one, ← mul_assoc, h403]
    clear hxs hxs1 hxs2 hxs3 hprimes hpw hsum_all hlen he3_ex he5_ex
    have hp1_307 : 307 ≤ p1 := prime_ge_307 hp1_p hp1_295
    have hp2_311 : 311 ≤ p2 := prime_ge_311 hp2_p (by omega)
    have hp3_313 : 313 ≤ p3 := by omega
    have hp4_317 : 317 ≤ p4 := prime_ge_317 hp4_p (by omega)
    have hn_lt' : 225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT := by
      rw [← hn_eq]; exact hn_lt
    have hsum_eq' : ∑ d ∈ (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
        403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      rw [← hn_eq]; exact hsum_eq
    have hPrim' : ∀ d ∈ (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors, d.Deficient := by
      rw [← hn_eq]; exact hPrim
    obtain ⟨hM1_def, hM2_def, hM3_def, hM3p4_def⟩ :=
      extract_defs hp1_307 hp1_p ha1 hp12 hp2_p ha2 hp23 hp3_p ha3 hp34 hp4_p ha4 hsum_eq' hPrim'
    have hAb : 2 * n < ∑ d ∈ n.divisors, d := by
      have h1 : n.Abundant := hweird.1
      rw [Nat.Abundant] at h1
      have hn_pos : 0 < n := by rw [hn_eq]; positivity
      have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
        rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      omega
    have hB_lt := sigma_B_lt e11 e103
    have hBpos : 0 < 225 * 11 ^ e11 * 103 ^ e103 := by positivity
    have hAb' : 2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
        403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      rw [← hn_eq, ← hsum_eq]; exact hAb
    have hp1_le759 : p1 ≤ 759 := p1_le_759_uncond hBpos hB_lt hp1_odd hp12 hp23 hp34 hAb'
    have h10_lt' : 10 * (403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
        21 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
      sigma_mul_10_lt_21n hBpos hB_lt hp1_307 hp2_311 hp3_313 hp4_317
    set Δ := (∑ d ∈ n.divisors, d) - 2 * n
    by_cases hge23 : 23 ≤ Δ
    · have hge23' : 23 ≤ 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
          2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
        rw [← hn_eq, ← hsum_eq]; exact hge23
      exact hweird.2 (by
        rw [hn_eq]
        exact close_ge23 he11 he103 hp1_307 hp1_le759 hp1_p ha1 hp12 hp2_311 hp2_p ha2
          hp23 hp3_313 hp3_p ha3 hp34 hp4_317 hp4_p ha4 hn_lt' hsum_eq' hAb' h10_lt' hge23')
    · -- All-even exponents exceed 10^21, so 2 ∣ σ(n), hence Δ is even
      have h2_dvd_sigma : 2 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsum_eq]
        by_cases o11 : Odd e11
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (sigmaPE_even_of_odd_odd (by decide) o11) _) _) _) _) _) _
        · by_cases o103 : Odd e103
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (sigmaPE_even_of_odd_odd (by decide) o103) _) _) _) _) _
          · by_cases oa1 : Odd a1
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right (sigmaPE_even_of_odd_odd hp1_odd oa1) _) _) _) _
            · by_cases oa2 : Odd a2
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right (sigmaPE_even_of_odd_odd hp2_odd oa2) _) _) _
              · by_cases oa3 : Odd a3
                · exact dvd_mul_of_dvd_left
                    (dvd_mul_of_dvd_right (sigmaPE_even_of_odd_odd hp3_odd oa3) _) _
                · by_cases oa4 : Odd a4
                  · exact dvd_mul_of_dvd_right (sigmaPE_even_of_odd_odd hp4_odd oa4) _
                  · exfalso
                    have he103_2 : 2 ≤ e103 := by
                      rcases Nat.even_or_odd e103 with ⟨k, hk⟩ | ho
                      · omega
                      · exact absurd ho o103
                    have ha1_2 : 2 ≤ a1 := by rcases Nat.even_or_odd a1 with ⟨k, hk⟩ | ho; omega; exact absurd ho oa1
                    have ha2_2 : 2 ≤ a2 := by rcases Nat.even_or_odd a2 with ⟨k, hk⟩ | ho; omega; exact absurd ho oa2
                    have ha3_2 : 2 ≤ a3 := by rcases Nat.even_or_odd a3 with ⟨k, hk⟩ | ho; omega; exact absurd ho oa3
                    have ha4_2 : 2 ≤ a4 := by rcases Nat.even_or_odd a4 with ⟨k, hk⟩ | ho; omega; exact absurd ho oa4
                    have g11 : 11 ^ 2 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by omega) he11
                    have g103 : 103 ^ 2 ≤ 103 ^ e103 := Nat.pow_le_pow_right (by omega) he103_2
                    have gp1 : 307 ^ 2 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_right (by omega) ha1_2) (Nat.pow_le_pow_left hp1_307 a1)
                    have gp2 : 311 ^ 2 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_right (by omega) ha2_2) (Nat.pow_le_pow_left hp2_311 a2)
                    have gp3 : 313 ^ 2 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_right (by omega) ha3_2) (Nat.pow_le_pow_left hp3_313 a3)
                    have gp4 : 317 ^ 2 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_right (by omega) ha4_2) (Nat.pow_le_pow_left hp4_317 a4)
                    have h6 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                      (Nat.mul_le_mul (Nat.mul_le_mul_left 225 g11) g103) gp1) gp2) gp3) gp4
                    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 225 * 11 ^ 2 * 103 ^ 2 * 307 ^ 2 * 311 ^ 2 * 313 ^ 2 * 317 ^ 2) h6) hn_lt'
      have hΔ_even : Δ % 2 = 0 := by
        rcases h2_dvd_sigma with ⟨a, ha⟩
        dsimp only [Δ]; omega
      have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
      have hn_pos : 0 < n := by rw [hn_eq]; positivity
      have h27225_dvd : 27225 ∣ n := by
        rw [hn_eq]
        have h121 : 121 ∣ 11 ^ e11 := Nat.pow_dvd_pow 11 he11
        have hbase : 27225 ∣ 225 * 11 ^ e11 := show 225 * 121 ∣ 225 * 11 ^ e11 from Nat.mul_dvd_mul_left 225 h121
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left hbase _) _) _) _) _
      have h27225_le : 27225 ≤ n := Nat.le_of_dvd hn_pos h27225_dvd
      have close_pair : ∀ x y : ℕ, x < y → y < 27225 → x ∣ 27225 → y ∣ 27225 → x + y = Δ → False := by
        intro x y hxy hy hx_d hy_d hsum
        exact hweird.2 (pseudoperfect_of_complement hn_pos hAb (T := {x, y})
          (by intro d hd
              rw [Nat.mem_properDivisors]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl
              · exact ⟨dvd_trans hx_d h27225_dvd, by omega⟩
              · exact ⟨dvd_trans hy_d h27225_dvd, by omega⟩)
          (by rw [Finset.sum_pair (ne_of_lt hxy)]; exact hsum))
      have hΔ_split : Δ = 4 ∨ Δ = 6 ∨ Δ = 8 ∨ Δ = 10 ∨ Δ = 12 ∨ Δ = 14 ∨ Δ = 16 ∨ Δ = 18 ∨ Δ = 20 ∨ (Δ = 2 ∨ Δ = 22) := by omega
      rcases hΔ_split with h4 | h6 | h8 | h10 | h12 | h14 | h16 | h18 | h20 | hbad
      · exact close_pair 1 3 (by omega) (by omega) (by decide) (by decide) (by omega)
      · exact close_pair 1 5 (by omega) (by omega) (by decide) (by decide) (by omega)
      · exact close_pair 3 5 (by omega) (by omega) (by decide) (by decide) (by omega)
      · exact close_pair 1 9 (by omega) (by omega) (by decide) (by decide) (by omega)
      · exact close_pair 1 11 (by omega) (by omega) (by decide) (by decide) (by omega)
      · exact close_pair 3 11 (by omega) (by omega) (by decide) (by decide) (by omega)
      · exact close_pair 1 15 (by omega) (by omega) (by decide) (by decide) (by omega)
      · exact close_pair 3 15 (by omega) (by omega) (by decide) (by decide) (by omega)
      · exact close_pair 5 15 (by omega) (by omega) (by decide) (by decide) (by omega)
      · have hDelta_eq : 403 * sigmaPE 11 e11 * sigmaPE 103 e103 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
            2 * (225 * 11 ^ e11 * 103 ^ e103 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ := by
          dsimp only [Δ]; rw [← hn_eq, ← hsum_eq]; omega
        exact close_bad_delta he11 he103 hp1_307 hp1_p hp1_odd ha1 hp12 hp2_311 hp2_p hp2_odd ha2
          hp23 hp3_313 hp3_p hp3_odd ha3 hp34 hp4_317 ha4 hn_lt' hM1_def hM2_def hM3_def hM3p4_def hDelta_eq hbad
  · simp at hlen

end Erdos470Cutoff295H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 :=
  Erdos470Cutoff295H2.h2_proof
