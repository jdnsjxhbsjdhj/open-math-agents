import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1
-- Credit: @bigdegenenergy

/-!
Reduction of smooth-shifted primes (Friedlander 1989 / AGP Section 3)

We reduce the powersmooth-shifted prime hypothesis `H1` of
`Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1`
(`q ∈ (c u^13, u^13]` with `q - 1 ∣ W ≤ 4^(u^4)`) to two analytic ingredients:

* `H1`: The Bombieri-Vinogradov theorem (Chebyshev theta form).
* `H2`: Friedlander (1989) bilinear upper bound on rough-cofactor shifted primes
  for moduli `a = r₁ * r₂` with `r₁ < r₂` primes in `(x^(249/1000), x^(499/2000)]`,
  `x = u^13`.

Inside `main`, we prove completely:
1. The Chebyshev LCM upper bound `Nat.lcmUpto n ≤ 4 ^ n` for all `n : ℕ`, via the
   trinomial divisibility `Nat.lcmUpto (6 * m) ∣ Nat.lcmUpto m * choose(6m, 3m) * choose(3m, m)`
   and the elementary bound `choose(6m, 3m) * choose(3m, m) ≤ 432 ^ m`.
2. The powersmooth-vs-smooth reduction: at most `3 * u^11` integers `q ∈ (u^13 / 2, u^13]`
   have `q - 1` `u^4`-smooth without dividing `Nat.lcmUpto (u^4)`.
3. A positive constant lower bound on `∑_{a ∈ A(u)} 1 / φ(a)` via Chebyshev prime bounds.
4. Multiplicity-at-most-6 combinatorics for `a = r₁ * r₂ ∣ q - 1` and extraction of
   `c * u^13 / log(u + 2)` powersmooth-shifted primes from `H1` and `H2`.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1

open Finset Real Filter
open scoped BigOperators Classical

/-- Bombieri-Vinogradov theorem (theta version, an arbitrary coprime residue for each modulus). -/
def H1 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,
      |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a q % q),
          Real.log p - x / (Nat.totient q : ℝ)| ≤ C * x / Real.log x ^ A

/-- Friedlander (1989) bilinear upper bound on rough-cofactor shifted primes for
moduli `a = r₁ * r₂` with `r₁ < r₂` primes in `(x^(249/1000), x^(499/2000)]` and `x = u^13`. -/
def H2 : Prop :=
  ∃ U₀ : ℕ, ∀ u : ℕ, U₀ ≤ u →
    let x : ℕ := u ^ 13
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    ∑ a ∈ A, ∑ q ∈ (Finset.Ioc (u ^ 4) x).filter Nat.Prime,
      ∑ p ∈ (Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]),
        Real.log (p : ℝ) ≤
      (99 / 100 : ℝ) * ((x : ℝ) / 2) * ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)

namespace Helpers

-- ============================================================================
-- Section 1: Elementary Chebyshev LCM bound `Nat.lcmUpto n ≤ 4 ^ n`
-- ============================================================================

private lemma lcmUpto_le_four_pow_lt_54 : ∀ k : Fin 54, Nat.lcmUpto k.val ≤ 4 ^ k.val := by
  let f : ℕ → ℕ := Nat.rec 1 (fun n acc => Nat.lcm acc (n + 1))
  have hfeq : ∀ n : ℕ, f n = Nat.lcmUpto n := by
    intro n
    induction n with
    | zero => simp [f, Nat.lcmUpto]
    | succ k ih =>
      change Nat.lcm (f k) (k + 1) = Nat.lcmUpto (k + 1)
      rw [ih, Nat.lcmUpto, Nat.lcmUpto]
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.lcm_insert]
      change Nat.lcm ((Finset.Icc 1 k).lcm id) (k + 1) = Nat.lcm (k + 1) ((Finset.Icc 1 k).lcm id)
      exact Nat.lcm_comm _ _
  have hdec : ∀ k : Fin 54, f k.val ≤ 4 ^ k.val := by decide +kernel
  intro k
  rw [← hfeq k.val]
  exact hdec k

private lemma multinom_le_432_pow (m : ℕ) :
    Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m ≤ 432 ^ m := by
  have h1 : Nat.choose (6 * m) (3 * m) * 3 ^ (3 * m) * 3 ^ (3 * m) ≤ (3 + 3) ^ (6 * m) := by
    rw [add_pow]
    have hmem : 3 * m ∈ Finset.range (6 * m + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k => 3 ^ k * 3 ^ (6 * m - k) * (6 * m).choose k)
      (fun _ _ => Nat.zero_le _) hmem
    have hsub : 6 * m - 3 * m = 3 * m := by omega
    rw [hsub] at hle
    linarith
  have h2 : Nat.choose (3 * m) m * 2 ^ (2 * m) * 1 ^ m ≤ (2 + 1) ^ (3 * m) := by
    rw [add_pow]
    have hmem : 2 * m ∈ Finset.range (3 * m + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k => 2 ^ k * 1 ^ (3 * m - k) * (3 * m).choose k)
      (fun _ _ => Nat.zero_le _) hmem
    have hsub : 3 * m - 2 * m = m := by omega
    have hsym : (3 * m).choose (2 * m) = (3 * m).choose m := by
      rw [← Nat.choose_symm (by omega : m ≤ 3 * m)]
      congr 1
      omega
    rw [hsub, hsym] at hle
    linarith
  have h3 : (3 + 3 : ℕ) ^ (6 * m) = 6 ^ (6 * m) := by norm_num
  have h4 : (2 + 1 : ℕ) ^ (3 * m) = 3 ^ (3 * m) := by norm_num
  rw [h3] at h1
  rw [h4, one_pow, mul_one] at h2
  have hmul : (Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m) * (3 ^ (3 * m) * 2 ^ (2 * m)) ≤
      6 ^ (6 * m) := by
    calc (Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m) * (3 ^ (3 * m) * 2 ^ (2 * m))
        = Nat.choose (6 * m) (3 * m) * 3 ^ (3 * m) * (Nat.choose (3 * m) m * 2 ^ (2 * m)) := by ring
      _ ≤ Nat.choose (6 * m) (3 * m) * 3 ^ (3 * m) * 3 ^ (3 * m) :=
          Nat.mul_le_mul_left _ h2
      _ ≤ 6 ^ (6 * m) := h1
  have h6eq : 6 ^ (6 * m) = 432 ^ m * (3 ^ (3 * m) * 2 ^ (2 * m)) := by
    have h1' : (6 : ℕ) ^ (6 * m) = (6 ^ 6) ^ m := by rw [← pow_mul]
    have h2' : (3 : ℕ) ^ (3 * m) = (3 ^ 3) ^ m := by rw [← pow_mul]
    have h3' : (2 : ℕ) ^ (2 * m) = (2 ^ 2) ^ m := by rw [← pow_mul]
    rw [h1', h2', h3', ← mul_pow, ← mul_pow]
    norm_num
  rw [h6eq] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))

private lemma lcmUpto_six_mul_dvd (m : ℕ) :
    Nat.lcmUpto (6 * m) ∣ Nat.lcmUpto m * (Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m) := by
  set M := Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m
  have hMpos : 0 < M := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hne1 : Nat.lcmUpto (6 * m) ≠ 0 := Nat.lcmUpto_ne_zero (6 * m)
  have hne2 : Nat.lcmUpto m * M ≠ 0 := mul_ne_zero (Nat.lcmUpto_ne_zero m) hMpos.ne'
  rw [← Nat.factorization_prime_le_iff_dvd hne1 hne2]
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero m) hMpos.ne', Finsupp.add_apply,
    Nat.factorization_lcmUpto (6 * m) hp, Nat.factorization_lcmUpto m hp]
  have hfac_eq : M * (Nat.factorial (3 * m) * Nat.factorial (2 * m) * Nat.factorial m) =
      Nat.factorial (6 * m) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 * m ≤ 6 * m by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
    have hsub1 : 6 * m - 3 * m = 3 * m := by omega
    have hsub2 : 3 * m - m = 2 * m := by omega
    rw [hsub1] at h1
    rw [hsub2] at h2
    dsimp only [M]
    calc (6 * m).choose (3 * m) * (3 * m).choose m *
          (Nat.factorial (3 * m) * Nat.factorial (2 * m) * Nat.factorial m)
        = (6 * m).choose (3 * m) * Nat.factorial (3 * m) *
          ((3 * m).choose m * Nat.factorial m * Nat.factorial (2 * m)) := by ring
      _ = (6 * m).choose (3 * m) * Nat.factorial (3 * m) * Nat.factorial (3 * m) := by rw [h2]
      _ = Nat.factorial (6 * m) := h1
  set b := p.log (6 * m) + 1
  have hb6 : p.log (6 * m) < b := by omega
  have hb3 : p.log (3 * m) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb6
  have hb2 : p.log (2 * m) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb6
  have hb1 : p.log m < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb6
  have hfac_p : M.factorization p +
      ((Nat.factorial (3 * m)).factorization p + (Nat.factorial (2 * m)).factorization p +
        (Nat.factorial m).factorization p) =
      (Nat.factorial (6 * m)).factorization p := by
    have := congr_arg (fun n => n.factorization p) hfac_eq
    simp only [Nat.factorization_mul hMpos.ne'
      (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _)),
      Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply] at this
    linarith
  rw [Nat.factorization_factorial hp hb6, Nat.factorization_factorial hp hb3,
    Nat.factorization_factorial hp hb2, Nat.factorization_factorial hp hb1] at hfac_p
  have hsum_ge : (∑ i ∈ Finset.Ico 1 b, (3 * m / p ^ i + 2 * m / p ^ i + m / p ^ i)) +
      (p.log (6 * m) - p.log m) ≤ ∑ i ∈ Finset.Ico 1 b, 6 * m / p ^ i := by
    have hcard : p.log (6 * m) - p.log m =
        ∑ i ∈ Finset.Ico 1 b, if p.log m < i then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : (Finset.Ico 1 b).filter (fun i => p.log m < i) =
          Finset.Ico (p.log m + 1) b := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Ico]
        omega
      rw [hfilt, Nat.card_Ico]
      have hle : p.log m ≤ p.log (6 * m) := Nat.log_mono_right (by omega)
      omega
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    set d := p ^ i
    have hd_pos : 0 < d := pow_pos hp.pos i
    have hdiv3 : 3 * m / d = (6 * m / d) / 2 := by
      rw [Nat.div_div_eq_div_mul, mul_comm d 2, ← Nat.div_div_eq_div_mul]
      congr 1
      omega
    have hdiv2 : 2 * m / d = (6 * m / d) / 3 := by
      rw [Nat.div_div_eq_div_mul, mul_comm d 3, ← Nat.div_div_eq_div_mul]
      congr 1
      omega
    have hdiv1 : m / d = (6 * m / d) / 6 := by
      rw [Nat.div_div_eq_div_mul, mul_comm d 6, ← Nat.div_div_eq_div_mul]
      congr 1
      omega
    rw [hdiv3, hdiv2, hdiv1]
    set k := 6 * m / d
    split_ifs with hgt
    · have hpi_le : d ≤ 6 * m := by
        have hi_le : i ≤ p.log (6 * m) := by
          have := (Finset.mem_Ico.mp hi).2
          omega
        by_cases hm0 : m = 0
        · simp [hm0, b] at hi
        exact (Nat.pow_le_pow_right hp.pos hi_le).trans (Nat.pow_log_le_self p (by omega))
      have hpi_gt : m < d := Nat.lt_pow_of_log_lt hp.one_lt hgt
      have hk1 : 1 ≤ k := Nat.div_pos hpi_le hd_pos
      have hk5 : k ≤ 5 := by
        have hlt6 : 6 * m < 6 * d := by omega
        have : 6 * m / d < 6 := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by linarith)
        omega
      omega
    · omega
  have hsum_eq : ∑ i ∈ Finset.Ico 1 b, (3 * m / p ^ i + 2 * m / p ^ i + m / p ^ i) =
      (∑ i ∈ Finset.Ico 1 b, 3 * m / p ^ i) + (∑ i ∈ Finset.Ico 1 b, 2 * m / p ^ i) +
      (∑ i ∈ Finset.Ico 1 b, m / p ^ i) := by
    simp only [Finset.sum_add_distrib]
  rw [hsum_eq] at hsum_ge
  omega

private lemma pow_1728_le_4096 {q : ℕ} (hq : 9 ≤ q) : 1728 ^ (q + 1) ≤ 4096 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 1728 ^ (k + 1 + 1) = 1728 ^ (k + 1) * 1728 := by rw [pow_succ]
      _ ≤ 4096 ^ k * 4096 := Nat.mul_le_mul ih (by omega)
      _ = 4096 ^ (k + 1) := by rw [pow_succ]

lemma lcmUpto_le_four_pow : ∀ n : ℕ, Nat.lcmUpto n ≤ 4 ^ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h54 : n < 54
    · exact lcmUpto_le_four_pow_lt_54 ⟨n, h54⟩
    · have hn54 : 54 ≤ n := Nat.le_of_not_lt h54
      set q := n / 6
      have hq9 : 9 ≤ q := by omega
      set m := q + 1
      have hm_lt : m < n := by omega
      have hn_le : n ≤ 6 * m := by omega
      have hdvd1 : Nat.lcmUpto n ∣ Nat.lcmUpto (6 * m) := by
        rw [Nat.lcmUpto, Nat.lcmUpto]
        exact Finset.lcm_dvd fun k hk =>
          Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
            (Finset.mem_Icc.mp hk).2.trans hn_le⟩)
      have hdvd2 := hdvd1.trans (lcmUpto_six_mul_dvd m)
      have hMpos : 0 < Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m :=
        Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
      have hle1 : Nat.lcmUpto n ≤
          Nat.lcmUpto m * (Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m) :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos m) hMpos) hdvd2
      have hle2 : Nat.lcmUpto m ≤ 4 ^ m := ih m hm_lt
      have hle3 : Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m ≤ 432 ^ m :=
        multinom_le_432_pow m
      calc Nat.lcmUpto n ≤ 4 ^ m * 432 ^ m := hle1.trans (Nat.mul_le_mul hle2 hle3)
        _ = 1728 ^ (q + 1) := by dsimp only [m]; rw [← mul_pow]; norm_num
        _ ≤ 4096 ^ q := pow_1728_le_4096 hq9
        _ = 4 ^ (6 * q) := by rw [pow_mul]; norm_num
        _ ≤ 4 ^ n := Nat.pow_le_pow_right (by omega) (by omega)

-- ============================================================================
-- Section 2: Powersmooth vs Smooth Removal (`≤ 3 * u^11` exceptions)
-- ============================================================================

private lemma sum_inv_sq_Ioc_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (1 : ℝ) / ((a - 1 : ℕ) : ℝ) := by
  have hstep : ∀ n ∈ Finset.Ioc a b,
      (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := le_trans ha (le_of_lt (Finset.mem_Ioc.mp hn).1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [div_sub_div _ _ hnm1_pos.ne' hn_pos.ne', one_mul, mul_one,
      div_le_div_iff₀ (sq_pos_of_pos hn_pos) (mul_pos hnm1_pos hn_pos)]
    rw [hsub]
    nlinarith
  have htel : ∀ k : ℕ, ∑ n ∈ Finset.Ioc a (a + k),
      ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
      (1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((a + k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIoc : Finset.Ioc a (a + (k + 1)) = insert (a + k + 1) (Finset.Ioc a (a + k)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
      have hsub : a + k + 1 - 1 = a + k := by omega
      rw [hsub]
      have hadd : a + (k + 1) = a + k + 1 := by omega
      rw [hadd]
      ring
  by_cases hab : b ≤ a
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hab)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hlt : a < b := lt_of_not_ge hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    calc ∑ n ∈ Finset.Ioc a (a + k), (1 : ℝ) / ((n : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Ioc a (a + k), ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = (1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((a + k : ℕ) : ℝ) := htel k
      _ ≤ (1 : ℝ) / (a : ℝ) := by linarith [show (0 : ℝ) ≤ (1 : ℝ) / ((a + k : ℕ) : ℝ) by positivity]
      _ ≤ (1 : ℝ) / ((a - 1 : ℕ) : ℝ) := by
          refine div_le_div_of_nonneg_left (by norm_num) ?_ ?_
          · exact_mod_cast (show 0 < a - 1 by omega)
          · exact_mod_cast (show a - 1 ≤ a by omega)

private lemma card_mult_shifted_le (x d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 x).filter (fun q => 1 < q ∧ d ∣ q - 1)).card ≤ x / d := by
  have hsub : (Finset.Icc 1 x).filter (fun q => 1 < q ∧ d ∣ q - 1) ⊆
      (Finset.Icc 1 (x / d)).image (fun k => d * k + 1) := by
    intro q hq
    obtain ⟨hqIcc, hq1, hdvd⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, hqx⟩ := Finset.mem_Icc.mp hqIcc
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    have hk_le : k ≤ x / d := by
      refine (Nat.le_div_iff_mul_le hd).mpr ?_
      rw [mul_comm]
      omega
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, by omega⟩
  calc ((Finset.Icc 1 x).filter (fun q => 1 < q ∧ d ∣ q - 1)).card
      ≤ ((Finset.Icc 1 (x / d)).image (fun k => d * k + 1)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (x / d)).card := Finset.card_image_le
    _ = x / d := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (x / d) 1

lemma card_non_powersmooth_le (u : ℕ) (hu : 2 ≤ u) :
    let x := u ^ 13
    let y := u ^ 4
    (((Finset.Ioc (x / 2) x).filter
      (fun q => q.Prime ∧ (∀ r ∈ (q - 1).primeFactors, r ≤ y) ∧ ¬ (q - 1 ∣ Nat.lcmUpto y))).card : ℝ) ≤
      3 * ((u : ℝ) ^ 11) := by
  intro x y
  set Bad := (Finset.Ioc (x / 2) x).filter
    (fun q => q.Prime ∧ (∀ r ∈ (q - 1).primeFactors, r ≤ y) ∧ ¬ (q - 1 ∣ Nat.lcmUpto y))
  set P := (Finset.Icc 1 y).filter Nat.Prime
  have hcover : Bad ⊆ P.biUnion (fun p => (Finset.Icc 1 x).filter (fun q => 1 < q ∧ p ^ (p.log y + 1) ∣ q - 1)) := by
    intro q hq
    obtain ⟨hqIoc, hqp, hsmooth, hndvd⟩ := Finset.mem_filter.mp hq
    have hqm1_ne : q - 1 ≠ 0 := by have := hqp.two_le; omega
    have hnot : ¬ ∀ p : ℕ, p.Prime → (q - 1).factorization p ≤ (Nat.lcmUpto y).factorization p := by
      intro hall
      exact hndvd ((Nat.factorization_prime_le_iff_dvd hqm1_ne (Nat.lcmUpto_ne_zero y)).mp hall)
    push Not at hnot
    obtain ⟨p, hpp, hlt⟩ := hnot
    rw [Nat.factorization_lcmUpto y hpp] at hlt
    have hp_mem_fac : p ∈ (q - 1).primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    have hpy : p ≤ y := hsmooth p hp_mem_fac
    have hp_in_P : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hpy⟩, hpp⟩
    have hpow_dvd : p ^ (p.log y + 1) ∣ q - 1 :=
      (hpp.pow_dvd_iff_le_factorization hqm1_ne).mpr hlt
    have hq_Icc : q ∈ Finset.Icc 1 x := Finset.mem_Icc.mpr ⟨hqp.one_le, (Finset.mem_Ioc.mp hqIoc).2⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp_in_P, Finset.mem_filter.mpr ⟨hq_Icc, hqp.one_lt, hpow_dvd⟩⟩
  have hcard_le : Bad.card ≤ ∑ p ∈ P, x / (p ^ (p.log y + 1)) := by
    calc Bad.card
        ≤ (P.biUnion (fun p => (Finset.Icc 1 x).filter (fun q => 1 < q ∧ p ^ (p.log y + 1) ∣ q - 1))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ p ∈ P, ((Finset.Icc 1 x).filter (fun q => 1 < q ∧ p ^ (p.log y + 1) ∣ q - 1)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, x / (p ^ (p.log y + 1)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact card_mult_shifted_le x _ (pow_pos (Finset.mem_filter.mp hp).2.pos _)
  have hsplit : ∑ p ∈ P, (x / (p ^ (p.log y + 1)) : ℕ) =
      (∑ p ∈ P.filter (fun p => p ≤ u ^ 2), x / (p ^ (p.log y + 1))) +
      (∑ p ∈ P.filter (fun p => ¬ p ≤ u ^ 2), x / (p ^ (p.log y + 1))) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ u ^ 2) _).symm
  have hsmall : ∑ p ∈ P.filter (fun p => p ≤ u ^ 2), x / (p ^ (p.log y + 1)) ≤ u ^ 11 := by
    have hterm : ∀ p ∈ P.filter (fun p => p ≤ u ^ 2), x / (p ^ (p.log y + 1)) ≤ u ^ 9 := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hgt : y < p ^ (p.log y + 1) := Nat.lt_pow_succ_log_self hpp.one_lt y
      have hle : x / (p ^ (p.log y + 1)) ≤ x / y :=
        Nat.div_le_div_left hgt.le (pow_pos (by omega : 0 < u) 4)
      have hdiv : x / y = u ^ 9 := by
        dsimp only [x, y]
        have : u ^ 13 = u ^ 4 * u ^ 9 := by ring
        rw [this, Nat.mul_div_cancel_left _ (pow_pos (by omega : 0 < u) 4)]
      omega
    calc ∑ p ∈ P.filter (fun p => p ≤ u ^ 2), x / (p ^ (p.log y + 1))
        ≤ ∑ _p ∈ P.filter (fun p => p ≤ u ^ 2), u ^ 9 := Finset.sum_le_sum hterm
      _ = (P.filter (fun p => p ≤ u ^ 2)).card * u ^ 9 := by simp
      _ ≤ u ^ 2 * u ^ 9 := by
          refine Nat.mul_le_mul_right _ ?_
          have hsub : P.filter (fun p => p ≤ u ^ 2) ⊆ Finset.Icc 1 (u ^ 2) := by
            intro p hp
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1,
              (Finset.mem_filter.mp hp).2⟩
          exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      _ = u ^ 11 := by ring
  have hlarge : ((∑ p ∈ P.filter (fun p => ¬ p ≤ u ^ 2), x / (p ^ (p.log y + 1)) : ℕ) : ℝ) ≤
      2 * ((u : ℝ) ^ 11) := by
    rw [Nat.cast_sum]
    have hsub : P.filter (fun p => ¬ p ≤ u ^ 2) ⊆ Finset.Ioc (u ^ 2) y := by
      intro p hp
      obtain ⟨hpP, hnot⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge hnot, (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2⟩
    have hterm : ∀ p ∈ P.filter (fun p => ¬ p ≤ u ^ 2),
        ((x / (p ^ (p.log y + 1)) : ℕ) : ℝ) ≤ (x : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
      intro p hp
      obtain ⟨hpP, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpIcc, hpp⟩ := Finset.mem_filter.mp hpP
      have hlog1 : 1 ≤ p.log y := Nat.le_log_of_pow_le hpp.one_lt (by simpa using (Finset.mem_Icc.mp hpIcc).2)
      have hp2_le : p ^ 2 ≤ p ^ (p.log y + 1) := Nat.pow_le_pow_right hpp.pos (by omega)
      have hdiv_le : x / (p ^ (p.log y + 1)) ≤ x / p ^ 2 :=
        Nat.div_le_div_left hp2_le (pow_pos hpp.pos 2)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have h1 : ((x / p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) / ((p : ℝ) ^ 2) := by
        rw [le_div_iff₀ (sq_pos_of_pos hp_pos)]
        exact_mod_cast Nat.div_mul_le_self x (p ^ 2)
      calc ((x / (p ^ (p.log y + 1)) : ℕ) : ℝ)
          ≤ ((x / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hdiv_le
        _ ≤ (x : ℝ) / ((p : ℝ) ^ 2) := h1
        _ = (x : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by ring
    have hu2 : 4 ≤ u ^ 2 := by nlinarith
    have hsum_inv := sum_inv_sq_Ioc_le (u ^ 2) y (by omega)
    have hrecip : (1 : ℝ) / (((u ^ 2 - 1 : ℕ) : ℝ)) ≤ 2 / ((u : ℝ) ^ 2) := by
      have h1 : (0 : ℝ) < ((u ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < u ^ 2 - 1 by omega)
      have h2 : (0 : ℝ) < (u : ℝ) ^ 2 := by positivity
      rw [div_le_div_iff₀ h1 h2]
      have h3 : (u ^ 2 : ℕ) ≤ 2 * (u ^ 2 - 1) := by omega
      have h4 : ((u ^ 2 : ℕ) : ℝ) ≤ 2 * ((u ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at h4 ⊢
      linarith
    calc ∑ p ∈ P.filter (fun p => ¬ p ≤ u ^ 2), ((x / (p ^ (p.log y + 1)) : ℕ) : ℝ)
        ≤ ∑ p ∈ P.filter (fun p => ¬ p ≤ u ^ 2), (x : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ Finset.Ioc (u ^ 2) y, (x : ℝ) * ((1 : ℝ) / ((n : ℝ) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (x : ℝ) * ∑ n ∈ Finset.Ioc (u ^ 2) y, (1 : ℝ) / ((n : ℝ) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ (x : ℝ) * ((1 : ℝ) / ((u ^ 2 - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ ≤ (x : ℝ) * (2 / ((u : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hrecip (by positivity)
      _ = 2 * ((u : ℝ) ^ 11) := by
          dsimp only [x]
          push_cast
          have hu_ne : (u : ℝ) ≠ 0 := by positivity
          field_simp
  have hcast : (Bad.card : ℝ) ≤
      ((∑ p ∈ P.filter (fun p => p ≤ u ^ 2), x / (p ^ (p.log y + 1)) : ℕ) : ℝ) +
      ((∑ p ∈ P.filter (fun p => ¬ p ≤ u ^ 2), x / (p ^ (p.log y + 1)) : ℕ) : ℝ) := by
    exact_mod_cast (hcard_le.trans (le_of_eq hsplit))
  have hsmall_r : ((∑ p ∈ P.filter (fun p => p ≤ u ^ 2), x / (p ^ (p.log y + 1)) : ℕ) : ℝ) ≤
      (u : ℝ) ^ 11 := by exact_mod_cast hsmall
  linarith

lemma card_smooth_sub_powersmooth_le (u : ℕ) (hu : 2 ≤ u) (Q_sm Q_ps : Finset ℕ)
    (hsm : ∀ q ∈ Q_sm, q ∈ Finset.Ioc (u ^ 13 / 2) (u ^ 13) ∧
      q.Prime ∧ ∀ r ∈ (q - 1).primeFactors, r ≤ u ^ 4)
    (hps : ∀ q ∈ Q_sm, q - 1 ∣ Nat.lcmUpto (u ^ 4) → q ∈ Q_ps) :
    (Q_sm.card : ℝ) ≤ (Q_ps.card : ℝ) + 3 * ((u : ℝ) ^ 11) := by
  have hsplit : Q_sm.card = (Q_sm.filter (fun q => q - 1 ∣ Nat.lcmUpto (u ^ 4))).card +
      (Q_sm.filter (fun q => ¬ (q - 1 ∣ Nat.lcmUpto (u ^ 4)))).card :=
    (Finset.card_filter_add_card_filter_not (s := Q_sm) (p := fun q => q - 1 ∣ Nat.lcmUpto (u ^ 4))).symm
  have hsplit_r : (Q_sm.card : ℝ) = ((Q_sm.filter (fun q => q - 1 ∣ Nat.lcmUpto (u ^ 4))).card : ℝ) +
      ((Q_sm.filter (fun q => ¬ (q - 1 ∣ Nat.lcmUpto (u ^ 4)))).card : ℝ) := by exact_mod_cast hsplit
  have hsub_ps : Q_sm.filter (fun q => q - 1 ∣ Nat.lcmUpto (u ^ 4)) ⊆ Q_ps := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    exact hps q hq1 hq2
  have hle_ps : ((Q_sm.filter (fun q => q - 1 ∣ Nat.lcmUpto (u ^ 4))).card : ℝ) ≤ (Q_ps.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_ps
  have hsub_bad : Q_sm.filter (fun q => ¬ (q - 1 ∣ Nat.lcmUpto (u ^ 4))) ⊆
      (Finset.Ioc (u ^ 13 / 2) (u ^ 13)).filter
        (fun q => q.Prime ∧ (∀ r ∈ (q - 1).primeFactors, r ≤ u ^ 4) ∧ ¬ (q - 1 ∣ Nat.lcmUpto (u ^ 4))) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2, h3⟩ := hsm q hq1
    exact Finset.mem_filter.mpr ⟨h1, h2, h3, hq2⟩
  have hle_bad : ((Q_sm.filter (fun q => ¬ (q - 1 ∣ Nat.lcmUpto (u ^ 4)))).card : ℝ) ≤ 3 * ((u : ℝ) ^ 11) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub_bad) (card_non_powersmooth_le u hu)
  linarith only [hsplit_r, hle_ps, hle_bad]

-- ============================================================================
-- Section 3: Lower Bound on `∑_{a ∈ A(u)} 1 / φ(a)` via Chebyshev
-- ============================================================================

private lemma card_primes_Ioc_four_lower :
    ∃ T₀ : ℝ, 65536 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      (1 / 4 : ℝ) * t / Real.log t ≤ (((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime).card : ℝ) := by
  have hup := Chebyshev.eventually_primeCounting_le (ε := 1 / 100) (by norm_num)
  rw [Filter.eventually_atTop] at hup
  obtain ⟨M₁, hM₁⟩ := hup
  have hlog_o := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 1000 by norm_num)
  rw [Filter.eventually_atTop] at hlog_o
  obtain ⟨M₂, hM₂⟩ := hlog_o
  set T₀ := max (max (4 * M₁) (4 * M₂)) 65536
  refine ⟨T₀, le_max_right _ _, fun t ht => ?_⟩
  have ht65536 : 65536 ≤ t := (le_max_right _ _).trans ht
  have ht4M₁ : 4 * M₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have ht4M₂ : 4 * M₂ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have ht_pos : 0 < t := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlog4_lt : Real.log 4 < 1.39 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hlogt_ge : 8 * Real.log 4 ≤ Real.log t := by
    have hpow : (4 : ℝ) ^ 8 ≤ t := by norm_num; linarith
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlogt4 : (7 / 8 : ℝ) * Real.log t ≤ Real.log (t / 4) := by
    rw [Real.log_div ht_pos.ne' (by norm_num)]
    linarith
  have hlogt4_pos : 0 < Real.log (t / 4) := by linarith
  have hlo : (65 / 100 : ℝ) * t / Real.log t ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    have hpi := Chebyshev.pi_ge' (x := t) (by linarith)
    have hlogt2 : Real.log (t + 2) ≤ (1 / 1000 : ℝ) * (t + 2) := by
      have h := hM₂ (t + 2) (by linarith)
      dsimp only [id] at h
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
        abs_of_nonneg (by linarith)] at h
      exact h
    have hnum : (65 / 100 : ℝ) * t ≤ (t - 1) * Real.log 2 - Real.log (t + 2) := by
      have h2 := Real.log_two_gt_d9
      nlinarith
    exact (div_le_div_of_nonneg_right hnum hlogt_pos.le).trans hpi
  have hhi : (Nat.primeCounting ⌊t / 4⌋₊ : ℝ) ≤ (40 / 100 : ℝ) * t / Real.log t := by
    have hpi := hM₁ (t / 4) (by linarith)
    have hnum : (Real.log 4 + 1 / 100) * (t / 4) ≤ (35 / 100 : ℝ) * t := by
      nlinarith only [hlog4_lt, ht_pos]
    calc (Nat.primeCounting ⌊t / 4⌋₊ : ℝ)
        ≤ (Real.log 4 + 1 / 100) * (t / 4) / Real.log (t / 4) := hpi
      _ ≤ (35 / 100 : ℝ) * t / Real.log (t / 4) :=
          div_le_div_of_nonneg_right hnum hlogt4_pos.le
      _ ≤ (35 / 100 : ℝ) * t / ((7 / 8 : ℝ) * Real.log t) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogt4
      _ = (40 / 100 : ℝ) * t / Real.log t := by ring
  have hcard_eq : ((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime).card + Nat.primeCounting ⌊t / 4⌋₊ =
      Nat.primeCounting ⌊t⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_eq_filter_Icc_one]
    have hle : ⌊t / 4⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono (by linarith)
    have hunion : (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime =
        (Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime ∪ (Finset.Icc 1 ⌊t / 4⌋₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle' : p ≤ ⌊t / 4⌋₊
        · exact Or.inr ⟨⟨h1, hle'⟩, hp⟩
        · exact Or.inl ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨by omega, h2⟩, hp⟩
        · exact ⟨⟨h1, by omega⟩, hp⟩
    have hdisj : Disjoint ((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime)
        ((Finset.Icc 1 ⌊t / 4⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard_r : (((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊t⌋₊ : ℝ) - (Nat.primeCounting ⌊t / 4⌋₊ : ℝ) := by
    have : (((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime).card : ℝ) +
        (Nat.primeCounting ⌊t / 4⌋₊ : ℝ) = (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
      exact_mod_cast hcard_eq
    linarith
  rw [hcard_r]
  have hsub : (65 / 100 : ℝ) * t / Real.log t - (40 / 100 : ℝ) * t / Real.log t =
      (1 / 4 : ℝ) * t / Real.log t := by ring
  linarith

private lemma sum_inv_R_lower :
    ∃ U₁ : ℕ, 2 ≤ U₁ ∧ ∀ u : ℕ, U₁ ≤ u →
      let x : ℕ := u ^ 13
      let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
        (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
      (1 / 40000 : ℝ) ≤ ∑ r ∈ R, (1 : ℝ) / (r : ℝ) := by
  obtain ⟨T₀, hT₀_ge, hpi⟩ := card_primes_Ioc_four_lower
  have hlim1 : Tendsto (fun u : ℕ => ((u ^ 13 : ℕ) : ℝ) ^ (1 / 2000 : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun u : ℕ => ((u : ℝ) ^ (13 / 2000 : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 2000)).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with u hu
    push_cast
    rw [← Real.rpow_natCast (u : ℝ) 13, ← Real.rpow_mul (Nat.cast_nonneg u)]
    norm_num
  have hlim2 : Tendsto (fun u : ℕ => ((u ^ 13 : ℕ) : ℝ) ^ (249 / 1000 : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun u : ℕ => ((u : ℝ) ^ (3237 / 1000 : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3237 / 1000)).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with u hu
    push_cast
    rw [← Real.rpow_natCast (u : ℝ) 13, ← Real.rpow_mul (Nat.cast_nonneg u)]
    norm_num
  have hlim3 : Tendsto (fun u : ℕ => Real.log ((u ^ 13 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (((tendsto_pow_atTop (by omega : 13 ≠ 0)).comp tendsto_natCast_atTop_atTop).congr
        (fun u => by push_cast; rfl))
  have hev : ∀ᶠ u : ℕ in atTop,
      2 ≤ u ∧
      (16 : ℝ) ≤ ((u ^ 13 : ℕ) : ℝ) ^ (1 / 2000 : ℝ) ∧
      T₀ ≤ ((u ^ 13 : ℕ) : ℝ) ^ (249 / 1000 : ℝ) ∧
      (20000 : ℝ) ≤ Real.log ((u ^ 13 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hlim1.eventually_ge_atTop 16,
      hlim2.eventually_ge_atTop T₀, hlim3.eventually_ge_atTop 20000] with u h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨U₁, hU₁⟩ := hev
  refine ⟨max U₁ 2, le_max_right _ _, fun u hu => ?_⟩
  obtain ⟨hu2, hx_gap, hx_lo, hlogx_ge⟩ := hU₁ u ((le_max_left _ _).trans hu)
  set x : ℕ := u ^ 13
  set R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
    (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < u) 13
  have hx_gt1 : (1 : ℝ) < (x : ℝ) := by
    have : 1 < x := by
      dsimp only [x]
      exact one_lt_pow₀ (by omega : 1 < u) (by omega)
    exact_mod_cast this
  set a : ℝ := (x : ℝ) ^ (249 / 1000 : ℝ)
  set b : ℝ := (x : ℝ) ^ (499 / 2000 : ℝ)
  have ha_ge : T₀ ≤ a := hx_lo
  have ha_pos : 0 < a := lt_of_lt_of_le (by linarith) ha_ge
  have hb_eq : b = a * (x : ℝ) ^ (1 / 2000 : ℝ) := by
    dsimp only [a, b]
    rw [← Real.rpow_add hx_pos]
    norm_num
  have hba : (16 : ℝ) ≤ b / a := by
    rw [hb_eq, mul_div_cancel_left₀ _ ha_pos.ne']
    exact hx_gap
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_lt : Real.log 4 < 1.39 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  set K : ℕ := ⌊Real.log (b / a) / Real.log 4⌋₊
  have hlogba : Real.log (b / a) = (1 / 2000 : ℝ) * Real.log (x : ℝ) := by
    rw [hb_eq, mul_div_cancel_left₀ _ ha_pos.ne', Real.log_rpow hx_pos]
  have hK_ge : (1 / 4000 : ℝ) * Real.log (x : ℝ) / Real.log 4 ≤ (K : ℝ) := by
    have h1 : Real.log (b / a) / Real.log 4 - 1 < (K : ℝ) := by
      have := Nat.lt_floor_add_one (Real.log (b / a) / Real.log 4)
      linarith
    rw [hlogba] at h1
    have h2 : (1 : ℝ) ≤ (1 / 4000 : ℝ) * Real.log (x : ℝ) / Real.log 4 := by
      rw [one_le_div hlog4_pos]
      linarith
    have hhalf : (1 / 2000 : ℝ) * Real.log (x : ℝ) / Real.log 4 =
        2 * ((1 / 4000 : ℝ) * Real.log (x : ℝ) / Real.log 4) := by ring
    linarith only [h1, h2, hhalf]
  let B (k : ℕ) : Finset ℕ := (Finset.Ioc ⌊a * (4 : ℝ) ^ k⌋₊ ⌊a * (4 : ℝ) ^ (k + 1)⌋₊).filter Nat.Prime
  have hB_sub : ∀ k ∈ Finset.range K, B k ⊆ R := by
    intro k hk r hr
    have hk_lt : k < K := Finset.mem_range.mp hk
    obtain ⟨hrIoc, hrp⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Ioc.mp hrIoc
    have ha_lt_r : a < (r : ℝ) := by
      have h1 : a ≤ a * (4 : ℝ) ^ k :=
        le_mul_of_one_le_right ha_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
      have h2 : a * (4 : ℝ) ^ k < (r : ℝ) := by
        have hfl := Nat.lt_floor_add_one (a * (4 : ℝ) ^ k)
        have hle : (⌊a * (4 : ℝ) ^ k⌋₊ + 1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_lo
        linarith
      linarith
    have hr_le_b : (r : ℝ) ≤ b := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ Real.log (b / a) / Real.log 4 := by
        have : (k + 1 : ℕ) ≤ K := hk_lt
        exact (show ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) by exact_mod_cast this).trans
          (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog4_pos.le))
      have h4pow : (4 : ℝ) ^ (k + 1) ≤ b / a := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
        exact (le_div_iff₀ hlog4_pos).mp hk1
      have hmul : a * (4 : ℝ) ^ (k + 1) ≤ b := by
        have := (le_div_iff₀ ha_pos).mp h4pow
        linarith
      exact ((show (r : ℝ) ≤ (⌊a * (4 : ℝ) ^ (k + 1)⌋₊ : ℝ) by exact_mod_cast hr_hi).trans
        (Nat.floor_le (by positivity))).trans hmul
    have hr_pow1 : x ^ 249 < r ^ 1000 := by
      have h1 : (a : ℝ) ^ 1000 < (r : ℝ) ^ 1000 :=
        pow_lt_pow_left₀ ha_lt_r ha_pos.le (by omega)
      have ha1000 : a ^ 1000 = (x : ℝ) ^ 249 := by
        dsimp only [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        norm_num
      rw [ha1000] at h1
      exact_mod_cast h1
    have hr_pow2 : r ^ 2000 ≤ x ^ 499 := by
      have h1 : (r : ℝ) ^ 2000 ≤ b ^ 2000 :=
        pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le_b 2000
      have hb2000 : b ^ 2000 = (x : ℝ) ^ 499 := by
        dsimp only [b]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        norm_num
      rw [hb2000] at h1
      exact_mod_cast h1
    have hr_le_u4 : r ≤ u ^ 4 := by
      have h1 : r ^ 2000 ≤ (u ^ 4) ^ 2000 := by
        calc r ^ 2000 ≤ (u ^ 13) ^ 499 := hr_pow2
          _ = u ^ 6487 := by rw [← pow_mul]
          _ ≤ u ^ 8000 := Nat.pow_le_pow_right (by omega) (by omega)
          _ = (u ^ 4) ^ 2000 := by rw [← pow_mul]
      exact le_of_pow_le_pow_left₀ (by omega) (Nat.zero_le _) h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrp.one_le, hr_le_u4⟩, hrp, hr_pow1, hr_pow2⟩
  have hB_disj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) B := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr1 hr2
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr1).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ⌊a * (4 : ℝ) ^ (k₁ + 1)⌋₊ ≤ ⌊a * (4 : ℝ) ^ k₂⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)) ha_pos.le)
      omega
    · have hle : ⌊a * (4 : ℝ) ^ (k₂ + 1)⌋₊ ≤ ⌊a * (4 : ℝ) ^ k₁⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)) ha_pos.le)
      omega
  have hB_sum : ∀ k ∈ Finset.range K,
      (1 / 4 : ℝ) / Real.log (x : ℝ) ≤ ∑ r ∈ B k, (1 : ℝ) / (r : ℝ) := by
    intro k hk
    set t : ℝ := a * (4 : ℝ) ^ (k + 1)
    have ht_ge : T₀ ≤ t :=
      ha_ge.trans (le_mul_of_one_le_right ha_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)))
    have ht_pos : 0 < t := by linarith
    have ht_le_x : t ≤ (x : ℝ) := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ Real.log (b / a) / Real.log 4 := by
        have : (k + 1 : ℕ) ≤ K := Finset.mem_range.mp hk
        exact (show ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) by exact_mod_cast this).trans
          (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog4_pos.le))
      have h4pow : (4 : ℝ) ^ (k + 1) ≤ b / a := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
        exact (le_div_iff₀ hlog4_pos).mp hk1
      have htb : t ≤ b := by
        have := (le_div_iff₀ ha_pos).mp h4pow
        dsimp only [t]; linarith
      have hbx : b ≤ (x : ℝ) := by
        dsimp only [b]
        calc (x : ℝ) ^ (499 / 2000 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by norm_num)
          _ = (x : ℝ) := Real.rpow_one _
      exact htb.trans hbx
    have ht4 : t / 4 = a * (4 : ℝ) ^ k := by
      dsimp only [t]
      rw [pow_succ]
      ring
    have hcard := hpi t ht_ge
    rw [ht4] at hcard
    have hterm : ∀ r ∈ B k, (1 : ℝ) / t ≤ (1 : ℝ) / (r : ℝ) := by
      intro r hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hr).2.pos
      have hr_fl : r ≤ ⌊t⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2
      have hr_le : (r : ℝ) ≤ t :=
        (show (r : ℝ) ≤ (⌊t⌋₊ : ℝ) by exact_mod_cast hr_fl).trans (Nat.floor_le ht_pos.le)
      exact div_le_div_of_nonneg_left (by norm_num) hr_pos hr_le
    have hlog_le : Real.log t ≤ Real.log (x : ℝ) := Real.log_le_log ht_pos ht_le_x
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    calc (1 / 4 : ℝ) / Real.log (x : ℝ)
        ≤ (1 / 4 : ℝ) / Real.log t := div_le_div_of_nonneg_left (by norm_num) hlogt_pos hlog_le
      _ = ((1 / 4 : ℝ) * t / Real.log t) * ((1 : ℝ) / t) := by field_simp
      _ ≤ ((B k).card : ℝ) * ((1 : ℝ) / t) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _r ∈ B k, (1 : ℝ) / t := by simp
      _ ≤ ∑ r ∈ B k, (1 : ℝ) / (r : ℝ) := Finset.sum_le_sum hterm
  have hbiUnion_sub : (Finset.range K).biUnion B ⊆ R :=
    Finset.biUnion_subset.mpr hB_sub
  calc (1 / 40000 : ℝ)
      ≤ ((1 / 4000 : ℝ) * Real.log (x : ℝ) / Real.log 4) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) := by
        have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
        have hEq : ((1 / 4000 : ℝ) * Real.log (x : ℝ) / Real.log 4) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) =
            1 / (16000 * Real.log 4) := by field_simp; ring
        rw [hEq]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
    _ ≤ (K : ℝ) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) :=
        mul_le_mul_of_nonneg_right hK_ge (by positivity)
    _ = ∑ _k ∈ Finset.range K, (1 / 4 : ℝ) / Real.log (x : ℝ) := by simp
    _ ≤ ∑ k ∈ Finset.range K, ∑ r ∈ B k, (1 : ℝ) / (r : ℝ) := Finset.sum_le_sum hB_sum
    _ = ∑ r ∈ (Finset.range K).biUnion B, (1 : ℝ) / (r : ℝ) :=
        (Finset.sum_biUnion hB_disj).symm
    _ ≤ ∑ r ∈ R, (1 : ℝ) / (r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub (fun _ _ _ => by positivity)

private lemma mul_inj_on_ordered_primes {R : Finset ℕ} (hR : ∀ r ∈ R, r.Prime) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (↑((R ×ˢ R).filter (fun p => p.1 < p.2)) : Set (ℕ × ℕ)) := by
  rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
  dsimp only at heq
  obtain ⟨h1p, h1lt⟩ := Finset.mem_filter.mp h1
  obtain ⟨h2p, h2lt⟩ := Finset.mem_filter.mp h2
  obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp h1p
  obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp h2p
  have hpa1 := hR a₁ ha1
  have hpb1 := hR b₁ hb1
  have hpa2 := hR a₂ ha2
  have hpb2 := hR b₂ hb2
  have hdvd : a₁ ∣ a₂ * b₂ := ⟨b₁, heq.symm⟩
  rcases hpa1.dvd_mul.mp hdvd with h12 | h12
  · have ha_eq : a₁ = a₂ := (Nat.prime_dvd_prime_iff_eq hpa1 hpa2).mp h12
    subst ha_eq
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hpa1.pos heq)
  · have ha_eq : a₁ = b₂ := (Nat.prime_dvd_prime_iff_eq hpa1 hpb2).mp h12
    have hb_eq : b₁ = a₂ := Nat.eq_of_mul_eq_mul_left hpa1.pos (by rw [heq, ← ha_eq, mul_comm])
    omega

lemma sum_inv_totient_A_lower :
    ∃ U₂ : ℕ, 10000 ≤ U₂ ∧ ∀ u : ℕ, U₂ ≤ u →
      let x : ℕ := u ^ 13
      let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
        (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
      let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
      (1 / 4000000000 : ℝ) ≤ ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) := by
  obtain ⟨U₁, hU₁2, hR_lo⟩ := sum_inv_R_lower
  refine ⟨max U₁ 10000, le_max_right U₁ 10000, fun u hu => ?_⟩
  have hu1 : U₁ ≤ u := (le_max_left _ _).trans hu
  have hu10000 : 10000 ≤ u := (le_max_right _ _).trans hu
  set x : ℕ := u ^ 13
  set R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
    (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
  set P2 : Finset (ℕ × ℕ) := (R ×ˢ R).filter (fun p => p.1 < p.2)
  set A : Finset ℕ := P2.image (fun p => p.1 * p.2)
  have hR_prime : ∀ r ∈ R, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2.1
  have hinj := mul_inj_on_ordered_primes hR_prime
  have htot_ge : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) := by
    refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    have hp1 := hR_prime p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hp2 := hR_prime p.2 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have ha_pos : 0 < p.1 * p.2 := Nat.mul_pos hp1.pos hp2.pos
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast Nat.totient_pos.mpr ha_pos)
      (by exact_mod_cast Nat.totient_le (p.1 * p.2))
  have hA_eq : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = ∑ p ∈ P2, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_mul]
  have hsq_id : (∑ r ∈ R, (1 : ℝ) / (r : ℝ)) ^ 2 =
      2 * (∑ p ∈ P2, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) + ∑ r ∈ R, (1 : ℝ) / ((r : ℝ) ^ 2) := by
    have hprod : (∑ r ∈ R, (1 : ℝ) / (r : ℝ)) ^ 2 =
        ∑ p ∈ R ×ˢ R, (1 : ℝ) / (p.1 : ℝ) * (1 / (p.2 : ℝ)) := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
    rw [hprod]
    have hpart : R ×ˢ R = P2 ∪ (R ×ˢ R).filter (fun p => p.2 < p.1) ∪
        (R ×ˢ R).filter (fun p => p.1 = p.2) := by
      ext ⟨a, b⟩
      simp only [P2, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro h
        rcases lt_trichotomy a b with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨h, hlt⟩)
        · exact Or.inr ⟨h, heq⟩
        · exact Or.inl (Or.inr ⟨h, hgt⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hdisj1 : Disjoint P2 ((R ×ˢ R).filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj2 : Disjoint (P2 ∪ (R ×ˢ R).filter (fun p => p.2 < p.1))
        ((R ×ˢ R).filter (fun p => p.1 = p.2)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have heq := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · have := (Finset.mem_filter.mp h1a).2; omega
      · have := (Finset.mem_filter.mp h1b).2; omega
    have hswap : ∑ p ∈ (R ×ˢ R).filter (fun p => p.2 < p.1), (1 : ℝ) / (p.1 : ℝ) * (1 / (p.2 : ℝ)) =
        ∑ p ∈ P2, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
      refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpr, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro p₁ _ p₂ _ heq; exact Prod.swap_injective heq
      · intro p hp
        obtain ⟨hpr, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
        exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, Prod.swap_swap p⟩
      · intro p _; simp only [Prod.fst_swap, Prod.snd_swap]; ring
    have hdiag : ∑ p ∈ (R ×ˢ R).filter (fun p => p.1 = p.2), (1 : ℝ) / (p.1 : ℝ) * (1 / (p.2 : ℝ)) =
        ∑ r ∈ R, (1 : ℝ) / ((r : ℝ) ^ 2) := by
      refine Finset.sum_nbij Prod.fst ?_ ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p₁ h1 p₂ h2 heq
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        exact Prod.ext heq (by linarith)
      · intro r hr
        exact ⟨(r, r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hr⟩, rfl⟩, rfl⟩
      · intro p hp
        have e : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        rw [← e]
        ring
    have hP2_eq : ∑ p ∈ P2, (1 : ℝ) / (p.1 : ℝ) * (1 / (p.2 : ℝ)) =
        ∑ p ∈ P2, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) :=
      Finset.sum_congr rfl fun p _ => by ring
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, hP2_eq, hswap, hdiag]
    ring
  have hR_gt_u3 : ∀ r ∈ R, u ^ 3 < r := by
    intro r hr
    have hpow := (Finset.mem_filter.mp hr).2.2.1
    have hlt : (u ^ 3) ^ 1000 < r ^ 1000 := by
      calc (u ^ 3) ^ 1000 = u ^ 3000 := by rw [← pow_mul]
        _ < u ^ 3237 := Nat.pow_lt_pow_right (by omega) (by omega)
        _ = (u ^ 13) ^ 249 := by rw [← pow_mul]
        _ < r ^ 1000 := hpow
    exact lt_of_pow_lt_pow_left₀ 1000 (Nat.zero_le r) hlt
  have hR_sub_Ioc : R ⊆ Finset.Ioc (u ^ 3) (u ^ 4) := by
    intro r hr
    exact Finset.mem_Ioc.mpr ⟨hR_gt_u3 r hr, (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2⟩
  have hdiag_le : ∑ r ∈ R, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ (1 / 10000000000 : ℝ) := by
    have hu3_ge : 1000000000000 ≤ u ^ 3 := by
      calc 1000000000000 = 10000 ^ 3 := by norm_num
        _ ≤ u ^ 3 := Nat.pow_le_pow_left hu10000 3
    calc ∑ r ∈ R, (1 : ℝ) / ((r : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Ioc (u ^ 3) (u ^ 4), (1 : ℝ) / ((n : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hR_sub_Ioc (fun _ _ _ => by positivity)
      _ ≤ (1 : ℝ) / ((u ^ 3 - 1 : ℕ) : ℝ) := sum_inv_sq_Ioc_le (u ^ 3) (u ^ 4) (by omega)
      _ ≤ (1 / 10000000000 : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < u ^ 3 - 1 by omega)) (by norm_num)]
          have : (10000000000 : ℕ) ≤ u ^ 3 - 1 := by omega
          have hcast : (10000000000 : ℝ) ≤ ((u ^ 3 - 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
  have hsum_R := hR_lo u hu1
  have hsq_ge : (1 / 1600000000 : ℝ) ≤ (∑ r ∈ R, (1 : ℝ) / (r : ℝ)) ^ 2 := by
    have h1 : (1 / 1600000000 : ℝ) = (1 / 40000 : ℝ) ^ 2 := by norm_num
    rw [h1]
    exact pow_le_pow_left₀ (by norm_num) hsum_R 2
  linarith

-- ============================================================================
-- Section 4: Multiplicity Bound and Main Reduction
-- ============================================================================

private lemma prod_primes_dvd_of_dvd {T : Finset ℕ} {n : ℕ}
    (hp : ∀ r ∈ T, r.Prime) (hd : ∀ r ∈ T, r ∣ n) : (∏ r ∈ T, r) ∣ n := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hap : a.Prime := hp a (Finset.mem_insert_self a s)
    have hsp : ∀ r ∈ s, r.Prime := fun r hr => hp r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime a (∏ r ∈ s, r) :=
      Nat.coprime_prod_right_iff.mpr fun r hr =>
        (Nat.coprime_primes hap (hsp r hr)).mpr (fun heq => ha (heq ▸ hr))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
      (ih hsp (fun r hr => hd r (Finset.mem_insert_of_mem hr)))

lemma card_A_dvd_le_six (u p : ℕ) (hu : 2 ≤ u) (hp : p.Prime) (hpx : p ≤ u ^ 13) :
    let x : ℕ := u ^ 13
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun q => q.1 < q.2)).image (fun q => q.1 * q.2)
    (A.filter (fun a => a ∣ p - 1)).card ≤ 6 := by
  intro x R A
  set S := R.filter (fun r => r ∣ p - 1)
  have hS_card : S.card ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ S.card := by omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq h5
    have hTp : ∀ r ∈ T, r.Prime := fun r hr => (Finset.mem_filter.mp (Finset.mem_filter.mp (hTS hr)).1).2.1
    have hTd : ∀ r ∈ T, r ∣ p - 1 := fun r hr => (Finset.mem_filter.mp (hTS hr)).2
    have hprod_dvd : (∏ r ∈ T, r) ∣ p - 1 := prod_primes_dvd_of_dvd hTp hTd
    have hpm1_pos : 0 < p - 1 := by have := hp.two_le; omega
    have hprod_lt : ∏ r ∈ T, r < x := lt_of_le_of_lt (Nat.le_of_dvd hpm1_pos hprod_dvd) (by omega)
    have hpow_lt : (∏ r ∈ T, r) ^ 1000 < x ^ 1000 := Nat.pow_lt_pow_left hprod_lt (by omega)
    have hpow_ge : x ^ 1245 ≤ (∏ r ∈ T, r) ^ 1000 := by
      rw [← Finset.prod_pow]
      calc x ^ 1245 = (x ^ 249) ^ 5 := by ring
        _ = ∏ _r ∈ T, x ^ 249 := by rw [Finset.prod_const, hTcard]
        _ ≤ ∏ r ∈ T, r ^ 1000 := Finset.prod_le_prod' fun r hr =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp (hTS hr)).1).2.2.1.le
    have hx1 : 1 ≤ x := pow_pos (by omega : 0 < u) 13
    have h1000_le : x ^ 1000 ≤ x ^ 1245 := Nat.pow_le_pow_right hx1 (by omega)
    omega
  have hsub : A.filter (fun a => a ∣ p - 1) ⊆
      ((S ×ˢ S).filter (fun q => q.1 < q.2)).image (fun q => q.1 * q.2) := by
    intro a ha
    obtain ⟨haA, hadvd⟩ := Finset.mem_filter.mp ha
    obtain ⟨⟨r₁, r₂⟩, h12, rfl⟩ := Finset.mem_image.mp haA
    obtain ⟨hpr, hlt⟩ := Finset.mem_filter.mp h12
    obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hpr
    have h1s : r₁ ∈ S := Finset.mem_filter.mpr ⟨hr1, (dvd_mul_right r₁ r₂).trans hadvd⟩
    have h2s : r₂ ∈ S := Finset.mem_filter.mpr ⟨hr2, (dvd_mul_left r₂ r₁).trans hadvd⟩
    exact Finset.mem_image.mpr ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1s, h2s⟩, hlt⟩, rfl⟩
  have hpairs : ((S ×ˢ S).filter (fun q => q.1 < q.2)).card ≤ 6 := by
    set L := (S ×ˢ S).filter (fun q => q.1 < q.2)
    set U := (S ×ˢ S).filter (fun q => q.2 < q.1)
    set D := (S ×ˢ S).filter (fun q => q.1 = q.2)
    have hLU_eq : L.card = U.card := by
      refine Finset.card_nbij Prod.swap ?_ ?_ ?_
      · intro q hq
        obtain ⟨hpr, hlt⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro q₁ _ q₂ _ heq; exact Prod.swap_injective heq
      · intro q hq
        obtain ⟨hpr, hlt⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
        exact ⟨q.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, Prod.swap_swap q⟩
    have hD_eq : D.card = S.card := by
      refine Finset.card_nbij Prod.fst ?_ ?_ ?_
      · intro q hq; exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
      · intro q₁ h1 q₂ h2 heq
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        exact Prod.ext heq (by omega)
      · intro r hr; exact ⟨(r, r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hr⟩, rfl⟩, rfl⟩
    have hpart : S ×ˢ S = L ∪ U ∪ D := by
      ext ⟨a, b⟩
      simp only [L, U, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro h
        rcases lt_trichotomy a b with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨h, hlt⟩)
        · exact Or.inr ⟨h, heq⟩
        · exact Or.inl (Or.inr ⟨h, hgt⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint L U := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (L ∪ U) D := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have heq := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · have := (Finset.mem_filter.mp h1a).2; omega
      · have := (Finset.mem_filter.mp h1b).2; omega
    have htot : S.card * S.card = L.card + U.card + D.card := by
      rw [← Finset.card_product, hpart, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1]
    rw [← hLU_eq, hD_eq] at htot
    nlinarith
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hpairs)

lemma theta_diff_le_smooth_card (u : ℕ) (hu : 2 ≤ u) (Q_sm : Finset ℕ)
    (hQ_sm_iff : ∀ p : ℕ, p ∈ Q_sm ↔
      p ∈ Finset.Ioc (u ^ 13 / 2) (u ^ 13) ∧ p.Prime ∧ ∀ r ∈ (p - 1).primeFactors, r ≤ u ^ 4) :
    let x : ℕ := u ^ 13
    let y : ℕ := u ^ 4
    let x₂ : ℕ := x / 2
    let R : Finset ℕ := (Finset.Icc 1 y).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    (∑ a ∈ A, ∑ p ∈ (Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD a]), Real.log (p : ℝ)) -
    (∑ a ∈ A, ∑ q ∈ (Finset.Ioc y x).filter Nat.Prime,
      ∑ p ∈ (Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]), Real.log (p : ℝ)) ≤
    6 * Real.log (x : ℝ) * (Q_sm.card : ℝ) := by
  intro x y x₂ R A
  have hM_sub_BAD :
      (∑ a ∈ A, ∑ p ∈ (Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD a]), Real.log (p : ℝ)) -
      (∑ a ∈ A, ∑ q ∈ (Finset.Ioc y x).filter Nat.Prime,
        ∑ p ∈ (Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]), Real.log (p : ℝ)) ≤
      ∑ a ∈ A, ∑ p ∈ Q_sm.filter (fun p => p ≡ 1 [MOD a]), Real.log (p : ℝ) := by
    have hpoint : ∀ a ∈ A,
        (∑ p ∈ (Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD a]), Real.log (p : ℝ)) ≤
        (∑ p ∈ Q_sm.filter (fun p => p ≡ 1 [MOD a]), Real.log (p : ℝ)) +
        (∑ q ∈ (Finset.Ioc y x).filter Nat.Prime,
          ∑ p ∈ (Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]), Real.log (p : ℝ)) := by
      intro a ha
      set Pa := (Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD a])
      set Pa_sm := Pa.filter (fun p => ∀ r ∈ (p - 1).primeFactors, r ≤ y)
      set Pa_rg := Pa.filter (fun p => ¬ ∀ r ∈ (p - 1).primeFactors, r ≤ y)
      have hPa_split : ∑ p ∈ Pa, Real.log (p : ℝ) =
          (∑ p ∈ Pa_sm, Real.log (p : ℝ)) + (∑ p ∈ Pa_rg, Real.log (p : ℝ)) :=
        (Finset.sum_filter_add_sum_filter_not Pa _ _).symm
      have hPa_sm_eq : Pa_sm = Q_sm.filter (fun p => p ≡ 1 [MOD a]) := by
        ext p
        simp only [Pa_sm, Pa, Finset.mem_filter, hQ_sm_iff]
        tauto
      have hPa_rg_le : ∑ p ∈ Pa_rg, Real.log (p : ℝ) ≤
          ∑ q ∈ (Finset.Ioc y x).filter Nat.Prime,
            ∑ p ∈ (Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]), Real.log (p : ℝ) := by
        have hswap : ∑ q ∈ (Finset.Ioc y x).filter Nat.Prime,
              ∑ p ∈ (Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]), Real.log (p : ℝ) =
            ∑ p ∈ Finset.Ioc x₂ x,
              (((Finset.Ioc y x).filter (fun q => q.Prime ∧ p.Prime ∧ p ≡ 1 [MOD (a * q)])).card : ℝ) *
                Real.log (p : ℝ) := by
          have hpush : ∀ q : ℕ,
              (if q.Prime then
                ∑ p ∈ Finset.Ioc x₂ x, if p.Prime ∧ p ≡ 1 [MOD (a * q)] then Real.log (p : ℝ) else 0
              else 0) =
              ∑ p ∈ Finset.Ioc x₂ x,
                if q.Prime ∧ p.Prime ∧ p ≡ 1 [MOD (a * q)] then Real.log (p : ℝ) else 0 := by
            intro q
            by_cases hq : q.Prime <;> simp [hq]
          simp_rw [Finset.sum_filter, hpush]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hswap]
        have hPa_rg_sub : Pa_rg ⊆ Finset.Ioc x₂ x :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        calc ∑ p ∈ Pa_rg, Real.log (p : ℝ)
            ≤ ∑ p ∈ Pa_rg,
                (((Finset.Ioc y x).filter (fun q => q.Prime ∧ p.Prime ∧ p ≡ 1 [MOD (a * q)])).card : ℝ) *
                  Real.log (p : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨hpPa, hnot_sm⟩ := Finset.mem_filter.mp hp
              obtain ⟨hpIoc, hpp, hpmod⟩ := Finset.mem_filter.mp hpPa
              push Not at hnot_sm
              obtain ⟨q, hqfac, hq_gt⟩ := hnot_sm
              have ⟨hqp, hqdvd, hpm1_ne⟩ := Nat.mem_primeFactors.mp hqfac
              have hq_le_x : q ≤ x :=
                (Nat.le_of_dvd (Nat.pos_of_ne_zero hpm1_ne) hqdvd).trans (by
                  have := (Finset.mem_Ioc.mp hpIoc).2; omega)
              have hcop_aq : Nat.Coprime a q := by
                obtain ⟨⟨r₁, r₂⟩, h12, rfl⟩ := Finset.mem_image.mp ha
                obtain ⟨hpr, _⟩ := Finset.mem_filter.mp h12
                obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hpr
                have hr1p := (Finset.mem_filter.mp hr1).2.1
                have hr2p := (Finset.mem_filter.mp hr2).2.1
                have hr1y : r₁ ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr1).1).2
                have hr2y : r₂ ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr2).1).2
                exact ((Nat.coprime_primes hr1p hqp).mpr (by omega)).mul_left
                  ((Nat.coprime_primes hr2p hqp).mpr (by omega))
              have hadvd : a ∣ p - 1 := (Nat.modEq_iff_dvd' hpp.one_le).mp hpmod.symm
              have haqdvd : a * q ∣ p - 1 := hcop_aq.mul_dvd_of_dvd_of_dvd hadvd hqdvd
              have haqmod : p ≡ 1 [MOD (a * q)] := ((Nat.modEq_iff_dvd' hpp.one_le).mpr haqdvd).symm
              have hq_in : q ∈ (Finset.Ioc y x).filter (fun q => q.Prime ∧ p.Prime ∧ p ≡ 1 [MOD (a * q)]) :=
                Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hq_le_x⟩, hqp, hpp, haqmod⟩
              have hcard1 : (1 : ℝ) ≤
                  (((Finset.Ioc y x).filter (fun q => q.Prime ∧ p.Prime ∧ p ≡ 1 [MOD (a * q)])).card : ℝ) := by
                exact_mod_cast Finset.card_pos.mpr ⟨q, hq_in⟩
              have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
              nlinarith only [hcard1, hlogp_nn]
          _ ≤ ∑ p ∈ Finset.Ioc x₂ x,
                (((Finset.Ioc y x).filter (fun q => q.Prime ∧ p.Prime ∧ p ≡ 1 [MOD (a * q)])).card : ℝ) *
                  Real.log (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hPa_rg_sub fun p _ _ =>
                mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
      rw [hPa_split, hPa_sm_eq]
      linarith only [hPa_rg_le]
    have htot := Finset.sum_le_sum hpoint
    rw [Finset.sum_add_distrib] at htot
    linarith only [htot]
  have hsmooth_up :
      (∑ a ∈ A, ∑ p ∈ Q_sm.filter (fun p => p ≡ 1 [MOD a]), Real.log (p : ℝ)) ≤
      6 * Real.log (x : ℝ) * (Q_sm.card : ℝ) := by
    have hswap : (∑ a ∈ A, ∑ p ∈ Q_sm.filter (fun p => p ≡ 1 [MOD a]), Real.log (p : ℝ)) =
        ∑ p ∈ Q_sm, ((A.filter (fun a => p ≡ 1 [MOD a])).card : ℝ) * Real.log (p : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    calc ∑ p ∈ Q_sm, ((A.filter (fun a => p ≡ 1 [MOD a])).card : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ Q_sm, 6 * Real.log (x : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpIoc, hpp, _⟩ := (hQ_sm_iff p).mp hp
          have hpx : p ≤ x := (Finset.mem_Ioc.mp hpIoc).2
          have hfilt_eq : A.filter (fun a => p ≡ 1 [MOD a]) = A.filter (fun a => a ∣ p - 1) := by
            ext a; simp only [Finset.mem_filter]
            exact and_congr_right fun _ =>
              ⟨fun h => (Nat.modEq_iff_dvd' hpp.one_le).mp h.symm,
               fun h => ((Nat.modEq_iff_dvd' hpp.one_le).mpr h).symm⟩
          rw [hfilt_eq]
          have hc6 : ((A.filter (fun a => a ∣ p - 1)).card : ℝ) ≤ 6 := by
            exact_mod_cast card_A_dvd_le_six u p hu hpp hpx
          have hlogp : Real.log (p : ℝ) ≤ Real.log (x : ℝ) :=
            Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hpx)
          exact mul_le_mul hc6 hlogp (Real.log_natCast_nonneg p) (by norm_num)
      _ = 6 * Real.log (x : ℝ) * (Q_sm.card : ℝ) := by simp [mul_comm]
  exact hM_sub_BAD.trans hsmooth_up

end Helpers

open Helpers

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.H1 := by
  intro hBV hBAD
  obtain ⟨B, C, hBV2⟩ := hBV 2 (by norm_num)
  obtain ⟨U_bad, hBAD⟩ := hBAD
  obtain ⟨U₂, hU₂_ge, hS_lo⟩ := sum_inv_totient_A_lower
  -- Set up asymptotic thresholds for u
  set B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hBB' : B ≤ B' := le_max_left B 0
  have hlog_o := (isLittleO_log_rpow_rpow_atTop B' (show (0 : ℝ) < 1 / 1000 by norm_num)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Filter.eventually_atTop] at hlog_o
  obtain ⟨X_log, hX_log⟩ := hlog_o
  have hlim_x : Tendsto (fun u : ℕ => ((u ^ 13 : ℕ) : ℝ)) atTop atTop :=
    ((tendsto_pow_atTop (by omega : 13 ≠ 0)).comp tendsto_natCast_atTop_atTop).congr
      (fun u => by push_cast; rfl)
  have hlim_logx : Tendsto (fun u : ℕ => Real.log ((u ^ 13 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlim_x
  set M_err : ℝ := max 100 (Real.sqrt (160000000000000 * (|C| + 1)))
  have hev : ∀ᶠ u : ℕ in atTop,
      max (max U_bad U₂) 10000000000000000 ≤ u ∧
      max X_log 100 ≤ ((u ^ 13 : ℕ) : ℝ) ∧
      M_err ≤ Real.log ((u ^ 13 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop (max (max U_bad U₂) 10000000000000000),
      hlim_x.eventually_ge_atTop (max X_log 100),
      hlim_logx.eventually_ge_atTop M_err] with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨U₀, hU₀⟩ := hev
  refine ⟨1 / 400000000000000, U₀, by norm_num, fun u hu => ?_⟩
  obtain ⟨hu_ge, hx_ge, hlogx_ge⟩ := hU₀ u hu
  have hu_bad : U_bad ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu_ge
  have hu_U2 : U₂ ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu_ge
  have hu_big : 10000000000000000 ≤ u := (le_max_right _ _).trans hu_ge
  have hu2 : 2 ≤ u := by omega
  set x : ℕ := u ^ 13
  set y : ℕ := u ^ 4
  set x₂ : ℕ := x / 2
  set R : Finset ℕ := (Finset.Icc 1 y).filter
    (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
  set A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
  set W : ℕ := Nat.lcmUpto y
  set Q_smooth : Finset ℕ := (Finset.Ioc x₂ x).filter
    (fun q => q.Prime ∧ ∀ r ∈ (q - 1).primeFactors, r ≤ y)
  set Q : Finset ℕ := Q_smooth.filter (fun q => q - 1 ∣ W)
  refine ⟨W, Q, Nat.lcmUpto_pos y, lcmUpto_le_four_pow y, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqS, hqdvd⟩ := Finset.mem_filter.mp hq
    simp only [Q_smooth, Finset.mem_filter] at hqS
    obtain ⟨hqIoc, hqp, _⟩ := hqS
    obtain ⟨hq_lo, hq_hi⟩ := Finset.mem_Ioc.mp hqIoc
    refine ⟨hqp, hqdvd, ?_, by exact_mod_cast hq_hi⟩
    have hx_ge100 : (100 : ℝ) ≤ (x : ℝ) := (le_max_right _ _).trans hx_ge
    have hq_gt : (x : ℝ) / 2 - 1 < (q : ℝ) := by
      have hdiv : 2 * x₂ + 1 ≥ x := by omega
      have hdiv_r : 2 * (x₂ : ℝ) + 1 ≥ (x : ℝ) := by exact_mod_cast hdiv
      have hq_ge : ((x₂ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo
      push_cast at hq_ge
      linarith
    have hx_cast : ((u : ℝ) ^ 13) = (x : ℝ) := by dsimp only [x]; push_cast; rfl
    rw [hx_cast]
    linarith
  · -- Prove Q.card ≥ (1 / 400000000000000) * u^13 / log(u + 2)
    have hx_pos : (0 : ℝ) < (x : ℝ) := by
      have := (le_max_right X_log 100).trans hx_ge; linarith
    have hx_ge100 : (100 : ℝ) ≤ (x : ℝ) := (le_max_right X_log 100).trans hx_ge
    have hx₂_ge : (x : ℝ) / 3 ≤ (x₂ : ℝ) := by
      have hdiv : 2 * x₂ + 1 ≥ x := by omega
      have hdiv_r : 2 * (x₂ : ℝ) + 1 ≥ (x : ℝ) := by exact_mod_cast hdiv
      linarith
    have hx₂_le : (x₂ : ℝ) ≤ (x : ℝ) / 2 := by
      have hdiv : 2 * x₂ ≤ x := Nat.mul_div_le x 2
      have hdiv_r : 2 * (x₂ : ℝ) ≤ (x : ℝ) := by exact_mod_cast hdiv
      linarith
    have hx₂_pos : (0 : ℝ) < (x₂ : ℝ) := by linarith
    have hx₂_ge2 : (2 : ℝ) ≤ (x₂ : ℝ) := by linarith
    have hlogx_ge100 : (100 : ℝ) ≤ Real.log (x : ℝ) := (le_max_left _ _).trans hlogx_ge
    have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
    have hlogx₂_ge : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log (x₂ : ℝ) := by
      have h1 : Real.log ((x : ℝ) / 3) ≤ Real.log (x₂ : ℝ) := Real.log_le_log (by positivity) hx₂_ge
      rw [Real.log_div hx_pos.ne' (by norm_num)] at h1
      have hlog3 : Real.log 3 ≤ 2 := by
        have hlt : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.exp_one_gt_d9
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr hlt
      linarith
    have hlogx₂_pos : 0 < Real.log (x₂ : ℝ) := by linarith
    have hlogx₂_ge1 : (1 : ℝ) ≤ Real.log (x₂ : ℝ) := by linarith
    have hlogx₂_le : Real.log (x₂ : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log hx₂_pos (by linarith)
    -- Step A: Show A ⊆ Icc 1 ⌊√(x₂) / (log x₂)^B⌋₊ and A ⊆ Icc 1 ⌊√x / (log x)^B⌋₊
    have hlog_bound : Real.log (x : ℝ) ^ B' ≤ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 1000 : ℝ) := by
      have h := hX_log (x : ℝ) ((le_max_left _ _).trans hx_ge)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hlogx_pos.le _),
        abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at h
      exact h
    have hA_sub_x₂ : A ⊆ Finset.Icc 1 ⌊Real.sqrt (x₂ : ℝ) / Real.log (x₂ : ℝ) ^ B⌋₊ := by
      intro a ha
      obtain ⟨⟨r₁, r₂⟩, h12, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hpr, _⟩ := Finset.mem_filter.mp h12
      obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hpr
      have hp1 := (Finset.mem_filter.mp hr1).2.1
      have hp2 := (Finset.mem_filter.mp hr2).2.1
      have ha_pos : 1 ≤ r₁ * r₂ := Nat.mul_pos hp1.pos hp2.pos
      have hr1_pow := (Finset.mem_filter.mp hr1).2.2.2
      have hr2_pow := (Finset.mem_filter.mp hr2).2.2.2
      have ha_pow : (r₁ * r₂) ^ 2000 ≤ x ^ 998 := by
        rw [mul_pow]
        calc r₁ ^ 2000 * r₂ ^ 2000 ≤ x ^ 499 * x ^ 499 := Nat.mul_le_mul hr1_pow hr2_pow
          _ = x ^ 998 := by rw [← pow_add]
      have ha_rpow : ((r₁ * r₂ : ℕ) : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) := by
        have h1 : ((r₁ * r₂ : ℕ) : ℝ) ^ 2000 ≤ ((x : ℝ) ^ (499 / 1000 : ℝ)) ^ 2000 := by
          rw [← Real.rpow_natCast ((x : ℝ) ^ _), ← Real.rpow_mul hx_pos.le]
          norm_num
          exact_mod_cast ha_pow
        exact le_of_pow_le_pow_left₀ (by omega) (Real.rpow_nonneg hx_pos.le _) h1
      have hlogB_le : Real.log (x₂ : ℝ) ^ B ≤ Real.log (x : ℝ) ^ B' := by
        calc Real.log (x₂ : ℝ) ^ B ≤ Real.log (x₂ : ℝ) ^ B' :=
              Real.rpow_le_rpow_of_exponent_le hlogx₂_ge1 hBB'
          _ ≤ Real.log (x : ℝ) ^ B' :=
              Real.rpow_le_rpow hlogx₂_pos.le hlogx₂_le hB'_nn
      have hsqrt_ge : (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt (x₂ : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have h1 : (1 / 4 : ℝ) * (x : ℝ) ≤ (x₂ : ℝ) := by linarith
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h2
        have h3 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
        rwa [h3] at h2
      have ha_le : ((r₁ * r₂ : ℕ) : ℝ) ≤ Real.sqrt (x₂ : ℝ) / Real.log (x₂ : ℝ) ^ B := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx₂_pos B)]
        calc ((r₁ * r₂ : ℕ) : ℝ) * Real.log (x₂ : ℝ) ^ B
            ≤ (x : ℝ) ^ (499 / 1000 : ℝ) * Real.log (x : ℝ) ^ B' :=
              mul_le_mul ha_rpow hlogB_le (Real.rpow_nonneg hlogx₂_pos.le _)
                (Real.rpow_nonneg hx_pos.le _)
          _ ≤ (x : ℝ) ^ (499 / 1000 : ℝ) * ((1 / 2 : ℝ) * (x : ℝ) ^ (1 / 1000 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_bound (Real.rpow_nonneg hx_pos.le _)
          _ = (1 / 2 : ℝ) * ((x : ℝ) ^ (499 / 1000 : ℝ) * (x : ℝ) ^ (1 / 1000 : ℝ)) := by ring
          _ = (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hx_pos]; norm_num
          _ ≤ Real.sqrt (x₂ : ℝ) := hsqrt_ge
      exact Finset.mem_Icc.mpr ⟨ha_pos, Nat.le_floor ha_le⟩
    have hA_sub_x : A ⊆ Finset.Icc 1 ⌊Real.sqrt (x : ℝ) / Real.log (x : ℝ) ^ B⌋₊ := by
      intro a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp (hA_sub_x₂ ha)
      refine Finset.mem_Icc.mpr ⟨ha1, Nat.le_floor ?_⟩
      have ha_r : (a : ℝ) ≤ Real.sqrt (x₂ : ℝ) / Real.log (x₂ : ℝ) ^ B :=
        (show (a : ℝ) ≤ (⌊Real.sqrt (x₂ : ℝ) / Real.log (x₂ : ℝ) ^ B⌋₊ : ℝ) by exact_mod_cast ha2).trans
          (Nat.floor_le (by positivity))
      -- Actually prove directly from a ≤ x^(499/1000) to avoid B sign issue on log x vs log x₂
      obtain ⟨⟨r₁, r₂⟩, h12, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hpr, _⟩ := Finset.mem_filter.mp h12
      obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hpr
      have ha_pow : (r₁ * r₂) ^ 2000 ≤ x ^ 998 := by
        rw [mul_pow]
        calc r₁ ^ 2000 * r₂ ^ 2000 ≤ x ^ 499 * x ^ 499 :=
              Nat.mul_le_mul (Finset.mem_filter.mp hr1).2.2.2 (Finset.mem_filter.mp hr2).2.2.2
          _ = x ^ 998 := by rw [← pow_add]
      have ha_rpow : ((r₁ * r₂ : ℕ) : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) := by
        have h1 : ((r₁ * r₂ : ℕ) : ℝ) ^ 2000 ≤ ((x : ℝ) ^ (499 / 1000 : ℝ)) ^ 2000 := by
          rw [← Real.rpow_natCast ((x : ℝ) ^ _), ← Real.rpow_mul hx_pos.le]
          norm_num
          exact_mod_cast ha_pow
        exact le_of_pow_le_pow_left₀ (by omega) (Real.rpow_nonneg hx_pos.le _) h1
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos B)]
      calc ((r₁ * r₂ : ℕ) : ℝ) * Real.log (x : ℝ) ^ B
          ≤ (x : ℝ) ^ (499 / 1000 : ℝ) * Real.log (x : ℝ) ^ B' :=
            mul_le_mul ha_rpow (Real.rpow_le_rpow_of_exponent_le (by linarith) hBB')
              (Real.rpow_nonneg hlogx_pos.le _) (Real.rpow_nonneg hx_pos.le _)
        _ ≤ (x : ℝ) ^ (499 / 1000 : ℝ) * ((1 / 2 : ℝ) * (x : ℝ) ^ (1 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_bound (Real.rpow_nonneg hx_pos.le _)
        _ = (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
            rw [mul_left_comm, ← Real.rpow_add hx_pos]; norm_num
        _ ≤ Real.sqrt (x : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            linarith [Real.sqrt_nonneg (x : ℝ)]
    -- Step B: Apply Bombieri-Vinogradov at x and x₂ with residue 1
    have hBV_x := hBV2 (x : ℝ) (by linarith) (fun _ => 1) (fun q => Nat.coprime_one_left q)
    have hBV_x₂ := hBV2 (x₂ : ℝ) hx₂_ge2 (fun _ => 1) (fun q => Nat.coprime_one_left q)
    simp only [Nat.floor_natCast] at hBV_x hBV_x₂
    have hsum_err_x :
        ∑ a ∈ A, |∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a),
          Real.log (p : ℝ) - (x : ℝ) / (Nat.totient a : ℝ)| ≤
        C * (x : ℝ) / Real.log (x : ℝ) ^ (2 : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hA_sub_x (fun _ _ _ => abs_nonneg _)).trans hBV_x
    have hsum_err_x₂ :
        ∑ a ∈ A, |∑ p ∈ (Finset.range (x₂ + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a),
          Real.log (p : ℝ) - (x₂ : ℝ) / (Nat.totient a : ℝ)| ≤
        C * (x₂ : ℝ) / Real.log (x₂ : ℝ) ^ (2 : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hA_sub_x₂ (fun _ _ _ => abs_nonneg _)).trans hBV_x₂
    -- Step C: Lower bound M_θ
    set M_θ : ℝ := ∑ a ∈ A,
      ∑ p ∈ (Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD a]), Real.log (p : ℝ)
    set S_A : ℝ := ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)
    have hS_A_lo : (1 / 4000000000 : ℝ) ≤ S_A := hS_lo u hu_U2
    have hIoc_split : ∀ a : ℕ,
        (∑ p ∈ (Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD a]), Real.log (p : ℝ)) =
        (∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a), Real.log (p : ℝ)) -
        (∑ p ∈ (Finset.range (x₂ + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a), Real.log (p : ℝ)) := by
      intro a
      have hx₂_le_x : x₂ ≤ x := Nat.div_le_self x 2
      have hunion : (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a) =
          (Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD a]) ∪
          (Finset.range (x₂ + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
        simp only [Nat.ModEq]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases hle : p ≤ x₂
          · exact Or.inr ⟨by omega, h2, h3⟩
          · exact Or.inl ⟨⟨by omega, by omega⟩, h2, h3⟩
        · rintro (⟨⟨_, hhi⟩, h2, h3⟩ | ⟨hlo, h2, h3⟩)
          · exact ⟨by omega, h2, h3⟩
          · exact ⟨by omega, h2, h3⟩
      have hdisj : Disjoint ((Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD a]))
          ((Finset.range (x₂ + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a)) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).1
        have := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
        omega
      rw [hunion, Finset.sum_union hdisj]
      ring
    have hM_diff : |M_θ - ((x : ℝ) - (x₂ : ℝ)) * S_A| ≤
        C * (x : ℝ) / Real.log (x : ℝ) ^ (2 : ℝ) + C * (x₂ : ℝ) / Real.log (x₂ : ℝ) ^ (2 : ℝ) := by
      have hrew : M_θ - ((x : ℝ) - (x₂ : ℝ)) * S_A =
          ∑ a ∈ A,
            ((∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a), Real.log (p : ℝ) -
              (x : ℝ) / (Nat.totient a : ℝ)) -
             (∑ p ∈ (Finset.range (x₂ + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a), Real.log (p : ℝ) -
              (x₂ : ℝ) / (Nat.totient a : ℝ))) := by
        dsimp only [M_θ, S_A]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hIoc_split a]
        ring
      rw [hrew]
      calc |∑ a ∈ A, ((∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a), Real.log (p : ℝ) -
              (x : ℝ) / (Nat.totient a : ℝ)) -
             (∑ p ∈ (Finset.range (x₂ + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a), Real.log (p : ℝ) -
              (x₂ : ℝ) / (Nat.totient a : ℝ)))|
          ≤ ∑ a ∈ A, |(∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a), Real.log (p : ℝ) -
              (x : ℝ) / (Nat.totient a : ℝ)) -
             (∑ p ∈ (Finset.range (x₂ + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a), Real.log (p : ℝ) -
              (x₂ : ℝ) / (Nat.totient a : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ A, (|∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a), Real.log (p : ℝ) -
              (x : ℝ) / (Nat.totient a : ℝ)| +
             |∑ p ∈ (Finset.range (x₂ + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a), Real.log (p : ℝ) -
              (x₂ : ℝ) / (Nat.totient a : ℝ)|) := Finset.sum_le_sum fun _ _ => abs_sub _ _
        _ = (∑ a ∈ A, |∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a), Real.log (p : ℝ) -
              (x : ℝ) / (Nat.totient a : ℝ)|) +
            (∑ a ∈ A, |∑ p ∈ (Finset.range (x₂ + 1)).filter (fun p => p.Prime ∧ p % a = 1 % a), Real.log (p : ℝ) -
              (x₂ : ℝ) / (Nat.totient a : ℝ)|) := Finset.sum_add_distrib
        _ ≤ C * (x : ℝ) / Real.log (x : ℝ) ^ (2 : ℝ) + C * (x₂ : ℝ) / Real.log (x₂ : ℝ) ^ (2 : ℝ) :=
            add_le_add hsum_err_x hsum_err_x₂
    have herr_small :
        C * (x : ℝ) / Real.log (x : ℝ) ^ (2 : ℝ) + C * (x₂ : ℝ) / Real.log (x₂ : ℝ) ^ (2 : ℝ) ≤
        (1 / 200 : ℝ) * ((x : ℝ) / 2) * S_A := by
      have hr2_x : Real.log (x : ℝ) ^ (2 : ℝ) = Real.log (x : ℝ) ^ 2 := Real.rpow_two _
      have hr2_x₂ : Real.log (x₂ : ℝ) ^ (2 : ℝ) = Real.log (x₂ : ℝ) ^ 2 := Real.rpow_two _
      rw [hr2_x, hr2_x₂]
      have hC_le : C ≤ |C| + 1 := by linarith [le_abs_self C]
      have h1 : C * (x : ℝ) / Real.log (x : ℝ) ^ 2 ≤ (|C| + 1) * (x : ℝ) / Real.log (x : ℝ) ^ 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hx_pos.le) (sq_nonneg _)
      have h2 : C * (x₂ : ℝ) / Real.log (x₂ : ℝ) ^ 2 ≤
          2 * (|C| + 1) * (x : ℝ) / Real.log (x : ℝ) ^ 2 := by
        have hsq : (1 / 4 : ℝ) * Real.log (x : ℝ) ^ 2 ≤ Real.log (x₂ : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hlogx₂_ge 2
          linarith
        calc C * (x₂ : ℝ) / Real.log (x₂ : ℝ) ^ 2
            ≤ (|C| + 1) * ((x : ℝ) / 2) / Real.log (x₂ : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul hC_le hx₂_le hx₂_pos.le (by positivity)) (sq_nonneg _)
          _ ≤ (|C| + 1) * ((x : ℝ) / 2) / ((1 / 4 : ℝ) * Real.log (x : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
          _ = 2 * (|C| + 1) * (x : ℝ) / Real.log (x : ℝ) ^ 2 := by ring
      have hlogsq_ge : 160000000000000 * (|C| + 1) ≤ Real.log (x : ℝ) ^ 2 := by
        have hM : Real.sqrt (160000000000000 * (|C| + 1)) ≤ Real.log (x : ℝ) :=
          (le_max_right _ _).trans hlogx_ge
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have h3 : 3 * (|C| + 1) * (x : ℝ) / Real.log (x : ℝ) ^ 2 ≤
          (1 / 200 : ℝ) * ((x : ℝ) / 2) * (1 / 4000000000 : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos hlogx_pos)]
        nlinarith
      have h4 : (1 / 200 : ℝ) * ((x : ℝ) / 2) * (1 / 4000000000 : ℝ) ≤
          (1 / 200 : ℝ) * ((x : ℝ) / 2) * S_A :=
        mul_le_mul_of_nonneg_left hS_A_lo (by positivity)
      have hadd : (|C| + 1) * (x : ℝ) / Real.log (x : ℝ) ^ 2 +
          2 * (|C| + 1) * (x : ℝ) / Real.log (x : ℝ) ^ 2 =
          3 * (|C| + 1) * (x : ℝ) / Real.log (x : ℝ) ^ 2 := by ring
      linarith only [h1, h2, h3, h4, hadd]
    have hM_lo : (199 / 200 : ℝ) * ((x : ℝ) / 2) * S_A ≤ M_θ := by
      have h1 : -(M_θ - ((x : ℝ) - (x₂ : ℝ)) * S_A) ≤
          C * (x : ℝ) / Real.log (x : ℝ) ^ (2 : ℝ) + C * (x₂ : ℝ) / Real.log (x₂ : ℝ) ^ (2 : ℝ) :=
        (neg_le_abs _).trans hM_diff
      have h2 : ((x : ℝ) / 2) * S_A ≤ ((x : ℝ) - (x₂ : ℝ)) * S_A :=
        mul_le_mul_of_nonneg_right (by linarith only [hx₂_le]) (by linarith only [hS_A_lo])
      linarith only [h1, h2, herr_small]
    -- Step D: Combine with H2 (BAD_θ upper bound)
    set BAD_θ : ℝ := ∑ a ∈ A, ∑ q ∈ (Finset.Ioc y x).filter Nat.Prime,
      ∑ p ∈ (Finset.Ioc x₂ x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)]), Real.log (p : ℝ)
    have hBAD_hi : BAD_θ ≤ (99 / 100 : ℝ) * ((x : ℝ) / 2) * S_A := hBAD u hu_bad
    -- Step E: Show M_θ - BAD_θ ≤ 6 * log x * Q_smooth.card
    have hdiff_le : M_θ - BAD_θ ≤ 6 * Real.log (x : ℝ) * (Q_smooth.card : ℝ) :=
      theta_diff_le_smooth_card u hu2 Q_smooth (fun p => by
        simp only [Q_smooth, x₂, x, y, Finset.mem_filter])
    -- Step F: Final arithmetic to lower bound Q.card
    have hlogx_le_13 : Real.log (x : ℝ) ≤ 13 * Real.log ((u + 2 : ℕ) : ℝ) := by
      dsimp only [x]
      push_cast
      rw [Real.log_pow]
      have h1 : Real.log (u : ℝ) ≤ Real.log ((u + 2 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show u ≤ u + 2 by omega))
      push_cast at h1 ⊢
      linarith only [h1]
    have hlog_u2_pos : 0 < Real.log ((u + 2 : ℕ) : ℝ) := by
      have : (1 : ℝ) < ((u + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < u + 2 by omega)
      exact Real.log_pos this
    have hQsm_lo : (1 / 200000000000000 : ℝ) * ((u : ℝ) ^ 13) / Real.log ((u + 2 : ℕ) : ℝ) ≤
        (Q_smooth.card : ℝ) := by
      have h1 : (1 / 200 : ℝ) * ((x : ℝ) / 2) * (1 / 4000000000 : ℝ) ≤
          6 * Real.log (x : ℝ) * (Q_smooth.card : ℝ) := by
        have h2 : (1 / 200 : ℝ) * ((x : ℝ) / 2) * (1 / 4000000000 : ℝ) ≤
            (1 / 200 : ℝ) * ((x : ℝ) / 2) * S_A :=
          mul_le_mul_of_nonneg_left hS_A_lo (by positivity)
        have h3 : (1 / 200 : ℝ) * ((x : ℝ) / 2) * S_A ≤ M_θ - BAD_θ := by
          linarith only [hM_lo, hBAD_hi]
        exact h2.trans (h3.trans hdiff_le)
      have h2 : 6 * Real.log (x : ℝ) * (Q_smooth.card : ℝ) ≤
          78 * Real.log ((u + 2 : ℕ) : ℝ) * (Q_smooth.card : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hlogx_le_13]) (Nat.cast_nonneg Q_smooth.card)
      have hx_cast : ((u : ℝ) ^ 13) = (x : ℝ) := by dsimp only [x]; push_cast; rfl
      rw [hx_cast, div_le_iff₀ hlog_u2_pos]
      have h3 : (1 / 200 : ℝ) * ((x : ℝ) / 2) * (1 / 4000000000 : ℝ) ≤
          78 * Real.log ((u + 2 : ℕ) : ℝ) * (Q_smooth.card : ℝ) := h1.trans h2
      have hx_nn : (0 : ℝ) ≤ (x : ℝ) := hx_pos.le
      linarith only [h3, hx_nn]
    -- Subtract non-powersmooth exceptions
    have hQ_sub : (Q_smooth.card : ℝ) ≤ (Q.card : ℝ) + 3 * ((u : ℝ) ^ 11) := by
      refine card_smooth_sub_powersmooth_le u hu2 Q_smooth Q ?_ ?_
      · intro q hq
        simp only [Q_smooth, x₂, x, y, Finset.mem_filter] at hq
        exact hq
      · intro q hq hdvd
        exact Finset.mem_filter.mpr ⟨hq, hdvd⟩
    set T_target : ℝ := (1 / 400000000000000 : ℝ) * ((u : ℝ) ^ 13) / Real.log ((u + 2 : ℕ) : ℝ)
    have hBad_small : 3 * ((u : ℝ) ^ 11) ≤ T_target := by
      dsimp only [T_target]
      rw [le_div_iff₀ hlog_u2_pos]
      have hlog_le : Real.log ((u + 2 : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by
        have h1 : Real.log ((u + 2 : ℕ) : ℝ) ≤ ((u + 2 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
        push_cast at h1 ⊢
        linarith only [h1, h2]
      have hu_r : (10000000000000000 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_big
      calc 3 * (u : ℝ) ^ 11 * Real.log ((u + 2 : ℕ) : ℝ)
          ≤ 3 * (u : ℝ) ^ 11 * (2 * (u : ℝ)) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 6 * (u : ℝ) ^ 12 := by ring
        _ ≤ (1 / 400000000000000 : ℝ) * (u : ℝ) ^ 13 := by
            have h6 : (6 : ℝ) ≤ (1 / 400000000000000 : ℝ) * (u : ℝ) := by linarith only [hu_r]
            have hmul := mul_le_mul_of_nonneg_right h6 (show (0 : ℝ) ≤ (u : ℝ) ^ 12 by positivity)
            linarith only [hmul]
    have h2T : 2 * T_target = (1 / 200000000000000 : ℝ) * ((u : ℝ) ^ 13) / Real.log ((u + 2 : ℕ) : ℝ) := by
      dsimp only [T_target]
      ring
    change T_target ≤ (Q.card : ℝ)
    linarith only [hQsm_lo, hQ_sub, hBad_small, h2T]

end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1
