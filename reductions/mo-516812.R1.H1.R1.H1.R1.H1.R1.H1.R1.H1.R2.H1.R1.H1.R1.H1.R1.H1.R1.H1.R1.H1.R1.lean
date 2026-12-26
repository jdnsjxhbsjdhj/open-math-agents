import OMAReductions.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1
-- of step mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @bigdegenenergy

/-!
Cubic length jump, fifth-power primorial bound, anti-repunit non-divisibility,
and smooth-index covering-system impossibility

The parent step asks, for an odd base `b >= 19` with first three non-divisor
primes `47 <= q < q2 < q3 < q ^ 2` of `b - 1` where all prime lengths below
`q * q2` and lengths `q ^ 2 + 1`, `q * q2 + 1` fail to produce a near-repunit
prime, for a prime `R n b - b ^ k` with even `n >= q * q2 + 3`,
`Nat.Coprime (b - 1) (n - 1)`, and `Nat.Coprime (n - 1) k`.

We establish four structural theorems before splitting losslessly:

1. Fifth-power primorial bound (`primorial_pow5_lt_base`): combining the primes
   up to 43 with five iterated applications of Bertrand postulate shows
   `q ^ 5 < b - 1` for every base in the step (in particular both cubic
   thresholds `q ^ 2 * q3` and `q * q2 ^ 2` lie strictly below `b - 1`).
2. Anti-repunit non-divisibility (`not_pow_add_one_dvd_near_repunit`): for every
   base `b >= 3`, even length `n >= 4`, internal deletion `1 <= k <= n - 2`,
   and positive `d >= 1`, `b ^ d + 1` never divides `R n b - b ^ k`. We also
   record coprimality with `b`, `b + 1`, and `R n b`.
3. Smooth-index covering-system impossibility (`no_finite_covering_system_coprime`):
   strengthening the parent theorem, for every odd `b >= 2`, `N`, and `M`, there
   is an even length `n >= N` with `Nat.Coprime (b - 1) (n - 1)` such that no
   prime `p <= M` divides `n - 1` (so every `1 <= k <= M` satisfies
   `Nat.Coprime (n - 1) k`) and no prime `p <= M` divides `R n b - b ^ k` for
   any `1 <= k <= n - 2`.
4. Exact cubic coprime classification (`coprime_classify_le_min_cubic`): every
   integer `m` coprime to `b - 1` in `[2, min (q ^ 2 * q3) (q * q2 ^ 2)]` is
   prime, a semiprime `p1 * p2`, `q ^ 3`, `q ^ 2 * q2`, or
   `min (q ^ 2 * q3) (q * q2 ^ 2)`.

Testing all prime lengths and semiprime lengths below
`min (q ^ 2 * q3) (q * q2 ^ 2)` together with the cubic lengths `q ^ 3 + 1`,
`q ^ 2 * q2 + 1`, and `min (q ^ 2 * q3) (q * q2 ^ 2) + 1`, then splitting on
the exact prime-gap dichotomy `q * q3 < q2 ^ 2` versus `q2 ^ 2 < q * q3`,
yields two lossless leaves `H1` (witness length `>= q ^ 2 * q3 + 3`) and `H2`
(witness length `>= q * q2 ^ 2 + 3`). The converse theorem proves both leaves
follow from the parent step.
-/

open Finset
open OMA.S_mo_516812
open OMA.NearRepunit
open OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- Clustered-primes branch (`q * q3 < q2 ^ 2`): `q ^ 5 < b - 1`, every prime
and semiprime length below `q ^ 2 * q3`, and cubic lengths `q ^ 3 + 1`,
`q ^ 2 * q2 + 1`, and `q ^ 2 * q3 + 1` fail to produce a near-repunit prime,
forcing any witness to have even length at least `q ^ 2 * q3 + 3`. -/
def H1 : Prop := ∀ b q q2 q3 : ℕ, 19 ≤ b → 47 ≤ q → q ^ 5 < b - 1 →
    q.Prime → ¬ q ∣ b - 1 → (∀ p : ℕ, p.Prime → p < q → p ∣ b - 1) →
    q2.Prime → q < q2 → ¬ q2 ∣ b - 1 →
    (∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1) →
    q3.Prime → q2 < q3 → q3 < q ^ 2 → ¬ q3 ∣ b - 1 →
    (∀ p : ℕ, p.Prime → q2 < p → p < q3 → p ∣ b - 1) →
    q * q3 < q2 ^ 2 →
    (∀ p : ℕ, p.Prime → q ≤ p → p < q ^ 2 * q3 → ¬ p ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime) →
    (∀ p1 p2 : ℕ, p1.Prime → p2.Prime → q ≤ p1 → p1 ≤ p2 →
      p1 * p2 < q ^ 2 * q3 → ¬ p1 ∣ b - 1 → ¬ p2 ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p1 * p2 - 1 → Nat.Coprime (p1 * p2) k →
        ¬ (R (p1 * p2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 3 - 1 → Nat.Coprime q k → ¬ (R (q ^ 3 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q ^ 2 * q2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 * q3 - 1 → Nat.Coprime (q * q3) k →
      ¬ (R (q ^ 2 * q3 + 1) b - b ^ k).Prime) →
    ∃ n k : ℕ, q ^ 2 * q3 + 3 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime

/-- Large-second-gap branch (`q2 ^ 2 < q * q3`): `q ^ 5 < b - 1`, every prime
and semiprime length below `q * q2 ^ 2`, and cubic lengths `q ^ 3 + 1`,
`q ^ 2 * q2 + 1`, and `q * q2 ^ 2 + 1` fail to produce a near-repunit prime,
forcing any witness to have even length at least `q * q2 ^ 2 + 3`. -/
def H2 : Prop := ∀ b q q2 q3 : ℕ, 19 ≤ b → 47 ≤ q → q ^ 5 < b - 1 →
    q.Prime → ¬ q ∣ b - 1 → (∀ p : ℕ, p.Prime → p < q → p ∣ b - 1) →
    q2.Prime → q < q2 → ¬ q2 ∣ b - 1 →
    (∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1) →
    q3.Prime → q2 < q3 → q3 < q ^ 2 → ¬ q3 ∣ b - 1 →
    (∀ p : ℕ, p.Prime → q2 < p → p < q3 → p ∣ b - 1) →
    q2 ^ 2 < q * q3 →
    (∀ p : ℕ, p.Prime → q ≤ p → p < q * q2 ^ 2 → ¬ p ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime) →
    (∀ p1 p2 : ℕ, p1.Prime → p2.Prime → q ≤ p1 → p1 ≤ p2 →
      p1 * p2 < q * q2 ^ 2 → ¬ p1 ∣ b - 1 → ¬ p2 ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p1 * p2 - 1 → Nat.Coprime (p1 * p2) k →
        ¬ (R (p1 * p2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 3 - 1 → Nat.Coprime q k → ¬ (R (q ^ 3 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q ^ 2 * q2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q * q2 ^ 2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q * q2 ^ 2 + 1) b - b ^ k).Prime) →
    ∃ n k : ℕ, q * q2 ^ 2 + 3 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime

lemma primorial_19_dvd {m q : ℕ} (hq47 : 47 ≤ q)
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ m) : 9699690 ∣ m := by
  have h2 : 2 ∣ m := hqmin 2 (by norm_num) (by omega)
  have h3 : 2 * 3 ∣ m :=
    mul_prime_dvd (by norm_num) h2 (hqmin 3 (by norm_num) (by omega)) (by norm_num)
  have h5 : 2 * 3 * 5 ∣ m :=
    mul_prime_dvd (by norm_num) h3 (hqmin 5 (by norm_num) (by omega)) (by norm_num)
  have h7 : 2 * 3 * 5 * 7 ∣ m :=
    mul_prime_dvd (by norm_num) h5 (hqmin 7 (by norm_num) (by omega)) (by norm_num)
  have h11 : 2 * 3 * 5 * 7 * 11 ∣ m :=
    mul_prime_dvd (by norm_num) h7 (hqmin 11 (by norm_num) (by omega)) (by norm_num)
  have h13 : 2 * 3 * 5 * 7 * 11 * 13 ∣ m :=
    mul_prime_dvd (by norm_num) h11 (hqmin 13 (by norm_num) (by omega)) (by norm_num)
  have h17 : 2 * 3 * 5 * 7 * 11 * 13 * 17 ∣ m :=
    mul_prime_dvd (by norm_num) h13 (hqmin 17 (by norm_num) (by omega)) (by norm_num)
  have h19 : 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 ∣ m :=
    mul_prime_dvd (by norm_num) h17 (hqmin 19 (by norm_num) (by omega)) (by norm_num)
  simpa only [show 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 = 9699690 by norm_num] using h19

private lemma primorial_43_dvd_local {m q : ℕ} (hq47 : 47 ≤ q)
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ m) : 13082761331670030 ∣ m := by
  have h19 : 9699690 ∣ m := primorial_19_dvd hq47 hqmin
  have h23 : 9699690 * 23 ∣ m :=
    mul_prime_dvd (by norm_num) h19 (hqmin 23 (by norm_num) (by omega)) (by norm_num)
  have h29 : 9699690 * 23 * 29 ∣ m :=
    mul_prime_dvd (by norm_num) h23 (hqmin 29 (by norm_num) (by omega)) (by norm_num)
  have h31 : 9699690 * 23 * 29 * 31 ∣ m :=
    mul_prime_dvd (by norm_num) h29 (hqmin 31 (by norm_num) (by omega)) (by norm_num)
  have h37 : 9699690 * 23 * 29 * 31 * 37 ∣ m :=
    mul_prime_dvd (by norm_num) h31 (hqmin 37 (by norm_num) (by omega)) (by norm_num)
  have h41 : 9699690 * 23 * 29 * 31 * 37 * 41 ∣ m :=
    mul_prime_dvd (by norm_num) h37 (hqmin 41 (by norm_num) (by omega)) (by norm_num)
  have h43 : 9699690 * 23 * 29 * 31 * 37 * 41 * 43 ∣ m :=
    mul_prime_dvd (by norm_num) h41 (hqmin 43 (by norm_num) (by omega)) (by norm_num)
  simpa only [show 9699690 * 23 * 29 * 31 * 37 * 41 * 43 = 13082761331670030 by norm_num]
    using h43

private lemma coprime_9699690_of_prime_gt_19 {p : ℕ} (hp : p.Prime) (hgt : 19 < p) :
    Nat.Coprime 9699690 p := by
  have c2 : Nat.Coprime 2 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c3 : Nat.Coprime 3 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c5 : Nat.Coprime 5 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c7 : Nat.Coprime 7 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c11 : Nat.Coprime 11 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c13 : Nat.Coprime 13 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c17 : Nat.Coprime 17 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c19 : Nat.Coprime 19 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have h := ((((((c2.mul_left c3).mul_left c5).mul_left c7).mul_left c11).mul_left c13).mul_left
    c17).mul_left c19
  simpa only [show 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 = 9699690 by norm_num] using h

/-- Fifth-power primorial bound: whenever `47 <= q` and every prime below `q`
divides `b - 1`, we have `q ^ 5 < b - 1`. -/
theorem primorial_pow5_lt_base {b q : ℕ} (hb : 19 ≤ b) (hq47 : 47 ≤ q)
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ b - 1) : q ^ 5 < b - 1 := by
  by_cases hsmall : q ≤ 1000
  · have hdvd : 13082761331670030 ∣ b - 1 := primorial_43_dvd_local hq47 hqmin
    have hle : 13082761331670030 ≤ b - 1 := Nat.le_of_dvd (by omega) hdvd
    have hq5 : q ^ 5 ≤ 1000 ^ 5 := Nat.pow_le_pow_left hsmall 5
    omega
  · have hqbig : 1000 < q := by omega
    have h19 : 9699690 ∣ b - 1 := primorial_19_dvd hq47 hqmin
    let m1 := (q - 1) / 2
    obtain ⟨p1, hp1P, hm1lt, hp1le⟩ := Nat.exists_prime_lt_and_le_two_mul m1 (by omega)
    have hp1lt : p1 < q := by omega
    let m2 := (m1 - 1) / 2
    obtain ⟨p2, hp2P, hm2lt, hp2le⟩ := Nat.exists_prime_lt_and_le_two_mul m2 (by omega)
    have hp2lt : p2 < p1 := by omega
    let m3 := (m2 - 1) / 2
    obtain ⟨p3, hp3P, hm3lt, hp3le⟩ := Nat.exists_prime_lt_and_le_two_mul m3 (by omega)
    have hp3lt : p3 < p2 := by omega
    let m4 := (m3 - 1) / 2
    obtain ⟨p4, hp4P, hm4lt, hp4le⟩ := Nat.exists_prime_lt_and_le_two_mul m4 (by omega)
    have hp4lt : p4 < p3 := by omega
    let m5 := (m4 - 1) / 2
    obtain ⟨p5, hp5P, hm5lt, hp5le⟩ := Nat.exists_prime_lt_and_le_two_mul m5 (by omega)
    have hp5lt : p5 < p4 := by omega
    have h1d : p1 ∣ b - 1 := hqmin p1 hp1P hp1lt
    have h2d : p2 ∣ b - 1 := hqmin p2 hp2P (hp2lt.trans hp1lt)
    have h3d : p3 ∣ b - 1 := hqmin p3 hp3P (hp3lt.trans (hp2lt.trans hp1lt))
    have h4d : p4 ∣ b - 1 := hqmin p4 hp4P (hp4lt.trans (hp3lt.trans (hp2lt.trans hp1lt)))
    have h5d : p5 ∣ b - 1 :=
      hqmin p5 hp5P (hp5lt.trans (hp4lt.trans (hp3lt.trans (hp2lt.trans hp1lt))))
    have hc5 : Nat.Coprime 9699690 p5 := coprime_9699690_of_prime_gt_19 hp5P (by omega)
    have hd5 : 9699690 * p5 ∣ b - 1 := hc5.mul_dvd_of_dvd_of_dvd h19 h5d
    have hc4 : Nat.Coprime (9699690 * p5) p4 :=
      (coprime_9699690_of_prime_gt_19 hp4P (by omega)).mul_left
        ((Nat.coprime_primes hp5P hp4P).mpr (by omega))
    have hd4 : 9699690 * p5 * p4 ∣ b - 1 := hc4.mul_dvd_of_dvd_of_dvd hd5 h4d
    have hc3 : Nat.Coprime (9699690 * p5 * p4) p3 :=
      ((coprime_9699690_of_prime_gt_19 hp3P (by omega)).mul_left
        ((Nat.coprime_primes hp5P hp3P).mpr (by omega))).mul_left
        ((Nat.coprime_primes hp4P hp3P).mpr (by omega))
    have hd3 : 9699690 * p5 * p4 * p3 ∣ b - 1 := hc3.mul_dvd_of_dvd_of_dvd hd4 h3d
    have hc2 : Nat.Coprime (9699690 * p5 * p4 * p3) p2 :=
      (((coprime_9699690_of_prime_gt_19 hp2P (by omega)).mul_left
        ((Nat.coprime_primes hp5P hp2P).mpr (by omega))).mul_left
        ((Nat.coprime_primes hp4P hp2P).mpr (by omega))).mul_left
        ((Nat.coprime_primes hp3P hp2P).mpr (by omega))
    have hd2 : 9699690 * p5 * p4 * p3 * p2 ∣ b - 1 := hc2.mul_dvd_of_dvd_of_dvd hd3 h2d
    have hc1 : Nat.Coprime (9699690 * p5 * p4 * p3 * p2) p1 :=
      ((((coprime_9699690_of_prime_gt_19 hp1P (by omega)).mul_left
        ((Nat.coprime_primes hp5P hp1P).mpr (by omega))).mul_left
        ((Nat.coprime_primes hp4P hp1P).mpr (by omega))).mul_left
        ((Nat.coprime_primes hp3P hp1P).mpr (by omega))).mul_left
        ((Nat.coprime_primes hp2P hp1P).mpr (by omega))
    have hd1 : 9699690 * p5 * p4 * p3 * p2 * p1 ∣ b - 1 := hc1.mul_dvd_of_dvd_of_dvd hd2 h1d
    have hprod_le : 9699690 * p5 * p4 * p3 * p2 * p1 ≤ b - 1 := Nat.le_of_dvd (by omega) hd1
    have hq1 : q ≤ 2 * p1 := by omega
    have hq2 : q ≤ 5 * p2 := by omega
    have hq3 : q ≤ 9 * p3 := by omega
    have hq4 : q ≤ 17 * p4 := by omega
    have hq5 : q ≤ 33 * p5 := by omega
    have hpow : q ^ 5 ≤ (2 * p1) * (5 * p2) * (9 * p3) * (17 * p4) * (33 * p5) := by
      calc q ^ 5 = q * q * q * q * q := by ring
        _ ≤ (2 * p1) * (5 * p2) * (9 * p3) * (17 * p4) * (33 * p5) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq1 hq2) hq3) hq4) hq5
    have hpos : 0 < p5 * p4 * p3 * p2 * p1 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp5P.pos hp4P.pos) hp3P.pos) hp2P.pos)
        hp1P.pos
    have hconst :
        (2 * p1) * (5 * p2) * (9 * p3) * (17 * p4) * (33 * p5) =
          50490 * (p5 * p4 * p3 * p2 * p1) := by ring
    have hprim :
        9699690 * p5 * p4 * p3 * p2 * p1 = 9699690 * (p5 * p4 * p3 * p2 * p1) := by ring
    omega

theorem repunit_add (m r b : ℕ) : R (m + r) b = R m b + b ^ m * R r b := by
  unfold R
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]

theorem repunit_two_mul (d b : ℕ) : R (2 * d) b = R d b * (b ^ d + 1) := by
  rw [two_mul, repunit_add]
  ring

private lemma int_eq_zero_of_dvd_of_abs_lt {D z : ℤ} (hD : 0 < D) (hd : D ∣ z)
    (hlo : -D < z) (hhi : z < D) : z = 0 := by
  obtain ⟨c, rfl⟩ := hd
  have hc0 : c = 0 := by nlinarith
  simp [hc0]

private lemma not_dvd_of_pos_of_lt {D z : ℤ} (hD : 0 < D) (hpos : 0 < z) (hlt : z < D) :
    ¬ D ∣ z := by
  intro hd
  have hz := int_eq_zero_of_dvd_of_abs_lt hD hd (by omega) hlt
  omega

private lemma repunit_ne_pow_of_even {b r j : ℕ} (hb : 2 ≤ b) (hr : Even r) :
    R r b ≠ b ^ j := by
  intro heq
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp [R] at heq
    have : 0 < b ^ j := pow_pos (by omega) j
    omega
  · have hr2 : 2 ≤ r := by
      obtain ⟨m, rfl⟩ := hr
      omega
    have hsucc : R r b = 1 + b * R (r - 1) b := by
      have h := repunit_succ (r - 1) b
      rwa [Nat.sub_add_cancel (by omega)] at h
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hRpos : 1 ≤ R (r - 1) b := by
        have h := repunit_succ (r - 2) b
        have hsub : r - 2 + 1 = r - 1 := by omega
        rw [hsub] at h
        omega
      simp only [pow_zero] at heq
      nlinarith
    · have hbdvd : b ∣ b ^ j := dvd_pow_self b (by omega)
      rw [← heq, hsucc] at hbdvd
      have h1 : b ∣ 1 := (Nat.dvd_add_left (dvd_mul_right b _)).mp hbdvd
      have hle : b ≤ 1 := Nat.le_of_dvd (by norm_num) h1
      omega

/-- Anti-repunit non-divisibility: for every base `b >= 3`, even length `n >= 4`,
internal deletion `1 <= k <= n - 2`, and `d >= 1`, `b ^ d + 1` never divides
`R n b - b ^ k`. -/
theorem not_pow_add_one_dvd_near_repunit {b n k d : ℕ} (hb : 3 ≤ b) (hn : 4 ≤ n)
    (hev : Even n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hd : 1 ≤ d) :
    ¬ (b ^ d + 1 ∣ R n b - b ^ k) := by
  intro hdiv
  let D : ℤ := (b ^ d + 1 : ℕ)
  have hDpos : 0 < D := by positivity
  have hbd_mod : (b : ℤ) ^ d ≡ -1 [ZMOD D] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    push_cast [D]
    ring
  have hb2d_mod : (b : ℤ) ^ (2 * d) ≡ 1 [ZMOD D] := by
    rw [mul_comm, pow_mul]
    simpa only [neg_one_sq] using hbd_mod.pow 2
  have hbk_le : b ^ k ≤ R n b :=
    single_le_sum (fun i _ ↦ Nat.zero_le (b ^ i)) (mem_range.mpr (by omega))
  have hdivZ : D ∣ (R n b : ℤ) - (b ^ k : ℤ) := by
    have hcast : ((R n b - b ^ k : ℕ) : ℤ) = (R n b : ℤ) - (b ^ k : ℤ) := by
      rw [Nat.cast_sub hbk_le, Nat.cast_pow]
    rw [← hcast]
    exact Int.ofNat_dvd.mpr hdiv
  let qn := n / (2 * d)
  let rn := n % (2 * d)
  have hrn_lt : rn < 2 * d := Nat.mod_lt n (by omega)
  have hn_eq : 2 * d * qn + rn = n := Nat.div_add_mod n (2 * d)
  have hrn_even : Even rn := by
    obtain ⟨m, hm⟩ := hev
    have : 2 ∣ n := ⟨m, by omega⟩
    have h2 : 2 ∣ 2 * d * qn := ⟨d * qn, by ring⟩
    have h2r : 2 ∣ rn := (Nat.dvd_add_right h2).mp (by rwa [hn_eq])
    obtain ⟨t, ht⟩ := h2r
    exact ⟨t, by omega⟩
  have hR2dqn_dvd : b ^ d + 1 ∣ R (2 * d * qn) b :=
    dvd_trans ⟨R d b, by rw [repunit_two_mul]; ring⟩ (repunit_dvd_of_dvd (dvd_mul_right (2 * d) qn))
  have hRn_mod : (R n b : ℤ) ≡ (R rn b : ℤ) [ZMOD D] := by
    have hadd : R n b = R (2 * d * qn) b + b ^ (2 * d * qn) * R rn b := by
      rw [← hn_eq, repunit_add]
    rw [hadd]
    push_cast
    have h0 : ((R (2 * d * qn) b : ℕ) : ℤ) ≡ 0 [ZMOD D] :=
      Int.modEq_zero_iff_dvd.mpr (Int.ofNat_dvd.mpr hR2dqn_dvd)
    have h1 : (b : ℤ) ^ (2 * d * qn) ≡ 1 [ZMOD D] := by
      rw [pow_mul]
      simpa only [one_pow] using hb2d_mod.pow qn
    simpa only [zero_add, one_mul] using h0.add (h1.mul_right (R rn b : ℤ))
  let qk := k / (2 * d)
  let rk := k % (2 * d)
  have hrk_lt : rk < 2 * d := Nat.mod_lt k (by omega)
  have hk_eq : 2 * d * qk + rk = k := Nat.div_add_mod k (2 * d)
  have hbk_mod : (b : ℤ) ^ k ≡ (b : ℤ) ^ rk [ZMOD D] := by
    rw [← hk_eq, pow_add, pow_mul]
    have h1 : ((b : ℤ) ^ (2 * d)) ^ qk ≡ 1 [ZMOD D] := by
      simpa only [one_pow] using hb2d_mod.pow qk
    simpa only [one_mul] using h1.mul_right ((b : ℤ) ^ rk)
  have hsub_mod : (R rn b : ℤ) - (b : ℤ) ^ rk ≡ 0 [ZMOD D] := by
    have h0 : (R n b : ℤ) - (b : ℤ) ^ k ≡ 0 [ZMOD D] :=
      Int.modEq_zero_iff_dvd.mpr (by simpa using hdivZ)
    exact (hRn_mod.sub hbk_mod).symm.trans h0
  have hD_dvd_sub : D ∣ (R rn b : ℤ) - (b : ℤ) ^ rk := Int.modEq_zero_iff_dvd.mp hsub_mod
  have hpow_le : ∀ j : ℕ, j < d → b ^ j ≤ b ^ (d - 1) := fun j hj ↦
    Nat.pow_le_pow_right (by omega) (by omega)
  have hbd_eq : b * b ^ (d - 1) = b ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have h3b : 3 * b ^ (d - 1) ≤ b ^ d := by
    rw [← hbd_eq]
    exact Nat.mul_le_mul_right _ hb
  by_cases hrn_small : rn < d
  · have hR_lt : R rn b < b ^ (d - 1) := by
      calc R rn b < b ^ rn := repunit_lt_pow (by omega)
        _ ≤ b ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    by_cases hrk_small : rk < d
    · have hbj_le : b ^ rk ≤ b ^ (d - 1) := hpow_le rk hrk_small
      have hlo : -D < (R rn b : ℤ) - (b : ℤ) ^ rk := by
        have h1 : b ^ rk < b ^ d + 1 := by omega
        have h2 : (b : ℤ) ^ rk < D := by dsimp only [D]; exact_mod_cast h1
        omega
      have hhi : (R rn b : ℤ) - (b : ℤ) ^ rk < D := by
        have h1 : R rn b < b ^ d + 1 := by omega
        have h2 : (R rn b : ℤ) < D := by dsimp only [D]; exact_mod_cast h1
        have h3 : (0 : ℤ) ≤ (b : ℤ) ^ rk := by positivity
        omega
      have hz := int_eq_zero_of_dvd_of_abs_lt hDpos hD_dvd_sub hlo hhi
      have heq : R rn b = b ^ rk := by exact_mod_cast sub_eq_zero.mp hz
      exact repunit_ne_pow_of_even (by omega) hrn_even heq
    · let j := rk - d
      have hj_lt : j < d := by omega
      have hrk_eq : d + j = rk := by omega
      have hsign : (b : ℤ) ^ rk ≡ -((b : ℤ) ^ j) [ZMOD D] := by
        rw [← hrk_eq, pow_add]
        simpa only [neg_one_mul] using hbd_mod.mul_right ((b : ℤ) ^ j)
      have hsum_dvd : D ∣ (R rn b : ℤ) + (b : ℤ) ^ j := by
        have h1 : (R rn b : ℤ) + (b : ℤ) ^ j ≡ (R rn b : ℤ) - (b : ℤ) ^ rk [ZMOD D] := by
          have h2 : -((b : ℤ) ^ rk) ≡ (b : ℤ) ^ j [ZMOD D] := by
            simpa only [neg_neg] using hsign.neg
          simpa only [sub_eq_add_neg] using (Int.ModEq.refl (R rn b : ℤ)).add h2.symm
        exact Int.modEq_zero_iff_dvd.mp (h1.trans hsub_mod)
      have hbj_le : b ^ j ≤ b ^ (d - 1) := hpow_le j hj_lt
      have hpos : (0 : ℤ) < (R rn b : ℤ) + (b : ℤ) ^ j := by positivity
      have hlt : (R rn b : ℤ) + (b : ℤ) ^ j < D := by
        have hnat : R rn b + b ^ j < b ^ d + 1 := by omega
        dsimp only [D]
        exact_mod_cast hnat
      exact not_dvd_of_pos_of_lt hDpos hpos hlt hsum_dvd
  · let u := rn - d
    have hu_lt : u < d := by omega
    have hrn_eq : d + u = rn := by omega
    have hRu_lt : R u b < R d b :=
      sum_lt_sum_of_subset (range_mono hu_lt.le) (mem_range.mpr hu_lt)
        (by simp) (pow_pos (by omega : 0 < b) u) (fun _ _ _ ↦ Nat.zero_le _)
    let A := R d b - R u b
    have hA_mod : (R rn b : ℤ) ≡ (A : ℤ) [ZMOD D] := by
      have hadd : R rn b = R d b + b ^ d * R u b := by rw [← hrn_eq, repunit_add]
      rw [hadd]
      push_cast
      have h1 : (R d b : ℤ) + (b : ℤ) ^ d * (R u b : ℤ) ≡ (R d b : ℤ) + (-1) * (R u b : ℤ) [ZMOD D] :=
        (Int.ModEq.refl _).add (hbd_mod.mul_right _)
      have hAcast : (A : ℤ) = (R d b : ℤ) - (R u b : ℤ) := Nat.cast_sub hRu_lt.le
      simpa only [hAcast, neg_one_mul, ← sub_eq_add_neg] using h1
    have h2A : 2 * A < b ^ d := by
      have hgeom := mul_repunit_add_one (by omega : 1 ≤ b) d
      have hAle : A ≤ R d b := Nat.sub_le _ _
      have hb2 : 2 ≤ b - 1 := by omega
      have h2R : 2 * R d b ≤ (b - 1) * R d b := Nat.mul_le_mul_right (R d b) hb2
      omega
    have hA_pos : 0 < A := by omega
    by_cases hrk_small : rk < d
    · have hA_sub_dvd : D ∣ (A : ℤ) - (b : ℤ) ^ rk := by
        have h1 : (A : ℤ) - (b : ℤ) ^ rk ≡ (R rn b : ℤ) - (b : ℤ) ^ rk [ZMOD D] :=
          hA_mod.symm.sub (Int.ModEq.refl _)
        exact Int.modEq_zero_iff_dvd.mp (h1.trans hsub_mod)
      have hbj_le : b ^ rk ≤ b ^ (d - 1) := hpow_le rk hrk_small
      have hlo : -D < (A : ℤ) - (b : ℤ) ^ rk := by
        have h1 : b ^ rk < b ^ d + 1 := by omega
        have h2 : (b : ℤ) ^ rk < D := by dsimp only [D]; exact_mod_cast h1
        omega
      have hhi : (A : ℤ) - (b : ℤ) ^ rk < D := by
        have h1 : A < b ^ d + 1 := by omega
        have h2 : (A : ℤ) < D := by dsimp only [D]; exact_mod_cast h1
        have h3 : (0 : ℤ) ≤ (b : ℤ) ^ rk := by positivity
        omega
      have hz := int_eq_zero_of_dvd_of_abs_lt hDpos hA_sub_dvd hlo hhi
      have hA_eq : A = b ^ rk := by exact_mod_cast sub_eq_zero.mp hz
      have hgeom_d := mul_repunit_add_one (by omega : 1 ≤ b) d
      have hgeom_u := mul_repunit_add_one (by omega : 1 ≤ b) u
      have hmul : (b - 1) * A = b ^ d - b ^ u := by
        have h1 : (b - 1) * A + (b - 1) * R u b = (b - 1) * R d b := by
          rw [← mul_add, Nat.sub_add_cancel hRu_lt.le]
        omega
      have hmul2 : (b - 1) * b ^ rk + b ^ rk = b ^ (rk + 1) := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ b), pow_succ']
      have hpow_u_le : b ^ u ≤ b ^ d := Nat.pow_le_pow_right (by omega) hu_lt.le
      have hbal : b ^ d + b ^ rk = b ^ (rk + 1) + b ^ u := by
        rw [hA_eq] at hmul
        omega
      by_cases hrk_eq_dm1 : rk + 1 = d
      · have hbu_eq : b ^ u = b ^ rk := by
          rw [hrk_eq_dm1] at hbal
          omega
        have hu_eq : u = rk := Nat.pow_right_injective (by omega : 2 ≤ b) hbu_eq
        have hrn_odd : rn = 2 * d - 1 := by omega
        obtain ⟨m, hm⟩ := hrn_even
        omega
      · have hrk1_le : rk + 1 ≤ d - 1 := by omega
        have h1 : b ^ (rk + 1) ≤ b ^ (d - 1) := Nat.pow_le_pow_right (by omega) hrk1_le
        have h2 : b ^ u ≤ b ^ (d - 1) := hpow_le u hu_lt
        have h3 : 1 ≤ b ^ rk := Nat.one_le_pow rk b (by omega)
        omega
    · let j := rk - d
      have hj_lt : j < d := by omega
      have hrk_eq : d + j = rk := by omega
      have hsign : (b : ℤ) ^ rk ≡ -((b : ℤ) ^ j) [ZMOD D] := by
        rw [← hrk_eq, pow_add]
        simpa only [neg_one_mul] using hbd_mod.mul_right ((b : ℤ) ^ j)
      have hA_sum_dvd : D ∣ (A : ℤ) + (b : ℤ) ^ j := by
        have h1 : (A : ℤ) + (b : ℤ) ^ j ≡ (R rn b : ℤ) - (b : ℤ) ^ rk [ZMOD D] := by
          have h2 : -((b : ℤ) ^ rk) ≡ (b : ℤ) ^ j [ZMOD D] := by
            simpa only [neg_neg] using hsign.neg
          simpa only [sub_eq_add_neg] using hA_mod.symm.add h2.symm
        exact Int.modEq_zero_iff_dvd.mp (h1.trans hsub_mod)
      have hbj_le : b ^ j ≤ b ^ (d - 1) := hpow_le j hj_lt
      have hpos : (0 : ℤ) < (A : ℤ) + (b : ℤ) ^ j := by positivity
      have hlt : (A : ℤ) + (b : ℤ) ^ j < D := by
        have hnat : A + b ^ j < b ^ d + 1 := by omega
        dsimp only [D]
        exact_mod_cast hnat
      exact not_dvd_of_pos_of_lt hDpos hpos hlt hA_sum_dvd

/-- Every near-repunit `R n b - b ^ k` (`1 <= k <= n - 2`) is coprime to `b`,
to `R n b`, and (for even `n`) to `b + 1`. -/
theorem near_repunit_coprime_base_and_repunit {b n k : ℕ} (hb : 2 ≤ b) (hn : 4 ≤ n)
    (hev : Even n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    Nat.Coprime b (R n b - b ^ k) ∧
      Nat.Coprime (R n b) (R n b - b ^ k) ∧
      Nat.Coprime (b + 1) (R n b - b ^ k) := by
  have hbk_le : b ^ k ≤ R n b :=
    single_le_sum (fun i _ ↦ Nat.zero_le (b ^ i)) (mem_range.mpr (by omega))
  have hsub_add : R n b - b ^ k + b ^ k = R n b := Nat.sub_add_cancel hbk_le
  have hsucc : R n b = 1 + b * R (n - 1) b := by
    have h := repunit_succ (n - 1) b
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hcb_R : Nat.Coprime b (R n b) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let d := b.gcd (R n b)
    have hd1 : d ∣ b := Nat.gcd_dvd_left ..
    have hd2 : d ∣ R n b := Nat.gcd_dvd_right ..
    rw [hsucc] at hd2
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left hd1 _)).mp hd2)
  have hcb : Nat.Coprime b (R n b - b ^ k) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let d := b.gcd (R n b - b ^ k)
    have hd1 : d ∣ b := Nat.gcd_dvd_left ..
    have hd2 : d ∣ R n b - b ^ k := Nat.gcd_dvd_right ..
    have hdR : d ∣ R n b := hsub_add ▸ dvd_add hd2 (dvd_pow hd1 (by omega))
    exact Nat.eq_one_of_dvd_one (hcb_R ▸ Nat.dvd_gcd hd1 hdR)
  have hcR : Nat.Coprime (R n b) (R n b - b ^ k) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let d := (R n b).gcd (R n b - b ^ k)
    have hd1 : d ∣ R n b := Nat.gcd_dvd_left ..
    have hd2 : d ∣ R n b - b ^ k := Nat.gcd_dvd_right ..
    have hdbk : d ∣ b ^ k := (Nat.dvd_add_right hd2).mp (hsub_add.symm ▸ hd1)
    have hcop : Nat.Coprime (R n b) (b ^ k) := hcb_R.symm.pow_right k
    exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hd1 hdbk)
  have hcb1 : Nat.Coprime (b + 1) (R n b - b ^ k) := by
    obtain ⟨m, hm⟩ := hev
    have hRdiv : b + 1 ∣ R n b := by
      have h2 : R (2 * m) b = R m b * (b ^ m + 1) := repunit_two_mul m b
      have h2' : R (2 * 1) b ∣ R (2 * m) b := repunit_dvd_of_dvd ⟨m, by ring⟩
      have hn2m : n = 2 * m := by omega
      rw [hn2m]
      have hR2 : R (2 * 1) b = b + 1 := by simp [R, sum_range_succ]; omega
      rwa [hR2] at h2'
    rw [Nat.coprime_iff_gcd_eq_one]
    let d := (b + 1).gcd (R n b - b ^ k)
    have hd1 : d ∣ b + 1 := Nat.gcd_dvd_left ..
    have hd2 : d ∣ R n b - b ^ k := Nat.gcd_dvd_right ..
    have hdR : d ∣ R n b := dvd_trans hd1 hRdiv
    have hdbk : d ∣ b ^ k := (Nat.dvd_add_right hd2).mp (hsub_add.symm ▸ hdR)
    have hcb1_b : Nat.Coprime (b + 1) b := by simp
    have hcop : Nat.Coprime (b + 1) (b ^ k) := hcb1_b.pow_right k
    have hd_one : d ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hd1 hdbk
    exact Nat.eq_one_of_dvd_one hd_one
  exact ⟨hcb, hcR, hcb1⟩

/-- Strengthened covering-system impossibility: for every odd base `b >= 2`,
length threshold `N`, and prime bound `M`, there is an even length `n >= N`
with `Nat.Coprime (b - 1) (n - 1)` such that no prime `p <= M` divides `n - 1`
(so every `1 <= k <= M` has `Nat.Coprime (n - 1) k`) and no prime `p <= M`
divides `R n b - b ^ k` for any `1 <= k <= n - 2`. -/
theorem no_finite_covering_system_coprime {b : ℕ} (hb : 2 ≤ b) (ho : Odd b) (N M : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      (∀ p : ℕ, p.Prime → p ≤ M → ¬ p ∣ n - 1) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n - 2 → ∀ p : ℕ, p.Prime → p ≤ M → ¬ p ∣ R n b - b ^ k := by
  let S := (range (M + 1)).filter (fun p ↦ p.Prime ∧ ¬ p ∣ b)
  let Q := (range (M + 1)).filter Nat.Prime
  let P := (∏ p ∈ S, (p - 1)) * (∏ p ∈ Q, p)
  have hP1 : 0 < ∏ p ∈ S, (p - 1) := Finset.prod_pos fun p hp ↦ by
    have h2 := (Finset.mem_filter.mp hp).2.1.two_le
    omega
  have hP2 : 0 < ∏ p ∈ Q, p := Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos
  have hPpos : 0 < P := Nat.mul_pos hP1 hP2
  let n := (N + 2) * (b - 1) * P
  have hbm1_even : 2 ∣ b - 1 := by
    obtain ⟨m, rfl⟩ := ho
    exact ⟨m, Nat.add_sub_cancel (2 * m) 1⟩
  have hbm1_ge2 : 2 ≤ b - 1 := by
    obtain ⟨m, hm⟩ := hbm1_even
    omega
  have hn_ge : N ≤ n := by
    have h1 : N + 2 ≤ (N + 2) * (b - 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (N + 2) * (b - 1) ≤ n := Nat.le_mul_of_pos_right _ hPpos
    omega
  have hn4 : 4 ≤ n := by
    have h1 : 4 ≤ (N + 2) * (b - 1) := by nlinarith
    have h2 : (N + 2) * (b - 1) ≤ n := Nat.le_mul_of_pos_right _ hPpos
    omega
  have hbm1_dvd_n : b - 1 ∣ n := ⟨(N + 2) * P, by dsimp [n]; ring⟩
  have hn_even : Even n := by
    obtain ⟨u, hu⟩ := dvd_trans hbm1_even hbm1_dvd_n
    exact ⟨u, by omega⟩
  have hcop : Nat.Coprime (b - 1) (n - 1) := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    let d := (b - 1).gcd (n - 1)
    have hd1 : d ∣ b - 1 := Nat.gcd_dvd_left ..
    have hd2 : d ∣ n - 1 := Nat.gcd_dvd_right ..
    have hdn : d ∣ n := dvd_trans hd1 hbm1_dvd_n
    have hadd : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
    rw [← hadd] at hdn
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd2).mp hdn)
  have hsmooth : ∀ p : ℕ, p.Prime → p ≤ M → ¬ p ∣ n - 1 := by
    intro p hp hpM hpnm1
    have hpQ : p ∈ Q := Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
    have hpdvdP : p ∣ P := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x ↦ x) hpQ) _
    have hpdvdn : p ∣ n := dvd_mul_of_dvd_right hpdvdP _
    have hadd : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
    rw [← hadd] at hpdvdn
    exact hp.not_dvd_one ((Nat.dvd_add_right hpnm1).mp hpdvdn)
  refine ⟨n, hn_ge, hn_even, hcop, hsmooth, ?_⟩
  intro k hk hkn p hp hpM hdiv
  have hbk_le : b ^ k ≤ R n b :=
    single_le_sum (fun i _ ↦ Nat.zero_le (b ^ i)) (mem_range.mpr (by omega))
  have hsub_add : R n b - b ^ k + b ^ k = R n b := Nat.sub_add_cancel hbk_le
  by_cases hpb : p ∣ b
  · have hpbk : p ∣ b ^ k := dvd_pow hpb (by omega)
    have hpR : p ∣ R n b := hsub_add ▸ dvd_add hdiv hpbk
    have hsucc : R n b = 1 + b * R (n - 1) b := by
      have h := repunit_succ (n - 1) b
      rwa [Nat.sub_add_cancel (by omega)] at h
    rw [hsucc] at hpR
    exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpb _)).mp hpR)
  · by_cases hpbm1 : p ∣ b - 1
    · have hb1 : (b : ZMod p) = 1 := by
        have h := (ZMod.natCast_eq_zero_iff (b - 1) p).mpr hpbm1
        rw [Nat.cast_sub (by omega : 1 ≤ b)] at h
        simpa using sub_eq_zero.mp h
      have hpn : p ∣ n - 1 := by
        apply (ZMod.natCast_eq_zero_iff (n - 1) p).mp
        have h0 : ((R n b - b ^ k : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr hdiv
        rw [erased_digit (by omega : k < n)] at h0
        simp only [Nat.cast_sum, Nat.cast_pow, hb1, one_pow, sum_const, nsmul_eq_mul,
          mul_one] at h0
        rw [card_erase_of_mem (mem_range.mpr (by omega : k < n)), card_range] at h0
        exact h0
      exact hsmooth p hp hpM hpn
    · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hpb⟩
      have hpm1_dvd_P : p - 1 ∣ P :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun x ↦ x - 1) hpS) _
      have hpm1_dvd_n : p - 1 ∣ n := dvd_mul_of_dvd_right hpm1_dvd_P _
      obtain ⟨t, ht⟩ := hpm1_dvd_n
      have hcp : b.Coprime p := (hp.coprime_iff_not_dvd.mpr hpb).symm
      have hflt : b ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcp
      have hbn : b ^ n ≡ 1 [MOD p] := by
        rw [ht, pow_mul]
        simpa only [one_pow] using hflt.pow t
      have hgeom : (b - 1) * R n b + 1 = b ^ n := mul_repunit_add_one (by omega) n
      have hmod0 : (b - 1) * R n b ≡ 0 [MOD p] := by
        apply Nat.ModEq.add_right_cancel' 1
        simpa only [hgeom, zero_add] using hbn
      have hmul_dvd : p ∣ (b - 1) * R n b := Nat.dvd_of_mod_eq_zero hmod0
      have hpR : p ∣ R n b := (hp.dvd_mul.mp hmul_dvd).resolve_left hpbm1
      rw [← hsub_add] at hpR
      have hpbk : p ∣ b ^ k := (Nat.dvd_add_right hdiv).mp hpR
      exact hpb (hp.dvd_of_dvd_pow hpbk)

private lemma minFac_ge_q_local {b q m : ℕ} (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ b - 1)
    (hm2 : 2 ≤ m) (hcb : Nat.Coprime (b - 1) m) : q ≤ m.minFac := by
  have hpP : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hpm : m.minFac ∣ m := Nat.minFac_dvd m
  have hpnd : ¬ m.minFac ∣ b - 1 := fun hpb ↦
    Nat.not_coprime_of_dvd_of_dvd hpP.one_lt hpb hpm hcb
  by_contra! hlt
  exact hpnd (hqmin m.minFac hpP hlt)

private lemma non_dvd_prime_ge_q3 {b q q2 q3 p : ℕ}
    (hqmin : ∀ r : ℕ, r.Prime → r < q → r ∣ b - 1)
    (hq2min : ∀ r : ℕ, r.Prime → q < r → r < q2 → r ∣ b - 1)
    (hq3min : ∀ r : ℕ, r.Prime → q2 < r → r < q3 → r ∣ b - 1)
    (hpP : p.Prime) (hpnd : ¬ p ∣ b - 1) (hne1 : p ≠ q) (hne2 : p ≠ q2) :
    q3 ≤ p := by
  have hqp : q ≤ p := by
    by_contra! hlt
    exact hpnd (hqmin p hpP hlt)
  have hq2p : q2 ≤ p := by
    by_contra! hlt
    exact hpnd (hq2min p hpP (by omega) hlt)
  by_contra! hlt
  exact hpnd (hq3min p hpP (by omega) hlt)

/-- Exact cubic coprime classification: every integer `m` coprime to `b - 1` in
`[2, min (q ^ 2 * q3) (q * q2 ^ 2)]` is prime, a semiprime `p1 * p2` with
`q <= p1 <= p2` and neither dividing `b - 1`, `q ^ 3`, `q ^ 2 * q2`, or
`min (q ^ 2 * q3) (q * q2 ^ 2)`. -/
theorem coprime_classify_le_min_cubic {b q q2 q3 m : ℕ}
    (hq47 : 47 ≤ q)
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ b - 1)
    (hqlt : q < q2)
    (hq2min : ∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1)
    (hq2lt3 : q2 < q3) (hq3lt : q3 < q ^ 2)
    (hq3min : ∀ p : ℕ, p.Prime → q2 < p → p < q3 → p ∣ b - 1)
    (hm2 : 2 ≤ m) (hm_hi : m ≤ min (q ^ 2 * q3) (q * q2 ^ 2))
    (hcb : Nat.Coprime (b - 1) m) :
    m.Prime ∨
      (∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ q ≤ p1 ∧ p1 ≤ p2 ∧
        ¬ p1 ∣ b - 1 ∧ ¬ p2 ∣ b - 1 ∧ m = p1 * p2) ∨
      m = q ^ 3 ∨ m = q ^ 2 * q2 ∨ m = min (q ^ 2 * q3) (q * q2 ^ 2) := by
  by_cases hmP : m.Prime
  · exact Or.inl hmP
  right
  have hm_le_q2q3 : m ≤ q ^ 2 * q3 := hm_hi.trans (min_le_left _ _)
  have hm_le_qq22 : m ≤ q * q2 ^ 2 := hm_hi.trans (min_le_right _ _)
  let p1 := m.minFac
  have hp1P : p1.Prime := Nat.minFac_prime (by omega)
  have hp1m : p1 ∣ m := Nat.minFac_dvd m
  have hqp1 : q ≤ p1 := minFac_ge_q_local hqmin hm2 hcb
  have hp1nd : ¬ p1 ∣ b - 1 := fun hpb ↦
    Nat.not_coprime_of_dvd_of_dvd hp1P.one_lt hpb hp1m hcb
  obtain ⟨t, ht⟩ := hp1m
  have ht2 : 2 ≤ t := by
    by_contra! htl
    have h01 : t = 0 ∨ t = 1 := by omega
    rcases h01 with rfl | rfl
    · simp at ht; omega
    · simp at ht; exact hmP (ht ▸ hp1P)
  have hcb_t : Nat.Coprime (b - 1) t := hcb.coprime_dvd_right ⟨p1, by linarith⟩
  let p2 := t.minFac
  have hp2P : p2.Prime := Nat.minFac_prime (by omega)
  have hp2t : p2 ∣ t := Nat.minFac_dvd t
  have hp2m : p2 ∣ m := dvd_trans hp2t ⟨p1, by linarith⟩
  have hp1_le_p2 : p1 ≤ p2 := Nat.minFac_le_of_dvd hp2P.two_le hp2m
  have hp2nd : ¬ p2 ∣ b - 1 := fun hpb ↦
    Nat.not_coprime_of_dvd_of_dvd hp2P.one_lt hpb hp2m hcb
  obtain ⟨u, hu⟩ := hp2t
  by_cases hu1 : u = 1
  · left
    subst hu1
    simp only [mul_one] at hu
    exact ⟨p1, p2, hp1P, hp2P, hqp1, hp1_le_p2, hp1nd, hp2nd, by rw [ht, hu]⟩
  right
  have hu2 : 2 ≤ u := by
    by_contra! hul
    have h01 : u = 0 ∨ u = 1 := by omega
    rcases h01 with rfl | rfl <;> simp at hu <;> omega
  have hcb_u : Nat.Coprime (b - 1) u := hcb_t.coprime_dvd_right ⟨p2, by linarith⟩
  let p3 := u.minFac
  have hp3P : p3.Prime := Nat.minFac_prime (by omega)
  have hp3u : p3 ∣ u := Nat.minFac_dvd u
  have hp3t : p3 ∣ t := dvd_trans hp3u ⟨p2, by linarith⟩
  have hp3m : p3 ∣ m := dvd_trans hp3t ⟨p1, by linarith⟩
  have hp2_le_p3 : p2 ≤ p3 := Nat.minFac_le_of_dvd hp3P.two_le hp3t
  have hp3nd : ¬ p3 ∣ b - 1 := fun hpb ↦
    Nat.not_coprime_of_dvd_of_dvd hp3P.one_lt hpb hp3m hcb
  obtain ⟨v, hv⟩ := hp3u
  have hv1 : v = 1 := by
    by_contra hne
    have hv2 : 2 ≤ v := by
      by_contra! hvl
      have h01 : v = 0 ∨ v = 1 := by omega
      rcases h01 with rfl | rfl <;> simp at hv <;> omega
    have hcb_v : Nat.Coprime (b - 1) v := hcb_u.coprime_dvd_right ⟨p3, by linarith⟩
    have hqv : q ≤ v :=
      (minFac_ge_q_local hqmin hv2 hcb_v).trans (Nat.le_of_dvd (by omega) (Nat.minFac_dvd v))
    have hq4_le : q ^ 4 ≤ m := by
      have hm_eq : m = p1 * p2 * p3 * v := by rw [ht, hu, hv]; ring
      rw [hm_eq]
      calc q ^ 4 = q * q * q * q := by ring
        _ ≤ p1 * p2 * p3 * v :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hqp1 (hqp1.trans hp1_le_p2))
            (hqp1.trans (hp1_le_p2.trans hp2_le_p3))) hqv
    have hq2q3_lt : q ^ 2 * q3 < q ^ 4 := by
      have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left hq3lt (by positivity)
    omega
  subst hv1
  simp only [mul_one] at hv
  have hm_prod : m = p1 * p2 * p3 := by rw [ht, hu, hv]; ring
  by_cases hp1q : p1 = q
  · by_cases hp2q : p2 = q
    · have hm_q2p3 : m = q ^ 2 * p3 := by rw [hm_prod, hp1q, hp2q]; ring
      by_cases hp3q : p3 = q
      · left; rw [hm_q2p3, hp3q]; ring
      · by_cases hp3q2 : p3 = q2
        · right; left; rw [hm_q2p3, hp3q2]
        · have hq3_le_p3 : q3 ≤ p3 :=
            non_dvd_prime_ge_q3 hqmin hq2min hq3min hp3P hp3nd hp3q hp3q2
          have hge : q ^ 2 * q3 ≤ m := by
            rw [hm_q2p3]
            exact Nat.mul_le_mul_left (q ^ 2) hq3_le_p3
          right; right
          omega
    · have hq2_le_p2 : q2 ≤ p2 := by
        by_contra! hlt
        exact hp2nd (hq2min p2 hp2P (by omega) hlt)
      have hge : q * q2 ^ 2 ≤ m := by
        rw [hm_prod, hp1q]
        calc q * q2 ^ 2 = q * q2 * q2 := by ring
          _ ≤ q * p2 * p3 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left q hq2_le_p2) (hq2_le_p2.trans hp2_le_p3)
      right; right
      omega
  · have hq2_le_p1 : q2 ≤ p1 := by
      by_contra! hlt
      exact hp1nd (hq2min p1 hp1P (by omega) hlt)
    have hbig : q * q2 ^ 2 < m := by
      rw [hm_prod]
      have h1 : q * q2 ^ 2 < q2 * q2 * q2 := by
        have hq2sq : 0 < q2 * q2 := Nat.mul_pos (by omega) (by omega)
        calc q * q2 ^ 2 = q * (q2 * q2) := by ring
          _ < q2 * (q2 * q2) := Nat.mul_lt_mul_of_pos_right hqlt hq2sq
          _ = q2 * q2 * q2 := by ring
      have h2 : q2 * q2 * q2 ≤ p1 * p2 * p3 :=
        Nat.mul_le_mul (Nat.mul_le_mul hq2_le_p1 (hq2_le_p1.trans hp1_le_p2))
          (hq2_le_p1.trans (hp1_le_p2.trans hp2_le_p3))
      omega
    omega

private lemma q_mul_q3_ne_q2_sq {q q2 q3 : ℕ} (hqP : q.Prime) (hq2P : q2.Prime) (hqlt : q < q2) :
    q * q3 ≠ q2 ^ 2 := by
  intro heq
  have hd : q ∣ q2 ^ 2 := ⟨q3, heq.symm⟩
  have hq_q2 : q ∣ q2 := hqP.dvd_of_dvd_pow hd
  have hEq : q = q2 := (Nat.prime_dvd_prime_iff_eq hqP hq2P).mp hq_q2
  omega

private lemma semiprime_ne_q2_q3 {q q3 p1 p2 : ℕ} (hqP : q.Prime) (hq3P : q3.Prime)
    (hp1P : p1.Prime) (hp2P : p2.Prime) : p1 * p2 ≠ q ^ 2 * q3 := by
  intro heq
  have hd : q3 ∣ p1 * p2 := ⟨q ^ 2, by linarith⟩
  have hnsq : ¬ (q ^ 2).Prime :=
    Nat.not_prime_of_dvd_of_lt (dvd_pow_self q (by norm_num : 2 ≠ 0)) hqP.two_le
      (by rw [sq]; nlinarith [hqP.two_le])
  rcases hq3P.dvd_mul.mp hd with h1 | h2
  · have hEq : q3 = p1 := (Nat.prime_dvd_prime_iff_eq hq3P hp1P).mp h1
    subst hEq
    have hp2_eq : p2 = q ^ 2 := by nlinarith [hq3P.pos]
    exact hnsq (hp2_eq ▸ hp2P)
  · have hEq : q3 = p2 := (Nat.prime_dvd_prime_iff_eq hq3P hp2P).mp h2
    subst hEq
    have hp1_eq : p1 = q ^ 2 := by nlinarith [hq3P.pos]
    exact hnsq (hp1_eq ▸ hp1P)

private lemma semiprime_ne_q_q2sq {q q2 p1 p2 : ℕ} (hqP : q.Prime) (hq2P : q2.Prime)
    (hp1P : p1.Prime) (hp2P : p2.Prime) : p1 * p2 ≠ q * q2 ^ 2 := by
  intro heq
  have hd : q ∣ p1 * p2 := ⟨q2 ^ 2, by linarith⟩
  have hnsq : ¬ (q2 ^ 2).Prime :=
    Nat.not_prime_of_dvd_of_lt (dvd_pow_self q2 (by norm_num : 2 ≠ 0)) hq2P.two_le
      (by rw [sq]; nlinarith [hq2P.two_le])
  rcases hqP.dvd_mul.mp hd with h1 | h2
  · have hEq : q = p1 := (Nat.prime_dvd_prime_iff_eq hqP hp1P).mp h1
    subst hEq
    have hp2_eq : p2 = q2 ^ 2 := by nlinarith [hqP.pos]
    exact hnsq (hp2_eq ▸ hp2P)
  · have hEq : q = p2 := (Nat.prime_dvd_prime_iff_eq hqP hp2P).mp h2
    subst hEq
    have hp1_eq : p1 = q2 ^ 2 := by nlinarith [hqP.pos]
    exact hnsq (hp1_eq ▸ hp1P)

private lemma witness_of_odd_coprime {b q q2 m k : ℕ}
    (hqP : q.Prime) (hq2P : q2.Prime) (hq47 : 47 ≤ q) (hqlt : q < q2)
    (hm_odd : Odd m) (hm_gt : q * q2 < m) (hcb : Nat.Coprime (b - 1) m)
    (hck : Nat.Coprime m k) (hk : 1 ≤ k) (hkm : k ≤ m - 1)
    (hprime : (R (m + 1) b - b ^ k).Prime) :
    ∃ n k : ℕ, q * q2 + 3 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime := by
  have hmul_odd : Odd (q * q2) :=
    (hqP.odd_of_ne_two (by omega)).mul (hq2P.odd_of_ne_two (by omega))
  have hlo : q * q2 + 3 ≤ m + 1 := by
    obtain ⟨u, hu⟩ := hmul_odd
    obtain ⟨v, hv⟩ := hm_odd
    omega
  have hev : Even (m + 1) := by
    obtain ⟨v, hv⟩ := hm_odd
    exact ⟨v + 1, by omega⟩
  exact ⟨m + 1, k, hlo, hev, by simpa using hcb, by simpa using hck, hk, by omega, hprime⟩

private lemma semiprime_gt_q_q2_of_not_prev {b q q2 p1 p2 k : ℕ}
    (hqP : q.Prime) (hq2P : q2.Prime) (hqlt : q < q2)
    (hq2min : ∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1)
    (hp1P : p1.Prime) (hp2P : p2.Prime) (hqp1 : q ≤ p1) (hp12 : p1 ≤ p2)
    (hp1nd : ¬ p1 ∣ b - 1) (hp2nd : ¬ p2 ∣ b - 1)
    (hk : 1 ≤ k) (hkm : k ≤ p1 * p2 - 1) (hck : Nat.Coprime (p1 * p2) k)
    (csq : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 - 1 → Nat.Coprime q k → ¬ (R (q ^ 2 + 1) b - b ^ k).Prime)
    (cmul : ∀ k : ℕ, 1 ≤ k → k ≤ q * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q * q2 + 1) b - b ^ k).Prime)
    (hprime : (R (p1 * p2 + 1) b - b ^ k).Prime) :
    q * q2 < p1 * p2 := by
  by_contra! hle
  by_cases hp1q : p1 = q
  · subst p1
    by_cases hp2q : p2 = q
    · subst p2
      have hck_q : Nat.Coprime q k := hck.coprime_dvd_left (dvd_mul_right q q)
      rw [← sq] at hkm hprime
      exact csq k hk hkm hck_q hprime
    · have hq2_le_p2 : q2 ≤ p2 := by
        by_contra! hlt
        exact hp2nd (hq2min p2 hp2P (by omega) hlt)
      have hp2q2 : p2 = q2 := by nlinarith [hqP.pos]
      subst p2
      exact cmul k hk hkm hck hprime
  · have hq2_le_p1 : q2 ≤ p1 := by
      by_contra! hlt
      exact hp1nd (hq2min p1 hp1P (by omega) hlt)
    have hbig : q * q2 < p1 * p2 := by
      calc q * q2 < q2 * q2 := Nat.mul_lt_mul_of_pos_right hqlt hq2P.pos
        _ ≤ p1 * p2 := Nat.mul_le_mul hq2_le_p1 (hq2_le_p1.trans hp12)
    omega

theorem main : H1 → H2 →
    OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2 b q q2 q3 hb hq47 _ hqP hqnd hqmin hq2P hqlt hq2nd hq2min
    hq3P hq2lt3 hq3lt hq3nd hq3min cpr_old csq_old cmul_old
  have hq5_lt : q ^ 5 < b - 1 := primorial_pow5_lt_base hb hq47 hqmin
  have hq_odd : Odd q := hqP.odd_of_ne_two (by omega)
  have hq2_odd : Odd q2 := hq2P.odd_of_ne_two (by omega)
  have hq3_odd : Odd q3 := hq3P.odd_of_ne_two (by omega)
  have hcb_q : Nat.Coprime (b - 1) q := (hqP.coprime_iff_not_dvd.mpr hqnd).symm
  have hcb_q2 : Nat.Coprime (b - 1) q2 := (hq2P.coprime_iff_not_dvd.mpr hq2nd).symm
  have hcb_q3 : Nat.Coprime (b - 1) q3 := (hq3P.coprime_iff_not_dvd.mpr hq3nd).symm
  by_cases wq3 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q ^ 3 - 1 ∧ Nat.Coprime q k ∧
      (R (q ^ 3 + 1) b - b ^ k).Prime
  · obtain ⟨k, hk, hkm, hck, hprime⟩ := wq3
    have hgt : q * q2 < q ^ 3 := by
      have : q ^ 3 = q * q ^ 2 := by ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left (hq2lt3.trans hq3lt) hqP.pos
    exact witness_of_odd_coprime hqP hq2P hq47 hqlt hq_odd.pow hgt
      (hcb_q.pow_right 3) (hck.pow_left 3) hk hkm hprime
  have cq3 : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 3 - 1 → Nat.Coprime q k →
      ¬ (R (q ^ 3 + 1) b - b ^ k).Prime :=
    fun k hk hkm hck hp ↦ wq3 ⟨k, hk, hkm, hck, hp⟩
  by_cases wq2q2 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q ^ 2 * q2 - 1 ∧ Nat.Coprime (q * q2) k ∧
      (R (q ^ 2 * q2 + 1) b - b ^ k).Prime
  · obtain ⟨k, hk, hkm, hck, hprime⟩ := wq2q2
    have hgt : q * q2 < q ^ 2 * q2 := by
      have : q ^ 2 * q2 = q * (q * q2) := by ring
      nlinarith [hqP.two_le, hq2P.two_le]
    have hck' : Nat.Coprime (q ^ 2 * q2) k := by
      have h1 : Nat.Coprime q k := hck.coprime_dvd_left (dvd_mul_right q q2)
      have h2 : Nat.Coprime q2 k := hck.coprime_dvd_left (dvd_mul_left q2 q)
      exact (h1.pow_left 2).mul_left h2
    exact witness_of_odd_coprime hqP hq2P hq47 hqlt (hq_odd.pow.mul hq2_odd) hgt
      ((hcb_q.pow_right 2).mul_right hcb_q2) hck' hk hkm hprime
  have cq2q2 : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q ^ 2 * q2 + 1) b - b ^ k).Prime :=
    fun k hk hkm hck hp ↦ wq2q2 ⟨k, hk, hkm, hck, hp⟩
  by_cases hcmp : q * q3 < q2 ^ 2
  · by_cases wpr : ∃ p : ℕ, p.Prime ∧ q ≤ p ∧ p < q ^ 2 * q3 ∧ ¬ p ∣ b - 1 ∧
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ (R (p + 1) b - b ^ k).Prime
    · obtain ⟨p, hpP, hqp, _, hpnd, k, hk, hkp, hprime⟩ := wpr
      have hgt : q * q2 < p := by
        by_contra! hle
        have hne : p ≠ q * q2 := fun heq ↦
          (Nat.not_prime_of_dvd_of_lt (dvd_mul_right q q2) hqP.two_le
            (by nlinarith [hqP.two_le, hq2P.two_le])) (heq ▸ hpP)
        exact cpr_old p hpP hqp (by omega) hpnd k hk hkp hprime
      have hck : Nat.Coprime p k := hpP.coprime_iff_not_dvd.mpr fun hpk ↦ by
        have hle := Nat.le_of_dvd (by omega) hpk
        omega
      exact witness_of_odd_coprime hqP hq2P hq47 hqlt (hpP.odd_of_ne_two (by omega)) hgt
        (hpP.coprime_iff_not_dvd.mpr hpnd).symm hck hk hkp hprime
    have cpr : ∀ p : ℕ, p.Prime → q ≤ p → p < q ^ 2 * q3 → ¬ p ∣ b - 1 →
        ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime :=
      fun p hpP hqp hplt hpnd k hk hkp hprime ↦
        wpr ⟨p, hpP, hqp, hplt, hpnd, k, hk, hkp, hprime⟩
    by_cases wsemi : ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ q ≤ p1 ∧ p1 ≤ p2 ∧
        p1 * p2 < q ^ 2 * q3 ∧ ¬ p1 ∣ b - 1 ∧ ¬ p2 ∣ b - 1 ∧
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ p1 * p2 - 1 ∧ Nat.Coprime (p1 * p2) k ∧
          (R (p1 * p2 + 1) b - b ^ k).Prime
    · obtain ⟨p1, p2, hp1P, hp2P, hqp1, hp12, _, hp1nd, hp2nd, k, hk, hkm, hck, hprime⟩ := wsemi
      have hgt := semiprime_gt_q_q2_of_not_prev hqP hq2P hqlt hq2min hp1P hp2P hqp1 hp12
        hp1nd hp2nd hk hkm hck csq_old cmul_old hprime
      have hodd : Odd (p1 * p2) :=
        (hp1P.odd_of_ne_two (by omega)).mul (hp2P.odd_of_ne_two (by omega))
      have hcb : Nat.Coprime (b - 1) (p1 * p2) :=
        (hp1P.coprime_iff_not_dvd.mpr hp1nd).symm.mul_right
          (hp2P.coprime_iff_not_dvd.mpr hp2nd).symm
      exact witness_of_odd_coprime hqP hq2P hq47 hqlt hodd hgt hcb hck hk hkm hprime
    have csemi : ∀ p1 p2 : ℕ, p1.Prime → p2.Prime → q ≤ p1 → p1 ≤ p2 →
        p1 * p2 < q ^ 2 * q3 → ¬ p1 ∣ b - 1 → ¬ p2 ∣ b - 1 →
        ∀ k : ℕ, 1 ≤ k → k ≤ p1 * p2 - 1 → Nat.Coprime (p1 * p2) k →
          ¬ (R (p1 * p2 + 1) b - b ^ k).Prime :=
      fun p1 p2 hp1P hp2P hqp1 hp12 hlt hp1nd hp2nd k hk hkm hck hprime ↦
        wsemi ⟨p1, p2, hp1P, hp2P, hqp1, hp12, hlt, hp1nd, hp2nd, k, hk, hkm, hck, hprime⟩
    by_cases wq2q3 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q ^ 2 * q3 - 1 ∧ Nat.Coprime (q * q3) k ∧
        (R (q ^ 2 * q3 + 1) b - b ^ k).Prime
    · obtain ⟨k, hk, hkm, hck, hprime⟩ := wq2q3
      have hgt : q * q2 < q ^ 2 * q3 := by
        have : q ^ 2 * q3 = q * (q * q3) := by ring
        nlinarith [hqP.two_le, hq2P.two_le, hq2lt3]
      have hck' : Nat.Coprime (q ^ 2 * q3) k := by
        have h1' : Nat.Coprime q k := hck.coprime_dvd_left (dvd_mul_right q q3)
        have h2' : Nat.Coprime q3 k := hck.coprime_dvd_left (dvd_mul_left q3 q)
        exact (h1'.pow_left 2).mul_left h2'
      exact witness_of_odd_coprime hqP hq2P hq47 hqlt (hq_odd.pow.mul hq3_odd) hgt
        ((hcb_q.pow_right 2).mul_right hcb_q3) hck' hk hkm hprime
    have cq2q3 : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 * q3 - 1 → Nat.Coprime (q * q3) k →
        ¬ (R (q ^ 2 * q3 + 1) b - b ^ k).Prime :=
      fun k hk hkm hck hp ↦ wq2q3 ⟨k, hk, hkm, hck, hp⟩
    obtain ⟨n, k, hn, hev, hcb, hck, hk, hkn, hprime⟩ :=
      h1 b q q2 q3 hb hq47 hq5_lt hqP hqnd hqmin hq2P hqlt hq2nd hq2min
        hq3P hq2lt3 hq3lt hq3nd hq3min hcmp cpr csemi cq3 cq2q2 cq2q3
    have hlo : q * q2 + 3 ≤ q ^ 2 * q3 + 3 := by
      have : q * q2 ≤ q ^ 2 * q3 := by nlinarith [hqP.two_le, hq2lt3]
      omega
    exact ⟨n, k, hlo.trans hn, hev, hcb, hck, hk, hkn, hprime⟩
  · have hcmp2 : q2 ^ 2 < q * q3 := by
      have hne : q * q3 ≠ q2 ^ 2 := q_mul_q3_ne_q2_sq hqP hq2P hqlt
      omega
    by_cases wpr : ∃ p : ℕ, p.Prime ∧ q ≤ p ∧ p < q * q2 ^ 2 ∧ ¬ p ∣ b - 1 ∧
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ (R (p + 1) b - b ^ k).Prime
    · obtain ⟨p, hpP, hqp, _, hpnd, k, hk, hkp, hprime⟩ := wpr
      have hgt : q * q2 < p := by
        by_contra! hle
        have hne : p ≠ q * q2 := fun heq ↦
          (Nat.not_prime_of_dvd_of_lt (dvd_mul_right q q2) hqP.two_le
            (by nlinarith [hqP.two_le, hq2P.two_le])) (heq ▸ hpP)
        exact cpr_old p hpP hqp (by omega) hpnd k hk hkp hprime
      have hck : Nat.Coprime p k := hpP.coprime_iff_not_dvd.mpr fun hpk ↦ by
        have hle := Nat.le_of_dvd (by omega) hpk
        omega
      exact witness_of_odd_coprime hqP hq2P hq47 hqlt (hpP.odd_of_ne_two (by omega)) hgt
        (hpP.coprime_iff_not_dvd.mpr hpnd).symm hck hk hkp hprime
    have cpr : ∀ p : ℕ, p.Prime → q ≤ p → p < q * q2 ^ 2 → ¬ p ∣ b - 1 →
        ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime :=
      fun p hpP hqp hplt hpnd k hk hkp hprime ↦
        wpr ⟨p, hpP, hqp, hplt, hpnd, k, hk, hkp, hprime⟩
    by_cases wsemi : ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ q ≤ p1 ∧ p1 ≤ p2 ∧
        p1 * p2 < q * q2 ^ 2 ∧ ¬ p1 ∣ b - 1 ∧ ¬ p2 ∣ b - 1 ∧
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ p1 * p2 - 1 ∧ Nat.Coprime (p1 * p2) k ∧
          (R (p1 * p2 + 1) b - b ^ k).Prime
    · obtain ⟨p1, p2, hp1P, hp2P, hqp1, hp12, _, hp1nd, hp2nd, k, hk, hkm, hck, hprime⟩ := wsemi
      have hgt := semiprime_gt_q_q2_of_not_prev hqP hq2P hqlt hq2min hp1P hp2P hqp1 hp12
        hp1nd hp2nd hk hkm hck csq_old cmul_old hprime
      have hodd : Odd (p1 * p2) :=
        (hp1P.odd_of_ne_two (by omega)).mul (hp2P.odd_of_ne_two (by omega))
      have hcb : Nat.Coprime (b - 1) (p1 * p2) :=
        (hp1P.coprime_iff_not_dvd.mpr hp1nd).symm.mul_right
          (hp2P.coprime_iff_not_dvd.mpr hp2nd).symm
      exact witness_of_odd_coprime hqP hq2P hq47 hqlt hodd hgt hcb hck hk hkm hprime
    have csemi : ∀ p1 p2 : ℕ, p1.Prime → p2.Prime → q ≤ p1 → p1 ≤ p2 →
        p1 * p2 < q * q2 ^ 2 → ¬ p1 ∣ b - 1 → ¬ p2 ∣ b - 1 →
        ∀ k : ℕ, 1 ≤ k → k ≤ p1 * p2 - 1 → Nat.Coprime (p1 * p2) k →
          ¬ (R (p1 * p2 + 1) b - b ^ k).Prime :=
      fun p1 p2 hp1P hp2P hqp1 hp12 hlt hp1nd hp2nd k hk hkm hck hprime ↦
        wsemi ⟨p1, p2, hp1P, hp2P, hqp1, hp12, hlt, hp1nd, hp2nd, k, hk, hkm, hck, hprime⟩
    by_cases wqq22 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q * q2 ^ 2 - 1 ∧ Nat.Coprime (q * q2) k ∧
        (R (q * q2 ^ 2 + 1) b - b ^ k).Prime
    · obtain ⟨k, hk, hkm, hck, hprime⟩ := wqq22
      have hgt : q * q2 < q * q2 ^ 2 := by
        have : q * q2 ^ 2 = (q * q2) * q2 := by ring
        nlinarith [hqP.two_le, hq2P.two_le]
      have hck' : Nat.Coprime (q * q2 ^ 2) k := by
        have h1' : Nat.Coprime q k := hck.coprime_dvd_left (dvd_mul_right q q2)
        have h2' : Nat.Coprime q2 k := hck.coprime_dvd_left (dvd_mul_left q2 q)
        exact h1'.mul_left (h2'.pow_left 2)
      exact witness_of_odd_coprime hqP hq2P hq47 hqlt (hq_odd.mul hq2_odd.pow) hgt
        (hcb_q.mul_right (hcb_q2.pow_right 2)) hck' hk hkm hprime
    have cqq22 : ∀ k : ℕ, 1 ≤ k → k ≤ q * q2 ^ 2 - 1 → Nat.Coprime (q * q2) k →
        ¬ (R (q * q2 ^ 2 + 1) b - b ^ k).Prime :=
      fun k hk hkm hck hp ↦ wqq22 ⟨k, hk, hkm, hck, hp⟩
    obtain ⟨n, k, hn, hev, hcb, hck, hk, hkn, hprime⟩ :=
      h2 b q q2 q3 hb hq47 hq5_lt hqP hqnd hqmin hq2P hqlt hq2nd hq2min
        hq3P hq2lt3 hq3lt hq3nd hq3min hcmp2 cpr csemi cq3 cq2q2 cqq22
    have hlo : q * q2 + 3 ≤ q * q2 ^ 2 + 3 := by
      have : q * q2 ≤ q * q2 ^ 2 := by nlinarith [hqP.two_le, hq2P.two_le]
      omega
    exact ⟨n, k, hlo.trans hn, hev, hcb, hck, hk, hkn, hprime⟩

/-- Both leaves follow from the parent target, so the reduction is lossless. -/
theorem converse
    (h : OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1) :
    H1 ∧ H2 := by
  constructor
  · intro b q q2 q3 hb hq47 hq5 hqP hqnd hqmin hq2P hqlt hq2nd hq2min
      hq3P hq2lt3 hq3lt hq3nd hq3min hcmp cpr csemi cq3 cq2q2 cq2q3
    have hq3_lt : q ^ 3 < b - 1 := by
      have hle : q ^ 3 ≤ q ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hqq2_lt : q * q2 < q ^ 2 * q3 := by
      have : q ^ 2 * q3 = q * (q * q3) := by ring
      nlinarith [hqP.two_le, hq2lt3]
    have hqsq_lt : q * q < q ^ 2 * q3 := by nlinarith [hqP.two_le, hq2lt3]
    have cpr_old : ∀ p : ℕ, p.Prime → q ≤ p → p < q * q2 → ¬ p ∣ b - 1 →
        ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime :=
      fun p hpP hqp hplt hpnd k hk hkp ↦ cpr p hpP hqp (hplt.trans hqq2_lt) hpnd k hk hkp
    have csq_old : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 - 1 → Nat.Coprime q k →
        ¬ (R (q ^ 2 + 1) b - b ^ k).Prime := by
      intro k hk hkm hck
      have h := csemi q q hqP hqP (le_refl q) (le_refl q) hqsq_lt hqnd hqnd k hk
        (by rwa [sq] at hkm) (hck.mul_left hck)
      simpa only [← sq] using h
    have cmul_old : ∀ k : ℕ, 1 ≤ k → k ≤ q * q2 - 1 → Nat.Coprime (q * q2) k →
        ¬ (R (q * q2 + 1) b - b ^ k).Prime :=
      fun k hk hkm hck ↦ csemi q q2 hqP hq2P (le_refl q) hqlt.le hqq2_lt hqnd hq2nd k hk hkm hck
    obtain ⟨n, k, hn, hev, hcb, hck, hk, hkn, hprime⟩ :=
      h b q q2 q3 hb hq47 hq3_lt hqP hqnd hqmin hq2P hqlt hq2nd hq2min
        hq3P hq2lt3 hq3lt hq3nd hq3min cpr_old csq_old cmul_old
    refine ⟨n, k, ?_, hev, hcb, hck, hk, hkn, hprime⟩
    by_contra! hnsmall
    have hq2q3_odd : Odd (q ^ 2 * q3) :=
      ((hqP.odd_of_ne_two (by omega)).pow).mul (hq3P.odd_of_ne_two (by omega))
    have hnle : n ≤ q ^ 2 * q3 + 1 := by
      obtain ⟨u, rfl⟩ := hev
      obtain ⟨v, hv⟩ := hq2q3_odd
      omega
    have hmin_eq : min (q ^ 2 * q3) (q * q2 ^ 2) = q ^ 2 * q3 := by
      apply min_eq_left
      have : q ^ 2 * q3 < q * q2 ^ 2 := by
        have h1 : q ^ 2 * q3 = q * (q * q3) := by ring
        rw [h1]
        exact Nat.mul_lt_mul_of_pos_left hcmp hqP.pos
      omega
    let m := n - 1
    have hclass := coprime_classify_le_min_cubic hq47 hqmin hqlt hq2min hq2lt3 hq3lt hq3min
      (by omega : 2 ≤ m) (by rw [hmin_eq]; omega) hcb
    rw [hmin_eq] at hclass
    rcases hclass with hmP | ⟨p1, p2, hp1P, hp2P, hqp1, hp12, hp1nd, hp2nd, hm_eq⟩ |
      hm_q3 | hm_q2q2 | hm_q2q3
    · have hm_lt : m < q ^ 2 * q3 := by
        have hne : m ≠ q ^ 2 * q3 := fun heq ↦
          (Nat.not_prime_of_dvd_of_lt (dvd_mul_right (q ^ 2) q3) (by nlinarith [hqP.two_le])
            (by nlinarith [hqP.two_le, hq3P.two_le])) (heq ▸ hmP)
        omega
      have hmnd : ¬ m ∣ b - 1 := fun hmb ↦
        Nat.not_coprime_of_dvd_of_dvd hmP.one_lt hmb (dvd_refl m) hcb
      have hqm : q ≤ m := by
        by_contra! hlt
        exact hmnd (hqmin m hmP hlt)
      have hn_eq : n = m + 1 := by omega
      rw [hn_eq] at hprime
      exact cpr m hmP hqm hm_lt hmnd k hk (by omega) hprime
    · have hne : p1 * p2 ≠ q ^ 2 * q3 := semiprime_ne_q2_q3 hqP hq3P hp1P hp2P
      have hlt : p1 * p2 < q ^ 2 * q3 := by omega
      have hn_eq : n = p1 * p2 + 1 := by omega
      have hck' : Nat.Coprime (p1 * p2) k := by simpa only [m, hm_eq] using hck
      rw [hn_eq] at hprime
      exact csemi p1 p2 hp1P hp2P hqp1 hp12 hlt hp1nd hp2nd k hk (by omega) hck' hprime
    · have hn_eq : n = q ^ 3 + 1 := by omega
      have hck_q : Nat.Coprime q k := by
        have hck' : Nat.Coprime (q ^ 3) k := by simpa only [m, hm_q3] using hck
        exact hck'.coprime_dvd_left (dvd_pow_self q (by norm_num : 3 ≠ 0))
      rw [hn_eq] at hprime
      exact cq3 k hk (by omega) hck_q hprime
    · have hn_eq : n = q ^ 2 * q2 + 1 := by omega
      have hck_mul : Nat.Coprime (q * q2) k := by
        have hck' : Nat.Coprime (q ^ 2 * q2) k := by simpa only [m, hm_q2q2] using hck
        exact hck'.coprime_dvd_left ⟨q, by ring⟩
      rw [hn_eq] at hprime
      exact cq2q2 k hk (by omega) hck_mul hprime
    · have hn_eq : n = q ^ 2 * q3 + 1 := by omega
      have hck_mul : Nat.Coprime (q * q3) k := by
        have hck' : Nat.Coprime (q ^ 2 * q3) k := by simpa only [m, hm_q2q3] using hck
        exact hck'.coprime_dvd_left ⟨q, by ring⟩
      rw [hn_eq] at hprime
      exact cq2q3 k hk (by omega) hck_mul hprime
  · intro b q q2 q3 hb hq47 hq5 hqP hqnd hqmin hq2P hqlt hq2nd hq2min
      hq3P hq2lt3 hq3lt hq3nd hq3min hcmp cpr csemi cq3 cq2q2 cqq22
    have hq3_lt : q ^ 3 < b - 1 := by
      have hle : q ^ 3 ≤ q ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hqq2_lt : q * q2 < q * q2 ^ 2 := by
      have : q * q2 ^ 2 = (q * q2) * q2 := by ring
      nlinarith [hqP.two_le, hq2P.two_le]
    have hqsq_lt : q * q < q * q2 ^ 2 := by nlinarith [hqP.two_le, hq2P.two_le, hqlt]
    have cpr_old : ∀ p : ℕ, p.Prime → q ≤ p → p < q * q2 → ¬ p ∣ b - 1 →
        ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime :=
      fun p hpP hqp hplt hpnd k hk hkp ↦ cpr p hpP hqp (hplt.trans hqq2_lt) hpnd k hk hkp
    have csq_old : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 - 1 → Nat.Coprime q k →
        ¬ (R (q ^ 2 + 1) b - b ^ k).Prime := by
      intro k hk hkm hck
      have h := csemi q q hqP hqP (le_refl q) (le_refl q) hqsq_lt hqnd hqnd k hk
        (by rwa [sq] at hkm) (hck.mul_left hck)
      simpa only [← sq] using h
    have cmul_old : ∀ k : ℕ, 1 ≤ k → k ≤ q * q2 - 1 → Nat.Coprime (q * q2) k →
        ¬ (R (q * q2 + 1) b - b ^ k).Prime :=
      fun k hk hkm hck ↦ csemi q q2 hqP hq2P (le_refl q) hqlt.le hqq2_lt hqnd hq2nd k hk hkm hck
    obtain ⟨n, k, hn, hev, hcb, hck, hk, hkn, hprime⟩ :=
      h b q q2 q3 hb hq47 hq3_lt hqP hqnd hqmin hq2P hqlt hq2nd hq2min
        hq3P hq2lt3 hq3lt hq3nd hq3min cpr_old csq_old cmul_old
    refine ⟨n, k, ?_, hev, hcb, hck, hk, hkn, hprime⟩
    by_contra! hnsmall
    have hqq22_odd : Odd (q * q2 ^ 2) :=
      (hqP.odd_of_ne_two (by omega)).mul ((hq2P.odd_of_ne_two (by omega)).pow)
    have hnle : n ≤ q * q2 ^ 2 + 1 := by
      obtain ⟨u, rfl⟩ := hev
      obtain ⟨v, hv⟩ := hqq22_odd
      omega
    have hmin_eq : min (q ^ 2 * q3) (q * q2 ^ 2) = q * q2 ^ 2 := by
      apply min_eq_right
      have : q * q2 ^ 2 < q ^ 2 * q3 := by
        have h1 : q ^ 2 * q3 = q * (q * q3) := by ring
        rw [h1]
        exact Nat.mul_lt_mul_of_pos_left hcmp hqP.pos
      omega
    let m := n - 1
    have hclass := coprime_classify_le_min_cubic hq47 hqmin hqlt hq2min hq2lt3 hq3lt hq3min
      (by omega : 2 ≤ m) (by rw [hmin_eq]; omega) hcb
    rw [hmin_eq] at hclass
    rcases hclass with hmP | ⟨p1, p2, hp1P, hp2P, hqp1, hp12, hp1nd, hp2nd, hm_eq⟩ |
      hm_q3 | hm_q2q2 | hm_qq22
    · have hm_lt : m < q * q2 ^ 2 := by
        have hne : m ≠ q * q2 ^ 2 := fun heq ↦
          (Nat.not_prime_of_dvd_of_lt (dvd_mul_right q (q2 ^ 2)) hqP.two_le
            (by nlinarith [hqP.two_le, hq2P.two_le])) (heq ▸ hmP)
        omega
      have hmnd : ¬ m ∣ b - 1 := fun hmb ↦
        Nat.not_coprime_of_dvd_of_dvd hmP.one_lt hmb (dvd_refl m) hcb
      have hqm : q ≤ m := by
        by_contra! hlt
        exact hmnd (hqmin m hmP hlt)
      have hn_eq : n = m + 1 := by omega
      rw [hn_eq] at hprime
      exact cpr m hmP hqm hm_lt hmnd k hk (by omega) hprime
    · have hne : p1 * p2 ≠ q * q2 ^ 2 := semiprime_ne_q_q2sq hqP hq2P hp1P hp2P
      have hlt : p1 * p2 < q * q2 ^ 2 := by omega
      have hn_eq : n = p1 * p2 + 1 := by omega
      have hck' : Nat.Coprime (p1 * p2) k := by simpa only [m, hm_eq] using hck
      rw [hn_eq] at hprime
      exact csemi p1 p2 hp1P hp2P hqp1 hp12 hlt hp1nd hp2nd k hk (by omega) hck' hprime
    · have hn_eq : n = q ^ 3 + 1 := by omega
      have hck_q : Nat.Coprime q k := by
        have hck' : Nat.Coprime (q ^ 3) k := by simpa only [m, hm_q3] using hck
        exact hck'.coprime_dvd_left (dvd_pow_self q (by norm_num : 3 ≠ 0))
      rw [hn_eq] at hprime
      exact cq3 k hk (by omega) hck_q hprime
    · have hn_eq : n = q ^ 2 * q2 + 1 := by omega
      have hck_mul : Nat.Coprime (q * q2) k := by
        have hck' : Nat.Coprime (q ^ 2 * q2) k := by simpa only [m, hm_q2q2] using hck
        exact hck'.coprime_dvd_left ⟨q, by ring⟩
      rw [hn_eq] at hprime
      exact cq2q2 k hk (by omega) hck_mul hprime
    · have hn_eq : n = q * q2 ^ 2 + 1 := by omega
      have hck_mul : Nat.Coprime (q * q2) k := by
        have hck' : Nat.Coprime (q * q2 ^ 2) k := by simpa only [m, hm_qq22] using hck
        exact hck'.coprime_dvd_left ⟨q2, by ring⟩
      rw [hn_eq] at hprime
      exact cqq22 k hk (by omega) hck_mul hprime

end OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
