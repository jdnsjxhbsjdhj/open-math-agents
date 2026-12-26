import OMAReductions.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- of step mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @bigdegenenergy

/-!
Quartic length jump, eighth-power primorial-gap bound, exact repunit
divisibility characterization, and prime-length covering-system impossibility

The parent step asks, in the primorial-gap case where `47 <= q < q2 < q ^ 2`
are the only primes below `q ^ 2` not dividing `b - 1` and lengths `q ^ 2 + 1`,
`q * q2 + 1`, and all prime lengths below `min (q2 ^ 2) (q ^ 3)` fail to give
a near-repunit prime, for a prime `R n b - b ^ k` with even
`n >= min (q2 ^ 2) (q ^ 3) + 1`, `Nat.Coprime (b - 1) (n - 1)`, and
`Nat.Coprime (n - 1) k`.

We establish five structural theorems before splitting losslessly:

1. Eighth-power primorial-gap bound (`primorial_gap_pow8_lt_base`): using the
   primorial up to 43 together with five Bertrand intervals below `q ^ 2` (at
   most one of whose primes can equal `q2`), we prove `q ^ 8 < b - 1` (and
   hence `q2 ^ 4 < b - 1`) for every base in the step.
2. Exact repunit divisibility characterization (`repunit_dvd_near_repunit_iff`):
   for every `b >= 2`, `n >= 3`, `1 <= k <= n - 2`, and `d >= 1`,
   `R d b | R n b - b ^ k <-> d | n - 1 /\ d | k`.
3. Exact base-minus-one congruence and gcd (`near_repunit_modEq_pred` and
   `gcd_near_repunit_base_sub_one`): `R n b - b ^ k = n - 1 (mod b - 1)` and
   `gcd (b - 1) (R n b - b ^ k) = gcd (b - 1) (n - 1)`.
4. Prime-length covering-system impossibility
   (`no_finite_covering_system_prime_length`): applying Dirichlet theorem on
   primes in arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq`),
   for every odd `b >= 2`, `N`, and `M`, there is a prime `p >= N` not dividing
   `b - 1` such that no prime `r <= M` divides `R (p + 1) b - b ^ k` for any
   `1 <= k <= p - 1`.
5. Exact quartic coprime classification (`coprime_classify_le_q4`): under the
   primorial-gap hypothesis, every `m` coprime to `b - 1` in `[2, q ^ 4]` is
   prime, a semiprime `p1 * p2`, one of the four `{q, q2}`-cubes `q ^ 3`,
   `q ^ 2 * q2`, `q * q2 ^ 2`, `q2 ^ 3`, or `q ^ 4`.

Testing all prime and semiprime lengths below `q ^ 4`, the quartic length
`q ^ 4 + 1`, and the applicable `{q, q2}`-cube lengths below `q ^ 4`, then
splitting on the exact trichotomy `q2 ^ 3 < q ^ 4`,
`q ^ 4 < q2 ^ 3 /\ q2 ^ 2 < q ^ 3`, and `q ^ 3 < q2 ^ 2`, yields three
lossless leaves `H1`, `H2`, and `H3`, all forcing witness length `>= q ^ 4 + 3`.
The converse theorem proves that all three leaves follow from the parent step.
-/

open Finset
open OMA.S_mo_516812
open OMA.NearRepunit
open OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- Small-gap branch (`q2 ^ 3 < q ^ 4`): all four `{q, q2}`-cubes lie below
`q ^ 4`. Every prime and semiprime length below `q ^ 4`, all four cube lengths,
and `q ^ 4 + 1` fail to produce a near-repunit prime, forcing `q ^ 4 + 3 <= n`. -/
def H1 : Prop := ∀ b q q2 : ℕ, 19 ≤ b → 47 ≤ q → q ^ 8 < b - 1 →
    q.Prime → ¬ q ∣ b - 1 → (∀ p : ℕ, p.Prime → p < q → p ∣ b - 1) →
    q2.Prime → q < q2 → ¬ q2 ∣ b - 1 →
    (∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1) →
    q2 < q ^ 2 →
    (∀ p : ℕ, p.Prime → q2 < p → p < q ^ 2 → p ∣ b - 1) →
    q2 ^ 3 < q ^ 4 →
    (∀ p : ℕ, p.Prime → q ≤ p → p < q ^ 4 → ¬ p ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime) →
    (∀ p1 p2 : ℕ, p1.Prime → p2.Prime → q ≤ p1 → p1 ≤ p2 →
      p1 * p2 < q ^ 4 → ¬ p1 ∣ b - 1 → ¬ p2 ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p1 * p2 - 1 → Nat.Coprime (p1 * p2) k →
        ¬ (R (p1 * p2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 3 - 1 → Nat.Coprime q k → ¬ (R (q ^ 3 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q ^ 2 * q2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q * q2 ^ 2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q * q2 ^ 2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q2 ^ 3 - 1 → Nat.Coprime q2 k → ¬ (R (q2 ^ 3 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 4 - 1 → Nat.Coprime q k → ¬ (R (q ^ 4 + 1) b - b ^ k).Prime) →
    ∃ n k : ℕ, q ^ 4 + 3 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime

/-- Medium-gap branch (`q ^ 4 < q2 ^ 3` and `q2 ^ 2 < q ^ 3`): exactly three
`{q, q2}`-cubes (`q ^ 3`, `q ^ 2 * q2`, `q * q2 ^ 2`) lie below `q ^ 4`.
Every prime and semiprime length below `q ^ 4`, those three cube lengths, and
`q ^ 4 + 1` fail to produce a near-repunit prime, forcing `q ^ 4 + 3 <= n`. -/
def H2 : Prop := ∀ b q q2 : ℕ, 19 ≤ b → 47 ≤ q → q ^ 8 < b - 1 →
    q.Prime → ¬ q ∣ b - 1 → (∀ p : ℕ, p.Prime → p < q → p ∣ b - 1) →
    q2.Prime → q < q2 → ¬ q2 ∣ b - 1 →
    (∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1) →
    q2 < q ^ 2 →
    (∀ p : ℕ, p.Prime → q2 < p → p < q ^ 2 → p ∣ b - 1) →
    q ^ 4 < q2 ^ 3 → q2 ^ 2 < q ^ 3 →
    (∀ p : ℕ, p.Prime → q ≤ p → p < q ^ 4 → ¬ p ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime) →
    (∀ p1 p2 : ℕ, p1.Prime → p2.Prime → q ≤ p1 → p1 ≤ p2 →
      p1 * p2 < q ^ 4 → ¬ p1 ∣ b - 1 → ¬ p2 ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p1 * p2 - 1 → Nat.Coprime (p1 * p2) k →
        ¬ (R (p1 * p2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 3 - 1 → Nat.Coprime q k → ¬ (R (q ^ 3 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q ^ 2 * q2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q * q2 ^ 2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q * q2 ^ 2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 4 - 1 → Nat.Coprime q k → ¬ (R (q ^ 4 + 1) b - b ^ k).Prime) →
    ∃ n k : ℕ, q ^ 4 + 3 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime

/-- Large-gap branch (`q ^ 3 < q2 ^ 2`): only `q ^ 3` and `q ^ 2 * q2` lie
below `q ^ 4`. Every prime and semiprime length below `q ^ 4`, those two cube
lengths, and `q ^ 4 + 1` fail to produce a near-repunit prime, forcing
`q ^ 4 + 3 <= n`. -/
def H3 : Prop := ∀ b q q2 : ℕ, 19 ≤ b → 47 ≤ q → q ^ 8 < b - 1 →
    q.Prime → ¬ q ∣ b - 1 → (∀ p : ℕ, p.Prime → p < q → p ∣ b - 1) →
    q2.Prime → q < q2 → ¬ q2 ∣ b - 1 →
    (∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1) →
    q2 < q ^ 2 →
    (∀ p : ℕ, p.Prime → q2 < p → p < q ^ 2 → p ∣ b - 1) →
    q ^ 3 < q2 ^ 2 →
    (∀ p : ℕ, p.Prime → q ≤ p → p < q ^ 4 → ¬ p ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime) →
    (∀ p1 p2 : ℕ, p1.Prime → p2.Prime → q ≤ p1 → p1 ≤ p2 →
      p1 * p2 < q ^ 4 → ¬ p1 ∣ b - 1 → ¬ p2 ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p1 * p2 - 1 → Nat.Coprime (p1 * p2) k →
        ¬ (R (p1 * p2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 3 - 1 → Nat.Coprime q k → ¬ (R (q ^ 3 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q ^ 2 * q2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 4 - 1 → Nat.Coprime q k → ¬ (R (q ^ 4 + 1) b - b ^ k).Prime) →
    ∃ n k : ℕ, q ^ 4 + 3 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime

lemma primorial_13_dvd_local {m q : ℕ} (hq47 : 47 ≤ q)
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ m) : 30030 ∣ m := by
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
  simpa only [show 2 * 3 * 5 * 7 * 11 * 13 = 30030 by norm_num] using h13

private lemma primorial_43_dvd_local {m q : ℕ} (hq47 : 47 ≤ q)
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ m) : 13082761331670030 ∣ m := by
  have h13 : 30030 ∣ m := primorial_13_dvd_local hq47 hqmin
  have h17 : 30030 * 17 ∣ m :=
    mul_prime_dvd (by norm_num) h13 (hqmin 17 (by norm_num) (by omega)) (by norm_num)
  have h19 : 30030 * 17 * 19 ∣ m :=
    mul_prime_dvd (by norm_num) h17 (hqmin 19 (by norm_num) (by omega)) (by norm_num)
  have h23 : 30030 * 17 * 19 * 23 ∣ m :=
    mul_prime_dvd (by norm_num) h19 (hqmin 23 (by norm_num) (by omega)) (by norm_num)
  have h29 : 30030 * 17 * 19 * 23 * 29 ∣ m :=
    mul_prime_dvd (by norm_num) h23 (hqmin 29 (by norm_num) (by omega)) (by norm_num)
  have h31 : 30030 * 17 * 19 * 23 * 29 * 31 ∣ m :=
    mul_prime_dvd (by norm_num) h29 (hqmin 31 (by norm_num) (by omega)) (by norm_num)
  have h37 : 30030 * 17 * 19 * 23 * 29 * 31 * 37 ∣ m :=
    mul_prime_dvd (by norm_num) h31 (hqmin 37 (by norm_num) (by omega)) (by norm_num)
  have h41 : 30030 * 17 * 19 * 23 * 29 * 31 * 37 * 41 ∣ m :=
    mul_prime_dvd (by norm_num) h37 (hqmin 41 (by norm_num) (by omega)) (by norm_num)
  have h43 : 30030 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 ∣ m :=
    mul_prime_dvd (by norm_num) h41 (hqmin 43 (by norm_num) (by omega)) (by norm_num)
  simpa only [show 30030 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 = 13082761331670030 by norm_num]
    using h43

private lemma coprime_30030_of_prime_gt_13_local {p : ℕ} (hp : p.Prime) (hgt : 13 < p) :
    Nat.Coprime 30030 p := by
  have c2 : Nat.Coprime 2 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c3 : Nat.Coprime 3 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c5 : Nat.Coprime 5 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c7 : Nat.Coprime 7 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c11 : Nat.Coprime 11 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c13 : Nat.Coprime 13 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have h := ((((c2.mul_left c3).mul_left c5).mul_left c7).mul_left c11).mul_left c13
  simpa only [show 2 * 3 * 5 * 7 * 11 * 13 = 30030 by norm_num] using h

private lemma four_primes_pow8_bound {m q a c d e : ℕ} (hm : 0 < m)
    (h30 : 30030 ∣ m)
    (haP : a.Prime) (hcP : c.Prime) (hdP : d.Prime) (heP : e.Prime)
    (ha13 : 13 < a) (hac : a < c) (hcd : c < d) (hde : d < e)
    (had : a ∣ m) (hcd' : c ∣ m) (hdd : d ∣ m) (hed : e ∣ m)
    (hqa : q ^ 2 ≤ 33 * a) (hqc : q ^ 2 ≤ 17 * c)
    (hqd : q ^ 2 ≤ 9 * d) (hqe : q ^ 2 ≤ 5 * e) :
    q ^ 8 < m := by
  have hca : Nat.Coprime 30030 a := coprime_30030_of_prime_gt_13_local haP ha13
  have hd1 : 30030 * a ∣ m := hca.mul_dvd_of_dvd_of_dvd h30 had
  have hcc : Nat.Coprime (30030 * a) c :=
    (coprime_30030_of_prime_gt_13_local hcP (by omega)).mul_left
      ((Nat.coprime_primes haP hcP).mpr (by omega))
  have hd2 : 30030 * a * c ∣ m := hcc.mul_dvd_of_dvd_of_dvd hd1 hcd'
  have hcd_cop : Nat.Coprime (30030 * a * c) d :=
    ((coprime_30030_of_prime_gt_13_local hdP (by omega)).mul_left
      ((Nat.coprime_primes haP hdP).mpr (by omega))).mul_left
      ((Nat.coprime_primes hcP hdP).mpr (by omega))
  have hd3 : 30030 * a * c * d ∣ m := hcd_cop.mul_dvd_of_dvd_of_dvd hd2 hdd
  have hce : Nat.Coprime (30030 * a * c * d) e :=
    (((coprime_30030_of_prime_gt_13_local heP (by omega)).mul_left
      ((Nat.coprime_primes haP heP).mpr (by omega))).mul_left
      ((Nat.coprime_primes hcP heP).mpr (by omega))).mul_left
      ((Nat.coprime_primes hdP heP).mpr (by omega))
  have hd4 : 30030 * a * c * d * e ∣ m := hce.mul_dvd_of_dvd_of_dvd hd3 hed
  have hprod_le : 30030 * a * c * d * e ≤ m := Nat.le_of_dvd hm hd4
  have hpow : q ^ 8 ≤ (33 * a) * (17 * c) * (9 * d) * (5 * e) := by
    calc q ^ 8 = q ^ 2 * q ^ 2 * q ^ 2 * q ^ 2 := by ring
      _ ≤ (33 * a) * (17 * c) * (9 * d) * (5 * e) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hqa hqc) hqd) hqe
  have hpos : 0 < a * c * d * e :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos haP.pos hcP.pos) hdP.pos) heP.pos
  have hconst : (33 * a) * (17 * c) * (9 * d) * (5 * e) = 25245 * (a * c * d * e) := by ring
  have hprim : 30030 * a * c * d * e = 30030 * (a * c * d * e) := by ring
  omega

/-- Eighth-power primorial-gap bound: whenever `47 <= q`, `q < q2`, and every
prime below `q ^ 2` other than `q` and `q2` divides `b - 1`, we have
`q ^ 8 < b - 1` (and consequently `q2 ^ 4 < b - 1`). -/
theorem primorial_gap_pow8_lt_base {b q q2 : ℕ} (hb : 19 ≤ b) (hq47 : 47 ≤ q)
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ b - 1)
    (hq2min : ∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1)
    (hgap : ∀ p : ℕ, p.Prime → q2 < p → p < q ^ 2 → p ∣ b - 1) :
    q ^ 8 < b - 1 := by
  by_cases hsmall : q ≤ 100
  · have hdvd : 13082761331670030 ∣ b - 1 := primorial_43_dvd_local hq47 hqmin
    have hle : 13082761331670030 ≤ b - 1 := Nat.le_of_dvd (by omega) hdvd
    have hq8 : q ^ 8 ≤ 100 ^ 8 := Nat.pow_le_pow_left hsmall 8
    omega
  · have hqbig : 100 < q := by omega
    have h30 : 30030 ∣ b - 1 := primorial_13_dvd_local hq47 hqmin
    have hq2_ge : 101 * q ≤ q ^ 2 := by rw [sq]; nlinarith
    obtain ⟨p1, hp1P, hm1lt, hp1le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul ((q ^ 2 - 1) / 2) (by omega)
    have hp1lt : p1 < q ^ 2 := by omega
    have h1 : q ^ 2 ≤ 2 * p1 := by omega
    have hp1_ge : 50 * q ≤ p1 := by omega
    obtain ⟨p2, hp2P, hm2lt, hp2le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul ((p1 - 1) / 2) (by omega)
    have hp2lt : p2 < p1 := by omega
    have h2 : q ^ 2 ≤ 5 * p2 := by omega
    have hp2_ge : 24 * q ≤ p2 := by omega
    obtain ⟨p3, hp3P, hm3lt, hp3le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul ((p2 - 1) / 2) (by omega)
    have hp3lt : p3 < p2 := by omega
    have h3 : q ^ 2 ≤ 9 * p3 := by omega
    have hp3_ge : 11 * q ≤ p3 := by omega
    obtain ⟨p4, hp4P, hm4lt, hp4le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul ((p3 - 1) / 2) (by omega)
    have hp4lt : p4 < p3 := by omega
    have h4 : q ^ 2 ≤ 17 * p4 := by omega
    have hp4_ge : 5 * q ≤ p4 := by omega
    obtain ⟨p5, hp5P, hm5lt, hp5le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul ((p4 - 1) / 2) (by omega)
    have hp5lt : p5 < p4 := by omega
    have h5 : q ^ 2 ≤ 33 * p5 := by omega
    have hqp5 : q < p5 := by omega
    clear hm1lt hp1le hm2lt hp2le hm3lt hp3le hm4lt hp4le hm5lt hp5le hp1_ge hp2_ge hp3_ge hp4_ge
    have hdiv_of_ne : ∀ p : ℕ, p.Prime → q < p → p < q ^ 2 → p ≠ q2 → p ∣ b - 1 := by
      intro p hpP hqp hplt hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hq2min p hpP hqp hlt
      · exact hgap p hpP hgt hplt
    by_cases e1 : p1 = q2
    · exact four_primes_pow8_bound (by omega) h30 hp5P hp4P hp3P hp2P (by omega) hp5lt hp4lt hp3lt
        (hdiv_of_ne p5 hp5P (by omega) (by omega) (by omega))
        (hdiv_of_ne p4 hp4P (by omega) (by omega) (by omega))
        (hdiv_of_ne p3 hp3P (by omega) (by omega) (by omega))
        (hdiv_of_ne p2 hp2P (by omega) (by omega) (by omega))
        h5 h4 h3 h2
    · by_cases e2 : p2 = q2
      · exact four_primes_pow8_bound (by omega) h30 hp5P hp4P hp3P hp1P (by omega) hp5lt hp4lt
          (hp3lt.trans hp2lt)
          (hdiv_of_ne p5 hp5P (by omega) (by omega) (by omega))
          (hdiv_of_ne p4 hp4P (by omega) (by omega) (by omega))
          (hdiv_of_ne p3 hp3P (by omega) (by omega) (by omega))
          (hdiv_of_ne p1 hp1P (by omega) (by omega) e1)
          h5 h4 h3 (by omega)
      · by_cases e3 : p3 = q2
        · exact four_primes_pow8_bound (by omega) h30 hp5P hp4P hp2P hp1P (by omega) hp5lt
            (hp4lt.trans hp3lt) hp2lt
            (hdiv_of_ne p5 hp5P (by omega) (by omega) (by omega))
            (hdiv_of_ne p4 hp4P (by omega) (by omega) (by omega))
            (hdiv_of_ne p2 hp2P (by omega) (by omega) e2)
            (hdiv_of_ne p1 hp1P (by omega) (by omega) e1)
            h5 h4 (by omega) (by omega)
        · by_cases e4 : p4 = q2
          · exact four_primes_pow8_bound (by omega) h30 hp5P hp3P hp2P hp1P (by omega)
              (hp5lt.trans hp4lt) hp3lt hp2lt
              (hdiv_of_ne p5 hp5P (by omega) (by omega) (by omega))
              (hdiv_of_ne p3 hp3P (by omega) (by omega) e3)
              (hdiv_of_ne p2 hp2P (by omega) (by omega) e2)
              (hdiv_of_ne p1 hp1P (by omega) (by omega) e1)
              h5 (by omega) (by omega) (by omega)
          · exact four_primes_pow8_bound (by omega) h30 hp4P hp3P hp2P hp1P (by omega)
              hp4lt hp3lt hp2lt
              (hdiv_of_ne p4 hp4P (by omega) (by omega) e4)
              (hdiv_of_ne p3 hp3P (by omega) (by omega) e3)
              (hdiv_of_ne p2 hp2P (by omega) (by omega) e2)
              (hdiv_of_ne p1 hp1P (by omega) (by omega) e1)
              (by omega) (by omega) (by omega) (by omega)

private lemma repunit_add_local (m r b : ℕ) : R (m + r) b = R m b + b ^ m * R r b := by
  unfold R
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]

private lemma int_eq_zero_of_dvd_of_abs_lt_local {D z : ℤ} (hD : 0 < D) (hd : D ∣ z)
    (hlo : -D < z) (hhi : z < D) : z = 0 := by
  obtain ⟨c, rfl⟩ := hd
  have hc0 : c = 0 := by nlinarith
  simp [hc0]

private lemma repunit_eq_pow_iff {b r j : ℕ} (hb : 2 ≤ b) :
    R r b = b ^ j ↔ r = 1 ∧ j = 0 := by
  constructor
  · intro heq
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp [R] at heq
      have hpos : 0 < b ^ j := pow_pos (by omega) j
      omega
    · by_cases hr1 : r = 1
      · subst hr1
        simp only [R, Finset.sum_range_one, pow_zero] at heq
        refine ⟨rfl, ?_⟩
        by_contra hj
        have h2 : 2 ≤ b ^ j := by
          calc 2 ≤ b := hb
            _ = b ^ 1 := (pow_one b).symm
            _ ≤ b ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have hr2 : 2 ≤ r := by omega
        have hsucc : R r b = 1 + b * R (r - 1) b := by
          have h := repunit_succ (r - 1) b
          rwa [Nat.sub_add_cancel (by omega)] at h
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · have hR1 : 1 ≤ R (r - 1) b := by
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
  · rintro ⟨rfl, rfl⟩
    simp [R]

/-- Exact characterization of repunit divisibility of near-repunits: for every
`b >= 2`, `n >= 3`, `1 <= k <= n - 2`, and `d >= 1`, `R d b` divides
`R n b - b ^ k` if and only if `d` divides both `n - 1` and `k`. -/
theorem repunit_dvd_near_repunit_iff {b n k d : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (hd : 1 ≤ d) :
    R d b ∣ R n b - b ^ k ↔ d ∣ n - 1 ∧ d ∣ k := by
  constructor
  · intro hdiv
    by_cases hd1 : d = 1
    · subst hd1
      exact ⟨one_dvd _, one_dvd _⟩
    have hd2 : 2 ≤ d := by omega
    let D : ℤ := (R d b : ℕ)
    have hRpos : 0 < R d b := by
      have := hb.trans (repunit_minimum hd2)
      omega
    have hDpos : 0 < D := by dsimp only [D]; exact_mod_cast hRpos
    have hbd_mod : (b : ℤ) ^ d ≡ 1 [ZMOD D] := by
      rw [Int.modEq_iff_dvd]
      have hgeom := mul_repunit_add_one (by omega : 1 ≤ b) d
      refine ⟨-((b - 1 : ℕ) : ℤ), ?_⟩
      have hZ : ((b - 1 : ℕ) : ℤ) * (R d b : ℤ) + 1 = (b : ℤ) ^ d := by exact_mod_cast hgeom
      dsimp only [D]
      linarith
    have hbk_le : b ^ k ≤ R n b :=
      single_le_sum (fun i _ ↦ Nat.zero_le (b ^ i)) (mem_range.mpr (by omega))
    have hdivZ : D ∣ (R n b : ℤ) - (b ^ k : ℤ) := by
      have hcast : ((R n b - b ^ k : ℕ) : ℤ) = (R n b : ℤ) - (b ^ k : ℤ) := by
        rw [Nat.cast_sub hbk_le, Nat.cast_pow]
      rw [← hcast]
      exact Int.ofNat_dvd.mpr hdiv
    let qn := n / d
    let rn := n % d
    have hrn_lt : rn < d := Nat.mod_lt n (by omega)
    have hn_eq : d * qn + rn = n := Nat.div_add_mod n d
    have hRn_mod : (R n b : ℤ) ≡ (R rn b : ℤ) [ZMOD D] := by
      have hadd : R n b = R (d * qn) b + b ^ (d * qn) * R rn b := by
        rw [← hn_eq, repunit_add_local]
      rw [hadd]
      push_cast
      have h0 : ((R (d * qn) b : ℕ) : ℤ) ≡ 0 [ZMOD D] :=
        Int.modEq_zero_iff_dvd.mpr (Int.ofNat_dvd.mpr (repunit_dvd_of_dvd (dvd_mul_right d qn)))
      have h1 : (b : ℤ) ^ (d * qn) ≡ 1 [ZMOD D] := by
        rw [pow_mul]
        simpa only [one_pow] using hbd_mod.pow qn
      simpa only [zero_add, one_mul] using h0.add (h1.mul_right (R rn b : ℤ))
    let qk := k / d
    let rk := k % d
    have hrk_lt : rk < d := Nat.mod_lt k (by omega)
    have hk_eq : d * qk + rk = k := Nat.div_add_mod k d
    have hbk_mod : (b : ℤ) ^ k ≡ (b : ℤ) ^ rk [ZMOD D] := by
      rw [← hk_eq, pow_add, pow_mul]
      have h1 : ((b : ℤ) ^ d) ^ qk ≡ 1 [ZMOD D] := by
        simpa only [one_pow] using hbd_mod.pow qk
      simpa only [one_mul] using h1.mul_right ((b : ℤ) ^ rk)
    have hsub_dvd : D ∣ (R rn b : ℤ) - (b : ℤ) ^ rk := by
      have h0 : (R n b : ℤ) - (b : ℤ) ^ k ≡ 0 [ZMOD D] :=
        Int.modEq_zero_iff_dvd.mpr (by simpa using hdivZ)
      exact Int.modEq_zero_iff_dvd.mp ((hRn_mod.sub hbk_mod).symm.trans h0)
    have hRrn_lt : R rn b < R d b :=
      sum_lt_sum_of_subset (range_mono hrn_lt.le) (mem_range.mpr hrn_lt)
        (by simp) (pow_pos (by omega : 0 < b) rn) (fun _ _ _ ↦ Nat.zero_le _)
    have hbrk_lt : b ^ rk < R d b := by
      have hpow_le : b ^ rk ≤ b ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have htwo : b ^ 0 + b ^ (d - 1) ≤ R d b := by
        have hsub : ({0, d - 1} : Finset ℕ) ⊆ range d := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ b ^ i) hsub (fun _ _ _ ↦ Nat.zero_le _)
        rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ d - 1)] at hsum
        exact hsum
      simp only [pow_zero] at htwo
      omega
    have hlo : -D < (R rn b : ℤ) - (b : ℤ) ^ rk := by
      have h1 : (b : ℤ) ^ rk < D := by dsimp only [D]; exact_mod_cast hbrk_lt
      omega
    have hhi : (R rn b : ℤ) - (b : ℤ) ^ rk < D := by
      have h1 : (R rn b : ℤ) < D := by dsimp only [D]; exact_mod_cast hRrn_lt
      have h2 : (0 : ℤ) ≤ (b : ℤ) ^ rk := by positivity
      omega
    have hz := int_eq_zero_of_dvd_of_abs_lt_local hDpos hsub_dvd hlo hhi
    have heq : R rn b = b ^ rk := by exact_mod_cast sub_eq_zero.mp hz
    obtain ⟨hrn1, hrk0⟩ := (repunit_eq_pow_iff hb).mp heq
    exact ⟨⟨qn, by omega⟩, ⟨qk, by omega⟩⟩
  · rintro ⟨hdn, hdk⟩
    have hdiv_n : R d b ∣ R (n - 1) b := repunit_dvd_of_dvd hdn
    have hdiv_k : R d b ∣ R k b := repunit_dvd_of_dvd hdk
    have heq := near_repunit_add_eq (by omega : 1 ≤ b) (by omega : 1 ≤ n) (by omega : k < n)
    have h1 : R d b ∣ b * R (n - 1) b := dvd_mul_of_dvd_right hdiv_n b
    have h2 : R d b ∣ (b - 1) * R k b := dvd_mul_of_dvd_right hdiv_k (b - 1)
    rw [← heq] at h1
    exact (Nat.dvd_add_left h2).mp h1

/-- Exact congruence modulo `b - 1`: every internal near-repunit
`R n b - b ^ k` is congruent to `n - 1` modulo `b - 1`. -/
theorem near_repunit_modEq_pred {b n k : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n) (hkn : k ≤ n - 2) :
    R n b - b ^ k ≡ n - 1 [MOD b - 1] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hb1 : (b : ZMod (b - 1)) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (b - 1) (b - 1)).mpr (dvd_refl _)
    rw [Nat.cast_sub (by omega : 1 ≤ b)] at h
    simpa using sub_eq_zero.mp h
  rw [erased_digit (by omega : k < n)]
  simp only [Nat.cast_sum, Nat.cast_pow, hb1, one_pow, sum_const, nsmul_eq_mul, mul_one]
  rw [card_erase_of_mem (mem_range.mpr (by omega : k < n)), card_range]

/-- Exact gcd with `b - 1`: `gcd (b - 1) (R n b - b ^ k) = gcd (b - 1) (n - 1)`. -/
theorem gcd_near_repunit_base_sub_one {b n k : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n) (hkn : k ≤ n - 2) :
    (b - 1).gcd (R n b - b ^ k) = (b - 1).gcd (n - 1) := by
  have hmod := near_repunit_modEq_pred hb hn hkn
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    exact (hmod.dvd_iff (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    exact (hmod.dvd_iff (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _)

/-- Prime-length covering-system impossibility: for every odd base `b >= 2`,
threshold `N`, and prime bound `M`, Dirichlet theorem on primes in arithmetic
progressions produces a prime `p >= N` with `¬ p | b - 1` (so length `n = p + 1`
is even with `gcd (b - 1) (n - 1) = 1` and `gcd (n - 1) k = 1` for all
`1 <= k <= p - 1`) such that no prime `r <= M` divides `R (p + 1) b - b ^ k`. -/
theorem no_finite_covering_system_prime_length {b : ℕ} (hb : 2 ≤ b) (ho : Odd b) (N M : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ ¬ p ∣ b - 1 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ∀ r : ℕ, r.Prime → r ≤ M → ¬ r ∣ R (p + 1) b - b ^ k := by
  let S := (range (M + 1)).filter (fun r ↦ r.Prime ∧ ¬ r ∣ b)
  let P := ∏ r ∈ S, (r - 1)
  have hPpos : 0 < P := Finset.prod_pos fun r hr ↦ by
    have h2 := (Finset.mem_filter.mp hr).2.1.two_le
    omega
  have hbm1_ge2 : 2 ≤ b - 1 := by
    obtain ⟨m, rfl⟩ := ho
    omega
  let L := (b - 1) * P
  have hL_ge2 : 2 ≤ L := by
    have : b - 1 ≤ L := Nat.le_mul_of_pos_right (b - 1) hPpos
    omega
  have hcop : Nat.Coprime (L - 1) L := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    let d := (L - 1).gcd L
    have hd1 : d ∣ L - 1 := Nat.gcd_dvd_left ..
    have hd2 : d ∣ L := Nat.gcd_dvd_right ..
    have hadd : (L - 1) + 1 = L := Nat.sub_add_cancel (by omega)
    rw [← hadd] at hd2
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd1).mp hd2)
  obtain ⟨p, hp_gt, hpP, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N (max M L)) (by omega : L ≠ 0) hcop
  have hpN : N ≤ p := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hp_gt)
  have hpL : L < p := lt_of_le_of_lt ((le_max_right M L).trans (le_max_right N _)) hp_gt
  have hL_dvd : L ∣ p + 1 := by
    have h1 : p + 1 ≡ (L - 1) + 1 [MOD L] := hpmod.add_right 1
    rw [Nat.sub_add_cancel (by omega)] at h1
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1)
  have hbm1_dvd : b - 1 ∣ p + 1 := dvd_trans (dvd_mul_right (b - 1) P) hL_dvd
  have hpnd : ¬ p ∣ b - 1 := by
    intro hpb
    have hpp1 : p ∣ p + 1 := dvd_trans hpb hbm1_dvd
    exact hpP.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hpp1)
  refine ⟨p, hpN, hpP, hpnd, ?_⟩
  intro k hk hkp r hr hrM hdiv
  have hbk_le : b ^ k ≤ R (p + 1) b :=
    single_le_sum (fun i _ ↦ Nat.zero_le (b ^ i)) (mem_range.mpr (by omega))
  have hsub_add : R (p + 1) b - b ^ k + b ^ k = R (p + 1) b := Nat.sub_add_cancel hbk_le
  by_cases hrb : r ∣ b
  · have hrbk : r ∣ b ^ k := dvd_pow hrb (by omega)
    have hrR : r ∣ R (p + 1) b := hsub_add ▸ dvd_add hdiv hrbk
    rw [repunit_succ] at hrR
    exact hr.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left hrb _)).mp hrR)
  · by_cases hrbm1 : r ∣ b - 1
    · have hmod := near_repunit_modEq_pred hb (by omega : 3 ≤ p + 1) (by omega : k ≤ p + 1 - 2)
      have hrp : r ∣ p := by
        have h1 := (hmod.dvd_iff hrbm1).mp hdiv
        simpa using h1
      have hrp1 : r ∣ p + 1 := dvd_trans hrbm1 hbm1_dvd
      exact hr.not_dvd_one ((Nat.dvd_add_right hrp).mp hrp1)
    · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), hr, hrb⟩
      have hrm1_dvd_P : r - 1 ∣ P := Finset.dvd_prod_of_mem (fun x ↦ x - 1) hrS
      have hrm1_dvd_n : r - 1 ∣ p + 1 :=
        dvd_trans (dvd_mul_of_dvd_right hrm1_dvd_P (b - 1)) hL_dvd
      obtain ⟨t, ht⟩ := hrm1_dvd_n
      have hcr : b.Coprime r := (hr.coprime_iff_not_dvd.mpr hrb).symm
      have hflt : b ^ (r - 1) ≡ 1 [MOD r] := Nat.ModEq.pow_card_sub_one_eq_one hr hcr
      have hbn : b ^ (p + 1) ≡ 1 [MOD r] := by
        rw [ht, pow_mul]
        simpa only [one_pow] using hflt.pow t
      have hgeom : (b - 1) * R (p + 1) b + 1 = b ^ (p + 1) := mul_repunit_add_one (by omega) (p + 1)
      have hmod0 : (b - 1) * R (p + 1) b ≡ 0 [MOD r] := by
        apply Nat.ModEq.add_right_cancel' 1
        simpa only [hgeom, zero_add] using hbn
      have hmul_dvd : r ∣ (b - 1) * R (p + 1) b := Nat.dvd_of_mod_eq_zero hmod0
      have hrR : r ∣ R (p + 1) b := (hr.dvd_mul.mp hmul_dvd).resolve_left hrbm1
      rw [← hsub_add] at hrR
      have hrbk : r ∣ b ^ k := (Nat.dvd_add_right hdiv).mp hrR
      exact hrb (hr.dvd_of_dvd_pow hrbk)

private lemma minFac_ge_q_local {b q m : ℕ} (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ b - 1)
    (hm2 : 2 ≤ m) (hcb : Nat.Coprime (b - 1) m) : q ≤ m.minFac := by
  have hpP : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hpm : m.minFac ∣ m := Nat.minFac_dvd m
  have hpnd : ¬ m.minFac ∣ b - 1 := fun hpb ↦
    Nat.not_coprime_of_dvd_of_dvd hpP.one_lt hpb hpm hcb
  by_contra! hlt
  exact hpnd (hqmin m.minFac hpP hlt)

private lemma prime_eq_q_or_q2_or_gt_qsq {b q q2 p : ℕ}
    (hq47 : 47 ≤ q)
    (hqmin : ∀ r : ℕ, r.Prime → r < q → r ∣ b - 1)
    (hqlt : q < q2)
    (hq2min : ∀ r : ℕ, r.Prime → q < r → r < q2 → r ∣ b - 1)
    (hgap : ∀ r : ℕ, r.Prime → q2 < r → r < q ^ 2 → r ∣ b - 1)
    (hpP : p.Prime) (hpnd : ¬ p ∣ b - 1) :
    p = q ∨ p = q2 ∨ q ^ 2 < p := by
  by_cases h1 : p = q
  · exact Or.inl h1
  by_cases h2 : p = q2
  · exact Or.inr (Or.inl h2)
  right; right
  have hqp : q ≤ p := by
    by_contra! hlt
    exact hpnd (hqmin p hpP hlt)
  have hq2p : q2 ≤ p := by
    by_contra! hlt
    exact hpnd (hq2min p hpP (by omega) hlt)
  have hge : q ^ 2 ≤ p := by
    by_contra! hlt
    exact hpnd (hgap p hpP (by omega) hlt)
  have hne : p ≠ q ^ 2 := by
    intro heq
    have hnsq : ¬ (q ^ 2).Prime :=
      Nat.not_prime_of_dvd_of_lt (dvd_pow_self q (by norm_num : 2 ≠ 0)) (by omega)
        (by rw [sq]; nlinarith)
    exact hnsq (heq ▸ hpP)
  omega

/-- Exact quartic coprime classification under the primorial-gap hypothesis:
every integer `m` coprime to `b - 1` in `[2, q ^ 4]` is prime, a semiprime
`p1 * p2` with `q <= p1 <= p2` and neither dividing `b - 1`, one of the four
`{q, q2}`-cubes `q ^ 3`, `q ^ 2 * q2`, `q * q2 ^ 2`, `q2 ^ 3`, or `q ^ 4`. -/
theorem coprime_classify_le_q4 {b q q2 m : ℕ}
    (hq47 : 47 ≤ q)
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ b - 1)
    (hqlt : q < q2)
    (hq2min : ∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1)
    (hgap : ∀ p : ℕ, p.Prime → q2 < p → p < q ^ 2 → p ∣ b - 1)
    (hm2 : 2 ≤ m) (hm_hi : m ≤ q ^ 4)
    (hcb : Nat.Coprime (b - 1) m) :
    m.Prime ∨
      (∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ q ≤ p1 ∧ p1 ≤ p2 ∧
        ¬ p1 ∣ b - 1 ∧ ¬ p2 ∣ b - 1 ∧ m = p1 * p2) ∨
      m = q ^ 3 ∨ m = q ^ 2 * q2 ∨ m = q * q2 ^ 2 ∨ m = q2 ^ 3 ∨ m = q ^ 4 := by
  by_cases hmP : m.Prime
  · exact Or.inl hmP
  right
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
  by_cases hv1 : v = 1
  · subst hv1
    simp only [mul_one] at hv
    have hm_prod : m = p1 * p2 * p3 := by rw [ht, hu, hv]; ring
    have hp3_cases := prime_eq_q_or_q2_or_gt_qsq hq47 hqmin hqlt hq2min hgap hp3P hp3nd
    have hp3_le : p3 = q ∨ p3 = q2 := by
      rcases hp3_cases with h | h | hbig
      · exact Or.inl h
      · exact Or.inr h
      · have hgt : q ^ 4 < m := by
          rw [hm_prod]
          calc q ^ 4 = q * q * q ^ 2 := by ring
            _ < q * q * p3 := Nat.mul_lt_mul_of_pos_left hbig (by positivity)
            _ ≤ p1 * p2 * p3 :=
              Nat.mul_le_mul_right p3 (Nat.mul_le_mul hqp1 (hqp1.trans hp1_le_p2))
        omega
    have hp1_cases : p1 = q ∨ p1 = q2 := by
      rcases prime_eq_q_or_q2_or_gt_qsq hq47 hqmin hqlt hq2min hgap hp1P hp1nd with h | h | hbig
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hq2_le_p3 : q ^ 2 < p3 := hbig.trans_le (hp1_le_p2.trans hp2_le_p3)
        have hgt : q ^ 4 < m := by
          rw [hm_prod]
          calc q ^ 4 = q * q * q ^ 2 := by ring
            _ < q * q * p3 := Nat.mul_lt_mul_of_pos_left hq2_le_p3 (by positivity)
            _ ≤ p1 * p2 * p3 :=
              Nat.mul_le_mul_right p3 (Nat.mul_le_mul hqp1 (hqp1.trans hp1_le_p2))
        omega
    have hp2_cases : p2 = q ∨ p2 = q2 := by
      rcases prime_eq_q_or_q2_or_gt_qsq hq47 hqmin hqlt hq2min hgap hp2P hp2nd with h | h | hbig
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hq2_le_p3 : q ^ 2 < p3 := hbig.trans_le hp2_le_p3
        have hgt : q ^ 4 < m := by
          rw [hm_prod]
          calc q ^ 4 = q * q * q ^ 2 := by ring
            _ < q * q * p3 := Nat.mul_lt_mul_of_pos_left hq2_le_p3 (by positivity)
            _ ≤ p1 * p2 * p3 :=
              Nat.mul_le_mul_right p3 (Nat.mul_le_mul hqp1 (hqp1.trans hp1_le_p2))
        omega
    rcases hp1_cases with h1 | h1 <;> rcases hp2_cases with h2 | h2 <;>
      rcases hp3_le with h3 | h3
    · left; rw [hm_prod, h1, h2, h3]; ring
    · right; left; rw [hm_prod, h1, h2, h3]; ring
    · omega
    · right; right; left; rw [hm_prod, h1, h2, h3]; ring
    · omega
    · omega
    · omega
    · right; right; right; left; rw [hm_prod, h1, h2, h3]; ring
  · have hv2 : 2 ≤ v := by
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
    right; right; right; right
    omega

private lemma pow_ne_of_distinct_primes {q q2 a c : ℕ} (hqP : q.Prime) (hq2P : q2.Prime)
    (hne : q ≠ q2) (ha : 0 < a) : q ^ a ≠ q2 ^ c := by
  intro heq
  have hd : q ∣ q2 ^ c := heq ▸ dvd_pow_self q (by omega)
  have hqq2 : q ∣ q2 := hqP.dvd_of_dvd_pow hd
  exact hne ((Nat.prime_dvd_prime_iff_eq hqP hq2P).mp hqq2)

private lemma semiprime_ne_q4 {q p1 p2 : ℕ} (hqP : q.Prime)
    (hp1P : p1.Prime) (hp2P : p2.Prime) : p1 * p2 ≠ q ^ 4 := by
  intro heq
  have hd : q ∣ p1 * p2 := heq.symm ▸ dvd_pow_self q (by norm_num)
  have hn3 : ¬ (q ^ 3).Prime :=
    Nat.not_prime_of_dvd_of_lt (dvd_pow_self q (by norm_num : 3 ≠ 0)) hqP.two_le
      (by
        have h1 : 1 < q ^ 2 := Nat.one_lt_pow (by norm_num) hqP.one_lt
        have hq3 : q ^ 3 = q * q ^ 2 := by ring
        nlinarith [hqP.two_le])
  rcases hqP.dvd_mul.mp hd with h1 | h2
  · have hEq : q = p1 := (Nat.prime_dvd_prime_iff_eq hqP hp1P).mp h1
    subst hEq
    have hq4 : q ^ 4 = q * q ^ 3 := by ring
    have hp2_eq : p2 = q ^ 3 := by nlinarith [hqP.pos]
    exact hn3 (hp2_eq ▸ hp2P)
  · have hEq : q = p2 := (Nat.prime_dvd_prime_iff_eq hqP hp2P).mp h2
    subst hEq
    have hq4 : q ^ 4 = q * q ^ 3 := by ring
    have hp1_eq : p1 = q ^ 3 := by nlinarith [hqP.pos]
    exact hn3 (hp1_eq ▸ hp1P)

private lemma witness_of_odd_coprime_gap {b q q2 m k : ℕ}
    (hm_odd : Odd m) (hm_ge : min (q2 ^ 2) (q ^ 3) ≤ m)
    (hcb : Nat.Coprime (b - 1) m) (hck : Nat.Coprime m k)
    (hk : 1 ≤ k) (hkm : k ≤ m - 1) (hprime : (R (m + 1) b - b ^ k).Prime) :
    ∃ n k : ℕ, min (q2 ^ 2) (q ^ 3) + 1 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime := by
  have hev : Even (m + 1) := by
    obtain ⟨v, hv⟩ := hm_odd
    exact ⟨v + 1, by omega⟩
  exact ⟨m + 1, k, by omega, hev, by simpa using hcb, by simpa using hck, hk, by omega, hprime⟩

private lemma semiprime_ge_min_of_not_prev {b q q2 p1 p2 k : ℕ}
    (hq2min : ∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1)
    (hgap : ∀ p : ℕ, p.Prime → q2 < p → p < q ^ 2 → p ∣ b - 1)
    (hp1P : p1.Prime) (hp2P : p2.Prime) (hqp1 : q ≤ p1) (hp12 : p1 ≤ p2)
    (hp1nd : ¬ p1 ∣ b - 1) (hp2nd : ¬ p2 ∣ b - 1)
    (hk : 1 ≤ k) (hkm : k ≤ p1 * p2 - 1) (hck : Nat.Coprime (p1 * p2) k)
    (csq : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 - 1 → Nat.Coprime q k → ¬ (R (q ^ 2 + 1) b - b ^ k).Prime)
    (cmul : ∀ k : ℕ, 1 ≤ k → k ≤ q * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q * q2 + 1) b - b ^ k).Prime)
    (hprime : (R (p1 * p2 + 1) b - b ^ k).Prime) :
    min (q2 ^ 2) (q ^ 3) ≤ p1 * p2 := by
  by_cases hp1q : p1 = q
  · subst p1
    by_cases hp2q : p2 = q
    · subst p2
      have hck_q : Nat.Coprime q k := hck.coprime_dvd_left (dvd_mul_right q q)
      rw [← sq] at hkm hprime
      exact absurd hprime (csq k hk hkm hck_q)
    · have hq2_le_p2 : q2 ≤ p2 := by
        by_contra! hlt
        exact hp2nd (hq2min p2 hp2P (by omega) hlt)
      by_cases hp2q2 : p2 = q2
      · subst p2
        exact absurd hprime (cmul k hk hkm hck)
      · have hqsq_le : q ^ 2 ≤ p2 := by
          by_contra! hlt
          exact hp2nd (hgap p2 hp2P (by omega) hlt)
        have hq3_le : q ^ 3 ≤ q * p2 := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left q hqsq_le
        exact (min_le_right _ _).trans hq3_le
  · have hq2_le_p1 : q2 ≤ p1 := by
      by_contra! hlt
      exact hp1nd (hq2min p1 hp1P (by omega) hlt)
    have hq2sq_le : q2 ^ 2 ≤ p1 * p2 := by
      rw [sq]
      exact Nat.mul_le_mul hq2_le_p1 (hq2_le_p1.trans hp12)
    exact (min_le_left _ _).trans hq2sq_le

theorem main : H1 → H2 → H3 →
    OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 b q q2 hb hq47 _ hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq hgap
    cpr_old csq_old cmul_old
  have hq8_lt : q ^ 8 < b - 1 := primorial_gap_pow8_lt_base hb hq47 hqmin hq2min hgap
  have hq_odd : Odd q := hqP.odd_of_ne_two (by omega)
  have hq2_odd : Odd q2 := hq2P.odd_of_ne_two (by omega)
  have hcb_q : Nat.Coprime (b - 1) q := (hqP.coprime_iff_not_dvd.mpr hqnd).symm
  have hcb_q2 : Nat.Coprime (b - 1) q2 := (hq2P.coprime_iff_not_dvd.mpr hq2nd).symm
  by_cases wpr : ∃ p : ℕ, p.Prime ∧ q ≤ p ∧ p < q ^ 4 ∧ ¬ p ∣ b - 1 ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ (R (p + 1) b - b ^ k).Prime
  · obtain ⟨p, hpP, hqp, _, hpnd, k, hk, hkp, hprime⟩ := wpr
    have hge : min (q2 ^ 2) (q ^ 3) ≤ p := by
      by_contra! hlt
      exact cpr_old p hpP hqp hlt hpnd k hk hkp hprime
    have hck : Nat.Coprime p k := hpP.coprime_iff_not_dvd.mpr fun hpk ↦ by
      have hle := Nat.le_of_dvd (by omega) hpk
      omega
    exact witness_of_odd_coprime_gap (hpP.odd_of_ne_two (by omega)) hge
      (hpP.coprime_iff_not_dvd.mpr hpnd).symm hck hk hkp hprime
  have cpr : ∀ p : ℕ, p.Prime → q ≤ p → p < q ^ 4 → ¬ p ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime :=
    fun p hpP hqp hplt hpnd k hk hkp hprime ↦
      wpr ⟨p, hpP, hqp, hplt, hpnd, k, hk, hkp, hprime⟩
  by_cases wsemi : ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ q ≤ p1 ∧ p1 ≤ p2 ∧
      p1 * p2 < q ^ 4 ∧ ¬ p1 ∣ b - 1 ∧ ¬ p2 ∣ b - 1 ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ p1 * p2 - 1 ∧ Nat.Coprime (p1 * p2) k ∧
        (R (p1 * p2 + 1) b - b ^ k).Prime
  · obtain ⟨p1, p2, hp1P, hp2P, hqp1, hp12, _, hp1nd, hp2nd, k, hk, hkm, hck, hprime⟩ := wsemi
    have hge := semiprime_ge_min_of_not_prev hq2min hgap hp1P hp2P hqp1 hp12
      hp1nd hp2nd hk hkm hck csq_old cmul_old hprime
    have hodd : Odd (p1 * p2) :=
      (hp1P.odd_of_ne_two (by omega)).mul (hp2P.odd_of_ne_two (by omega))
    have hcb : Nat.Coprime (b - 1) (p1 * p2) :=
      (hp1P.coprime_iff_not_dvd.mpr hp1nd).symm.mul_right
        (hp2P.coprime_iff_not_dvd.mpr hp2nd).symm
    exact witness_of_odd_coprime_gap hodd hge hcb hck hk hkm hprime
  have csemi : ∀ p1 p2 : ℕ, p1.Prime → p2.Prime → q ≤ p1 → p1 ≤ p2 →
      p1 * p2 < q ^ 4 → ¬ p1 ∣ b - 1 → ¬ p2 ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p1 * p2 - 1 → Nat.Coprime (p1 * p2) k →
        ¬ (R (p1 * p2 + 1) b - b ^ k).Prime :=
    fun p1 p2 hp1P hp2P hqp1 hp12 hlt hp1nd hp2nd k hk hkm hck hprime ↦
      wsemi ⟨p1, p2, hp1P, hp2P, hqp1, hp12, hlt, hp1nd, hp2nd, k, hk, hkm, hck, hprime⟩
  by_cases wq3 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q ^ 3 - 1 ∧ Nat.Coprime q k ∧
      (R (q ^ 3 + 1) b - b ^ k).Prime
  · obtain ⟨k, hk, hkm, hck, hprime⟩ := wq3
    exact witness_of_odd_coprime_gap hq_odd.pow (min_le_right _ _)
      (hcb_q.pow_right 3) (hck.pow_left 3) hk hkm hprime
  have cq3 : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 3 - 1 → Nat.Coprime q k →
      ¬ (R (q ^ 3 + 1) b - b ^ k).Prime :=
    fun k hk hkm hck hp ↦ wq3 ⟨k, hk, hkm, hck, hp⟩
  by_cases wq2q2 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q ^ 2 * q2 - 1 ∧ Nat.Coprime (q * q2) k ∧
      (R (q ^ 2 * q2 + 1) b - b ^ k).Prime
  · obtain ⟨k, hk, hkm, hck, hprime⟩ := wq2q2
    have hge : min (q2 ^ 2) (q ^ 3) ≤ q ^ 2 * q2 := by
      refine (min_le_right _ _).trans ?_
      rw [pow_succ]
      exact Nat.mul_le_mul_left (q ^ 2) hqlt.le
    have hck' : Nat.Coprime (q ^ 2 * q2) k :=
      ((hck.coprime_dvd_left (dvd_mul_right q q2)).pow_left 2).mul_left
        (hck.coprime_dvd_left (dvd_mul_left q2 q))
    exact witness_of_odd_coprime_gap (hq_odd.pow.mul hq2_odd) hge
      ((hcb_q.pow_right 2).mul_right hcb_q2) hck' hk hkm hprime
  have cq2q2 : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q ^ 2 * q2 + 1) b - b ^ k).Prime :=
    fun k hk hkm hck hp ↦ wq2q2 ⟨k, hk, hkm, hck, hp⟩
  by_cases wq4 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q ^ 4 - 1 ∧ Nat.Coprime q k ∧
      (R (q ^ 4 + 1) b - b ^ k).Prime
  · obtain ⟨k, hk, hkm, hck, hprime⟩ := wq4
    have hge : min (q2 ^ 2) (q ^ 3) ≤ q ^ 4 :=
      (min_le_right _ _).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    exact witness_of_odd_coprime_gap hq_odd.pow hge
      (hcb_q.pow_right 4) (hck.pow_left 4) hk hkm hprime
  have cq4 : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 4 - 1 → Nat.Coprime q k →
      ¬ (R (q ^ 4 + 1) b - b ^ k).Prime :=
    fun k hk hkm hck hp ↦ wq4 ⟨k, hk, hkm, hck, hp⟩
  have hlift : (∃ n k : ℕ, q ^ 4 + 3 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime) →
      ∃ n k : ℕ, min (q2 ^ 2) (q ^ 3) + 1 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime := by
    rintro ⟨n, k, hn, hev, hcb, hck, hk, hkn, hprime⟩
    have hq3_le_q4 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hlo : min (q2 ^ 2) (q ^ 3) + 1 ≤ q ^ 4 + 3 := by omega
    exact ⟨n, k, hlo.trans hn, hev, hcb, hck, hk, hkn, hprime⟩
  by_cases hbig : q ^ 3 < q2 ^ 2
  · exact hlift (h3 b q q2 hb hq47 hq8_lt hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq hgap
      hbig cpr csemi cq3 cq2q2 cq4)
  · have hq2sq_lt : q2 ^ 2 < q ^ 3 := by
      have hne : q ^ 3 ≠ q2 ^ 2 := pow_ne_of_distinct_primes hqP hq2P (by omega) (by norm_num)
      omega
    by_cases wqq22 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q * q2 ^ 2 - 1 ∧ Nat.Coprime (q * q2) k ∧
        (R (q * q2 ^ 2 + 1) b - b ^ k).Prime
    · obtain ⟨k, hk, hkm, hck, hprime⟩ := wqq22
      have hge : min (q2 ^ 2) (q ^ 3) ≤ q * q2 ^ 2 := by
        refine (min_le_left _ _).trans ?_
        exact Nat.le_mul_of_pos_left _ hqP.pos
      have hck' : Nat.Coprime (q * q2 ^ 2) k :=
        (hck.coprime_dvd_left (dvd_mul_right q q2)).mul_left
          ((hck.coprime_dvd_left (dvd_mul_left q2 q)).pow_left 2)
      exact witness_of_odd_coprime_gap (hq_odd.mul hq2_odd.pow) hge
        (hcb_q.mul_right (hcb_q2.pow_right 2)) hck' hk hkm hprime
    have cqq22 : ∀ k : ℕ, 1 ≤ k → k ≤ q * q2 ^ 2 - 1 → Nat.Coprime (q * q2) k →
        ¬ (R (q * q2 ^ 2 + 1) b - b ^ k).Prime :=
      fun k hk hkm hck hp ↦ wqq22 ⟨k, hk, hkm, hck, hp⟩
    by_cases hcube : q2 ^ 3 < q ^ 4
    · by_cases wq23 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q2 ^ 3 - 1 ∧ Nat.Coprime q2 k ∧
          (R (q2 ^ 3 + 1) b - b ^ k).Prime
      · obtain ⟨k, hk, hkm, hck, hprime⟩ := wq23
        have hge : min (q2 ^ 2) (q ^ 3) ≤ q2 ^ 3 :=
          (min_le_left _ _).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
        exact witness_of_odd_coprime_gap hq2_odd.pow hge
          (hcb_q2.pow_right 3) (hck.pow_left 3) hk hkm hprime
      have cq23 : ∀ k : ℕ, 1 ≤ k → k ≤ q2 ^ 3 - 1 → Nat.Coprime q2 k →
          ¬ (R (q2 ^ 3 + 1) b - b ^ k).Prime :=
        fun k hk hkm hck hp ↦ wq23 ⟨k, hk, hkm, hck, hp⟩
      exact hlift (h1 b q q2 hb hq47 hq8_lt hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq hgap
        hcube cpr csemi cq3 cq2q2 cqq22 cq23 cq4)
    · have hq4_lt_q23 : q ^ 4 < q2 ^ 3 := by
        have hne : q ^ 4 ≠ q2 ^ 3 := pow_ne_of_distinct_primes hqP hq2P (by omega) (by norm_num)
        omega
      exact hlift (h2 b q q2 hb hq47 hq8_lt hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq hgap
        hq4_lt_q23 hq2sq_lt cpr csemi cq3 cq2q2 cqq22 cq4)

private lemma converse_core
    (h : OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2)
    {b q q2 : ℕ} (hb : 19 ≤ b) (hq47 : 47 ≤ q) (hq8 : q ^ 8 < b - 1)
    (hqP : q.Prime) (hqnd : ¬ q ∣ b - 1) (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ b - 1)
    (hq2P : q2.Prime) (hqlt : q < q2) (hq2nd : ¬ q2 ∣ b - 1)
    (hq2min : ∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1)
    (hsq : q2 < q ^ 2) (hgap : ∀ p : ℕ, p.Prime → q2 < p → p < q ^ 2 → p ∣ b - 1)
    (cpr : ∀ p : ℕ, p.Prime → q ≤ p → p < q ^ 4 → ¬ p ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime)
    (csemi : ∀ p1 p2 : ℕ, p1.Prime → p2.Prime → q ≤ p1 → p1 ≤ p2 →
      p1 * p2 < q ^ 4 → ¬ p1 ∣ b - 1 → ¬ p2 ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p1 * p2 - 1 → Nat.Coprime (p1 * p2) k →
        ¬ (R (p1 * p2 + 1) b - b ^ k).Prime)
    (cq3 : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 3 - 1 → Nat.Coprime q k → ¬ (R (q ^ 3 + 1) b - b ^ k).Prime)
    (cq2q2 : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q ^ 2 * q2 + 1) b - b ^ k).Prime)
    (cq4 : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 4 - 1 → Nat.Coprime q k → ¬ (R (q ^ 4 + 1) b - b ^ k).Prime)
    (hqq22_opt : q ^ 4 < q * q2 ^ 2 ∨
      ∀ k : ℕ, 1 ≤ k → k ≤ q * q2 ^ 2 - 1 → Nat.Coprime (q * q2) k →
        ¬ (R (q * q2 ^ 2 + 1) b - b ^ k).Prime)
    (hq23_opt : q ^ 4 < q2 ^ 3 ∨
      ∀ k : ℕ, 1 ≤ k → k ≤ q2 ^ 3 - 1 → Nat.Coprime q2 k →
        ¬ (R (q2 ^ 3 + 1) b - b ^ k).Prime) :
    ∃ n k : ℕ, q ^ 4 + 3 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime := by
  have hq3_lt : q ^ 3 < b - 1 := by
    have hle : q ^ 3 ≤ q ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hq3_lt_q4 : q ^ 3 < q ^ 4 := by
    have : q ^ 4 = q * q ^ 3 := by ring
    have hpos : 0 < q ^ 3 := by positivity
    nlinarith
  have hmin_lt_q4 : min (q2 ^ 2) (q ^ 3) < q ^ 4 := lt_of_le_of_lt (min_le_right _ _) hq3_lt_q4
  have cpr_old : ∀ p : ℕ, p.Prime → q ≤ p → p < min (q2 ^ 2) (q ^ 3) → ¬ p ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime :=
    fun p hpP hqp hplt hpnd k hk hkp ↦ cpr p hpP hqp (hplt.trans hmin_lt_q4) hpnd k hk hkp
  have hqsq_lt : q * q < q ^ 4 := by
    have h1 : q * q = q ^ 2 := by ring
    have h2 : q ^ 2 < q ^ 3 := by
      have : q ^ 3 = q * q ^ 2 := by ring
      have hpos : 0 < q ^ 2 := by positivity
      nlinarith
    omega
  have hqq2_lt : q * q2 < q ^ 4 := by
    have h1 : q * q2 < q ^ 3 := by
      have : q ^ 3 = q * q ^ 2 := by ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left hsq hqP.pos
    omega
  have csq_old : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 - 1 → Nat.Coprime q k →
      ¬ (R (q ^ 2 + 1) b - b ^ k).Prime := by
    intro k hk hkm hck
    have h' := csemi q q hqP hqP (le_refl q) (le_refl q) hqsq_lt hqnd hqnd k hk
      (by rwa [sq] at hkm) (hck.mul_left hck)
    simpa only [← sq] using h'
  have cmul_old : ∀ k : ℕ, 1 ≤ k → k ≤ q * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q * q2 + 1) b - b ^ k).Prime :=
    fun k hk hkm hck ↦ csemi q q2 hqP hq2P (le_refl q) hqlt.le hqq2_lt hqnd hq2nd k hk hkm hck
  obtain ⟨n, k, hn, hev, hcb, hck, hk, hkn, hprime⟩ :=
    h b q q2 hb hq47 hq3_lt hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq hgap
      cpr_old csq_old cmul_old
  refine ⟨n, k, ?_, hev, hcb, hck, hk, hkn, hprime⟩
  by_contra! hnsmall
  have hq4_odd : Odd (q ^ 4) := (hqP.odd_of_ne_two (by omega)).pow
  have hnle : n ≤ q ^ 4 + 1 := by
    obtain ⟨u, rfl⟩ := hev
    obtain ⟨v, hv⟩ := hq4_odd
    omega
  have hm_ge2 : 2 ≤ n - 1 := by
    have h1 : 2 ≤ q2 ^ 2 := by rw [sq]; nlinarith
    have h2 : 2 ≤ q ^ 3 := hqP.two_le.trans (Nat.le_self_pow (by norm_num : 3 ≠ 0) q)
    omega
  let m := n - 1
  have hclass := coprime_classify_le_q4 hq47 hqmin hqlt hq2min hgap hm_ge2 (by omega : m ≤ q ^ 4) hcb
  rcases hclass with hmP | ⟨p1, p2, hp1P, hp2P, hqp1, hp12, hp1nd, hp2nd, hm_eq⟩ |
    hm_q3 | hm_q2q2 | hm_qq22 | hm_q23 | hm_q4
  · have hm_lt : m < q ^ 4 := by
      have hne : m ≠ q ^ 4 := fun heq ↦
        (Nat.not_prime_of_dvd_of_lt (dvd_pow_self q (by norm_num : 4 ≠ 0)) hqP.two_le
          (by
            have hq4 : q ^ 4 = q * q ^ 3 := by ring
            have h1 : 1 < q ^ 3 := Nat.one_lt_pow (by norm_num) hqP.one_lt
            nlinarith [hqP.two_le])) (heq ▸ hmP)
      omega
    have hmnd : ¬ m ∣ b - 1 := fun hmb ↦
      Nat.not_coprime_of_dvd_of_dvd hmP.one_lt hmb (dvd_refl m) hcb
    have hqm : q ≤ m := by
      by_contra! hlt
      exact hmnd (hqmin m hmP hlt)
    have hn_eq : n = m + 1 := by omega
    rw [hn_eq] at hprime
    exact cpr m hmP hqm hm_lt hmnd k hk (by omega) hprime
  · have hne : p1 * p2 ≠ q ^ 4 := semiprime_ne_q4 hqP hp1P hp2P
    have hlt : p1 * p2 < q ^ 4 := by omega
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
  · rcases hqq22_opt with hbig | cqq22
    · omega
    · have hn_eq : n = q * q2 ^ 2 + 1 := by omega
      have hck_mul : Nat.Coprime (q * q2) k := by
        have hck' : Nat.Coprime (q * q2 ^ 2) k := by simpa only [m, hm_qq22] using hck
        exact hck'.coprime_dvd_left ⟨q2, by ring⟩
      rw [hn_eq] at hprime
      exact cqq22 k hk (by omega) hck_mul hprime
  · rcases hq23_opt with hbig | cq23
    · omega
    · have hn_eq : n = q2 ^ 3 + 1 := by omega
      have hck_q2 : Nat.Coprime q2 k := by
        have hck' : Nat.Coprime (q2 ^ 3) k := by simpa only [m, hm_q23] using hck
        exact hck'.coprime_dvd_left (dvd_pow_self q2 (by norm_num : 3 ≠ 0))
      rw [hn_eq] at hprime
      exact cq23 k hk (by omega) hck_q2 hprime
  · have hn_eq : n = q ^ 4 + 1 := by omega
    have hck_q : Nat.Coprime q k := by
      have hck' : Nat.Coprime (q ^ 4) k := by simpa only [m, hm_q4] using hck
      exact hck'.coprime_dvd_left (dvd_pow_self q (by norm_num : 4 ≠ 0))
    rw [hn_eq] at hprime
    exact cq4 k hk (by omega) hck_q hprime

/-- All three leaves follow from the parent target, so the reduction is lossless. -/
theorem converse
    (h : OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2) :
    H1 ∧ H2 ∧ H3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro b q q2 hb hq47 hq8 hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq hgap _
      cpr csemi cq3 cq2q2 cqq22 cq23 cq4
    exact converse_core h hb hq47 hq8 hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq hgap
      cpr csemi cq3 cq2q2 cq4 (Or.inr cqq22) (Or.inr cq23)
  · intro b q q2 hb hq47 hq8 hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq hgap hq4_lt _
      cpr csemi cq3 cq2q2 cqq22 cq4
    exact converse_core h hb hq47 hq8 hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq hgap
      cpr csemi cq3 cq2q2 cq4 (Or.inr cqq22) (Or.inl hq4_lt)
  · intro b q q2 hb hq47 hq8 hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq hgap hbig
      cpr csemi cq3 cq2q2 cq4
    have hqq22_gt : q ^ 4 < q * q2 ^ 2 := by
      have : q ^ 4 = q * q ^ 3 := by ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left hbig hqP.pos
    have hq23_gt : q ^ 4 < q2 ^ 3 := by
      have : q * q2 ^ 2 < q2 ^ 3 := by
        have h1 : q2 ^ 3 = q2 * q2 ^ 2 := by ring
        rw [h1]
        exact Nat.mul_lt_mul_of_pos_right hqlt (pow_pos hq2P.pos 2)
      omega
    exact converse_core h hb hq47 hq8 hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq hgap
      cpr csemi cq3 cq2q2 cq4 (Or.inl hqq22_gt) (Or.inl hq23_gt)

end OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
