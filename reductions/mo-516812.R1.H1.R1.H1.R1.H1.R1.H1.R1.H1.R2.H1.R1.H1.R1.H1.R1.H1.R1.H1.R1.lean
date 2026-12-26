import OMAReductions.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1
-- of step mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @bigdegenenergy

/-!
Quadratic-to-cubic length jump, primorial cube bound, and covering-system impossibility

The parent step asks, for an odd base `b >= 19` with smallest non-divisor prime
`q >= 47` and second smallest non-divisor prime `q2 < q ^ 2` where lengths `q + 1`
and `q2 + 1` yield no near-repunit prime, for a prime `R n b - b ^ k` with even
`n >= q2 + 3`, `Nat.Coprime (b - 1) (n - 1)`, and `Nat.Coprime (n - 1) k`.

We establish three structural results before splitting losslessly:

1. Primorial cube bound (`primorial_cube_lt_base`): combining the primes up to 43
   with three iterated applications of Bertrand postulate shows `q ^ 3 < b - 1`
   for every base in the step (in particular `q2 < q ^ 2 < q * q2 < q ^ 3 < b - 1`).
2. Covering-system impossibility (`no_finite_covering_system`): for every odd base
   `b >= 2`, length threshold `N`, and prime bound `M`, there is an even `n >= N`
   with `Nat.Coprime (b - 1) (n - 1)` such that no prime `p <= M` divides
   `R n b - b ^ k` for any internal deletion `1 <= k <= n - 2`. Thus no finite
   covering system can obstruct near-repunit primes.
3. Exact coprime-interval classification (`coprime_interval_classify_mul` and
   `coprime_interval_classify_gap`): every `m` coprime to `b - 1` in `(q2, q * q2]`
   is either prime, `q ^ 2`, or `q * q2`. Moreover, if every prime in `(q2, q ^ 2)`
   divides `b - 1`, the same classification extends all the way to
   `min (q2 ^ 2) (q ^ 3)`.

Testing all prime-plus-one lengths in the classified range together with `q ^ 2 + 1`
and `q * q2 + 1`, then splitting on whether a third non-divisor prime `q3 < q ^ 2`
exists, produces two lossless leaves `H1` (witness length `>= q * q2 + 3`) and `H2`
(witness length `>= min (q2 ^ 2) (q ^ 3) + 1`). The converse proves both leaves
follow from the parent step.
-/

open Finset
open OMA.S_mo_516812
open OMA.NearRepunit
open OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- Regular case: a third non-divisor prime `q3 < q ^ 2` exists, `q ^ 3 < b - 1`,
and every prime length `p + 1` (`q <= p < q * q2`, `¬ p | b - 1`) as well as
lengths `q ^ 2 + 1` and `q * q2 + 1` fail to produce a near-repunit prime,
forcing any witness to have even length at least `q * q2 + 3`. -/
def H1 : Prop := ∀ b q q2 q3 : ℕ, 19 ≤ b → 47 ≤ q → q ^ 3 < b - 1 →
    q.Prime → ¬ q ∣ b - 1 → (∀ p : ℕ, p.Prime → p < q → p ∣ b - 1) →
    q2.Prime → q < q2 → ¬ q2 ∣ b - 1 →
    (∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1) →
    q3.Prime → q2 < q3 → q3 < q ^ 2 → ¬ q3 ∣ b - 1 →
    (∀ p : ℕ, p.Prime → q2 < p → p < q3 → p ∣ b - 1) →
    (∀ p : ℕ, p.Prime → q ≤ p → p < q * q2 → ¬ p ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 - 1 → Nat.Coprime q k → ¬ (R (q ^ 2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q * q2 + 1) b - b ^ k).Prime) →
    ∃ n k : ℕ, q * q2 + 3 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime

/-- Primorial-gap case: every prime in `(q2, q ^ 2)` divides `b - 1`, `q ^ 3 < b - 1`,
and every prime length `p + 1` (`q <= p < min (q2 ^ 2) (q ^ 3)`, `¬ p | b - 1`) as well
as lengths `q ^ 2 + 1` and `q * q2 + 1` fail to produce a near-repunit prime, forcing
any witness to have even length at least `min (q2 ^ 2) (q ^ 3) + 1`. -/
def H2 : Prop := ∀ b q q2 : ℕ, 19 ≤ b → 47 ≤ q → q ^ 3 < b - 1 →
    q.Prime → ¬ q ∣ b - 1 → (∀ p : ℕ, p.Prime → p < q → p ∣ b - 1) →
    q2.Prime → q < q2 → ¬ q2 ∣ b - 1 →
    (∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1) →
    q2 < q ^ 2 →
    (∀ p : ℕ, p.Prime → q2 < p → p < q ^ 2 → p ∣ b - 1) →
    (∀ p : ℕ, p.Prime → q ≤ p → p < min (q2 ^ 2) (q ^ 3) → ¬ p ∣ b - 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 - 1 → Nat.Coprime q k → ¬ (R (q ^ 2 + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q * q2 + 1) b - b ^ k).Prime) →
    ∃ n k : ℕ, min (q2 ^ 2) (q ^ 3) + 1 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime

lemma mul_prime_dvd {d p m : ℕ} (hp : p.Prime) (hd : d ∣ m) (hm : p ∣ m)
    (hnd : ¬ p ∣ d) : d * p ∣ m :=
  (hp.coprime_iff_not_dvd.mpr hnd).symm.mul_dvd_of_dvd_of_dvd hd hm

private lemma primorial_13_dvd {m q : ℕ} (hq47 : 47 ≤ q)
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ m) : 30030 ∣ m := by
  have h2 : 2 ∣ m := hqmin 2 (by norm_num) (by omega)
  have h3 : 2 * 3 ∣ m := mul_prime_dvd (by norm_num) h2 (hqmin 3 (by norm_num) (by omega)) (by norm_num)
  have h5 : 2 * 3 * 5 ∣ m := mul_prime_dvd (by norm_num) h3 (hqmin 5 (by norm_num) (by omega)) (by norm_num)
  have h7 : 2 * 3 * 5 * 7 ∣ m := mul_prime_dvd (by norm_num) h5 (hqmin 7 (by norm_num) (by omega)) (by norm_num)
  have h11 : 2 * 3 * 5 * 7 * 11 ∣ m :=
    mul_prime_dvd (by norm_num) h7 (hqmin 11 (by norm_num) (by omega)) (by norm_num)
  have h13 : 2 * 3 * 5 * 7 * 11 * 13 ∣ m :=
    mul_prime_dvd (by norm_num) h11 (hqmin 13 (by norm_num) (by omega)) (by norm_num)
  simpa only [show 2 * 3 * 5 * 7 * 11 * 13 = 30030 by norm_num] using h13

private lemma primorial_43_dvd {m q : ℕ} (hq47 : 47 ≤ q)
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ m) : 13082761331670030 ∣ m := by
  have h13 : 30030 ∣ m := primorial_13_dvd hq47 hqmin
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

private lemma coprime_30030_of_prime_gt_13 {p : ℕ} (hp : p.Prime) (hgt : 13 < p) :
    Nat.Coprime 30030 p := by
  have c2 : Nat.Coprime 2 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c3 : Nat.Coprime 3 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c5 : Nat.Coprime 5 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c7 : Nat.Coprime 7 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c11 : Nat.Coprime 11 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have c13 : Nat.Coprime 13 p := (Nat.coprime_primes (by norm_num) hp).mpr (by omega)
  have h := ((((c2.mul_left c3).mul_left c5).mul_left c7).mul_left c11).mul_left c13
  simpa only [show 2 * 3 * 5 * 7 * 11 * 13 = 30030 by norm_num] using h

/-- Primorial cube bound: whenever `q >= 47` and every prime below `q` divides `b - 1`,
we have `q ^ 3 < b - 1`. -/
theorem primorial_cube_lt_base {b q : ℕ} (hb : 19 ≤ b) (hq47 : 47 ≤ q)
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ b - 1) : q ^ 3 < b - 1 := by
  by_cases hsmall : q ≤ 100000
  · have hdvd : 13082761331670030 ∣ b - 1 := primorial_43_dvd hq47 hqmin
    have hle : 13082761331670030 ≤ b - 1 := Nat.le_of_dvd (by omega) hdvd
    have hq3 : q ^ 3 ≤ 100000 ^ 3 := Nat.pow_le_pow_left hsmall 3
    omega
  · have hqbig : 100000 < q := by omega
    have h30 : 30030 ∣ b - 1 := primorial_13_dvd hq47 hqmin
    let m1 := (q - 1) / 2
    have hm1 : 50000 ≤ m1 := by omega
    obtain ⟨p1, hp1P, hm1lt, hp1le⟩ := Nat.exists_prime_lt_and_le_two_mul m1 (by omega)
    have hp1lt : p1 < q := by omega
    let m2 := (m1 - 1) / 2
    have hm2 : 24999 ≤ m2 := by omega
    obtain ⟨p2, hp2P, hm2lt, hp2le⟩ := Nat.exists_prime_lt_and_le_two_mul m2 (by omega)
    have hp2lt : p2 < p1 := by omega
    let m3 := (m2 - 1) / 2
    have hm3 : 12499 ≤ m3 := by omega
    obtain ⟨p3, hp3P, hm3lt, hp3le⟩ := Nat.exists_prime_lt_and_le_two_mul m3 (by omega)
    have hp3lt : p3 < p2 := by omega
    have h1d : p1 ∣ b - 1 := hqmin p1 hp1P hp1lt
    have h2d : p2 ∣ b - 1 := hqmin p2 hp2P (hp2lt.trans hp1lt)
    have h3d : p3 ∣ b - 1 := hqmin p3 hp3P (hp3lt.trans (hp2lt.trans hp1lt))
    have hc3 : Nat.Coprime 30030 p3 := coprime_30030_of_prime_gt_13 hp3P (by omega)
    have hd3 : 30030 * p3 ∣ b - 1 := hc3.mul_dvd_of_dvd_of_dvd h30 h3d
    have hc2 : Nat.Coprime (30030 * p3) p2 :=
      (coprime_30030_of_prime_gt_13 hp2P (by omega)).mul_left
        ((Nat.coprime_primes hp3P hp2P).mpr (by omega))
    have hd2 : 30030 * p3 * p2 ∣ b - 1 := hc2.mul_dvd_of_dvd_of_dvd hd3 h2d
    have hc1 : Nat.Coprime (30030 * p3 * p2) p1 :=
      ((coprime_30030_of_prime_gt_13 hp1P (by omega)).mul_left
        ((Nat.coprime_primes hp3P hp1P).mpr (by omega))).mul_left
        ((Nat.coprime_primes hp2P hp1P).mpr (by omega))
    have hd1 : 30030 * p3 * p2 * p1 ∣ b - 1 := hc1.mul_dvd_of_dvd_of_dvd hd2 h1d
    have hprod_le : 30030 * p3 * p2 * p1 ≤ b - 1 := Nat.le_of_dvd (by omega) hd1
    have hq1 : q ≤ 2 * p1 := by omega
    have hq2 : q ≤ 5 * p2 := by omega
    have hq3 : q ≤ 9 * p3 := by omega
    have hcube : q ^ 3 ≤ (2 * p1) * (5 * p2) * (9 * p3) := by
      calc q ^ 3 = q * q * q := by ring
        _ ≤ (2 * p1) * (5 * p2) * (9 * p3) :=
          Nat.mul_le_mul (Nat.mul_le_mul hq1 hq2) hq3
    have hpos : 0 < p3 * p2 * p1 := Nat.mul_pos (Nat.mul_pos hp3P.pos hp2P.pos) hp1P.pos
    have h90 : (2 * p1) * (5 * p2) * (9 * p3) = 90 * (p3 * p2 * p1) := by ring
    have h30030 : 30030 * p3 * p2 * p1 = 30030 * (p3 * p2 * p1) := by ring
    omega

/-- Covering-system impossibility: for every odd base `b >= 2`, length threshold `N`,
and prime bound `M`, there is an even length `n >= N` with `Nat.Coprime (b - 1) (n - 1)`
such that every internal deletion `R n b - b ^ k` (`1 <= k <= n - 2`) avoids all prime
divisors `<= M`. -/
theorem no_finite_covering_system {b : ℕ} (hb : 2 ≤ b) (ho : Odd b) (N M : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n - 2 → ∀ p : ℕ, p.Prime → p ≤ M → ¬ p ∣ R n b - b ^ k := by
  let S := (range (M + 1)).filter (fun p ↦ p.Prime ∧ ¬ p ∣ b)
  let P := ∏ p ∈ S, (p - 1)
  have hPpos : 0 < P := Finset.prod_pos fun p hp ↦ by
    have h2 := (Finset.mem_filter.mp hp).2.1.two_le
    omega
  let n := (N + 2) * (b - 1) * P
  have hbm1_even : 2 ∣ b - 1 := by
    obtain ⟨m, rfl⟩ := ho
    exact ⟨m, Nat.add_sub_cancel (2 * m) 1⟩
  have hbm1_ge2 : 2 ≤ b - 1 := by
    obtain ⟨m, hm⟩ := hbm1_even
    have hpos : 0 < b - 1 := by omega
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
    have hd_one : d ∣ 1 := (Nat.dvd_add_right hd2).mp hdn
    exact Nat.eq_one_of_dvd_one hd_one
  refine ⟨n, hn_ge, hn_even, hcop, ?_⟩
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
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpbm1 hpn hcop
    · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hpb⟩
      have hpm1_dvd_P : p - 1 ∣ P := Finset.dvd_prod_of_mem (fun x ↦ x - 1) hpS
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

private lemma minFac_ge_q {b q m : ℕ} (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ b - 1)
    (hm2 : 2 ≤ m) (hcb : Nat.Coprime (b - 1) m) : q ≤ m.minFac := by
  have hpP : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hpm : m.minFac ∣ m := Nat.minFac_dvd m
  have hpnd : ¬ m.minFac ∣ b - 1 := fun hpb ↦
    Nat.not_coprime_of_dvd_of_dvd hpP.one_lt hpb hpm hcb
  by_contra! hlt
  exact hpnd (hqmin m.minFac hpP hlt)

/-- Every `m` coprime to `b - 1` in `(q2, q * q2]` is either prime, `q ^ 2`, or `q * q2`. -/
theorem coprime_interval_classify_mul {b q q2 m : ℕ}
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ b - 1)
    (hqlt : q < q2)
    (hq2min : ∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1)
    (hsq : q2 < q ^ 2) (hm_lo : q2 < m) (hm_hi : m ≤ q * q2)
    (hcb : Nat.Coprime (b - 1) m) :
    m.Prime ∨ m = q ^ 2 ∨ m = q * q2 := by
  by_cases hmP : m.Prime
  · exact Or.inl hmP
  right
  have hm2 : 2 ≤ m := by omega
  let p1 := m.minFac
  have hp1P : p1.Prime := Nat.minFac_prime (by omega)
  have hp1m : p1 ∣ m := Nat.minFac_dvd m
  have hqp1 : q ≤ p1 := minFac_ge_q hqmin hm2 hcb
  obtain ⟨t, ht⟩ := hp1m
  have ht2 : 2 ≤ t := by
    by_contra! htl
    have h01 : t = 0 ∨ t = 1 := by omega
    rcases h01 with rfl | rfl
    · simp at ht; omega
    · simp at ht; exact hmP (ht ▸ hp1P)
  have hcb_t : Nat.Coprime (b - 1) t := hcb.coprime_dvd_right ⟨p1, by linarith⟩
  have htm_le : p1 ≤ t := by
    have hrm : t.minFac ∣ m := dvd_trans (Nat.minFac_dvd t) ⟨p1, by linarith⟩
    have hrP : t.minFac.Prime := Nat.minFac_prime (by omega)
    exact (Nat.minFac_le_of_dvd hrP.two_le hrm).trans (Nat.le_of_dvd (by omega) (Nat.minFac_dvd t))
  by_cases hp1q : p1 = q
  · rw [hp1q] at ht
    have ht_le : t ≤ q2 := by
      have hqpos : 0 < q := hp1q ▸ hp1P.pos
      nlinarith
    let r := t.minFac
    have hrP : r.Prime := Nat.minFac_prime (by omega)
    have hrt : r ∣ t := Nat.minFac_dvd t
    have hrle : r ≤ t := Nat.le_of_dvd (by omega) hrt
    have hqr : q ≤ r := minFac_ge_q hqmin ht2 hcb_t
    have hrnd : ¬ r ∣ b - 1 := fun hrb ↦
      Nat.not_coprime_of_dvd_of_dvd hrP.one_lt hrb hrt hcb_t
    by_cases hrq : r = q
    · obtain ⟨u, hu⟩ := hrt
      rw [hrq] at hu
      by_cases hu1 : u = 1
      · left
        subst hu1
        simp only [mul_one] at hu
        rw [ht, hu, sq]
      · have hu2 : 2 ≤ u := by
          by_contra! hul
          have h01 : u = 0 ∨ u = 1 := by omega
          rcases h01 with rfl | rfl <;> simp at hu <;> omega
        have hcb_u : Nat.Coprime (b - 1) u := hcb_t.coprime_dvd_right ⟨q, by linarith⟩
        have hqu : q ≤ u :=
          (minFac_ge_q hqmin hu2 hcb_u).trans (Nat.le_of_dvd (by omega) (Nat.minFac_dvd u))
        have hsq_le : q ^ 2 ≤ t := by
          rw [sq, hu]
          exact Nat.mul_le_mul_left q hqu
        omega
    · have hq2r : q2 ≤ r := by
        by_contra! hlt
        exact hrnd (hq2min r hrP (by omega) hlt)
      have htq2 : t = q2 := by omega
      right
      rw [ht, htq2]
  · have hp1nd : ¬ p1 ∣ b - 1 := fun hpb ↦
      Nat.not_coprime_of_dvd_of_dvd hp1P.one_lt hpb ⟨t, ht⟩ hcb
    have hq2p1 : q2 ≤ p1 := by
      by_contra! hlt
      exact hp1nd (hq2min p1 hp1P (by omega) hlt)
    have hbig : q * q2 < m := by
      rw [ht]
      calc q * q2 < q2 * q2 := Nat.mul_lt_mul_of_pos_right hqlt (by omega)
        _ ≤ p1 * t := Nat.mul_le_mul hq2p1 (hq2p1.trans htm_le)
    omega

/-- In the primorial-gap case where every prime in `(q2, q ^ 2)` divides `b - 1`,
every `m` coprime to `b - 1` in `(q2, min (q2 ^ 2) (q ^ 3))` is prime, `q ^ 2`, or `q * q2`. -/
theorem coprime_interval_classify_gap {b q q2 m : ℕ}
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ b - 1)
    (hqlt : q < q2)
    (hq2min : ∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1)
    (hgap : ∀ p : ℕ, p.Prime → q2 < p → p < q ^ 2 → p ∣ b - 1)
    (hm_lo : q2 < m) (hm_hi : m < min (q2 ^ 2) (q ^ 3))
    (hcb : Nat.Coprime (b - 1) m) :
    m.Prime ∨ m = q ^ 2 ∨ m = q * q2 := by
  by_cases hmP : m.Prime
  · exact Or.inl hmP
  right
  have hm_lt_q2sq : m < q2 ^ 2 := lt_of_lt_of_le hm_hi (min_le_left _ _)
  have hm_lt_q3 : m < q ^ 3 := lt_of_lt_of_le hm_hi (min_le_right _ _)
  have hm2 : 2 ≤ m := by omega
  let p1 := m.minFac
  have hp1P : p1.Prime := Nat.minFac_prime (by omega)
  have hp1m : p1 ∣ m := Nat.minFac_dvd m
  have hqp1 : q ≤ p1 := minFac_ge_q hqmin hm2 hcb
  obtain ⟨t, ht⟩ := hp1m
  have ht2 : 2 ≤ t := by
    by_contra! htl
    have h01 : t = 0 ∨ t = 1 := by omega
    rcases h01 with rfl | rfl
    · simp at ht; omega
    · simp at ht; exact hmP (ht ▸ hp1P)
  have hcb_t : Nat.Coprime (b - 1) t := hcb.coprime_dvd_right ⟨p1, by linarith⟩
  have htm_le : p1 ≤ t := by
    have hrm : t.minFac ∣ m := dvd_trans (Nat.minFac_dvd t) ⟨p1, by linarith⟩
    have hrP : t.minFac.Prime := Nat.minFac_prime (by omega)
    exact (Nat.minFac_le_of_dvd hrP.two_le hrm).trans (Nat.le_of_dvd (by omega) (Nat.minFac_dvd t))
  by_cases hp1q : p1 = q
  · rw [hp1q] at ht
    by_cases htP : t.Prime
    · have htnd : ¬ t ∣ b - 1 := fun htb ↦
        Nat.not_coprime_of_dvd_of_dvd htP.one_lt htb (dvd_refl t) hcb_t
      have hqt : q ≤ t := by
        by_contra! hlt
        exact htnd (hqmin t htP hlt)
      by_cases htq : t = q
      · left; rw [ht, htq, sq]
      · have hq2t : q2 ≤ t := by
          by_contra! hlt
          exact htnd (hq2min t htP (by omega) hlt)
        by_cases htq2 : t = q2
        · right; rw [ht, htq2]
        · have hq2_le_t : q ^ 2 ≤ t := by
            by_contra! hlt
            exact htnd (hgap t htP (by omega) hlt)
          have hq3_le : q ^ 3 ≤ m := by
            rw [ht, pow_succ']
            exact Nat.mul_le_mul_left q hq2_le_t
          omega
    · let r := t.minFac
      have hrP : r.Prime := Nat.minFac_prime (by omega)
      have hrt : r ∣ t := Nat.minFac_dvd t
      have hqr : q ≤ r := minFac_ge_q hqmin ht2 hcb_t
      obtain ⟨u, hu⟩ := hrt
      have hu2 : 2 ≤ u := by
        by_contra! hul
        have h01 : u = 0 ∨ u = 1 := by omega
        rcases h01 with rfl | rfl
        · simp at hu; omega
        · simp at hu; exact htP (hu ▸ hrP)
      have hcb_u : Nat.Coprime (b - 1) u := hcb_t.coprime_dvd_right ⟨r, by linarith⟩
      have hqu : q ≤ u :=
        (minFac_ge_q hqmin hu2 hcb_u).trans (Nat.le_of_dvd (by omega) (Nat.minFac_dvd u))
      have hq2_le_t : q ^ 2 ≤ t := by
        rw [sq, hu]
        exact Nat.mul_le_mul hqr hqu
      have hq3_le : q ^ 3 ≤ m := by
        rw [ht, pow_succ']
        exact Nat.mul_le_mul_left q hq2_le_t
      omega
  · have hp1nd : ¬ p1 ∣ b - 1 := fun hpb ↦
      Nat.not_coprime_of_dvd_of_dvd hp1P.one_lt hpb ⟨t, ht⟩ hcb
    have hq2p1 : q2 ≤ p1 := by
      by_contra! hlt
      exact hp1nd (hq2min p1 hp1P (by omega) hlt)
    have hsq_le : q2 ^ 2 ≤ m := by
      rw [sq, ht]
      exact Nat.mul_le_mul hq2p1 (hq2p1.trans htm_le)
    omega

private lemma witness_of_prime_len {b q q2 p k : ℕ} (hq47 : 47 ≤ q)
    (hq2P : q2.Prime) (hqlt : q < q2) (hpP : p.Prime) (hpnd : ¬ p ∣ b - 1)
    (hq2lt : q2 < p) (hk : 1 ≤ k) (hkp : k ≤ p - 1) (hprime : (R (p + 1) b - b ^ k).Prime) :
    ∃ n k : ℕ, q2 + 3 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime := by
  have hp_odd : Odd p := hpP.odd_of_ne_two (by omega)
  have hq2_odd : Odd q2 := hq2P.odd_of_ne_two (by omega)
  have hlo : q2 + 3 ≤ p + 1 := by
    obtain ⟨u, hu⟩ := hq2_odd
    obtain ⟨v, hv⟩ := hp_odd
    omega
  have hev : Even (p + 1) := by
    obtain ⟨v, hv⟩ := hp_odd
    exact ⟨v + 1, by omega⟩
  have hcb : Nat.Coprime (b - 1) p := (hpP.coprime_iff_not_dvd.mpr hpnd).symm
  have hck : Nat.Coprime p k := hpP.coprime_iff_not_dvd.mpr fun hpk ↦ by
    have hle := Nat.le_of_dvd (by omega) hpk
    omega
  exact ⟨p + 1, k, hlo, hev, by simpa using hcb, by simpa using hck, hk, by omega, hprime⟩

private lemma witness_of_qsq_len {b q q2 k : ℕ} (hq47 : 47 ≤ q)
    (hqP : q.Prime) (hqnd : ¬ q ∣ b - 1) (hq2P : q2.Prime) (hqlt : q < q2)
    (hsq : q2 < q ^ 2) (hk : 1 ≤ k) (hk' : k ≤ q ^ 2 - 1) (hck : Nat.Coprime q k)
    (hprime : (R (q ^ 2 + 1) b - b ^ k).Prime) :
    ∃ n k : ℕ, q2 + 3 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime := by
  have hq_odd : Odd q := hqP.odd_of_ne_two (by omega)
  have hqsq_odd : Odd (q ^ 2) := hq_odd.pow
  have hq2_odd : Odd q2 := hq2P.odd_of_ne_two (by omega)
  have hlo : q2 + 3 ≤ q ^ 2 + 1 := by
    obtain ⟨u, hu⟩ := hq2_odd
    obtain ⟨v, hv⟩ := hqsq_odd
    omega
  have hev : Even (q ^ 2 + 1) := by
    obtain ⟨v, hv⟩ := hqsq_odd
    exact ⟨v + 1, by omega⟩
  have hcb : Nat.Coprime (b - 1) (q ^ 2) :=
    ((hqP.coprime_iff_not_dvd.mpr hqnd).symm).pow_right 2
  have hck2 : Nat.Coprime (q ^ 2) k := hck.pow_left 2
  exact ⟨q ^ 2 + 1, k, hlo, hev, by simpa using hcb, by simpa using hck2, hk, by omega, hprime⟩

private lemma witness_of_qmul_len {b q q2 k : ℕ} (hq47 : 47 ≤ q)
    (hqP : q.Prime) (hqnd : ¬ q ∣ b - 1) (hq2P : q2.Prime) (hqlt : q < q2)
    (hq2nd : ¬ q2 ∣ b - 1) (hk : 1 ≤ k) (hk' : k ≤ q * q2 - 1)
    (hck : Nat.Coprime (q * q2) k) (hprime : (R (q * q2 + 1) b - b ^ k).Prime) :
    ∃ n k : ℕ, q2 + 3 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime := by
  have hq_odd : Odd q := hqP.odd_of_ne_two (by omega)
  have hq2_odd : Odd q2 := hq2P.odd_of_ne_two (by omega)
  have hmul_odd : Odd (q * q2) := hq_odd.mul hq2_odd
  have hq2lt : q2 < q * q2 := by nlinarith
  have hlo : q2 + 3 ≤ q * q2 + 1 := by
    obtain ⟨u, hu⟩ := hq2_odd
    obtain ⟨v, hv⟩ := hmul_odd
    omega
  have hev : Even (q * q2 + 1) := by
    obtain ⟨v, hv⟩ := hmul_odd
    exact ⟨v + 1, by omega⟩
  have hcb : Nat.Coprime (b - 1) (q * q2) :=
    ((hqP.coprime_iff_not_dvd.mpr hqnd).symm).mul_right
      ((hq2P.coprime_iff_not_dvd.mpr hq2nd).symm)
  exact ⟨q * q2 + 1, k, hlo, hev, by simpa using hcb, by simpa using hck, hk, by omega, hprime⟩

theorem main : H1 → H2 →
    OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2 b q q2 hb hq47 hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq c1 c2
  have hq3_lt : q ^ 3 < b - 1 := primorial_cube_lt_base hb hq47 hqmin
  by_cases wsq : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q ^ 2 - 1 ∧ Nat.Coprime q k ∧
      (R (q ^ 2 + 1) b - b ^ k).Prime
  · obtain ⟨k, hk, hk', hck, hprime⟩ := wsq
    exact witness_of_qsq_len hq47 hqP hqnd hq2P hqlt hsq hk hk' hck hprime
  have csq : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 - 1 → Nat.Coprime q k →
      ¬ (R (q ^ 2 + 1) b - b ^ k).Prime :=
    fun k hk hk' hck hp ↦ wsq ⟨k, hk, hk', hck, hp⟩
  by_cases wmul : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q * q2 - 1 ∧ Nat.Coprime (q * q2) k ∧
      (R (q * q2 + 1) b - b ^ k).Prime
  · obtain ⟨k, hk, hk', hck, hprime⟩ := wmul
    exact witness_of_qmul_len hq47 hqP hqnd hq2P hqlt hq2nd hk hk' hck hprime
  have cmul : ∀ k : ℕ, 1 ≤ k → k ≤ q * q2 - 1 → Nat.Coprime (q * q2) k →
      ¬ (R (q * q2 + 1) b - b ^ k).Prime :=
    fun k hk hk' hck hp ↦ wmul ⟨k, hk, hk', hck, hp⟩
  by_cases hgap : ∀ p : ℕ, p.Prime → q2 < p → p < q ^ 2 → p ∣ b - 1
  · by_cases wpr : ∃ p : ℕ, p.Prime ∧ q ≤ p ∧ p < min (q2 ^ 2) (q ^ 3) ∧ ¬ p ∣ b - 1 ∧
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ (R (p + 1) b - b ^ k).Prime
    · obtain ⟨p, hpP, hqp, _, hpnd, k, hk, hkp, hprime⟩ := wpr
      have hq2lt : q2 < p := by
        by_contra! hle
        by_cases hpq : p = q
        · subst hpq; exact c1 k hk hkp hprime
        · by_cases hpq2 : p = q2
          · subst hpq2; exact c2 k hk hkp hprime
          · exact hpnd (hq2min p hpP (by omega) (by omega))
      exact witness_of_prime_len hq47 hq2P hqlt hpP hpnd hq2lt hk hkp hprime
    · have cpr : ∀ p : ℕ, p.Prime → q ≤ p → p < min (q2 ^ 2) (q ^ 3) → ¬ p ∣ b - 1 →
          ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime :=
        fun p hpP hqp hplt hpnd k hk hkp hprime ↦
          wpr ⟨p, hpP, hqp, hplt, hpnd, k, hk, hkp, hprime⟩
      obtain ⟨n, k, hn, hev, hcb, hck, hk, hkn, hprime⟩ :=
        h2 b q q2 hb hq47 hq3_lt hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq hgap cpr csq cmul
      have hq2_sq : q2 + 2 ≤ q2 ^ 2 := by rw [sq]; nlinarith
      have hq2_q3 : q2 + 2 ≤ q ^ 3 := by
        have hq23 : q ^ 2 + 2 ≤ q ^ 3 := by
          have : q ^ 3 = q * q ^ 2 := by ring
          nlinarith
        omega
      have hlo : q2 + 3 ≤ min (q2 ^ 2) (q ^ 3) + 1 := by omega
      exact ⟨n, k, hlo.trans hn, hev, hcb, hck, hk, hkn, hprime⟩
  · have hex : ∃ p : ℕ, p.Prime ∧ q2 < p ∧ p < q ^ 2 ∧ ¬ p ∣ b - 1 := by
      push Not at hgap
      exact hgap
    let q3 := Nat.find hex
    have hq3spec := Nat.find_spec hex
    have hq3P : q3.Prime := hq3spec.1
    have hq2lt3 : q2 < q3 := hq3spec.2.1
    have hq3lt : q3 < q ^ 2 := hq3spec.2.2.1
    have hq3nd : ¬ q3 ∣ b - 1 := hq3spec.2.2.2
    have hq3min : ∀ p : ℕ, p.Prime → q2 < p → p < q3 → p ∣ b - 1 := by
      intro p hpP hgt hlt
      by_contra hnd
      exact Nat.find_min hex hlt ⟨hpP, hgt, hlt.trans hq3lt, hnd⟩
    by_cases wpr : ∃ p : ℕ, p.Prime ∧ q ≤ p ∧ p < q * q2 ∧ ¬ p ∣ b - 1 ∧
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ (R (p + 1) b - b ^ k).Prime
    · obtain ⟨p, hpP, hqp, _, hpnd, k, hk, hkp, hprime⟩ := wpr
      have hq2lt : q2 < p := by
        by_contra! hle
        by_cases hpq : p = q
        · subst hpq; exact c1 k hk hkp hprime
        · by_cases hpq2 : p = q2
          · subst hpq2; exact c2 k hk hkp hprime
          · exact hpnd (hq2min p hpP (by omega) (by omega))
      exact witness_of_prime_len hq47 hq2P hqlt hpP hpnd hq2lt hk hkp hprime
    · have cpr : ∀ p : ℕ, p.Prime → q ≤ p → p < q * q2 → ¬ p ∣ b - 1 →
          ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ¬ (R (p + 1) b - b ^ k).Prime :=
        fun p hpP hqp hplt hpnd k hk hkp hprime ↦
          wpr ⟨p, hpP, hqp, hplt, hpnd, k, hk, hkp, hprime⟩
      obtain ⟨n, k, hn, hev, hcb, hck, hk, hkn, hprime⟩ :=
        h1 b q q2 q3 hb hq47 hq3_lt hqP hqnd hqmin hq2P hqlt hq2nd hq2min
          hq3P hq2lt3 hq3lt hq3nd hq3min cpr csq cmul
      have hlo : q2 + 3 ≤ q * q2 + 3 := by nlinarith
      exact ⟨n, k, hlo.trans hn, hev, hcb, hck, hk, hkn, hprime⟩

/-- Both leaves follow from the parent step, so the reduction is lossless. -/
theorem converse
    (h : OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1) :
    H1 ∧ H2 := by
  constructor
  · intro b q q2 q3 hb hq47 _ hqP hqnd hqmin hq2P hqlt hq2nd hq2min
      _ hq2lt3 hq3lt _ _ cpr csq cmul
    have hsq : q2 < q ^ 2 := hq2lt3.trans hq3lt
    have c1 : ∀ k : ℕ, 1 ≤ k → k ≤ q - 1 → ¬ (R (q + 1) b - b ^ k).Prime :=
      cpr q hqP (le_refl q) (by nlinarith) hqnd
    have c2 : ∀ k : ℕ, 1 ≤ k → k ≤ q2 - 1 → ¬ (R (q2 + 1) b - b ^ k).Prime :=
      cpr q2 hq2P hqlt.le (by nlinarith) hq2nd
    obtain ⟨n, k, hn, hev, hcb, hck, hk, hkn, hprime⟩ :=
      h b q q2 hb hq47 hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq c1 c2
    refine ⟨n, k, ?_, hev, hcb, hck, hk, hkn, hprime⟩
    by_contra! hnsmall
    have hmul_odd : Odd (q * q2) := (hqP.odd_of_ne_two (by omega)).mul (hq2P.odd_of_ne_two (by omega))
    have hnle : n ≤ q * q2 + 1 := by
      obtain ⟨u, rfl⟩ := hev
      obtain ⟨v, hv⟩ := hmul_odd
      omega
    let m := n - 1
    have hclass := coprime_interval_classify_mul hqmin hqlt hq2min hsq (by omega : q2 < m)
      (by omega : m ≤ q * q2) hcb
    rcases hclass with hmP | hm_qsq | hm_qmul
    · have hm_lt : m < q * q2 := by
        have hne : m ≠ q * q2 := fun heq ↦ by
          have hcomp : ¬ (q * q2).Prime :=
            Nat.not_prime_of_dvd_of_lt (dvd_mul_right q q2) (by omega) (by nlinarith)
          exact hcomp (heq ▸ hmP)
        omega
      have hmnd : ¬ m ∣ b - 1 := fun hmb ↦
        Nat.not_coprime_of_dvd_of_dvd hmP.one_lt hmb (dvd_refl m) hcb
      have hn_eq : n = m + 1 := by omega
      rw [hn_eq] at hprime
      exact cpr m hmP (by omega) hm_lt hmnd k hk (by omega) hprime
    · have hn_eq : n = q ^ 2 + 1 := by omega
      have hck_q : Nat.Coprime q k := by
        have hck' : Nat.Coprime (q ^ 2) k := by simpa only [m, hm_qsq] using hck
        exact hck'.coprime_dvd_left (dvd_pow_self q (by norm_num : 2 ≠ 0))
      rw [hn_eq] at hprime
      exact csq k hk (by omega) hck_q hprime
    · have hn_eq : n = q * q2 + 1 := by omega
      have hck_mul : Nat.Coprime (q * q2) k := by simpa only [m, hm_qmul] using hck
      rw [hn_eq] at hprime
      exact cmul k hk (by omega) hck_mul hprime
  · intro b q q2 hb hq47 _ hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq hgap cpr csq cmul
    have hq_lt_min : q < min (q2 ^ 2) (q ^ 3) := by
      have h1 : q < q2 ^ 2 := by rw [sq]; nlinarith
      have h2 : q < q ^ 3 := by
        have : q ^ 3 = q * q * q := by ring
        nlinarith
      exact lt_min h1 h2
    have hq2_lt_min : q2 < min (q2 ^ 2) (q ^ 3) := by
      have h1 : q2 < q2 ^ 2 := by rw [sq]; nlinarith
      have h2 : q2 < q ^ 3 := by
        have : q ^ 2 < q ^ 3 := by
          have : q ^ 3 = q * q ^ 2 := by ring
          nlinarith
        exact hsq.trans this
      exact lt_min h1 h2
    have c1 : ∀ k : ℕ, 1 ≤ k → k ≤ q - 1 → ¬ (R (q + 1) b - b ^ k).Prime :=
      cpr q hqP (le_refl q) hq_lt_min hqnd
    have c2 : ∀ k : ℕ, 1 ≤ k → k ≤ q2 - 1 → ¬ (R (q2 + 1) b - b ^ k).Prime :=
      cpr q2 hq2P hqlt.le hq2_lt_min hq2nd
    obtain ⟨n, k, hn, hev, hcb, hck, hk, hkn, hprime⟩ :=
      h b q q2 hb hq47 hqP hqnd hqmin hq2P hqlt hq2nd hq2min hsq c1 c2
    refine ⟨n, k, ?_, hev, hcb, hck, hk, hkn, hprime⟩
    by_contra! hnsmall
    let m := n - 1
    have hclass := coprime_interval_classify_gap hqmin hqlt hq2min hgap
      (by omega : q2 < m) (by omega : m < min (q2 ^ 2) (q ^ 3)) hcb
    rcases hclass with hmP | hm_qsq | hm_qmul
    · have hmnd : ¬ m ∣ b - 1 := fun hmb ↦
        Nat.not_coprime_of_dvd_of_dvd hmP.one_lt hmb (dvd_refl m) hcb
      have hn_eq : n = m + 1 := by omega
      rw [hn_eq] at hprime
      exact cpr m hmP (by omega) (by omega) hmnd k hk (by omega) hprime
    · have hn_eq : n = q ^ 2 + 1 := by omega
      have hck_q : Nat.Coprime q k := by
        have hck' : Nat.Coprime (q ^ 2) k := by simpa only [m, hm_qsq] using hck
        exact hck'.coprime_dvd_left (dvd_pow_self q (by norm_num : 2 ≠ 0))
      rw [hn_eq] at hprime
      exact csq k hk (by omega) hck_q hprime
    · have hn_eq : n = q * q2 + 1 := by omega
      have hck_mul : Nat.Coprime (q * q2) k := by simpa only [m, hm_qmul] using hck
      rw [hn_eq] at hprime
      exact cmul k hk (by omega) hck_mul hprime

end OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
