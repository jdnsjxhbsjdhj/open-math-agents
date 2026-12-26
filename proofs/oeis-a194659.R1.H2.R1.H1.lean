import OMAReductions.R_oeis_a194659_R1_H2_R1
import Mathlib

-- Credit: @remuonageru

/-!
A quantitative version of Bertrand's postulate for the far-tail condition
in the A204814 reduction. The rescaling and the explicit prime-count lower
bound are derived here. The small-prime product argument adapts the
Apache-2.0 mathlib proof by Patrick Stevens and Bolton Bailey, with the
large primes retained in the product. See `centralBinom_with_count`.
-/

namespace OMA.A204814Tail

open Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a204814.R1.H2.lean#L17-L47 (via LTS Wiki)
theorem strengthened_real {t : ℝ} (ht : 32768 ≤ t) :
    t * (2*t) ^ (3*√(2*t)) * 4 ^ (2*t/3) ≤ 4 ^ t := by
  let u := t / 64
  have hu : (512 : ℝ) ≤ u := by dsimp [u]; linarith
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have heq : t = 64*u := by dsimp [u]; ring
  have hbase : 2*t ≤ (2*u)^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 2*u-64) (by linarith : 0 ≤ 2*u)]
  have hsqrt : √(2*t) = 8 * √(2*u) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * √(2*u))]
    congr 1
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2*u)]
  have hpoly : t ≤ u^64 := by
    have h2 : u^2 ≤ u^64 := pow_le_pow_right₀ hu1 (by decide)
    nlinarith [mul_nonneg hu0.le (by linarith : 0 ≤ u-64)]
  have hpow : (2*t) ^ (3*√(2*t)) ≤ ((2*u) ^ √(2*u)) ^ (64 : ℕ) := by
    calc
      _ ≤ ((2*u)^2) ^ (3*√(2*t)) := Real.rpow_le_rpow (by linarith) hbase (by positivity)
      _ = (2*u) ^ (2*(3*√(2*t))) := by rw [← Real.rpow_natCast (2*u) 2, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (2*u) ^ (√(2*u)*64) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hsqrt]; nlinarith [Real.sqrt_nonneg (2*u)])
      _ = _ := by rw [Real.rpow_mul (by positivity)]; norm_num
  have hbound := pow_le_pow_left₀ (by positivity) (Bertrand.real_main_inequality hu) 64
  have hr : (4 : ℝ) ^ (2*t/3) = (4 ^ (2*u/3)) ^ (64 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (4 : ℝ))]
    congr 1
    rw [heq];ring
  have hrt : (4 : ℝ) ^ t = (4 ^ u) ^ (64 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (4 : ℝ))];congr 1;norm_num;linarith
  rw [hr, hrt]
  simp only [mul_pow] at hbound
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hpoly hpow (by positivity) (by positivity)) (by positivity)) hbound

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a204814.R1.H2.lean#L49-L59 (via LTS Wiki)
theorem strengthened_nat {t : ℕ} (ht : 32768 ≤ t) :
    t * (2*t) ^ (3 * Nat.sqrt (2*t)) * 4 ^ (2*t/3) ≤ 4^t := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
  refine le_trans ?_ (strengthened_real (t := (t:ℝ)) (by exact_mod_cast ht))
  gcongr
  · exact_mod_cast (show 1 ≤ 2*t by omega)
  · exact_mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num
  · exact Nat.cast_div_le.trans (by norm_cast)


open Nat Finset

/-- Refines the prime-factor split in mathlib's proof of Bertrand's postulate.
The small-prime estimates are those of Patrick Stevens and Bolton Bailey,
Mathlib/NumberTheory/Bertrand.lean, copyright 2020, Apache-2.0. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a204814.R1.H2.lean#L66-L114 (via LTS Wiki)
theorem centralBinom_with_count (t : ℕ) (ht : 2 < t) :
    centralBinom t ≤ (2*t) ^ (2*t).sqrt * 4^(2*t/3) *
      (2*t) ^ (primeCounting (2*t) - primeCounting t) := by
  let f := fun p : ℕ => p ^ (centralBinom t).factorization p
  have hpos : 0 < 2*t := by omega
  have hall : centralBinom t = ∏ p ∈ primesLE (2*t), f p := by
    rw [← t.prod_pow_factorization_centralBinom, primesLE_eq_filter_range]
    symm
    apply Finset.prod_filter_of_ne
    intro p _ h
    contrapose h
    simp [f, Nat.factorization_eq_zero_of_not_prime _ h]
  have hbody : ∏ p ∈ primesLE t, f p = ∏ p ∈ primesLE (2*t/3), f p := by
    symm
    apply Finset.prod_subset (primesLE_mono (by omega))
    intro p hp hnot
    have hle := Nat.le_of_mem_primesLE hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hl : 2*t/3 < p := by
      by_contra! hn
      exact hnot (Nat.mem_primesLE.mpr ⟨hn, hprime⟩)
    have hh : 2*t < 3*p := by omega
    simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul ht hle hh]
  have hsmall : ∏ p ∈ primesLE t, f p ≤ (2*t) ^ (2*t).sqrt * 4^(2*t/3) := by
    rw [hbody, ← Finset.prod_filter_mul_prod_filter_not (primesLE (2*t/3)) (· ≤ (2*t).sqrt)]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (show f p ≤ 2*t from Nat.pow_factorization_choose_le hpos)).trans ?_
      rw [Finset.prod_const]
      apply pow_right_mono₀ hpos
      refine (Finset.card_le_card (t := Icc 1 ((2*t).sqrt)) ?_).trans (by simp)
      intro p hp
      obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(prime_of_mem_primesLE hp).one_lt.le, hle⟩
    · apply le_trans _ (primorial_le_four_pow (2*t/3))
      refine (Finset.prod_le_prod' fun p hp => (show f p ≤ p from ?_)).trans ?_
      · obtain ⟨hpp, hlarge⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (one_lt_of_mem_primesLE hpp).le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge hlarge))
      · apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        intro p hp _
        exact (prime_of_mem_primesLE hp).one_lt.le
  have hsub : primesLE t ⊆ primesLE (2*t) := primesLE_mono (by omega)
  have htail : ∏ p ∈ primesLE (2*t) \ primesLE t, f p ≤
      (2*t)^(primeCounting (2*t) - primeCounting t) := by
    refine (Finset.prod_le_prod' fun p _ => (show f p ≤ 2*t from Nat.pow_factorization_choose_le hpos)).trans ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset hsub, primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting]
  rw [hall, ← Finset.prod_sdiff hsub, mul_comm]
  exact Nat.mul_le_mul hsmall htail


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a204814.R1.H2.lean#L116-L129 (via LTS Wiki)
theorem primes_in_doubled_interval {t : ℕ} (ht : 32768 ≤ t) :
    2 * (2*t).sqrt < primeCounting (2*t) - primeCounting t := by
  by_contra! hfew
  have hbase : 1 ≤ 2*t := by omega
  have hprod := centralBinom_with_count t (by omega)
  have hpow := Nat.pow_le_pow_right hbase hfew
  have hcentral : t.centralBinom ≤ (2*t) ^ (3 * (2*t).sqrt) * 4^(2*t/3) := by
    calc
      t.centralBinom ≤ _ := hprod
      _ ≤ (2*t) ^ (2*t).sqrt * 4^(2*t/3) * (2*t)^(2*(2*t).sqrt) := Nat.mul_le_mul_left _ hpow
      _ = _ := by rw [mul_right_comm, ← pow_add, show (2*t).sqrt + 2*(2*t).sqrt = 3 * (2*t).sqrt by omega]
  have hlow := Nat.four_pow_lt_mul_centralBinom t (by omega)
  have hhigh := (Nat.mul_le_mul_left t hcentral).trans (by simpa only [mul_assoc] using strengthened_nat ht)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a204814.R1.H2.lean#L131-L145 (via LTS Wiki)
theorem tail_estimate (n x : ℕ) (hn : 10000 < n) (hx : n^2 < x) :
    primeCounting (2 * n) < primeCounting x - primeCounting (x / 2) := by
  let t := x / 2
  have hnx : n^2 ≤ 2*t := by dsimp [t]; omega
  have ht : 32768 ≤ t := by nlinarith [Nat.mul_self_le_mul_self (show 10000 ≤ n by omega)]
  have hs : n ≤ (2*t).sqrt := Nat.le_sqrt'.mpr hnx
  have hpi : primeCounting (2*n) ≤ 2*n := by
    rw [← primesLE_card_eq_primeCounting]
    apply le_trans (Finset.card_le_card (t := Icc 1 (2*n)) ?_) (by simp)
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(prime_of_mem_primesLE hp).one_lt.le, le_of_mem_primesLE hp⟩
  have countle : primeCounting (2*t) ≤ primeCounting x := monotone_primeCounting (by dsimp [t]; omega)
  have hcount := primes_in_doubled_interval ht
  change primeCounting (2*n) < primeCounting x - primeCounting t
  omega

end OMA.A204814Tail

open Nat Finset OMA.S_oeis_a194659

private def rankAt (x : ℕ) := primeCounting x - primeCounting (x / 2)

private theorem growthRank (n : ℕ) : ∃ r, ∀ x ≥ r, n < rankAt x := by
  obtain ⟨m, hm⟩ := Nat.surjective_primeCounting n
  let t := m + 10001
  refine ⟨t^2 + 1, fun x hx => lt_of_le_of_lt ?_
    (OMA.A204814Tail.tail_estimate t x (by unfold t; omega) hx)⟩
  rw [← hm]
  exact Nat.monotone_primeCounting (by unfold t; omega)

private lemma oneStep {k : ℕ} (h : 0 < k) :
    rankAt k ≤ rankAt (k-1) + 1 ∧ (rankAt (k-1) < rankAt k → k.Prime) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have hm := Nat.monotone_primeCounting (show i/2 ≤ (i+1)/2 by omega)
  have hc : primeCounting (i+1) = primeCounting i + if (i+1).Prime then 1 else 0 :=
    Nat.count_succ Nat.Prime (i+1)
  unfold rankAt
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  split at hc <;> grind

private lemma rankPrime {p : ℕ} (hp : p.Prime) :
    rankAt p = ((Ioo (p/2) p).filter Nat.Prime).card + 1 := by
  have h : p/2 < p := Nat.div_lt_self hp.pos (by decide)
  have eq : (primesLE p \ primesLE (p/2)).erase p = (Ioo (p/2) p).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_sdiff, Nat.mem_primesLE, mem_filter, mem_Ioo]
    grind
  have hin : p ∈ primesLE p \ primesLE (p/2) := by simp [mem_primesLE, hp, h.not_ge]
  unfold rankAt
  rw [← primesLE_card_eq_primeCounting, ← primesLE_card_eq_primeCounting,
      ← card_sdiff_of_subset (primesLE_mono h.le), ← eq]
  exact (card_erase_add_one hin).symm

private theorem rankR (n : ℕ) : rankAt (R n) = n := by
  let S := {r : ℕ | ∀ x ≥ r, n ≤ rankAt x}
  obtain ⟨r, hr⟩ := growthRank n
  have hs : S.Nonempty := ⟨r, fun x hx => (hr x hx).le⟩
  have hR : R n ∈ S := Nat.sInf_mem hs
  have hlo := hR _ (le_refl _)
  by_contra he
  have high : n < rankAt (R n) := by omega
  have hp : 0 < R n := by
    by_contra! hz
    simp [rankAt, Nat.eq_zero_of_le_zero hz] at high
  have hstep := (oneStep hp).1
  have hprev : R n - 1 ∈ S := by
    intro x hx
    rcases le_or_gt (R n) x with h | h
    · exact hR x h
    · rw [show x = R n - 1 by omega]
      omega
  have : R n ≤ R n - 1 := Nat.sInf_le hprev
  omega

private theorem rankG (n : ℕ) : rankAt (G n) = n := by
  classical
  by_cases hn : n = 0
  · subst n
    have h : G 0 = 0 := by
      unfold G
      have hzero : {p : ℕ | p.Prime ∧ ∀ x : ℕ, x ≤ p → x.Prime →
          ((Ioo (x / 2) x).filter Nat.Prime).card < 0} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro p hp
        exact Nat.not_lt_zero _ (hp.2 p le_rfl hp.1)
      rw [hzero]
      simp
    simp [rankAt, h]
  obtain ⟨r, hr⟩ := growthRank n
  let S := {x | n < rankAt x}
  let k := sInf S
  have hk : n < rankAt k := Nat.sInf_mem (show S.Nonempty from ⟨r, hr r le_rfl⟩)
  have hp : 0 < k := by
    by_contra! hz
    simp [rankAt, Nat.eq_zero_of_le_zero hz] at hk
  have earlier : ∀ x < k, rankAt x ≤ n := by
    intro x hx
    by_contra! hh
    exact hx.not_ge (Nat.sInf_le (show x ∈ S from hh))
  have hprec := earlier (k-1) (by omega)
  have hkprime := (oneStep hp).2 (hprec.trans_lt hk)
  have heq : rankAt (k-1) = n := by have := (oneStep hp).1; omega
  let P := primesLE (k-1)
  have hne : P.Nonempty := by
    unfold P
    rw [← card_pos, primesLE_card_eq_primeCounting]
    unfold rankAt at heq
    omega
  let p := P.max' hne
  have hmem := Nat.mem_primesLE.mp (P.max'_mem hne)
  change p ≤ k-1 ∧ p.Prime at hmem
  have he : G n = p := by
    unfold G
    apply IsGreatest.csSup_eq
    constructor
    · refine ⟨hmem.2, fun x hx hx' => ?_⟩
      have hi := earlier x (by omega)
      rw [rankPrime hx'] at hi
      omega
    · intro q hq
      apply P.le_max' q
      refine Nat.mem_primesLE.mpr ⟨?_, hq.1⟩
      by_contra! hqk
      have hbad := hq.2 k (by omega) hkprime
      rw [rankPrime hkprime] at hk
      omega
  have heP : primesLE p = P := by
    apply Subset.antisymm (primesLE_mono hmem.1)
    exact fun q hq => Nat.mem_primesLE.mpr ⟨P.le_max' q hq, prime_of_mem_primesLE hq⟩
  have heπ : primeCounting p = primeCounting (k-1) := by
    rw [← primesLE_card_eq_primeCounting, heP, ← primesLE_card_eq_primeCounting]
  have hm := monotone_primeCounting (show p/2 ≤ (k-1)/2 by omega)
  rw [he]
  have hi := earlier p (by omega)
  unfold rankAt at *
  omega

theorem OMA.solution : OMA.R_oeis_a194659_R1_H2_R1.H1 := by
  exact fun n => ⟨rankR n, rankG n⟩
