import OMAReductions.R_oeis_a024677_R1

/-!
# An unbounded-gap reduction for A024677 (p ≥ 5)

Source: https://oeis.org/A024677
Credit: @huynd2210

Unlike reduction R1, which prescribes a fixed prime gap of length 12 and uses two
auxiliary primes to sieve the interior, this reduction removes all bounded-gap
assumptions. For a prime `p ≥ 5`, setting `D = 2 * ∏_{l < p prime} l` guarantees that
whenever consecutive primes `p < x < y` satisfy `D ∣ (y - x)` and `p ∣ (x + y)`, the
midpoint `(x + y) / 2` is divisible by `p` and coprime to every prime below `p`, so
`((x + y) / 2).minFac = p`.

We split `OMA.R_oeis_a024677_R1.H2` into:
* `H1`: existence of such a gap modulus `D` coprime to `p` (proved unconditionally below
  as `primorial_modulus`);
* `H2`: for every prime `p ≥ 5` and positive `D` with `¬ p ∣ D`, infinitely many
  consecutive primes have gap divisible by `D` and sum divisible by `p` (a Shiu-type
  gap divisibility condition paired with a single sum congruence).

We also prove that `H2` (and hence the target) follows from consecutive primes hitting
involution residue pairs `(1, b) mod M` with `b * b ≡ 1 [MOD M]`, and in particular from
the qualitative Lemke Oliver-Soundararajan conjecture on consecutive primes in arbitrary
coprime residue pairs `(a, b) mod M`. Finally, we prove the exact modular
characterization of `a n = p` for `p < Nat.nth Nat.Prime n`.
-/

namespace OMA.R_oeis_a024677_R1_H2_R2

open OMA.S_oeis_a024677

/-- Existence of a positive gap modulus `D` not divisible by `p` that, together with
`p ∣ x + y`, forces `p` to be the least prime factor of `(x + y) / 2` for all primes
`p < x < y`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∃ D : ℕ, 0 < D ∧ ¬ p ∣ D ∧
      ∀ x y : ℕ, x.Prime → y.Prime → p < x → x < y →
        D ∣ (y - x) → p ∣ (x + y) → ((x + y) / 2).minFac = p

/-- Unbounded-gap Shiu-plus-sum core: for every prime `p ≥ 5` and positive modulus `D`
not divisible by `p`, infinitely many consecutive primes have gap divisible by `D` and
sum divisible by `p`. -/
def H2 : Prop :=
  ∀ p D : ℕ, p.Prime → 5 ≤ p → 0 < D → ¬ p ∣ D →
    {n : ℕ | D ∣ (Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n) ∧
             p ∣ (Nat.nth Nat.Prime n + Nat.nth Nat.Prime (n + 1))}.Infinite

lemma nth_prime_gt_index (n : ℕ) : n < Nat.nth Nat.Prime n := by
  induction n with
  | zero =>
    rw [Nat.nth_prime_zero_eq_two]
    decide
  | succ n ih =>
    have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
    omega

theorem main : H1 → H2 → OMA.R_oeis_a024677_R1.H2 := by
  intro h1 h2 p hp h5
  obtain ⟨D, hDpos, hpD, hforce⟩ := h1 p hp h5
  have hinf := h2 p D hp h5 hDpos hpD
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, ⟨hdvd_sub, hdvd_add⟩, hgt⟩ := Set.infinite_iff_exists_gt.mp hinf (max N p)
  have hn_lt : n < Nat.nth Nat.Prime n := nth_prime_gt_index n
  have hxy : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  refine ⟨n, ⟨by omega, ?_⟩, by omega⟩
  exact hforce _ _ (Nat.prime_nth_prime n) (Nat.prime_nth_prime (n + 1))
    (by omega) hxy hdvd_sub hdvd_add

/-- Unconditional proof of `H1` using the doubled primorial `D = 2 * ∏_{l < p prime} l`. -/
theorem primorial_modulus : H1 := by
  intro p hp h5
  let S := (Finset.range p).filter Nat.Prime
  let P := ∏ l ∈ S, l
  have hPpos : 0 < P := Finset.prod_pos fun l hl => (Finset.mem_filter.mp hl).2.pos
  refine ⟨2 * P, by omega, ?_, ?_⟩
  · intro h
    rcases hp.dvd_mul.mp h with h2 | hP
    · have := Nat.le_of_dvd (by decide) h2
      omega
    · rw [Prime.dvd_finsetProd_iff hp.prime] at hP
      obtain ⟨l, hl, hpl⟩ := hP
      have hlt : l < p := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
      have hlpos : 0 < l := (Finset.mem_filter.mp hl).2.pos
      have := Nat.le_of_dvd hlpos hpl
      omega
  · intro x y hx hy hpx hxy hsub hadd
    have hx_odd : x % 2 = 1 := by rcases hx.eq_two_or_odd with h | h <;> omega
    have hy_odd : y % 2 = 1 := by rcases hy.eq_two_or_odd with h | h <;> omega
    have hmid2 : 2 * ((x + y) / 2) = x + y := by omega
    have hp_mid : p ∣ (x + y) / 2 := by
      rw [← hmid2] at hadd
      rcases hp.dvd_mul.mp hadd with h2 | hm
      · have := Nat.le_of_dvd (by decide) h2
        omega
      · exact hm
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hp_mid)
    by_contra! hlt
    let l := ((x + y) / 2).minFac
    have hl : l.Prime := Nat.minFac_prime (by omega)
    have hldvd : l ∣ (x + y) / 2 := Nat.minFac_dvd _
    have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hl⟩
    have hlP : l ∣ P := Finset.dvd_prod_of_mem (fun j => j) hlS
    obtain ⟨k, hk⟩ := hsub
    have hmid_eq : (x + y) / 2 = x + P * k := by
      have hk' : y - x = 2 * (P * k) := by rw [hk, mul_assoc]
      omega
    rw [hmid_eq] at hldvd
    have hlx : l ∣ x := (Nat.dvd_add_left (dvd_mul_of_dvd_left hlP k)).mp hldvd
    rcases (Nat.dvd_prime hx).mp hlx with h1 | hxeq
    · exact hl.ne_one h1
    · omega

/-- Only the unbounded-gap Shiu-plus-sum core `H2` remains open. -/
theorem gap_sum_suffices : H2 → OMA.R_oeis_a024677_R1.H2 := main primorial_modulus

/-- Consecutive primes hitting `(1, b) mod M` for an involution `b * b ≡ 1 [MOD M]`
imply `H2`. -/
theorem of_involution_pairs
    (pairs : ∀ M b : ℕ, 0 < M → b * b ≡ 1 [MOD M] →
      {n : ℕ | Nat.nth Nat.Prime n ≡ 1 [MOD M] ∧
               Nat.nth Nat.Prime (n + 1) ≡ b [MOD M]}.Infinite) :
    H2 := by
  intro p D hp h5 hDpos hpD
  have hcop : p.Coprime D := hp.coprime_iff_not_dvd.mpr hpD
  obtain ⟨b, hb_p, hb_D⟩ := Nat.chineseRemainder hcop (p - 1) 1
  have hMpos : 0 < p * D := Nat.mul_pos hp.pos hDpos
  have hb2_p : b * b ≡ 1 [MOD p] := by
    have h1 : b * b ≡ (p - 1) * (p - 1) [MOD p] := hb_p.mul hb_p
    have h2 : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
      zify [show 1 ≤ p by omega, show 2 ≤ p by omega]
      ring
    refine h1.trans ?_
    rw [h2, Nat.ModEq, Nat.mul_add_mod]
  have hb2_D : b * b ≡ 1 [MOD D] := by simpa using hb_D.mul hb_D
  have hb2 : b * b ≡ 1 [MOD p * D] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hb2_p, hb2_D⟩
  apply (pairs (p * D) b hMpos hb2).mono
  rintro n ⟨hn1, hn2⟩
  have hq_le : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)).le
  have h1D : Nat.nth Nat.Prime n ≡ 1 [MOD D] := hn1.of_dvd (dvd_mul_left D p)
  have h2D : Nat.nth Nat.Prime (n + 1) ≡ 1 [MOD D] :=
    (hn2.of_dvd (dvd_mul_left D p)).trans hb_D
  have h1p : Nat.nth Nat.Prime n ≡ 1 [MOD p] := hn1.of_dvd (dvd_mul_right p D)
  have h2p : Nat.nth Nat.Prime (n + 1) ≡ p - 1 [MOD p] :=
    (hn2.of_dvd (dvd_mul_right p D)).trans hb_p
  refine ⟨?_, ?_⟩
  · exact (Nat.modEq_iff_dvd' hq_le).mp (h1D.trans h2D.symm)
  · have hsum : Nat.nth Nat.Prime n + Nat.nth Nat.Prime (n + 1) ≡ 1 + (p - 1) [MOD p] :=
      h1p.add h2p
    rw [show 1 + (p - 1) = p by omega] at hsum
    exact Nat.modEq_zero_iff_dvd.mp (hsum.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

/-- The qualitative Lemke Oliver-Soundararajan conjecture on consecutive primes in
arbitrary coprime residue pairs `(a, b) mod M` implies `OMA.R_oeis_a024677_R1.H2`. -/
theorem of_residue_pairs
    (pairs : ∀ M a b : ℕ, 0 < M → a.Coprime M → b.Coprime M →
      {n : ℕ | Nat.nth Nat.Prime n ≡ a [MOD M] ∧
               Nat.nth Nat.Prime (n + 1) ≡ b [MOD M]}.Infinite) :
    OMA.R_oeis_a024677_R1.H2 := by
  apply gap_sum_suffices
  apply of_involution_pairs
  intro M b hM hb2
  have hb_cop : b.Coprime M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hgM : Nat.gcd b M ∣ M := Nat.gcd_dvd_right b M
    have hgb : Nat.gcd b M ∣ b * b := dvd_mul_of_dvd_left (Nat.gcd_dvd_left b M) b
    have hmod : b * b ≡ 1 [MOD Nat.gcd b M] := hb2.of_dvd hgM
    have h1 : Nat.gcd b M ∣ 1 := by
      have : b * b % Nat.gcd b M = 0 := Nat.mod_eq_zero_of_dvd hgb
      rw [Nat.ModEq, this] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod.symm
    exact Nat.eq_one_of_dvd_one h1
  exact pairs M 1 b hM (Nat.coprime_one_left M) hb_cop

/-- Exact modular characterization of `a n = p` once `p < Nat.nth Nat.Prime n`. -/
theorem exact_residue_characterization (p n : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hn : p < Nat.nth Nat.Prime n) :
    a n = p ↔
      Nat.nth Nat.Prime n % 4 = Nat.nth Nat.Prime (n + 1) % 4 ∧
      (∀ l : ℕ, l.Prime → 3 ≤ l → l < p →
        ¬ l ∣ (Nat.nth Nat.Prime n + Nat.nth Nat.Prime (n + 1))) ∧
      p ∣ (Nat.nth Nat.Prime n + Nat.nth Nat.Prime (n + 1)) := by
  set x := Nat.nth Nat.Prime n
  set y := Nat.nth Nat.Prime (n + 1)
  have hx : x.Prime := Nat.prime_nth_prime n
  have hy : y.Prime := Nat.prime_nth_prime (n + 1)
  have hxy : x < y := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  have hx_odd : x % 2 = 1 := by rcases hx.eq_two_or_odd with h | h <;> omega
  have hy_odd : y % 2 = 1 := by rcases hy.eq_two_or_odd with h | h <;> omega
  have hmid2 : 2 * ((x + y) / 2) = x + y := by omega
  have hodd_dvd : ∀ q : ℕ, q.Prime → 3 ≤ q → (q ∣ (x + y) / 2 ↔ q ∣ x + y) := by
    intro q hq hq3
    constructor
    · intro h
      rw [← hmid2]
      exact dvd_mul_of_dvd_right h 2
    · intro h
      rw [← hmid2] at h
      rcases hq.dvd_mul.mp h with h2 | hm
      · have := Nat.le_of_dvd (by decide) h2
        omega
      · exact hm
  have h2_iff : ¬ 2 ∣ (x + y) / 2 ↔ x % 4 = y % 4 := by omega
  change ((x + y) / 2).minFac = p ↔ _
  constructor
  · intro hmin
    have hp_mid : p ∣ (x + y) / 2 := hmin ▸ Nat.minFac_dvd ((x + y) / 2)
    refine ⟨h2_iff.mp ?_, ?_, (hodd_dvd p hp (by omega)).mp hp_mid⟩
    · intro h2
      have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) h2
      omega
    · intro l hl hl3 hlp hl_sum
      have hl_mid : l ∣ (x + y) / 2 := (hodd_dvd l hl hl3).mpr hl_sum
      have := Nat.minFac_le_of_dvd hl.two_le hl_mid
      omega
  · rintro ⟨hmod4, hno, hp_sum⟩
    have hp_mid : p ∣ (x + y) / 2 := (hodd_dvd p hp (by omega)).mpr hp_sum
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hp_mid)
    by_contra! hlt
    let l := ((x + y) / 2).minFac
    have hl : l.Prime := Nat.minFac_prime (by omega)
    have hldvd : l ∣ (x + y) / 2 := Nat.minFac_dvd _
    rcases hl.eq_two_or_odd with h2 | hodd
    · rw [h2] at hldvd
      exact h2_iff.mpr hmod4 hldvd
    · have hl3 : 3 ≤ l := by have := hl.two_le; omega
      exact hno l hl hl3 hlt ((hodd_dvd l hl hl3).mp hldvd)

end OMA.R_oeis_a024677_R1_H2_R2
