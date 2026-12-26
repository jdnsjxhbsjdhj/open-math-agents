import OMAReductions.R_oeis_a246052_R1

/-!
# Reduction R1 for OEIS A246052.R1.H2

Reduces `OMA.R_oeis_a246052_R1.H2` to two disjoint arithmetic branches after unconditionally
proving inside `main` that for `2 ≤ n` and `2 * n < p` (`p := A240978 n`):
1. `p.Prime` and `p ∣ A246053 n` (and hence `5 ≤ p`, `p ≠ 2`),
2. `p ≠ 2 * n + 1` (by von Staudt–Clausen and Fermat's Little Theorem: if `p = 2 * n + 1`,
   then `|B_{2n}|_p = p` and `|4^n - 2|_p = 1`, forcing `|r(⌈n/2⌉) r(⌊n/2⌋) / r(n)|_p ≤ 1/p < 1`,
   contradicting `p ∣ A246053 n`), so `2 * n + 1 < p`,
3. `padicNorm p ((4 : ℚ) ^ i - 2) = padicNorm p ((2 ^ (2 * i - 1) - 1 : ℕ) : ℚ)` for all `1 ≤ i`.

The two hypotheses separate the Mersenne-factor divisibility branch (`H1`: `p ∣ 2^(2*n-1) - 1`)
from the pure irregular-Bernoulli branch (`H2`: `¬ (p ∣ 2^(2*n-1) - 1)`, where the exponential
factor on the LHS evaluates to `1` and cancels out).
-/

namespace OMA.R_oeis_a246052_R1_H2_R1
open OMA.S_oeis_a246052 OMA.R_oeis_a246052_R1 Finset

/-- `H1` (Mersenne-factor branch): `p = A240978 n > 2*n + 1` is prime and divides `2^(2*n-1) - 1`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 0 < k → k < n → 2 * n + 1 < A240978 n →
    (A240978 n).Prime → A240978 n ∣ 2 ^ (2 * n - 1) - 1 →
    padicNorm (A240978 n) (bernoulli (2 * n)) *
      padicNorm (A240978 n) ((2 ^ (2 * n - 1) - 1 : ℕ) : ℚ) <
    (padicNorm (A240978 n) (bernoulli (2 * (n - k))) *
      padicNorm (A240978 n) ((2 ^ (2 * (n - k) - 1) - 1 : ℕ) : ℚ)) *
    (padicNorm (A240978 n) (bernoulli (2 * k)) *
      padicNorm (A240978 n) ((2 ^ (2 * k - 1) - 1 : ℕ) : ℚ))

/-- `H2` (Irregular Bernoulli branch): `p = A240978 n > 2*n + 1` is prime and does not divide
    `2^(2*n-1) - 1`, eliminating the exponential factor from the LHS. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 0 < k → k < n → 2 * n + 1 < A240978 n →
    (A240978 n).Prime → ¬ (A240978 n ∣ 2 ^ (2 * n - 1) - 1) →
    padicNorm (A240978 n) (bernoulli (2 * n)) <
    (padicNorm (A240978 n) (bernoulli (2 * (n - k))) *
      padicNorm (A240978 n) ((2 ^ (2 * (n - k) - 1) - 1 : ℕ) : ℚ)) *
    (padicNorm (A240978 n) (bernoulli (2 * k)) *
      padicNorm (A240978 n) ((2 ^ (2 * k - 1) - 1 : ℕ) : ℚ))

section

private lemma A240978_prime_and_dvd {n : ℕ} (hlt : 0 < A240978 n) :
    (A240978 n).Prime ∧ A240978 n ∣ A246053 n := by
  have hne : (A246053 n).primeFactors.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [A240978, hempty] at hlt
  obtain ⟨q, hq, hqeq⟩ := Finset.exists_mem_eq_sup (A246053 n).primeFactors hne id
  have hmem : A240978 n ∈ (A246053 n).primeFactors := by
    change A240978 n = q at hqeq
    rwa [hqeq]
  exact ⟨Nat.prime_of_mem_primeFactors hmem, Nat.dvd_of_mem_primeFactors hmem⟩

private lemma padicNorm_four_pow_sub_two_eq {p i : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hi : 1 ≤ i) :
    padicNorm p ((4 : ℚ) ^ i - 2) = padicNorm p ((2 ^ (2 * i - 1) - 1 : ℕ) : ℚ) := by
  have hfact : (4 : ℚ) ^ i - 2 = (2 : ℚ) * ((2 ^ (2 * i - 1) - 1 : ℕ) : ℚ) := by
    have hpow_pos : 1 ≤ 2 ^ (2 * i - 1) := Nat.one_le_two_pow
    have hsub : ((2 ^ (2 * i - 1) - 1 : ℕ) : ℚ) = (2 : ℚ) ^ (2 * i - 1) - 1 := by
      rw [Nat.cast_sub hpow_pos]
      push_cast
      rfl
    rw [hsub]
    have hexp : 2 * i = (2 * i - 1) + 1 := by omega
    calc (4 : ℚ) ^ i - 2
        = ((2 : ℚ) ^ 2) ^ i - 2 := by norm_num
      _ = (2 : ℚ) ^ (2 * i) - 2 := by rw [← pow_mul]
      _ = (2 : ℚ) ^ ((2 * i - 1) + 1) - 2 := by congr 2
      _ = (2 : ℚ) * ((2 : ℚ) ^ (2 * i - 1) - 1) := by rw [pow_succ]; ring
  rw [hfact, padicNorm.mul]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : padicNorm p (2 : ℚ) = 1 := by
    simpa using padicNorm.padicNorm_of_prime_of_ne (p := p) (q := 2) hp2
  rw [h2, one_mul]

private lemma padicNorm_bernoulli_le_one_of_lt {p i : ℕ} [Fact p.Prime]
    (hi : 1 ≤ i) (hlt : 2 * i < p - 1) :
    padicNorm p (bernoulli (2 * i)) ≤ 1 := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen i
  let S := (Finset.range (2 * i + 2)).filter (fun q => q.Prime ∧ q - 1 ∣ 2 * i)
  change (z : ℚ) = bernoulli (2 * i) + ∑ q ∈ S, (1 : ℚ) / q at hz
  have hEq : bernoulli (2 * i) = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / q := by linarith
  rw [hEq]
  refine (padicNorm.sub).trans (max_le (padicNorm.of_int z) ?_)
  refine padicNorm.sum_le' (fun q hq => ?_) zero_le_one
  simp only [S, Finset.mem_filter, Finset.mem_range] at hq
  have hpq : p ≠ q := by
    rintro rfl
    have hle : p - 1 ≤ 2 * i := Nat.le_of_dvd (by omega) hq.2.2
    omega
  have : Fact q.Prime := ⟨hq.2.1⟩
  rw [padicNorm.div, padicNorm.one, padicNorm.padicNorm_of_prime_of_ne hpq, div_one]

private lemma padicNorm_bernoulli_eq_p_of_eq {p n : ℕ} [Fact p.Prime]
    (hp_eq : p = 2 * n + 1) :
    padicNorm p (bernoulli (2 * n)) = p := by
  have hpP : p.Prime := Fact.out
  let S := (Finset.range (2 * n + 2)).filter (fun q => q.Prime ∧ q - 1 ∣ 2 * n)
  have hm' : p ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hpP, by rw [hp_eq]; simp⟩
  let t := ∑ q ∈ S.erase p, (1 : ℚ) / q
  have ht : padicNorm p t ≤ 1 := by
    apply padicNorm.sum_le' _ zero_le_one
    intro q hq
    have qP := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.1
    have : Fact q.Prime := ⟨qP⟩
    rw [padicNorm.div, padicNorm.one,
      padicNorm.padicNorm_of_prime_of_ne (Finset.ne_of_mem_erase hq).symm, div_one]
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen n
  have hsum : (1 : ℚ) / p + t = ∑ q ∈ S, (1 : ℚ) / q :=
    Finset.add_sum_erase S (fun q => (1 : ℚ) / q) hm'
  change (z : ℚ) = bernoulli (2 * n) + ∑ q ∈ S, (1 : ℚ) / q at hz
  have ha : padicNorm p ((z : ℚ) - t) ≤ 1 :=
    padicNorm.sub.trans (max_le (padicNorm.of_int z) ht)
  have hb : padicNorm p (-(1 / (p : ℚ))) = p := by
    rw [padicNorm.neg, padicNorm.div, padicNorm.one, padicNorm.padicNorm_p_of_prime]
    simp
  have hh : padicNorm p ((z : ℚ) - t) < padicNorm p (-(1 / (p : ℚ))) := by
    rw [hb]
    exact ha.trans_lt (by exact_mod_cast hpP.one_lt)
  have he : bernoulli (2 * n) = ((z : ℚ) - t) + -(1 / (p : ℚ)) := by linarith
  rw [he, padicNorm.add_eq_max_of_ne hh.ne, max_eq_right hh.le, hb]

private lemma padicNorm_nat_eq_one_of_not_dvd {p m : ℕ} [Fact p.Prime] (hnd : ¬ p ∣ m) :
    padicNorm p (m : ℚ) = 1 := by
  have hm0 : (m : ℚ) ≠ 0 := by
    intro h
    have : m = 0 := Nat.cast_eq_zero.mp h
    subst this
    exact hnd (dvd_zero p)
  rw [padicNorm.eq_zpow_of_nonzero hm0]
  have hv : padicValRat p (m : ℚ) = 0 := by
    rw [padicValRat.of_nat]
    exact_mod_cast padicValNat.eq_zero_of_not_dvd hnd
  simp [hv]

private lemma padicNorm_r_le_one_of_lt {p i : ℕ} [Fact p.Prime]
    (hi : 1 ≤ i) (hlt : 2 * i < p - 1) :
    padicNorm p (r i) ≤ 1 := by
  have hpP : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hfact_nd : ¬ p ∣ (2 * i).factorial := by
    rw [hpP.dvd_factorial]
    omega
  have h2_nd : ¬ p ∣ 2 := by
    intro hd
    have := Nat.le_of_dvd (by decide) hd
    omega
  unfold r
  rw [padicNorm.div, padicNorm.mul, padicNorm.mul, padicNorm.mul]
  have hsign : padicNorm p ((-1 : ℚ) ^ (i + 1)) = 1 := by
    rcases neg_one_pow_eq_or ℚ (i + 1) with h | h
    · rw [h, padicNorm.one]
    · rw [h, padicNorm.neg, padicNorm.one]
  have h2 : padicNorm p (2 : ℚ) = 1 := by
    simpa using padicNorm_nat_eq_one_of_not_dvd (p := p) (m := 2) h2_nd
  have hf : padicNorm p ((2 * i).factorial : ℚ) = 1 :=
    padicNorm_nat_eq_one_of_not_dvd hfact_nd
  rw [hsign, h2, hf, one_mul, one_mul, div_one]
  have hb := padicNorm_bernoulli_le_one_of_lt (p := p) hi hlt
  have hexp : padicNorm p ((4 : ℚ) ^ i - 2) ≤ 1 := by
    rw [padicNorm_four_pow_sub_two_eq hp2 hi]
    exact padicNorm.of_nat _
  exact mul_le_one₀ hb (padicNorm.nonneg _) hexp

private lemma A240978_ne_two_n_add_one {n : ℕ} (hn : 2 ≤ n) (_hlt : 2 * n < A240978 n) :
    A240978 n ≠ 2 * n + 1 := by
  intro hp_eq
  obtain ⟨hpP, hpdvd⟩ := A240978_prime_and_dvd (n := n) (by omega)
  set p := A240978 n
  have : Fact p.Prime := ⟨hpP⟩
  have hp5 : 5 ≤ p := by omega
  have hp2 : p ≠ 2 := by omega
  -- 1. padicNorm p (r n) = p
  have hrn : padicNorm p (r n) = p := by
    unfold r
    rw [padicNorm.div, padicNorm.mul, padicNorm.mul, padicNorm.mul]
    have hsign : padicNorm p ((-1 : ℚ) ^ (n + 1)) = 1 := by
      rcases neg_one_pow_eq_or ℚ (n + 1) with h | h
      · rw [h, padicNorm.one]
      · rw [h, padicNorm.neg, padicNorm.one]
    have h2 : padicNorm p (2 : ℚ) = 1 := by
      have h2_nd : ¬ p ∣ 2 := by intro hd; have := Nat.le_of_dvd (by decide) hd; omega
      simpa using padicNorm_nat_eq_one_of_not_dvd (p := p) (m := 2) h2_nd
    have hf : padicNorm p ((2 * n).factorial : ℚ) = 1 := by
      apply padicNorm_nat_eq_one_of_not_dvd
      rw [hpP.dvd_factorial]; omega
    have hb : padicNorm p (bernoulli (2 * n)) = p := padicNorm_bernoulli_eq_p_of_eq hp_eq
    have hexp : padicNorm p ((4 : ℚ) ^ n - 2) = 1 := by
      rw [padicNorm_four_pow_sub_two_eq hp2 (by omega)]
      apply padicNorm_nat_eq_one_of_not_dvd
      -- By Fermat's Little Theorem, 2^(p-1) ≡ 1 [MOD p]; if p ∣ 2^(2n-1) - 1 then
      -- 2^(2n-1) ≡ 1 [MOD p], so 2^(2n) ≡ 2 [MOD p], contradicting 2^(p-1) ≡ 1 [MOD p].
      intro hd
      have hflt : (2 : ZMod p) ^ (p - 1) = 1 := by
        apply ZMod.pow_card_sub_one_eq_one
        intro h0
        have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
        have := Nat.le_of_dvd (by decide) this
        omega
      have h1 : ((2 ^ (2 * n - 1) - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hd
      have h2m : (2 : ZMod p) ^ (2 * n - 1) = 1 := by
        have hpos : 1 ≤ 2 ^ (2 * n - 1) := Nat.one_le_two_pow
        have hcast : ((2 ^ (2 * n - 1) - 1 : ℕ) : ZMod p) = (2 : ZMod p) ^ (2 * n - 1) - 1 := by
          rw [Nat.cast_sub hpos]; push_cast; rfl
        rw [hcast, sub_eq_zero] at h1
        exact h1
      have hexp' : p - 1 = (2 * n - 1) + 1 := by omega
      rw [hexp', pow_succ, h2m, one_mul] at hflt
      have hsub : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr hflt
      norm_num at hsub
    rw [hsign, hb, hexp, h2, hf]
    ring
  -- 2. padicNorm p (r ((n+1)/2)) ≤ 1 and padicNorm p (r (n/2)) ≤ 1
  have hr1 : padicNorm p (r ((n + 1) / 2)) ≤ 1 :=
    padicNorm_r_le_one_of_lt (by omega) (by omega)
  have hr2 : padicNorm p (r (n / 2)) ≤ 1 :=
    padicNorm_r_le_one_of_lt (by omega) (by omega)
  -- 3. Therefore padicNorm p (r ((n+1)/2) * r (n/2) / r n) ≤ 1 / p < 1
  set q : ℚ := r ((n + 1) / 2) * r (n / 2) / r n
  have hq_norm : padicNorm p q ≤ 1 / (p : ℚ) := by
    dsimp [q]
    rw [padicNorm.div, padicNorm.mul, hrn]
    have hmul : padicNorm p (r ((n + 1) / 2)) * padicNorm p (r (n / 2)) ≤ 1 :=
      mul_le_one₀ hr1 (padicNorm.nonneg _) hr2
    have hp_pos : (0 : ℚ) < p := by exact_mod_cast hpP.pos
    exact div_le_div_of_nonneg_right hmul hp_pos.le
  have hq_lt1 : padicNorm p q < 1 := by
    have hp_gt1 : (1 : ℚ) < p := by exact_mod_cast hpP.one_lt
    have : (1 : ℚ) / p < 1 := (div_lt_one (by linarith)).mpr hp_gt1
    exact hq_norm.trans_lt this
  -- 4. Contradict p ∣ q.den = A246053 n (which implies padicNorm p q ≥ p > 1)
  have hq_ne : q ≠ 0 := by
    intro h0
    have hden1 : q.den = 1 := by rw [h0]; rfl
    change p ∣ q.den at hpdvd
    rw [hden1] at hpdvd
    exact hpP.not_dvd_one hpdvd
  have h_num_coprime : ¬ (p ∣ q.num.natAbs) := by
    intro hd
    have hcop := q.reduced
    have hgd : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hd hpdvd
    rw [hcop] at hgd
    exact hpP.not_dvd_one hgd
  have h_padic_ge : 1 < padicNorm p q := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq_eq, padicNorm.div]
    have hnum_one : padicNorm p (q.num : ℚ) = 1 := by
      have habs : padicNorm p (q.num : ℚ) = padicNorm p (q.num.natAbs : ℚ) := by
        rcases Int.natAbs_eq q.num with h | h
        · rw [h]; simp
        · rw [h]; simp [padicNorm.neg]
      rw [habs]
      exact padicNorm_nat_eq_one_of_not_dvd h_num_coprime
    have hden_lt : padicNorm p (q.den : ℚ) < 1 := by
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [padicNorm.eq_zpow_of_nonzero hden0]
      have hv : 0 < padicValRat p (q.den : ℚ) := by
        rw [padicValRat.of_nat]
        exact_mod_cast one_le_padicValNat_of_dvd q.den_nz hpdvd
      have hp_gt1 : (1 : ℚ) < p := by exact_mod_cast hpP.one_lt
      exact zpow_lt_one_of_neg₀ hp_gt1 (by omega)
    have hden_pos : 0 < padicNorm p (q.den : ℚ) := by
      rw [padicNorm.eq_zpow_of_nonzero (Nat.cast_ne_zero.mpr q.den_nz)]
      have hp_pos : (0 : ℚ) < p := by exact_mod_cast hpP.pos
      exact zpow_pos hp_pos _
    rw [hnum_one, one_lt_div hden_pos]
    exact hden_lt
  linarith

end

theorem main : H1 → H2 → OMA.R_oeis_a246052_R1.H2 := by
  intro h1 h2 n k hn hk0 hkn h2n
  obtain ⟨hpP, _⟩ := A240978_prime_and_dvd (n := n) (by omega)
  have hne : A240978 n ≠ 2 * n + 1 := A240978_ne_two_n_add_one hn h2n
  have hgt : 2 * n + 1 < A240978 n := by omega
  set p := A240978 n
  have : Fact p.Prime := ⟨hpP⟩
  have hp2 : p ≠ 2 := by omega
  dsimp only
  rw [padicNorm.mul, padicNorm.mul, padicNorm.mul,
    padicNorm_four_pow_sub_two_eq hp2 (by omega),
    padicNorm_four_pow_sub_two_eq hp2 (by omega),
    padicNorm_four_pow_sub_two_eq hp2 (by omega)]
  by_cases hm : p ∣ 2 ^ (2 * n - 1) - 1
  · exact h1 n k hn hk0 hkn hgt hpP hm
  · have h_one : padicNorm p ((2 ^ (2 * n - 1) - 1 : ℕ) : ℚ) = 1 :=
      padicNorm_nat_eq_one_of_not_dvd hm
    rw [h_one, mul_one]
    exact h2 n k hn hk0 hkn hgt hpP hm

end OMA.R_oeis_a246052_R1_H2_R1
