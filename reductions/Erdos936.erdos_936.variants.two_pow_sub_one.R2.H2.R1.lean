import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_sub_one_R2

open Filter Nat

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R2_H2_R1

/-- Only prime exponents are tested. The size condition is automatic by
the order of 2 modulo a prime divisor of a prime-index Mersenne number. -/
def H1 : Prop :=
  ∀ᶠ q : ℕ in atTop, q.Prime → ∃ p : ℕ, p.Prime ∧ q < p ∧
    p ∣ 2 ^ q - 1 ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1

/-- For each fixed prime base, the union over its powers has unbounded
non-Wieferich prime divisors. No eventual assertion on the levels is needed. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → ∀ B : ℕ, ∃ k p : ℕ, p.Prime ∧ B < p ∧
    p ∣ 2 ^ (q ^ k) - 1 ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1

/-- A smooth integer avoiding prescribed prime powers is bounded. -/
def H3 : Prop :=
  ∀ (B : ℕ) (k : ℕ → ℕ) (n : ℕ), n ≠ 0 →
    (∀ q ∈ n.primeFactors, q ≤ B) →
    (∀ q ∈ n.primeFactors, ¬ q ^ k q ∣ n) →
    n ≤ ∏ q ∈ Finset.range (B + 1), (q + 1) ^ k q

theorem smooth_bound : H3 := by
  intro B k n hn hs ha
  calc
    n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
      Nat.prod_primeFactors_pow_factorization hn
    _ ≤ ∏ q ∈ n.primeFactors, (q + 1) ^ k q := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro q hq
      have hp := Nat.prime_of_mem_primeFactors hq
      have hl := lt_of_not_ge (fun h => ha q hq ((hp.pow_dvd_iff_le_factorization hn).mpr h))
      exact (Nat.pow_le_pow_right hp.pos hl.le).trans (Nat.pow_le_pow_left (Nat.le_succ q) _)
    _ ≤ _ := by
      apply Finset.prod_le_prod_of_subset_of_one_le
      · exact fun q hq => Finset.mem_range.mpr (Nat.lt_succ_of_le (hs q hq))
      · exact fun _ _ => Nat.zero_le _
      · intro q _ _
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)

lemma lift_factor {p d n : ℕ} (h : p ∣ 2 ^ d - 1) (hd : d ∣ n) :
    p ∣ 2 ^ n - 1 := by
  obtain ⟨m, rfl⟩ := hd
  have he := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n := d))).mpr h
  apply (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
  simpa only [one_pow, pow_mul] using he.pow m

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R2.H2 := by
  intro h1 h2 h3
  obtain ⟨B, hb⟩ := eventually_atTop.1 h1
  choose! k p hw using fun (q : ℕ) (hq : q.Prime) => h2 q hq B
  filter_upwards [eventually_gt_atTop (∏ q ∈ Finset.range (B + 1), (q + 1) ^ k q),
    eventually_ne_atTop 0] with n hn hn0
  by_cases hs : ∀ q ∈ n.primeFactors, q ≤ B
  · have hex := mt (h3 B k n hn0 hs) (not_le.mpr hn)
    push Not at hex
    obtain ⟨q, hq, hd⟩ := hex
    obtain ⟨hp, hlt, hf, hw'⟩ := hw q (Nat.prime_of_mem_primeFactors hq)
    exact ⟨p q, hp, lift_factor hf hd, fun h =>
      (not_le.mpr hlt) (hs _ (Nat.mem_primeFactors.mpr ⟨hp, h, hn0⟩)), hw'⟩
  · push Not at hs
    obtain ⟨r, hr, hbr⟩ := hs
    have hne : n.primeFactors.Nonempty := ⟨r, hr⟩
    have hq := Finset.max'_mem n.primeFactors hne
    obtain ⟨s, hp, hlt, hf, hw'⟩ := hb _ (hbr.le.trans (Finset.le_max' _ r hr))
      (Nat.prime_of_mem_primeFactors hq)
    exact ⟨s, hp, lift_factor hf (Nat.dvd_of_mem_primeFactors hq), fun h =>
      (not_le.mpr hlt) (Finset.le_max' _ s (Nat.mem_primeFactors.mpr ⟨hp, h, hn0⟩)), hw'⟩

end OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R2_H2_R1
