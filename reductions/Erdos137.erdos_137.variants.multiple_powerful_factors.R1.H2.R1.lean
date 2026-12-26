import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1

namespace OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1_H2_R1

/-- The contribution of any set of primes up to b is at most exponential in b. -/
def H1 : Prop :=
  ∀ (b : ℕ) (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p ∧ p ≤ b) →
    (∏ p ∈ s, p) ≤ 4 ^ b

/-- Uniform superexponential growth in the lower index of the product of
primes occurring exactly once in the binomial coefficient. This only asks
for fixed exponential bases, with no dependence on the size of the top
index in the lower bound. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ᶠ k in Filter.atTop, ∀ n : ℕ, k ^ 2 < n →
    ∃ s : Finset ℕ, C ^ k < (∏ p ∈ s, p) ∧
      ∀ p ∈ s, Nat.Prime p ∧ p ∣ n.choose k ∧ ¬ p ^ 2 ∣ n.choose k

theorem small_primes : H1 := by
  intro b s hs
  apply le_trans _ (primorial_le_four_pow b)
  unfold primorial
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hs p hp).2),
      (hs p hp).1⟩
  · exact fun p _ => Nat.zero_le p
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2.one_le

lemma lift_prime {t k p : ℕ} (hp : p.Prime) (hk : k < p)
    (hd : p ∣ (t + k).choose k) (hs : ¬ p ^ 2 ∣ (t + k).choose k) :
    ∃ x : ℕ, t < x ∧ x ≤ t + k ∧ p ∣ x ∧ ¬ p ^ 2 ∣ x := by
  have he : (∏ i ∈ Finset.range k, (t + 1 + i)) = k.factorial * (t + k).choose k := by
    rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
  have hprod : p ∣ ∏ i ∈ Finset.range k, (t + 1 + i) := by
    rw [he]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i : ℕ => t + 1 + i)).mp hprod
  have hik := Finset.mem_range.mp hi
  refine ⟨t + 1 + i, by omega, by omega, hpi, ?_⟩
  intro hsq
  have hfull := dvd_trans hsq (Finset.dvd_prod_of_mem (fun j : ℕ => t + 1 + j) hi)
  rw [he] at hfull
  have hc := (hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp (not_le.mpr hk))).pow_left 2
  exact hs (hc.dvd_of_dvd_mul_left hfull)

theorem main : H1 → H2 →
    OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1.H2 := by
  intro hsmall hgrowth a ha
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hgrowth (4 ^ (2 * a)))
  apply Filter.eventually_atTop.mpr
  refine ⟨a * (K + 1), ?_⟩
  intro b hb t _ ht
  let k := b / a
  have hk : K + 1 ≤ k := (Nat.le_div_iff_mul_le ha).mpr (by rw [Nat.mul_comm]; exact hb)
  have hkb : k ≤ b := Nat.div_le_self _ _
  have hbound : b ≤ 2 * a * k := by
    have hrem : b < (k + 1) * a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self k)
    exact hrem.le.trans (by nlinarith [Nat.mul_le_mul_right a (show 1 ≤ k by omega)])
  obtain ⟨s, hprod, hs⟩ := hK k (by omega) (t + k)
    (lt_of_le_of_lt (Nat.pow_le_pow_left hkb 2) ht)
  have hex : ∃ p ∈ s, b < p := by
    by_contra! h
    apply (not_le_of_gt hprod)
    rw [← pow_mul]
    exact (hsmall b s (fun p hp => ⟨(hs p hp).1, h p hp⟩)).trans
      (Nat.pow_le_pow_right (by decide) hbound)
  obtain ⟨p, hps, hbp⟩ := hex
  obtain ⟨hp, hd, hsq⟩ := hs p hps
  obtain ⟨x, hx, hx', hpx, hn⟩ := lift_prime hp (lt_of_le_of_lt hkb hbp) hd hsq
  exact ⟨x, p, hx, hx', hbp, hp, hpx, hn⟩

end OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1_H2_R1
