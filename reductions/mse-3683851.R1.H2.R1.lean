import OMAReductions.R_mse_3683851_R1

-- Reduction mse-3683851.R1.H2.R1 of step mse-3683851.R1.H2.
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- Proved here: the whole range lcm(1, …, k - 1) < n. The classical argument leaves a term m of the
-- run whose every prime-power part p ^ v is at most k - 1; such a p ^ v divides lcm(1, …, k - 1),
-- so m divides it as well, and m is at most lcm(1, …, k - 1) (about e ^ k, far below (k - 1) ^ (k - 1)).
-- Left open: k ^ 2 < n ≤ lcm(1, …, k - 1), split into the finite window k ≤ 11 (then n ≤ 2520)
-- and the core 12 ≤ k.

namespace OMA.R_mse_3683851_R1_H2_R1

/-- Finite window: at most 11 consecutive composites starting at `n`
with `k ^ 2 < n ≤ 2520`. -/
def H1 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n → n ≤ 2520 → k ≤ 11 →
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card

/-- Remaining core: `12 ≤ k` and `k ^ 2 < n ≤ lcm(1, …, k - 1)`. -/
def H2 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id → 12 ≤ k →
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card

lemma lcm_ne_zero (k : ℕ) : (Finset.Icc 1 (k - 1)).lcm id ≠ 0 := by
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  obtain ⟨x, hx, hx0⟩ := h
  have h1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
  simp only [id] at hx0
  omega

lemma lcm_le_small : ∀ k : ℕ, k ≤ 11 → (Finset.Icc 1 (k - 1)).lcm id ≤ 2520 := by
  intro k hk
  interval_cases k <;> decide +kernel

/-- The classical argument with the sharper bound: if `lcm(1, …, k - 1) < n` then the product of
`n, …, n + k - 1` has at least `k` distinct prime factors. -/
lemma large_lcm (n k : ℕ) (hpos : ∀ i < k, 1 < n + i)
    (hn : (Finset.Icc 1 (k - 1)).lcm id < n) :
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card := by
  classical
  set P := ∏ i ∈ Finset.range k, (n + i) with hP
  set S := P.primeFactors with hS
  set L := (Finset.Icc 1 (k - 1)).lcm id with hLdef
  have hL0 : L ≠ 0 := lcm_ne_zero k
  by_contra hlt'
  have hlt : S.card < k := Nat.lt_of_not_le hlt'
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hlt
    · exact h
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  have hmax : ∀ p : ℕ, ∃ j ∈ Finset.range k,
      ∀ j' ∈ Finset.range k, (n + j').factorization p ≤ (n + j).factorization p := by
    intro p
    exact Finset.exists_max_image (Finset.range k) (fun j => (n + j).factorization p) hne
  choose J hJmem hJmax using hmax
  have hcard : (S.image J).card < (Finset.range k).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le hlt
  obtain ⟨i, hi, hiJ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hik : i < k := Finset.mem_range.mp hi
  set m := n + i with hm
  have hm1 : 1 < m := hpos i hik
  have hm0 : m ≠ 0 := by omega
  have hmP : m ∣ P := Finset.dvd_prod_of_mem _ hi
  have hP0 : P ≠ 0 := by
    rw [hP, Finset.prod_ne_zero_iff]
    intro a ha
    have := hpos a (Finset.mem_range.mp ha)
    omega
  have hsub : m.primeFactors ⊆ S := Nat.primeFactors_mono hmP hP0
  have hbound : ∀ p ∈ m.primeFactors, p ^ m.factorization p ≤ k - 1 := by
    intro p hp
    have hpS : p ∈ S := hsub hp
    have hJi : J p ≠ i := by
      intro h
      exact hiJ (Finset.mem_image.mpr ⟨p, hpS, h⟩)
    have hJk : J p < k := Finset.mem_range.mp (hJmem p)
    have hle : m.factorization p ≤ (n + J p).factorization p := hJmax p i hi
    have hd1 : p ^ m.factorization p ∣ n + i := Nat.ordProj_dvd m p
    have hd2 : p ^ m.factorization p ∣ n + J p :=
      (Nat.pow_dvd_pow p hle).trans (Nat.ordProj_dvd (n + J p) p)
    exact OMA.R_mse_3683851_R1.pow_le_of_dvd_two hik hJk (Ne.symm hJi) hd1 hd2
  have hdvd : m ∣ L := by
    rw [← Nat.factorization_prime_le_iff_dvd hm0 hL0]
    intro p hp
    by_cases hpm : p ∈ m.primeFactors
    · have hq : p ^ m.factorization p ∣ L := by
        have hmem : p ^ m.factorization p ∈ Finset.Icc 1 (k - 1) := by
          rw [Finset.mem_Icc]
          exact ⟨Nat.one_le_pow _ _ hp.pos, hbound p hpm⟩
        exact Finset.dvd_lcm (f := id) hmem
      exact (hp.pow_dvd_iff_le_factorization hL0).mp hq
    · have h0 : m.factorization p = 0 := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpm
        exact hpm
      rw [h0]
      exact Nat.zero_le _
  have hmL : m ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hdvd
  omega

theorem main : H1 → H2 → OMA.R_mse_3683851_R1.H2 := by
  intro h1 h2 n k h hsq _hbig
  by_cases hL : n ≤ (Finset.Icc 1 (k - 1)).lcm id
  · by_cases hk : k ≤ 11
    · exact h1 n k h hsq (le_trans hL (lcm_le_small k hk)) hk
    · exact h2 n k h hsq hL (by omega)
  · exact large_lcm n k (fun i hi => (h i hi).1) (Nat.lt_of_not_le hL)

end OMA.R_mse_3683851_R1_H2_R1
