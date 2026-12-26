import OMAReductions.R_oeis_a306761_R1

-- Reduction oeis-a306761.R1.H1.R2 of step oeis-a306761.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a306761_R1_H1_R2

open OMA.S_oeis_a306761

-- H1 is established in this file. Only n ≥ 13 remains for odd minima.
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → n ≤ 12 → k ∈ S n → Odd k → ∃ t ∈ S n, t < k

def H2 : Prop :=
  ∀ n k : ℕ, 13 ≤ n → k ∈ S n → Odd k → ∃ t ∈ S n, t < k

theorem main : H1 → H2 → OMA.R_oeis_a306761_R1.H1 := by
  intro small large n k hn hk ho
  by_cases h : n ≤ 12
  · exact small n k hn h hk ho
  · exact large n k (by omega) hk ho


theorem support_cases {k n : ℕ} (hn : 1 < n) (hk : k ∈ S n) (ho : Odd k) :
    (∃ s : Finset ℕ, s.card = n-1 ∧ (∀ p ∈ s, p.Prime ∧ 5 ≤ p) ∧
      (27 * ∏ p ∈ s, p) ∣ k ∧ 3 ∈ k.primeFactors ∧ s ⊆ k.primeFactors) ∨
    (∃ s : Finset ℕ, s.card = n ∧ (∀ p ∈ s, p.Prime ∧ 19 ≤ p) ∧
      (∏ p ∈ s, p) ∣ k ∧ s ⊆ k.primeFactors) := by
  obtain ⟨hcard, heq⟩ := hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hcard
    omega
  have hmod (p : ℕ) (hp : p ∈ k.primeFactors) : k / p ≡ k [MOD 9] := by
    have hh := Nat.modEq_nine_digits_sum (k / p)
    rw [heq p hp] at hh
    exact hh.trans (Nat.modEq_nine_digits_sum k).symm
  by_cases h3 : 3 ∣ k
  · have hm : 3 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hk0⟩
    have h27 : 27 ∣ k := by
      have hh := hmod 3 hm
      unfold Nat.ModEq at hh
      omega
    let s := k.primeFactors.erase 3
    have hsub : s ⊆ k.primeFactors := Finset.erase_subset _ _
    have hprod : (∏ p ∈ s, p) ∣ k :=
      (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd k)
    have hcop : Nat.Coprime 27 (∏ p ∈ s, p) := by
      change Nat.Coprime (3^3) (∏ p ∈ s, p)
      apply Nat.Coprime.pow_left
      apply Nat.coprime_prod_right_iff.mpr
      intro p hp
      exact (Nat.coprime_primes Nat.prime_three (Nat.prime_of_mem_primeFactors (hsub hp))).mpr
        (Finset.mem_erase.mp hp).1.symm
    refine Or.inl ⟨s, ?_, ?_, hcop.mul_dvd_of_dvd_of_dvd h27 hprod, hm, hsub⟩
    · exact (Finset.card_erase_of_mem hm).trans (by rw [hcard])
    · intro p hp
      obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp (hsub hp)
      refine ⟨hpr, ?_⟩
      have hl := hpr.two_le
      have hne := (Finset.mem_erase.mp hp).1
      obtain ⟨j, hj⟩ := ho.of_dvd_nat hd
      omega
  · refine Or.inr ⟨k.primeFactors, hcard, ?_, Nat.prod_primeFactors_dvd k, Finset.Subset.refl _⟩
    intro p hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hcop : Nat.Coprime 9 k :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2
    have hp1 : p ≡ 1 [MOD 9] := by
      apply Nat.ModEq.cancel_right_of_coprime hcop
      rw [one_mul]
      exact ((hmod p hp).symm.mul_left p).trans (by rw [Nat.mul_div_cancel' hd])
    refine ⟨hpr, ?_⟩
    have hl := hpr.two_le
    obtain ⟨j, hj⟩ := ho.of_dvd_nat hd
    unfold Nat.ModEq at hp1
    omega

/- Replacing even one prime in the initial segment increases the product
by at least the ratio of the first omitted prime to the last included one. -/
theorem product_gap (s t : Finset ℕ) (a b : ℕ) (hc : s.card = t.card)
    (hab : a ≤ b) (ht : ∀ p ∈ t, p ≤ a) (hs : ∀ p ∈ s, p ∉ t → b ≤ p) :
    s = t ∨ b * (∏ p ∈ t, p) ≤ a * (∏ p ∈ s, p) := by
  by_cases h : s = t
  · exact .inl h
  right
  let u := s ∩ t
  have hus : u ⊆ s := Finset.inter_subset_left
  have hut : u ⊆ t := Finset.inter_subset_right
  have hu : u.card < s.card := by
    apply Finset.card_lt_card
    refine ⟨hus, fun hs' => ?_⟩
    exact h (Finset.eq_of_subset_of_card_le (hs'.trans hut) hc.ge)
  obtain ⟨m,hm⟩ : ∃ m, s.card - u.card = m+1 := ⟨s.card-u.card-1, by omega⟩
  have h₁ : (∏ p ∈ t \ u, p) ≤ a^(m+1) := by
    rw [← hm,hc,← Finset.card_sdiff_of_subset hut]
    exact Finset.prod_le_pow_card _ _ _ (fun p hp => ht p (Finset.mem_sdiff.mp hp).1)
  have h₂ : b^(m+1) ≤ ∏ p ∈ s \ u, p := by
    rw [← hm,← Finset.card_sdiff_of_subset hus]
    apply Finset.pow_card_le_prod
    intro p hp
    obtain ⟨hp,hu⟩ := Finset.mem_sdiff.mp hp
    exact hs p hp (fun ht' => hu (Finset.mem_inter.mpr ⟨hp,ht'⟩))
  rw [← Finset.prod_sdiff hut, ← Finset.prod_sdiff hus, ← mul_assoc, ← mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ b * a^(m+1) := Nat.mul_le_mul_left b h₁
    _ = a * b * a^m := by ring
    _ ≤ a * b * b^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)
    _ = a * b^(m+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left a h₂


-- Candidate values from OEIS A306761 by Michel Lagneau, including
-- Giovanni Resta's value at n = 9 and candidate at n = 10.
-- https://oeis.org/A306761
-- The candidates for n = 11 and 12 come from a numerical search.
private theorem witness_of_primes {k n : ℕ} (ps : List ℕ)
    (h : ps.prod = k ∧ (∀ p ∈ ps, Nat.Prime p) ∧ ps.toFinset.card = n ∧
        ∀ p ∈ ps, (Nat.digits 10 (k / p)).sum = (Nat.digits 10 k).sum) :
    k ∈ S n := by
  obtain ⟨hk, hps, hn, hd⟩ := h
  have heq : k.primeFactors = ps.toFinset :=
    List.toFinset_eq_of_perm _ _ (Nat.primeFactorsList_unique hk hps).symm
  simp only [S, Set.mem_ofPred_eq, heq, List.mem_toFinset]
  exact ⟨hn, hd⟩

theorem witness2 : 54 ∈ S 2 := by
  apply witness_of_primes [2, 3, 3, 3]
  decide +kernel

theorem witness3 : 270 ∈ S 3 := by
  apply witness_of_primes [2, 3, 3, 3, 5]
  decide +kernel

theorem witness4 : 4158 ∈ S 4 := by
  apply witness_of_primes [2, 3, 3, 3, 7, 11]
  decide +kernel

theorem witness5 : 20790 ∈ S 5 := by
  apply witness_of_primes [2, 3, 3, 3, 5, 7, 11]
  decide +kernel

theorem witness6 : 270270 ∈ S 6 := by
  apply witness_of_primes [2, 3, 3, 3, 5, 7, 11, 13]
  decide +kernel

theorem witness7 : 36506106 ∈ S 7 := by
  apply witness_of_primes [2, 3, 3, 3, 7, 13, 17, 19, 23]
  decide +kernel

theorem witness8 : 464053590 ∈ S 8 := by
  apply witness_of_primes [2, 3, 3, 3, 5, 7, 11, 13, 17, 101]
  decide +kernel

theorem witness9 : 18621166410 ∈ S 9 := by
  apply witness_of_primes [2, 3, 3, 3, 5, 7, 11, 17, 19, 47, 59]
  decide +kernel

theorem witness10 : 1069808930190 ∈ S 10 := by
  apply witness_of_primes [2, 3, 3, 3, 5, 7, 7, 11, 13, 17, 29, 31, 37]
  decide +kernel

theorem witness11 : 7361162638830 ∈ S 11 := by
  apply witness_of_primes [2, 3, 3, 3, 5, 7, 11, 13, 17, 19, 37, 43, 53]
  decide +kernel

theorem witness12 : 161432008567830 ∈ S 12 := by
  apply witness_of_primes [2, 3, 3, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 53]
  decide +kernel

/- A certificate compares an even witness with the first possible odd
support, then with the least possible replacement of a prime. In the
one exceptional case the first product fails the division-by-5 test. -/
theorem beat_odd {n k w : ℕ} (hn : 1 < n) (hk : k ∈ S n) (ho : Odd k)
    (hw : w ∈ S n) (t : Finset ℕ) (a b : ℕ)
    (cert : a ≤ b ∧ t.card = n-1 ∧ (∀ p ∈ t, p ≤ a) ∧
        (∀ p : Fin b, Nat.Prime p.val → 5 ≤ p.val → p.val ∈ t) ∧
        w < 19^n ∧ a*w < b*(27 * ∏ p ∈ t, p) ∧
        (w < 27 * ∏ p ∈ t, p ∨
          (w < 2*(27 * ∏ p ∈ t, p) ∧ 5 ∈ t ∧
          (Nat.digits 10 ((27 * ∏ p ∈ t, p) / 5)).sum ≠
          (Nat.digits 10 (27 * ∏ p ∈ t, p)).sum))) : w ∈ S n ∧ w < k := by
  refine ⟨hw,?_⟩
  obtain ⟨hab,hc,ht,hall,h19,hgap,hbase⟩ := cert
  have hk0 : 0 < k := ho.pos
  rcases support_cases hn hk ho with ⟨s,hs,hp,hd,_,hsub⟩ | ⟨s,hs,hp,hd,_⟩
  · have houtside : ∀ p ∈ s, p ∉ t → b ≤ p := by
      intro p hps hpt
      by_contra! h
      exact hpt (hall ⟨p,h⟩ (hp p hps).1 (hp p hps).2)
    rcases product_gap s t a b (hs.trans hc.symm) hab ht houtside with rfl | hg
    · rcases hbase with h | ⟨h,h5,hbad⟩
      · exact h.trans_le (Nat.le_of_dvd hk0 hd)
      · by_contra! hle
        have he := Nat.eq_of_dvd_of_lt_two_mul hk0.ne' hd (hle.trans_lt h)
        have heq := hk.2 5 (hsub h5)
        rw [he] at heq
        exact hbad heq
    · apply Nat.lt_of_mul_lt_mul_left (a := a)
      refine hgap.trans_le ?_
      calc
        _ = 27 * (b * ∏ p ∈ t, p) := by ring
        _ ≤ 27 * (a * ∏ p ∈ s, p) := Nat.mul_le_mul_left 27 hg
        _ = a * (27 * ∏ p ∈ s, p) := by ring
        _ ≤ _ := Nat.mul_le_mul_left a (Nat.le_of_dvd hk0 hd)
  · have hbound : 19^s.card ≤ ∏ p ∈ s, p :=
      Finset.pow_card_le_prod _ _ _ (fun p h => (hp p h).2)
    rw [hs] at hbound
    exact h19.trans_le (hbound.trans (Nat.le_of_dvd hk0 hd))


set_option maxHeartbeats 1500000 in
theorem small_range : H1 := by
  intro n k hn hle hk ho
  interval_cases n
  · refine ⟨54,beat_odd hn hk ho witness2 {5} 5 7 ?_⟩
    decide +kernel
  · refine ⟨270,beat_odd hn hk ho witness3 {5,7} 7 11 ?_⟩
    decide +kernel
  · refine ⟨4158,beat_odd hn hk ho witness4 {5,7,11} 11 13 ?_⟩
    decide +kernel
  · refine ⟨20790,beat_odd hn hk ho witness5 {5,7,11,13} 13 17 ?_⟩
    decide +kernel
  · refine ⟨270270,beat_odd hn hk ho witness6 {5,7,11,13,17} 17 19 ?_⟩
    decide +kernel
  · refine ⟨36506106,beat_odd hn hk ho witness7 {5,7,11,13,17,19} 19 23 ?_⟩
    decide +kernel
  · refine ⟨464053590,beat_odd hn hk ho witness8 {5,7,11,13,17,19,23} 23 29 ?_⟩
    decide +kernel
  · refine ⟨18621166410,beat_odd hn hk ho witness9 {5,7,11,13,17,19,23,29} 29 31 ?_⟩
    decide +kernel
  · refine ⟨1069808930190,beat_odd hn hk ho witness10 {5,7,11,13,17,19,23,29,31} 31 37 ?_⟩
    decide +kernel
  · refine ⟨7361162638830,beat_odd hn hk ho witness11 {5,7,11,13,17,19,23,29,31,37} 37 41 ?_⟩
    decide +kernel
  · refine ⟨161432008567830,beat_odd hn hk ho witness12 {5,7,11,13,17,19,23,29,31,37,41} 41 43 ?_⟩
    decide +kernel

end OMA.R_oeis_a306761_R1_H1_R2
