import OMAReductions.R_oeis_a351538_R2_H1_R1

/-!
Extends @Air-crypto's square-secondary case. The existing impossible_support
theorem handles the prime factors of q+1 and r²+r+1. Those same two factors
persist at every secondary exponent 3t+2. The proof below transfers their
support directly, since equality of the full divisor sums need not persist.
-/
namespace A351538ThirdExponent
private noncomputable def next (p : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)

private theorem prime_next (p : ℕ) : (next p).Prime := Nat.prime_nth_prime _

private theorem lt_next {p : ℕ} (hp : p.Prime) : p < next p := by
  have h := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr
    (Nat.lt_succ_self (Nat.count Nat.Prime p))
  simpa only [Nat.nth_count hp, next] using h

open OMA.S_oeis_a351538 ArithmeticFunction Finset

private theorem next_two : next 2 = 3 := by
  unfold next
  rw [show Nat.count Nat.Prime 2 = 0 by decide, zero_add, Nat.nth_prime_one_eq_three]

private theorem prime_factors_of_family {p q r a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hd : p ∣ 2 * (q ^ a * r ^ b)) : p = 2 ∨ p = q ∨ p = r := by
  rcases hp.dvd_mul.mp hd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · rcases hp.dvd_mul.mp h with h | h
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h)))

private theorem dvd_shift {p k : ℕ} (hp : p.Prime) (hd : p ∣ A003961 k) :
    ∃ x ∈ k.primeFactors, p = next x := by
  unfold A003961 at hd
  rw [Finsupp.prod, Nat.support_factorization] at hd
  obtain ⟨x, hx, hpow⟩ := hp.prime.exists_mem_finset_dvd hd
  exact ⟨x, hx, (Nat.prime_dvd_prime_iff_eq hp (prime_next _)).mp (hp.dvd_of_dvd_pow hpow)⟩

private theorem even_geom_dvd (q m : ℕ) : q + 1 ∣ ∑ j ∈ Finset.range (2 * m), q ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ, add_assoc]
    exact dvd_add ih ⟨q ^ (2 * m), by ring⟩

private theorem cubic_geom_dvd (r t : ℕ) :
    r^2+r+1 ∣ ∑ i ∈ Finset.range (3*t+3), r^i := by
  induction t with
  | zero => simp [sum_range_succ]; ring_nf; exact dvd_refl _
  | succ t ih =>
    let n := 3*t+3
    change r^2+r+1 ∣ ∑ i ∈ Finset.range n, r^i at ih
    have h : 3*(t+1)+3 = n+1+1+1 := by dsimp [n]; omega
    rw [h, sum_range_succ, sum_range_succ, sum_range_succ]
    have block : r^n + r^(n+1) + r^(n+1+1) = (r^2+r+1)*r^n := by ring
    rw [add_assoc (∑ i ∈ Finset.range n, r^i) _ _, add_assoc (∑ i ∈ Finset.range n, r^i) _ _, block]
    exact dvd_add ih (dvd_mul_right ..)

theorem secondary_case (q r a tIndex : ℕ) (hq : q.Prime) (hr : r.Prime)
    (hq2 : 2 < q) (hr2 : 2 < r) (hqr : q ≠ r) (ha : Odd a)
    (hk : InSeq (2 * (q ^ a * r ^ (3*tIndex+2)))) : A351555 (2 * (q ^ a * r ^ (3*tIndex+2))) ≠ 0 := by
  let k := 2 * (q ^ a * r ^ (3*tIndex+2))
  change InSeq k at hk
  change A351555 k ≠ 0
  obtain ⟨-, hs4, hs3⟩ := hk
  have hqOdd := hq.odd_of_ne_two (by omega)
  have hrOdd := hr.odd_of_ne_two (by omega)
  have hqOdd' := Nat.odd_iff.mp hqOdd
  have hrOdd' := Nat.odd_iff.mp hrOdd
  have hcop : q.Coprime r := hq.coprime_iff_not_dvd.mpr
    (fun h => hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h))
  have hcop₂ : Nat.Coprime 2 (q ^ a * r ^ (3*tIndex+2)) := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact (hqOdd.pow).mul (hrOdd.pow)
  let S := ∑ j ∈ Finset.range (a + 1), q ^ j
  let B := r ^ 2 + r + 1
  have hsigB : B ∣ ArithmeticFunction.sigma 1 (r ^ (3*tIndex+2)) := by
    rw [sigma_one_apply_prime_pow hr]
    exact cubic_geom_dvd r tIndex
  have hsig : 3 * (S * B) ∣ OMA.S_oeis_a351538.sigma k := by
    unfold OMA.S_oeis_a351538.sigma k
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop₂,
      isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left a).pow_right _),
      sigma_one_apply_prime_pow hq]
    exact Nat.mul_dvd_mul_left 3 (Nat.mul_dvd_mul_left S hsigB)
  have hsig0 : OMA.S_oeis_a351538.sigma k ≠ 0 := by omega
  have hnoThree : ¬ 3 ∣ S * B := by
    intro h
    have h9 : 3 ^ 2 ∣ OMA.S_oeis_a351538.sigma k := by
      exact (Nat.mul_dvd_mul_left 3 h).trans hsig
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization hsig0).mp h9
    omega
  have hqsdvd : q + 1 ∣ S := by
    obtain ⟨m, hm⟩ := ha
    have he : a + 1 = 2 * (m + 1) := by omega
    change q + 1 ∣ ∑ j ∈ Finset.range (a + 1), q ^ j
    rw [he]
    exact even_geom_dvd q (m + 1)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, q + 1 = 2 * t := ⟨(q + 1) / 2, by omega⟩
  have h2tdvd : 2 * t ∣ S := ht ▸ hqsdvd
  have htdvd : t ∣ S := dvd_trans (dvd_mul_left t 2) h2tdvd
  have hnoTwoT : ¬ 2 ∣ t := by
    rintro ⟨w, hw⟩
    have h4 : 4 ∣ S := dvd_trans (⟨w, by rw [hw]; ring⟩ : 4 ∣ 2 * t) h2tdvd
    have hh : 4 ∣ OMA.S_oeis_a351538.sigma k := by
      exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h4 B) 3).trans hsig
    omega
  have hnoTwoB : ¬ 2 ∣ B := by
    have hb : Odd B := by
      exact ((hrOdd.pow).add_odd hrOdd).add_odd odd_one
    simpa only [← even_iff_two_dvd, Nat.not_even_iff_odd] using hb
  intro hzero
  have supportBound (p : ℕ) (hp : p.Prime) (hptwo : p ≠ 2) (hpthree : p ≠ 3)
      (hpd : p ∣ S * B) : p = q ∨ p = r ∨ p = next q ∨ p = next r := by
    have hpsig : p ∣ OMA.S_oeis_a351538.sigma k := by
      exact (dvd_mul_of_dvd_right hpd 3).trans hsig
    by_contra! hc
    have hpk : ¬ p ∣ k := by
      intro h
      rcases prime_factors_of_family hp hq hr h with hh | hh | hh
      · exact hptwo hh
      · exact hc.1 hh
      · exact hc.2.1 hh
    have hpshift : ¬ p ∣ A003961 k := by
      intro h
      obtain ⟨x, hx, hpx⟩ := dvd_shift hp h
      have hxp := Nat.prime_of_mem_primeFactors hx
      rcases prime_factors_of_family hxp hq hr (Nat.dvd_of_mem_primeFactors hx) with rfl | rfl | rfl
      · exact hpthree (hpx.trans next_two)
      · exact hc.2.2.1 hpx
      · exact hc.2.2.2 hpx
    have hval : k.factorization p ≠ (OMA.S_oeis_a351538.sigma k).factorization p := by
      rw [Nat.factorization_eq_zero_of_not_dvd hpk]
      exact Nat.ne_of_lt (hp.factorization_pos_of_dvd hsig0 hpsig)
    have hin : p ∈ ((OMA.S_oeis_a351538.sigma k).primeFactors.filter fun p =>
        p ≠ 2 ∧ ¬ p ∣ A003961 k ∧ k.factorization p ≠ (OMA.S_oeis_a351538.sigma k).factorization p) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpsig, hsig0⟩, hptwo, hpshift, hval⟩
    exact (Finset.card_ne_zero.mpr ⟨p, hin⟩) hzero
  have htfac (p : ℕ) (hp : p.Prime) (hpt : p ∣ t) : p = r ∨ p = next r := by
    have hpTwo : p ≠ 2 := fun he => hnoTwoT (he ▸ hpt)
    have hprod := dvd_mul_of_dvd_left (hpt.trans htdvd) B
    have hpThree : p ≠ 3 := fun he => hnoThree (he ▸ hprod)
    have hple := Nat.le_of_dvd (show 0 < t by omega) hpt
    have hlt := lt_next hq
    rcases supportBound p hp hpTwo hpThree hprod with he | he | he | he
    · omega
    · exact Or.inl he
    · omega
    · exact Or.inr he
  have hrq : r < q := by
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd (n := t) (by omega)
    have hple := Nat.le_of_dvd (show 0 < t by omega) hpt
    have hnr := lt_next hr
    rcases htfac p hp hpt with he | he <;> omega
  have hpoly (p : ℕ) (hp : p.Prime) (hpd : p ∣ r ^ 2 + r + 1) :
      p = q ∨ p = next q ∨ p = next r := by
    change p ∣ B at hpd
    have hprod := dvd_mul_of_dvd_right hpd S
    have hpTwo : p ≠ 2 := fun he => hnoTwoB (he ▸ hpd)
    have hpThree : p ≠ 3 := fun he => hnoThree (he ▸ hprod)
    rcases supportBound p hp hpTwo hpThree hprod with he | he | he | he
    · exact Or.inl he
    · rw [he] at hpd
      have hsum : r ∣ r ^ 2 + r := by
        refine ⟨r + 1, ?_⟩
        ring
      have hh : r ∣ 1 := by
        have hn := Nat.dvd_sub hpd hsum
        simpa only [B, Nat.add_sub_cancel_left] using hn
      have hn := Nat.le_of_dvd (by decide : 0 < 1) hh
      omega
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  exact OMA.R_oeis_a351538_R2.impossible_support hq hr hr2 hrq ht htfac hpoly


end A351538ThirdExponent

theorem OMA.solution : OMA.R_oeis_a351538_R2_H1_R1.H1 :=
  fun q r a t hq hr hq2 hr2 hne ha _ =>
    A351538ThirdExponent.secondary_case q r a t hq hr hq2 hr2 hne ha
