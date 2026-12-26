import OMAReductions.R_mse_3534503_R1_H2_R1_H2_R1

/-
Proof of mse-3534503.R1.H2.R1.H2.R1.H1:
Any odd integer n with at least 3 distinct prime factors and at least 5 prime factors
counted with multiplicity satisfies n >= 7 * 5 * 3^3 = 945, contradicting n = 2*k + 1 <= 601.
-/

namespace OMA.Mse3534503_H2_H1_Proof

open Finset

private lemma pow_ge_mul_three_pow {p e : ℕ} (hp : 3 ≤ p) (he : 1 ≤ e) :
    p * 3 ^ (e - 1) ≤ p ^ e := by
  have hpow : 3 ^ (e - 1) ≤ p ^ (e - 1) := Nat.pow_le_pow_left hp (e - 1)
  calc p * 3 ^ (e - 1) ≤ p * p ^ (e - 1) := Nat.mul_le_mul_left p hpow
    _ = p ^ (1 + (e - 1)) := by rw [pow_add, pow_one]
    _ = p ^ e := by rw [Nat.add_sub_cancel' he]

private lemma odd_ge_945 {n : ℕ} (hodd : ¬ 2 ∣ n) (hn : n ≠ 0)
    (hcard : 3 ≤ n.primeFactors.card)
    (hsum : 5 ≤ n.primeFactors.sum n.factorization) : 945 ≤ n := by
  set S := n.primeFactors
  set f := n.factorization
  have hp_ge3 : ∀ p ∈ S, 3 ≤ p := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      rintro rfl
      exact hodd (Nat.dvd_of_mem_primeFactors hp)
    have := hprime.two_le
    omega
  have hf_pos : ∀ p ∈ S, 1 ≤ f p := by
    intro p hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  have hc1 : 2 ≤ (S.erase 3).card := by
    have := Finset.card_erase_le (s := S) (a := 3)
    by_cases h3 : 3 ∈ S
    · rw [Finset.card_erase_of_mem h3]; omega
    · rw [Finset.erase_eq_of_notMem h3]; omega
  have hc2 : 1 ≤ ((S.erase 3).erase 5).card := by
    by_cases h5 : 5 ∈ S.erase 3
    · rw [Finset.card_erase_of_mem h5]; omega
    · rw [Finset.erase_eq_of_notMem h5]; omega
  obtain ⟨q, hq_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase 3).erase 5).card)
  have hq5 : q ≠ 5 := (Finset.mem_erase.mp hq_mem).1
  have hq3 : q ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq_mem).2).1
  have hqS : q ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hq_mem).2).2
  have hq_ge7 : 7 ≤ q := by
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqS
    have hq3' : 3 ≤ q := hp_ge3 q hqS
    have hq4 : q ≠ 4 := fun h => by subst h; exact absurd hqp (by decide)
    have hq6 : q ≠ 6 := fun h => by subst h; exact absurd hqp (by decide)
    omega
  have hc3 : 1 ≤ ((S.erase 3).erase q).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq3, hqS⟩)]
    omega
  obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase 3).erase q).card)
  have hrq : r ≠ q := (Finset.mem_erase.mp hr_mem).1
  have hr3 : r ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_mem).2).1
  have hrS : r ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_mem).2).2
  have hr_ge5 : 5 ≤ r := by
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrS
    have hr3' : 3 ≤ r := hp_ge3 r hrS
    have hr4 : r ≠ 4 := fun h => by subst h; exact absurd hrp (by decide)
    omega
  set T := (S.erase q).erase r
  have hr_er : r ∈ S.erase q := Finset.mem_erase.mpr ⟨hrq, hrS⟩
  have hprod_eq : n = q ^ f q * (r ^ f r * ∏ p ∈ T, p ^ f p) := by
    have h1 : ∏ p ∈ S, p ^ f p = n := Nat.factorization_prod_pow_eq_self hn
    rw [← h1, ← Finset.mul_prod_erase S (fun p => p ^ f p) hqS,
      ← Finset.mul_prod_erase (S.erase q) (fun p => p ^ f p) hr_er]
  have hsum_eq : S.sum f = f q + (f r + T.sum f) := by
    rw [← Finset.add_sum_erase S f hqS, ← Finset.add_sum_erase (S.erase q) f hr_er]
  have hT_bound : 3 ^ T.sum f ≤ ∏ p ∈ T, p ^ f p := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod'
    intro p hp
    have hpS : p ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    exact Nat.pow_le_pow_left (hp_ge3 p hpS) (f p)
  have hfq : 1 ≤ f q := hf_pos q hqS
  have hfr : 1 ≤ f r := hf_pos r hrS
  have hexp : 3 ≤ (f q - 1) + ((f r - 1) + T.sum f) := by omega
  have h3pow : 27 ≤ 3 ^ ((f q - 1) + ((f r - 1) + T.sum f)) := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ ((f q - 1) + ((f r - 1) + T.sum f)) := Nat.pow_le_pow_right (by decide) hexp
  have hqr : 35 ≤ q * r := by nlinarith
  have hmul : q * r * 3 ^ ((f q - 1) + ((f r - 1) + T.sum f)) ≤ n := by
    rw [hprod_eq, pow_add, pow_add]
    have h1 := pow_ge_mul_three_pow (hp_ge3 q hqS) hfq
    have h2 := pow_ge_mul_three_pow (hp_ge3 r hrS) hfr
    have h3 : q * r * (3 ^ (f q - 1) * (3 ^ (f r - 1) * 3 ^ T.sum f)) =
        (q * 3 ^ (f q - 1)) * ((r * 3 ^ (f r - 1)) * 3 ^ T.sum f) := by ring
    rw [h3]
    exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 hT_bound)
  nlinarith

end OMA.Mse3534503_H2_H1_Proof

theorem OMA.solution : OMA.R_mse_3534503_R1_H2_R1_H2_R1.H1 := by
  intro k m hk _ _ hcard hsum
  have h945 : 945 ≤ 2 * k + 1 :=
    OMA.Mse3534503_H2_H1_Proof.odd_ge_945 (by omega) (by omega) hcard hsum
  omega
