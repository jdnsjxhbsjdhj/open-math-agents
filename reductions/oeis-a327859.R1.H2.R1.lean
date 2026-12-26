import OMAReductions.R_oeis_a327859_R1

/-!
# Reduction of oeis-a327859.R1.H2

For `a n = primExp (arithDeriv n)`:
1. If `Odd n` and `Odd (∑ p ∈ n.primeFactors, n.factorization p)`, then `arithDeriv n` is odd,
   so `2 ∣ primExp (arithDeriv n) = a n`, contradicting `a n ∣ n`.
2. If `¬ 3 ∣ n` and `(arithDeriv n / 2) % 3 ≠ 0`, then `3 ∣ primExp (arithDeriv n) = a n`,
   contradicting `a n ∣ n`.

Thus `oeis-a327859.R1.H2` reduces to the surviving even/odd parity and mod-3 cases.
-/

-- Credit: @kili1

namespace OMA.R_oeis_a327859_R1_H2_R1

open OMA.S_oeis_a327859

private lemma two_dvd_primExp {m : ℕ} (hm : m % 2 = 1) : 2 ∣ primExp m := by
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  unfold primExp
  rw [hk, expAux]
  rw [if_neg (by omega), Nat.nth_prime_zero_eq_two, ← hk, hm, pow_one]
  exact dvd_mul_right 2 _

private lemma three_dvd_primExp {m : ℕ} (hm : (m / 2) % 3 ≠ 0) : 3 ∣ primExp m := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  unfold primExp
  rw [hk, expAux, if_neg (by omega)]
  rw [expAux, Nat.nth_prime_zero_eq_two, ← hk, if_neg (by omega), Nat.nth_prime_one_eq_three]
  have hpos : 0 < (m / 2) % 3 := by omega
  have h3 : 3 ∣ 3 ^ ((m / 2) % 3) := dvd_pow_self 3 hpos.ne'
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3 _) _

private lemma arithDeriv_mod_two_of_odd {n : ℕ} (hn : Odd n) :
    arithDeriv n % 2 = (∑ p ∈ n.primeFactors, n.factorization p) % 2 := by
  have hZ : (arithDeriv n : ZMod 2) = ((∑ p ∈ n.primeFactors, n.factorization p : ℕ) : ZMod 2) := by
    unfold arithDeriv
    rw [Nat.cast_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hq_odd : Odd (n / p) := by
      rcases hdvd with ⟨q, hq⟩
      have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
      rw [hq, Nat.mul_div_cancel_left q hp0]
      exact (Nat.odd_mul.mp (hq ▸ hn)).2
    have hq2 : ((n / p : ℕ) : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod, Nat.odd_iff.mp hq_odd]
      norm_num
    rw [Nat.cast_mul, hq2, one_mul]
  have h := congrArg ZMod.val hZ
  rwa [ZMod.val_natCast, ZMod.val_natCast] at h

private lemma not_dvd_of_odd_omega {n : ℕ} (hn : Odd n)
    (hOmega : Odd (∑ p ∈ n.primeFactors, n.factorization p)) : ¬ (a n ∣ n) := by
  intro hdvd
  have hm : arithDeriv n % 2 = 1 := by
    rw [arithDeriv_mod_two_of_odd hn]
    exact Nat.odd_iff.mp hOmega
  have h2a : 2 ∣ a n := two_dvd_primExp hm
  have h2n : 2 ∣ n := h2a.trans hdvd
  exact hn.not_two_dvd_nat h2n

private lemma not_dvd_of_not_three_dvd {n : ℕ} (hn3 : ¬ 3 ∣ n)
    (hm3 : (arithDeriv n / 2) % 3 ≠ 0) : ¬ (a n ∣ n) := by
  intro hdvd
  exact hn3 ((three_dvd_primExp hm3).trans hdvd)

/-- Surviving even case: `3 ∣ n` or `(arithDeriv n / 2) % 3 = 0`. -/
def H1 : Prop :=
  ∀ n : ℕ, 447 < n → ¬ Squarefree n → Even n →
    (3 ∣ n ∨ (arithDeriv n / 2) % 3 = 0) → ¬ (a n ∣ n)

/-- Surviving odd case: `Even Ω(n)` and (`3 ∣ n` or `(arithDeriv n / 2) % 3 = 0`). -/
def H2 : Prop :=
  ∀ n : ℕ, 447 < n → ¬ Squarefree n → Odd n →
    Even (∑ p ∈ n.primeFactors, n.factorization p) →
    (3 ∣ n ∨ (arithDeriv n / 2) % 3 = 0) → ¬ (a n ∣ n)

theorem main : H1 → H2 → OMA.R_oeis_a327859_R1.H2 := by
  intro h1 h2 n hn hns
  by_cases hm3 : (arithDeriv n / 2) % 3 = 0
  · rcases Nat.even_or_odd n with he | ho
    · exact h1 n hn hns he (Or.inr hm3)
    · rcases Nat.even_or_odd (∑ p ∈ n.primeFactors, n.factorization p) with hOm | hOm
      · exact h2 n hn hns ho hOm (Or.inr hm3)
      · exact not_dvd_of_odd_omega ho hOm
  · by_cases h3 : 3 ∣ n
    · rcases Nat.even_or_odd n with he | ho
      · exact h1 n hn hns he (Or.inl h3)
      · rcases Nat.even_or_odd (∑ p ∈ n.primeFactors, n.factorization p) with hOm | hOm
        · exact h2 n hn hns ho hOm (Or.inl h3)
        · exact not_dvd_of_odd_omega ho hOm
    · exact not_dvd_of_not_three_dvd h3 hm3

end OMA.R_oeis_a327859_R1_H2_R1
