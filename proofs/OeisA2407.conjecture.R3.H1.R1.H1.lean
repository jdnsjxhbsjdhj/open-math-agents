import OMAReductions.R_OeisA2407_conjecture_R3_H1_R1

/-!
# Proof of `OeisA2407.conjecture.R3.H1.R1.H1`

Witnesses `B = 300` and `k = 303 ∈ [300, 600)`, where `3 * 303 * 304 + 1 = 276337` is prime
(certified via depth-10 binary `noDivBin`), so `minFac = 276337` and `276337 < 276337 ^ 3`.
-/

namespace OMA.P_OeisA2407_conjecture_R3_H1_R1_H1

private def noDivBin (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi =>
    if hi < lo then true
    else decide (n < lo * lo) || decide (n % lo ≠ 0)
  | k + 1, lo, hi =>
    if hi < lo then true
    else if n < lo * lo then true
    else
      let mid := (lo + hi) / 2
      noDivBin n k lo mid && noDivBin n k (mid + 1) hi

private lemma noDivBin_true {n : ℕ} : ∀ k lo hi, hi - lo < 2 ^ k →
    noDivBin n k lo hi = true → ∀ d, lo ≤ d → d ≤ hi → d * d ≤ n → ¬ d ∣ n
  | 0, lo, hi, hlen, h, d, h1, h2, hsq, hdvd => by
    have hdlo : d = lo := by simp at hlen; omega
    subst hdlo
    have hlt : ¬ hi < d := by omega
    simp only [noDivBin, if_neg hlt, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hlt2 | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  | k + 1, lo, hi, hlen, h, d, h1, h2, hsq, hdvd => by
    have hnotlt : ¬ hi < lo := by omega
    have hlosq : lo * lo ≤ d * d := Nat.mul_le_mul h1 h1
    have hnotgt : ¬ n < lo * lo := by omega
    simp only [noDivBin, if_neg hnotlt, if_neg hnotgt, Bool.and_eq_true] at h
    set mid := (lo + hi) / 2
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hdm : d ≤ mid
    · exact noDivBin_true k lo mid (by omega) h.1 d h1 hdm hsq hdvd
    · exact noDivBin_true k (mid + 1) hi (by omega) h.2 d (by omega) h2 hsq hdvd

private lemma prime_of_noDivBin (n k hi : ℕ) (h2 : 2 ≤ n) (hsqhi : n < (hi + 1) * (hi + 1))
    (hlen : hi - 2 < 2 ^ k) (hnd : noDivBin n k 2 hi = true) : n.Prime := by
  by_contra hnp
  have hm := Nat.minFac_prime (by omega : n ≠ 1)
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmhi : n.minFac ≤ hi := by
    by_contra hgt
    have : (hi + 1) * (hi + 1) ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact noDivBin_true k 2 hi hlen hnd n.minFac hm.two_le hmhi hsq (Nat.minFac_dvd n)

private lemma prime_276337 : Nat.Prime 276337 :=
  prime_of_noDivBin 276337 10 530 (by omega) (by norm_num) (by norm_num) (by decide)

theorem solve : OMA.R_OeisA2407_conjecture_R3_H1_R1.H1 := by
  intro N hN
  refine ⟨300, hN, 303, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  have hv : 3 * 303 * (303 + 1) + 1 = 276337 := by norm_num
  have hmf : (276337 : ℕ).minFac = 276337 := by
    rcases prime_276337.eq_one_or_self_of_dvd _ (Nat.minFac_dvd 276337) with h1 | hself
    · exact absurd h1 (Nat.minFac_prime (by norm_num : (276337 : ℕ) ≠ 1)).ne_one
    · exact hself
  rw [hv, hmf]
  norm_num

end OMA.P_OeisA2407_conjecture_R3_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA2407_conjecture_R3_H1_R1.H1 :=
  OMA.P_OeisA2407_conjecture_R3_H1_R1_H1.solve
