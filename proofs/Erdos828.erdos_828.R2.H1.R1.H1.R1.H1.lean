import OMAReductions.R_Erdos828_erdos_828_R2_H1_R1_H1_R1

/-!
# Proof of `Erdos828.erdos_828.R2.H1.R1.H1.R1.H1`

Witnesses the Fermat prime set `s = {3, 5, 17, 257, 65537}`: every element is an odd prime,
`65537 > 300 ≥ B`, `∏ (p - 1) = 2^31`, and `(∏ p) + 1 = 2^32`.
-/

namespace OMA.P_Erdos828_erdos_828_R2_H1_R1_H1_R1_H1

open scoped BigOperators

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

private lemma prime_65537 : Nat.Prime 65537 :=
  prime_of_noDivBin 65537 8 256 (by omega) (by norm_num) (by norm_num) (by decide)

theorem solve : OMA.R_Erdos828_erdos_828_R2_H1_R1_H1_R1.H1 := by
  intro B hB
  refine ⟨{3, 5, 17, 257, 65537}, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, ⟨1, by norm_num⟩⟩
    · exact ⟨by norm_num, ⟨2, by norm_num⟩⟩
    · exact ⟨by norm_num, ⟨8, by norm_num⟩⟩
    · exact ⟨by norm_num, ⟨128, by norm_num⟩⟩
    · exact ⟨prime_65537, ⟨32768, by norm_num⟩⟩
  · exact ⟨65537, by simp, by omega⟩
  · have h1 : (∏ p ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), (p - 1)) = 2147483648 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      norm_num
    have h2 : (∏ p ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), p) = 4294967295 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      norm_num
    rw [h1, h2]
    exact ⟨2, by norm_num⟩

end OMA.P_Erdos828_erdos_828_R2_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos828_erdos_828_R2_H1_R1_H1_R1.H1 :=
  OMA.P_Erdos828_erdos_828_R2_H1_R1_H1_R1_H1.solve
