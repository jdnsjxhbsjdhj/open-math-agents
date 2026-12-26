import OMAReductions.R_mo_352006_R1_H2_R1

/-!
# Proof of `mo-352006.R1.H2.R1.H1`

Exhibits explicit witnesses `u` for all primes `q ≤ 300` with `q % 12 = 11` such that
`q ^ 2 - 4 * u` and `16 * u ^ 2 - q` are both prime, certified via depth-9 binary `noDivBin`.
-/

namespace OMA.P_mo_352006_R1_H2_R1_H1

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

theorem solve : OMA.R_mo_352006_R1_H2_R1.H1 := by
  intro q hle hq hmod
  have hcases : q = 11 ∨ q = 23 ∨ q = 35 ∨ q = 47 ∨ q = 59 ∨ q = 71 ∨ q = 83 ∨ q = 95 ∨ q = 107 ∨ q = 119 ∨ q = 131 ∨ q = 143 ∨ q = 155 ∨ q = 167 ∨ q = 179 ∨ q = 191 ∨ q = 203 ∨ q = 215 ∨ q = 227 ∨ q = 239 ∨ q = 251 ∨ q = 263 ∨ q = 275 ∨ q = 287 ∨ q = 299 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, prime_of_noDivBin (11 ^ 2 - 4 * 2) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 2 ^ 2 - 11) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨2, prime_of_noDivBin (23 ^ 2 - 4 * 2) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 2 ^ 2 - 23) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact absurd hq (by norm_num)
  · exact ⟨14, prime_of_noDivBin (47 ^ 2 - 4 * 14) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 14 ^ 2 - 47) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨30, prime_of_noDivBin (59 ^ 2 - 4 * 30) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 30 ^ 2 - 59) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨8, prime_of_noDivBin (71 ^ 2 - 4 * 8) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 8 ^ 2 - 71) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨5, prime_of_noDivBin (83 ^ 2 - 4 * 5) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 5 ^ 2 - 83) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact absurd hq (by norm_num)
  · exact ⟨3, prime_of_noDivBin (107 ^ 2 - 4 * 3) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 3 ^ 2 - 107) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact absurd hq (by norm_num)
  · exact ⟨17, prime_of_noDivBin (131 ^ 2 - 4 * 17) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 17 ^ 2 - 131) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact ⟨24, prime_of_noDivBin (167 ^ 2 - 4 * 24) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 24 ^ 2 - 167) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨75, prime_of_noDivBin (179 ^ 2 - 4 * 75) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 75 ^ 2 - 179) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨12, prime_of_noDivBin (191 ^ 2 - 4 * 12) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 12 ^ 2 - 191) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact ⟨14, prime_of_noDivBin (227 ^ 2 - 4 * 14) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 14 ^ 2 - 227) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨6, prime_of_noDivBin (239 ^ 2 - 4 * 6) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 6 ^ 2 - 239) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨5, prime_of_noDivBin (251 ^ 2 - 4 * 5) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 5 ^ 2 - 251) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨5, prime_of_noDivBin (263 ^ 2 - 4 * 5) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 5 ^ 2 - 263) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)

end OMA.P_mo_352006_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_352006_R1_H2_R1.H1 :=
  OMA.P_mo_352006_R1_H2_R1_H1.solve
