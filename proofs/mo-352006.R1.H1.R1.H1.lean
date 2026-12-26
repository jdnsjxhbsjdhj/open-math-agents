import OMAReductions.R_mo_352006_R1_H1_R1

/-!
# Proof of `mo-352006.R1.H1.R1.H1`

Exhibits explicit witnesses `u` for all primes `q ≤ 300` with `q % 12 = 7` such that
`q ^ 2 - 4 * u` and `16 * u ^ 2 - q` are both prime, certified via depth-9 binary `noDivBin`.
-/

namespace OMA.P_mo_352006_R1_H1_R1_H1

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

theorem solve : OMA.R_mo_352006_R1_H1_R1.H1 := by
  intro q hle hq hmod
  have hcases : q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 43 ∨ q = 55 ∨ q = 67 ∨ q = 79 ∨ q = 91 ∨ q = 103 ∨ q = 115 ∨ q = 127 ∨ q = 139 ∨ q = 151 ∨ q = 163 ∨ q = 175 ∨ q = 187 ∨ q = 199 ∨ q = 211 ∨ q = 223 ∨ q = 235 ∨ q = 247 ∨ q = 259 ∨ q = 271 ∨ q = 283 ∨ q = 295 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, prime_of_noDivBin (7 ^ 2 - 4 * 3) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 3 ^ 2 - 7) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨6, prime_of_noDivBin (19 ^ 2 - 4 * 6) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 6 ^ 2 - 19) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨27, prime_of_noDivBin (31 ^ 2 - 4 * 27) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 27 ^ 2 - 31) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨15, prime_of_noDivBin (43 ^ 2 - 4 * 15) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 15 ^ 2 - 43) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact absurd hq (by norm_num)
  · exact ⟨12, prime_of_noDivBin (67 ^ 2 - 4 * 12) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 12 ^ 2 - 67) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨30, prime_of_noDivBin (79 ^ 2 - 4 * 30) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 30 ^ 2 - 79) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact absurd hq (by norm_num)
  · exact ⟨3, prime_of_noDivBin (103 ^ 2 - 4 * 3) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 3 ^ 2 - 103) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact absurd hq (by norm_num)
  · exact ⟨63, prime_of_noDivBin (127 ^ 2 - 4 * 63) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 63 ^ 2 - 127) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨3, prime_of_noDivBin (139 ^ 2 - 4 * 3) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 3 ^ 2 - 139) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨15, prime_of_noDivBin (151 ^ 2 - 4 * 15) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 15 ^ 2 - 151) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨18, prime_of_noDivBin (163 ^ 2 - 4 * 18) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 18 ^ 2 - 163) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact ⟨90, prime_of_noDivBin (199 ^ 2 - 4 * 90) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 90 ^ 2 - 199) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨18, prime_of_noDivBin (211 ^ 2 - 4 * 18) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 18 ^ 2 - 211) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨12, prime_of_noDivBin (223 ^ 2 - 4 * 12) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 12 ^ 2 - 223) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact ⟨123, prime_of_noDivBin (271 ^ 2 - 4 * 123) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 123 ^ 2 - 271) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨114, prime_of_noDivBin (283 ^ 2 - 4 * 114) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide), prime_of_noDivBin (16 * 114 ^ 2 - 283) 9 512 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩
  · exact absurd hq (by norm_num)

end OMA.P_mo_352006_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_352006_R1_H1_R1.H1 :=
  OMA.P_mo_352006_R1_H1_R1_H1.solve
