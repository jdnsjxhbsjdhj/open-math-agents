import OMAReductions.R_oeis_a309158_R1_H1_R1

/-!
Proof of `oeis-a309158.R1.H1.R1.H1`.

For every prime `3 ≤ p ≤ 300` and every even `2 ≤ d ≤ p - 1`, we verify via a
certified computable search that there exists a prime `r` with `p ≤ r` and
`r + d ≤ 3 * p` such that `r + d` is also prime.
-/

namespace OMA.Proof_oeis_a309158_R1_H1_R1_H1

private def noDivFrom (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | k + 2 => (n % (k + 2) != 0) && noDivFrom n (k + 1)

private lemma noDivFrom_true {n m k : ℕ} (h : noDivFrom n m = true) (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    n % k ≠ 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [noDivFrom, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact h.1
      · exact ih h.2 (by omega)

private lemma noDivFrom_of_prime {p m : ℕ} (hp : p.Prime) (hm : m < p) :
    noDivFrom p m = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      simp only [noDivFrom, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, ih (by omega)⟩
      intro hmod
      have hdvd : m + 2 ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega

private def isPrime900 (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n (min (n - 1) 30)

private lemma isPrime900_sound {n : ℕ} (h : isPrime900 n = true) (hn : n ≤ 900) : n.Prime := by
  simp only [isPrime900, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hm30 : n.minFac ≤ 30 := by
    by_contra hgt
    have : 31 ≤ n.minFac := by omega
    nlinarith
  have hmlt_lt : n.minFac < n := by nlinarith
  have hmlt : n.minFac ≤ n - 1 := by omega
  have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  exact noDivFrom_true h.2 hm2 (le_min hmlt hm30) hmod

private lemma isPrime900_of_prime {p : ℕ} (hp : p.Prime) : isPrime900 p = true := by
  simp only [isPrime900, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDivFrom_of_prime hp (by have := hp.two_le; omega)⟩

private def existsPairAux (d hi : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | r, fuel + 1 =>
    (decide (r + d ≤ hi) && isPrime900 r && isPrime900 (r + d)) ||
      existsPairAux d hi (r + 2) fuel

private lemma existsPairAux_sound {d hi r fuel : ℕ} (hhi : hi ≤ 900)
    (h : existsPairAux d hi r fuel = true) :
    ∃ r' : ℕ, r ≤ r' ∧ r' + d ≤ hi ∧ r'.Prime ∧ (r' + d).Prime := by
  induction fuel generalizing r with
  | zero => simp [existsPairAux] at h
  | succ fuel ih =>
    simp only [existsPairAux, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hle, hr⟩, hrd⟩ | hnext
    · exact ⟨r, le_rfl, hle, isPrime900_sound hr (by omega), isPrime900_sound hrd (by omega)⟩
    · rcases ih hnext with ⟨r', hr', hle, hpr, hprd⟩
      exact ⟨r', by omega, hle, hpr, hprd⟩

private def checkAllD (p : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => existsPairAux (2 * (m + 1)) (3 * p) p (p + 1) && checkAllD p m

private lemma checkAllD_sound {p m k : ℕ} (hp : p ≤ 300)
    (h : checkAllD p m = true) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∃ r : ℕ, p ≤ r ∧ r + 2 * k ≤ 3 * p ∧ r.Prime ∧ (r + 2 * k).Prime := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [checkAllD, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact existsPairAux_sound (by omega) h.1
    · exact ih h.2 (by omega)

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | p, count + 1 =>
    (!isPrime900 p || checkAllD p ((p - 1) / 2)) && checkRange (p + 1) count

private lemma checkRange_sound {lo count p : ℕ}
    (h : checkRange lo count = true) (hlo : lo ≤ p) (hhi : p < lo + count)
    (hp : p.Prime) :
    checkAllD p ((p - 1) / 2) = true := by
  induction count generalizing lo with
  | zero => omega
  | succ count ih =>
    simp only [checkRange, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · rcases h.1 with hnp | hok
      · rw [isPrime900_of_prime hp] at hnp
        cases hnp
      · exact hok
    · exact ih h.2 (by omega) (by omega)

private lemma check_3_52 : checkRange 3 50 = true := by decide +kernel
private lemma check_53_102 : checkRange 53 50 = true := by decide +kernel
private lemma check_103_152 : checkRange 103 50 = true := by decide +kernel
private lemma check_153_202 : checkRange 153 50 = true := by decide +kernel
private lemma check_203_252 : checkRange 203 50 = true := by decide +kernel
private lemma check_253_300 : checkRange 253 48 = true := by decide +kernel

end OMA.Proof_oeis_a309158_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a309158_R1_H1_R1.H1 := by
  intro p hle hp hp3 d ⟨hd2, hdp, hdEven⟩
  rcases hdEven with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hkm : k ≤ (p - 1) / 2 := by omega
  have hall : OMA.Proof_oeis_a309158_R1_H1_R1_H1.checkAllD p ((p - 1) / 2) = true := by
    by_cases h1 : p < 53
    · exact OMA.Proof_oeis_a309158_R1_H1_R1_H1.checkRange_sound
        OMA.Proof_oeis_a309158_R1_H1_R1_H1.check_3_52 (by omega) h1 hp
    · by_cases h2 : p < 103
      · exact OMA.Proof_oeis_a309158_R1_H1_R1_H1.checkRange_sound
          OMA.Proof_oeis_a309158_R1_H1_R1_H1.check_53_102 (by omega) h2 hp
      · by_cases h3 : p < 153
        · exact OMA.Proof_oeis_a309158_R1_H1_R1_H1.checkRange_sound
            OMA.Proof_oeis_a309158_R1_H1_R1_H1.check_103_152 (by omega) h3 hp
        · by_cases h4 : p < 203
          · exact OMA.Proof_oeis_a309158_R1_H1_R1_H1.checkRange_sound
              OMA.Proof_oeis_a309158_R1_H1_R1_H1.check_153_202 (by omega) h4 hp
          · by_cases h5 : p < 253
            · exact OMA.Proof_oeis_a309158_R1_H1_R1_H1.checkRange_sound
                OMA.Proof_oeis_a309158_R1_H1_R1_H1.check_203_252 (by omega) h5 hp
            · exact OMA.Proof_oeis_a309158_R1_H1_R1_H1.checkRange_sound
                OMA.Proof_oeis_a309158_R1_H1_R1_H1.check_253_300 (by omega) (by omega) hp
  have hres := OMA.Proof_oeis_a309158_R1_H1_R1_H1.checkAllD_sound hle hall hk1 hkm
  simpa [two_mul] using hres
