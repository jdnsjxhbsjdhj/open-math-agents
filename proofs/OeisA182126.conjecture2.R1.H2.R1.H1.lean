import OMAReductions.R_OeisA182126_conjecture2_R1_H2_R1

/-!
# Proof of `OeisA182126.conjecture2.R1.H2.R1.H1`

Vacuous: `Nat.count Nat.Prime 2003 = 303`, so `Nat.nth Nat.Prime 303 = 2003`. For `k ≤ 300`,
`k + 2 < 303` gives `Nat.nth Nat.Prime (k + 2) < 2003 < 10000`.
-/

namespace OMA.P_OeisA182126_conjecture2_R1_H2_R1_H1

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

private lemma noDivBin_of_prime {n : ℕ} (hn : n.Prime) : ∀ k lo hi, 2 ≤ lo →
    noDivBin n k lo hi = true
  | 0, lo, hi, hlo => by
    simp only [noDivBin]
    by_cases hlt : hi < lo
    · rw [if_pos hlt]
    · rw [if_neg hlt, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      by_cases hsq : n < lo * lo
      · exact Or.inl hsq
      · right
        intro hmod
        rcases hn.eq_one_or_self_of_dvd lo (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
        · omega
        · rw [hself] at hsq
          have h2n : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn.two_le
          omega
  | k + 1, lo, hi, hlo => by
    simp only [noDivBin]
    by_cases hlt : hi < lo
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      by_cases hsq : n < lo * lo
      · rw [if_pos hsq]
      · rw [if_neg hsq, Bool.and_eq_true]
        exact ⟨noDivBin_of_prime hn k lo ((lo + hi) / 2) hlo,
               noDivBin_of_prime hn k ((lo + hi) / 2 + 1) hi (by omega)⟩

private def isPrimeBin (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else if n ≤ 5000 then noDivBin n 7 2 75
  else noDivBin n n 2 n

private lemma isPrimeBin_iff (n : ℕ) : isPrimeBin n = true ↔ n.Prime := by
  constructor
  · intro h
    unfold isPrimeBin at h
    by_cases hlt : n < 2
    · rw [if_pos hlt] at h; cases h
    · rw [if_neg hlt] at h
      by_cases h2 : n = 2
      · rw [h2]; exact Nat.prime_two
      · rw [if_neg h2] at h
        by_cases hev : n % 2 = 0
        · rw [if_pos hev] at h; cases h
        · rw [if_neg hev] at h
          by_contra hnp
          have hm := Nat.minFac_prime (by omega : n ≠ 1)
          have hsq : n.minFac * n.minFac ≤ n := by
            simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
          have hmdvd : n.minFac ∣ n := Nat.minFac_dvd n
          have hm2 : 2 ≤ n.minFac := hm.two_le
          by_cases hle : n ≤ 5000
          · rw [if_pos hle] at h
            have hm75 : n.minFac ≤ 75 := by
              by_contra hgt
              have : 76 * 76 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
              omega
            exact noDivBin_true 7 2 75 (by norm_num) h n.minFac hm2 hm75 hsq hmdvd
          · rw [if_neg hle] at h
            have hlen : n - 2 < 2 ^ n := by
              have := Nat.lt_two_pow_self (n := n); omega
            have hmn : n.minFac ≤ n := Nat.minFac_le (by omega)
            exact noDivBin_true n 2 n hlen h n.minFac hm2 hmn hsq hmdvd
  · intro hp
    unfold isPrimeBin
    have hlt : ¬ n < 2 := by have := hp.two_le; omega
    rw [if_neg hlt]
    by_cases h2 : n = 2
    · rw [if_pos h2]
    · rw [if_neg h2]
      have hev : ¬ n % 2 = 0 := by
        intro hmod
        rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself <;> omega
      rw [if_neg hev]
      by_cases hle : n ≤ 5000
      · rw [if_pos hle]; exact noDivBin_of_prime hp 7 2 75 (by omega)
      · rw [if_neg hle]; exact noDivBin_of_prime hp n 2 n (by omega)

private def primeCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => primeCount n + if isPrimeBin n then 1 else 0

private lemma primeCount_eq (n : ℕ) : Nat.count Nat.Prime n = primeCount n := by
  induction n with
  | zero => simp [primeCount]
  | succ n ih =>
    rw [Nat.count_succ, primeCount, ih]
    by_cases hp : n.Prime
    · have hb : isPrimeBin n = true := (isPrimeBin_iff n).mpr hp
      simp [hp, hb]
    · cases hb : isPrimeBin n with
      | true => exact False.elim (hp ((isPrimeBin_iff n).mp hb))
      | false => simp [hp]

private def pcInterval : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len = 0 then 0 else if isPrimeBin lo then 1 else 0
  | d + 1, lo, len =>
    if len = 0 then 0
    else if len = 1 then (if isPrimeBin lo then 1 else 0)
    else
      let h := len / 2
      pcInterval d lo h + pcInterval d (lo + h) (len - h)

private lemma pcInterval_eq : ∀ d lo len, len ≤ 2 ^ d →
    primeCount lo + pcInterval d lo len = primeCount (lo + len)
  | 0, lo, len, hle => by
    have h01 : len = 0 ∨ len = 1 := by simp at hle; omega
    rcases h01 with rfl | rfl
    · simp [pcInterval]
    · simp [pcInterval, primeCount]
  | d + 1, lo, len, hle => by
    by_cases h0 : len = 0
    · subst h0; simp [pcInterval]
    · by_cases h1 : len = 1
      · subst h1; simp [pcInterval, primeCount]
      · simp only [pcInterval, if_neg h0, if_neg h1]
        set h := len / 2
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
        have hh1 : h ≤ 2 ^ d := by omega
        have hh2 : len - h ≤ 2 ^ d := by omega
        rw [← Nat.add_assoc, pcInterval_eq d lo h hh1, pcInterval_eq d (lo + h) (len - h) hh2]
        congr 1; omega

private lemma pc_step (lo cnt nxt : ℕ) (hb : primeCount lo = cnt)
    (hc : cnt + pcInterval 8 lo 256 = nxt) : primeCount (lo + 256) = nxt := by
  have h1 := pcInterval_eq 8 lo 256 (by norm_num)
  rw [hb] at h1
  rw [← h1, hc]

private lemma pc_0 : primeCount 0 = 0 := rfl
private lemma pc_256 : primeCount 256 = 54 := pc_step 0 0 54 pc_0 (by decide)
private lemma pc_512 : primeCount 512 = 97 := pc_step 256 54 97 pc_256 (by decide)
private lemma pc_768 : primeCount 768 = 135 := pc_step 512 97 135 pc_512 (by decide)
private lemma pc_1024 : primeCount 1024 = 172 := pc_step 768 135 172 pc_768 (by decide)
private lemma pc_1280 : primeCount 1280 = 207 := pc_step 1024 172 207 pc_1024 (by decide)
private lemma pc_1536 : primeCount 1536 = 242 := pc_step 1280 207 242 pc_1280 (by decide)
private lemma pc_1792 : primeCount 1792 = 278 := pc_step 1536 242 278 pc_1536 (by decide)

private lemma count_2003 : Nat.count Nat.Prime 2003 = 303 := by
  rw [primeCount_eq]
  have h1 := pcInterval_eq 8 1792 211 (by norm_num)
  rw [pc_1792] at h1
  have hadd : 1792 + 211 = 2003 := by norm_num
  rw [hadd] at h1
  rw [← h1]
  decide

theorem solve : OMA.R_OeisA182126_conjecture2_R1_H2_R1.H1 := by
  intro k hle hgt
  have hp2003 : Nat.Prime 2003 := (isPrimeBin_iff 2003).mp (by decide)
  have hnth : Nat.nth Nat.Prime 303 = 2003 := by
    rw [← count_2003, Nat.nth_count hp2003]
  have hlt : Nat.nth Nat.Prime (k + 2) < Nat.nth Nat.Prime 303 :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  omega

end OMA.P_OeisA182126_conjecture2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA182126_conjecture2_R1_H2_R1.H1 :=
  OMA.P_OeisA182126_conjecture2_R1_H2_R1_H1.solve
