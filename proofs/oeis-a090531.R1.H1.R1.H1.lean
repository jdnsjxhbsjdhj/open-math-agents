import OMAReductions.R_oeis_a090531_R1_H1_R1

/-!
Proof of `oeis-a090531.R1.H1.R1.H1` by verified twin-prime multiple witnesses
for all squarefree `d ≤ 300` not dividing `8!`.
-/

namespace A090531Proof

private def noDivRange (n lo : ℕ) : ℕ → Bool
  | 0 => decide (n = 2 * lo + 3 ∨ n % (2 * lo + 3) ≠ 0)
  | d + 1 => noDivRange n lo d && noDivRange n (lo + 2 ^ d) d

private theorem noDivRange_sound (n : ℕ) :
    ∀ d lo, noDivRange n lo d = true → ∀ j, lo ≤ j → j < lo + 2 ^ d →
      n = 2 * j + 3 ∨ n % (2 * j + 3) ≠ 0
  | 0, lo, h, j, hlo, hhi => by
      have : j = lo := by omega
      subst this
      exact of_decide_eq_true h
  | d + 1, lo, h, j, hlo, hhi => by
      simp only [noDivRange, Bool.and_eq_true] at h
      by_cases hmid : j < lo + 2 ^ d
      · exact noDivRange_sound n d lo h.1 j hlo hmid
      · exact noDivRange_sound n d (lo + 2 ^ d) h.2 j (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private def isOddPrime257 (n : ℕ) : Bool :=
  decide (2 < n) && decide (n < 66049) && decide (n % 2 ≠ 0) && noDivRange n 0 7

private theorem isOddPrime257_prime (n : ℕ) (h : isOddPrime257 n = true) : n.Prime := by
  simp only [isOddPrime257, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hgt, hlt⟩, hodd⟩, hnd⟩
  by_contra hnp
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_two : 2 ≤ n.minFac := hmf_prime.two_le
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt_n : n.minFac < n := by nlinarith
  have hmf_lt : n.minFac < 259 := by nlinarith
  have hmf_odd : n.minFac % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ n.minFac := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hmf_dvd
    omega
  have hmf_ge3 : 3 ≤ n.minFac := by omega
  set j := (n.minFac - 3) / 2
  have hj_lt : j < 0 + 2 ^ 7 := by omega
  have hj_eq : 2 * j + 3 = n.minFac := by omega
  have hndj := noDivRange_sound n 7 0 hnd j (Nat.zero_le j) hj_lt
  rw [hj_eq] at hndj
  rcases hndj with hne | hmod
  · omega
  · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hmf_dvd)

private def hasSqDiv (d : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => decide (2 ≤ t + 1 ∧ d % ((t + 1) * (t + 1)) = 0) || hasSqDiv d t

private theorem hasSqDiv_not_sqfree (d : ℕ) :
    ∀ k, hasSqDiv d k = true → ¬ Squarefree d
  | 0, h => by simp [hasSqDiv] at h
  | k + 1, h => by
      simp only [hasSqDiv, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hge, hmod⟩ | hrest
      · intro hsf
        have hdvd : (k + 1) * (k + 1) ∣ d := Nat.dvd_iff_mod_eq_zero.mpr hmod
        have hu : IsUnit (k + 1) := hsf (k + 1) hdvd
        rw [Nat.isUnit_iff] at hu
        omega
      · exact hasSqDiv_not_sqfree d k hrest

private def checkOne (base : ℕ) (w : Array ℕ) (i : ℕ) : Bool :=
  if 80 ≤ i then true
  else
    let d := base + i
    if d == 0 || 300 < d || hasSqDiv d 17 || 40320 % d == 0 then true
    else
      let k := w.getD i 0
      let m := k * d
      decide (0 < m) && isOddPrime257 (m - 1) && isOddPrime257 (m + 1)

private def checkChunk (base : ℕ) (w : Array ℕ) (lo : ℕ) : ℕ → Bool
  | 0 => checkOne base w lo
  | d + 1 => checkChunk base w lo d && checkChunk base w (lo + 2 ^ d) d

private theorem checkChunk_sound (base : ℕ) (w : Array ℕ) :
    ∀ d lo, checkChunk base w lo d = true → ∀ i, lo ≤ i → i < lo + 2 ^ d → checkOne base w i = true
  | 0, lo, h, i, hlo, hhi => by
      have : i = lo := by omega
      subst this; exact h
  | d + 1, lo, h, i, hlo, hhi => by
      simp only [checkChunk, Bool.and_eq_true] at h
      by_cases hmid : i < lo + 2 ^ d
      · exact checkChunk_sound base w d lo h.1 i hlo hmid
      · exact checkChunk_sound base w d (lo + 2 ^ d) h.2 i (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem solveChunk (base : ℕ) (w : Array ℕ)
    (hchk : checkChunk base w 0 7 = true)
    (d : ℕ) (hlo : base ≤ d) (hhi : d < base + 80) (hd300 : d ≤ 300)
    (hsf : Squarefree d) (hnd : ¬ d ∣ (8 : ℕ).factorial) :
    ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ (m - 1).Prime ∧ (m + 1).Prime := by
  have hd0 : d ≠ 0 := hsf.ne_zero
  have hsqf : hasSqDiv d 17 = false := by
    cases h : hasSqDiv d 17
    · rfl
    · exact absurd hsf (hasSqDiv_not_sqfree d 17 h)
  have hfac : 40320 % d ≠ 0 := by
    intro hmod
    have : d ∣ 40320 := Nat.dvd_iff_mod_eq_zero.mpr hmod
    exact hnd (by simpa [show (8 : ℕ).factorial = 40320 by decide] using this)
  set i := d - base
  have hnot80 : ¬ 80 ≤ i := by omega
  have hd : base + i = d := by omega
  have hc := checkChunk_sound base w 7 0 hchk i (Nat.zero_le i) (by omega)
  have hskip : (d == 0 || 300 < d || hasSqDiv d 17 || 40320 % d == 0) = false := by
    simp only [hsqf, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨⟨hd0, by omega⟩, hfac⟩
  simp only [checkOne, hnot80, ↓reduceIte, hd, hskip, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨hmpos, hp1⟩, hp2⟩
  exact ⟨w.getD i 0 * d, hmpos, ⟨w.getD i 0, by ring⟩, isOddPrime257_prime _ hp1, isOddPrime257_prime _ hp2⟩

private def w0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 24, 0, 0, 0, 6, 0, 12, 0, 0, 9, 6, 0, 0, 12, 0, 0, 12, 0, 42, 0, 6, 3, 0, 0, 54, 6, 8, 0, 30, 0, 24, 0, 0, 3, 6, 0, 0, 0, 2, 0, 120, 0, 12, 0, 4, 6, 18, 0, 258, 21, 0, 0, 30, 3, 24, 0, 2, 0, 18, 0, 84, 27, 0, 0, 6, 4, 132]
private def w1 : Array ℕ := #[0, 0, 15, 54, 0, 12, 12, 4, 0, 48, 0, 12, 0, 14, 3, 6, 0, 114, 0, 0, 0, 42, 1, 6, 0, 0, 60, 6, 0, 48, 6, 18, 0, 24, 2, 48, 0, 0, 9, 12, 0, 0, 129, 10, 0, 0, 0, 144, 0, 8, 15, 30, 0, 36, 12, 0, 0, 6, 1, 12, 0, 2, 9, 6, 0, 42, 42, 0, 0, 12, 0, 78, 0, 0, 3, 18, 0, 24, 66, 40]
private def w2 : Array ℕ := #[0, 12, 0, 36, 0, 4, 27, 30, 0, 0, 6, 0, 0, 54, 2, 0, 0, 6, 24, 132, 0, 18, 6, 86, 0, 18, 7, 90, 0, 0, 3, 90, 0, 36, 57, 10, 0, 66, 0, 18, 0, 8, 21, 30, 0, 6, 3, 0, 0, 30, 0, 42, 0, 6, 3, 6, 0, 6, 24, 28, 0, 42, 9, 30, 0, 0, 12, 120, 0, 30, 24, 2, 0, 36, 0, 18, 0, 44, 6, 42]
private def w3 : Array ℕ := #[0, 18, 0, 0, 0, 0, 5, 6, 0, 18, 0, 18, 0, 30, 72, 4, 0, 54, 4, 120, 0, 0, 15, 84, 0, 24, 18, 16, 0, 60, 0, 12, 0, 4, 3, 0, 0, 210, 6, 0, 0, 12, 1, 6, 0, 2, 3, 6, 0, 0, 21, 38, 0, 60, 0, 12, 0, 0, 6, 30, 0]

private theorem chk0 : checkChunk 0 w0 0 7 = true := by decide +kernel
private theorem chk1 : checkChunk 80 w1 0 7 = true := by decide +kernel
private theorem chk2 : checkChunk 160 w2 0 7 = true := by decide +kernel
private theorem chk3 : checkChunk 240 w3 0 7 = true := by decide +kernel

end A090531Proof

theorem OMA.solution : OMA.R_oeis_a090531_R1_H1_R1.H1 := by
  intro d hle hsf hnd
  by_cases h0 : d < 80
  · exact A090531Proof.solveChunk 0 A090531Proof.w0 A090531Proof.chk0 d (by omega) h0 hle hsf hnd
  by_cases h1 : d < 160
  · exact A090531Proof.solveChunk 80 A090531Proof.w1 A090531Proof.chk1 d (by omega) h1 hle hsf hnd
  by_cases h2 : d < 240
  · exact A090531Proof.solveChunk 160 A090531Proof.w2 A090531Proof.chk2 d (by omega) h2 hle hsf hnd
  exact A090531Proof.solveChunk 240 A090531Proof.w3 A090531Proof.chk3 d (by omega) (by omega) hle hsf hnd
