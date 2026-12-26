import OMAReductions.R_oeis_a113604_R1_H2_R1_H3_R1

/-!
Proof of `oeis-a113604.R1.H2.R1.H3.R1.H1` by verified prime-iterate witnesses
for all `n ∈ (1000, 2000]` with `¬ 3 ∣ n`.
-/

namespace A113604Proof

open OMA.S_oeis_a113604

private def dsum4 (k : ℕ) : ℕ :=
  k % 10 + (k / 10) % 10 + (k / 100) % 10 + (k / 1000) % 10

private def fFast (k : ℕ) : ℕ := k + dsum4 k

private theorem digits_sum_step (k : ℕ) (hk : 0 < k) :
    (Nat.digits 10 k).sum = k % 10 + (Nat.digits 10 (k / 10)).sum := by
  rw [Nat.digits_def' (by omega) hk]
  simp

private theorem digits_sum_lt_10 (k : ℕ) (hk : k < 10) :
    (Nat.digits 10 k).sum = k % 10 := by
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [digits_sum_step k (by omega)]
    have hdiv : k / 10 = 0 := by omega
    rw [hdiv]; simp

private theorem digits_sum_lt_100 (k : ℕ) (hk : k < 100) :
    (Nat.digits 10 k).sum = k % 10 + (k / 10) % 10 := by
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [digits_sum_step k (by omega), digits_sum_lt_10 (k / 10) (by omega)]

private theorem digits_sum_lt_1000 (k : ℕ) (hk : k < 1000) :
    (Nat.digits 10 k).sum = k % 10 + (k / 10) % 10 + (k / 100) % 10 := by
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [digits_sum_step k (by omega), digits_sum_lt_100 (k / 10) (by omega)]
    have hdiv : k / 10 / 10 = k / 100 := by omega
    rw [hdiv]; omega

private theorem digits_sum_lt_10000 (k : ℕ) (hk : k < 10000) :
    (Nat.digits 10 k).sum = dsum4 k := by
  unfold dsum4
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [digits_sum_step k (by omega), digits_sum_lt_1000 (k / 10) (by omega)]
    have h1 : k / 10 / 10 = k / 100 := by omega
    have h2 : k / 10 / 100 = k / 1000 := by omega
    rw [h1, h2]; omega

private theorem f_eq_fFast (k : ℕ) (hk : k < 10000) : f k = fFast k := by
  unfold f fFast
  rw [digits_sum_lt_10000 k hk]

private theorem le_fFast (k : ℕ) : k ≤ fFast k := by
  unfold fFast; omega

private theorem le_iter_fFast : ∀ j n, n ≤ fFast^[j] n
  | 0, _ => le_refl _
  | j + 1, n => by
      rw [Function.iterate_succ_apply]
      exact le_trans (le_fFast n) (le_iter_fFast j (fFast n))

private theorem iter_f_eq : ∀ k n, fFast^[k] n < 10000 → f^[k] n = fFast^[k] n
  | 0, _, _ => rfl
  | k + 1, n, hlt => by
      have h1 : fFast n ≤ fFast^[k + 1] n := by
        rw [Function.iterate_succ_apply]
        exact le_iter_fFast k (fFast n)
      have hn : n < 10000 := by
        have := le_fFast n
        omega
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, f_eq_fFast n hn]
      exact iter_f_eq k (fFast n) (by simpa [Function.iterate_succ_apply] using hlt)

private def noDivOdd (n : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => decide (n % (2 * j + 3) ≠ 0) && noDivOdd n j

private theorem noDivOdd_sound (n : ℕ) :
    ∀ k, noDivOdd n k = true → ∀ j, j < k → n % (2 * j + 3) ≠ 0
  | 0, _, _, hj => by omega
  | k + 1, h, j, hj => by
      simp only [noDivOdd, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hjk : j = k
      · subst hjk; exact h.1
      · exact noDivOdd_sound n k h.2 j (by omega)

private def isOddPrime47 (n : ℕ) : Bool :=
  decide (2 < n) && decide (n < 2209) && decide (n % 2 ≠ 0) && noDivOdd n 23

private theorem isOddPrime47_prime (n : ℕ) (h : isOddPrime47 n = true) : n.Prime := by
  simp only [isOddPrime47, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hgt, hlt⟩, hodd⟩, hnd⟩
  by_contra hnp
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_two : 2 ≤ n.minFac := hmf_prime.two_le
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt : n.minFac < 47 := by nlinarith
  have hmf_odd : n.minFac % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ n.minFac := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hmf_dvd
    omega
  have hmf_ge3 : 3 ≤ n.minFac := by omega
  set j := (n.minFac - 3) / 2
  have hj_lt : j < 23 := by omega
  have hj_eq : 2 * j + 3 = n.minFac := by omega
  have hndj := noDivOdd_sound n 23 hnd j hj_lt
  rw [hj_eq] at hndj
  exact hndj (Nat.dvd_iff_mod_eq_zero.mp hmf_dvd)

private def checkOne (base : ℕ) (w : Array ℕ) (i : ℕ) : Bool :=
  if 100 ≤ i then true
  else
    let n := base + i
    if n % 3 = 0 then true
    else isOddPrime47 (fFast^[w.getD i 0] n)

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
    (n : ℕ) (hlo : base ≤ n) (hhi : n < base + 100) (hmod3 : n % 3 ≠ 0) :
    ∃ k : ℕ, (f^[k] n).Prime := by
  set i := n - base
  have hi : i < 100 := by omega
  have hnotge : ¬ 100 ≤ i := by omega
  have hn : base + i = n := by omega
  have hc := checkChunk_sound base w 7 0 hchk i (Nat.zero_le i) (by omega)
  simp only [checkOne, hnotge, ↓reduceIte, hn, hmod3] at hc
  set k := w.getD i 0
  have hp_prime : (fFast^[k] n).Prime := isOddPrime47_prime _ hc
  have hp_lt : fFast^[k] n < 2209 := by
    simp only [isOddPrime47, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.2
  have heq : f^[k] n = fFast^[k] n := iter_f_eq k n (by omega)
  exact ⟨k, heq ▸ hp_prime⟩

private def w0 : Array ℕ := #[8, 0, 7, 1, 0, 1, 6, 0, 0, 4, 0, 3, 0, 0, 5, 2, 0, 2, 0, 0, 0, 4, 0, 1, 1, 0, 3, 1, 0, 3, 0, 0, 0, 2, 0, 8, 2, 0, 0, 7, 0, 1, 1, 0, 6, 7, 0, 1, 0, 0, 0, 4, 0, 6, 5, 0, 6, 3, 0, 3, 0, 0, 0, 5, 0, 4, 2, 0, 0, 5, 0, 2, 2, 0, 4, 14, 0, 4, 3, 0, 1, 1, 0, 1, 3, 0, 0, 3, 0, 13, 0, 0, 0, 3, 0, 2, 0, 0, 2, 12]
private def w1 : Array ℕ := #[0, 11, 0, 0, 2, 10, 0, 2, 0, 0, 2, 1, 0, 9, 1, 0, 0, 1, 0, 4, 8, 0, 0, 3, 0, 7, 2, 0, 0, 8, 0, 2, 7, 0, 7, 6, 0, 1, 1, 0, 6, 3, 0, 8, 6, 0, 5, 5, 0, 2, 0, 0, 0, 7, 0, 5, 1, 0, 13, 4, 0, 4, 0, 0, 6, 3, 0, 3, 4, 0, 0, 3, 0, 1, 12, 0, 1, 5, 0, 2, 0, 0, 2, 2, 0, 3, 0, 0, 11, 1, 0, 2, 0, 0, 4, 1, 0, 1, 10, 0]
private def w2 : Array ℕ := #[0, 2, 0, 4, 1, 0, 1, 10, 0, 3, 3, 0, 0, 2, 0, 2, 0, 0, 9, 4, 0, 1, 0, 0, 3, 1, 0, 2, 0, 0, 0, 8, 0, 5, 2, 0, 0, 5, 0, 7, 1, 0, 3, 4, 0, 1, 6, 0, 0, 4, 0, 4, 2, 0, 3, 3, 0, 3, 0, 0, 5, 3, 0, 1, 1, 0, 1, 2, 0, 2, 4, 0, 2, 2, 0, 4, 0, 0, 0, 1, 0, 3, 0, 0, 1, 1, 0, 1, 0, 0, 0, 3, 0, 11, 2, 0, 0, 9, 0, 3]
private def w3 : Array ℕ := #[0, 0, 0, 2, 0, 2, 0, 0, 5, 10, 0, 1, 1, 0, 9, 1, 0, 8, 0, 0, 0, 4, 0, 9, 8, 0, 0, 6, 0, 3, 7, 0, 3, 8, 0, 7, 2, 0, 6, 10, 0, 5, 2, 0, 7, 3, 0, 9, 6, 0, 1, 4, 0, 1, 5, 0, 1, 6, 0, 2, 0, 0, 3, 8, 0, 5, 0, 0, 4, 1, 0, 3, 0, 0, 5, 2, 0, 7, 1, 0, 0, 4, 0, 5, 2, 0, 7, 3, 0, 6, 4, 0, 1, 5, 0, 3, 6, 0, 0, 4]
private def w4 : Array ℕ := #[0, 1, 5, 0, 3, 6, 0, 2, 0, 0, 4, 2, 0, 5, 2, 0, 5, 3, 0, 1, 1, 0, 0, 4, 0, 1, 0, 0, 0, 4, 0, 2, 0, 0, 3, 3, 0, 3, 0, 0, 1, 1, 0, 9, 1, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 27, 8, 0, 0, 1, 0, 6, 26, 0, 1, 1, 0, 1, 1, 0, 0, 26, 0, 7, 5, 0, 25, 7, 0, 1, 0, 0, 0, 5, 0, 25, 0, 0, 0, 6, 0, 4, 0, 0, 5, 24, 0, 6, 0, 0]
private def w5 : Array ℕ := #[4, 3, 0, 5, 24, 0, 6, 3, 0, 2, 0, 0, 1, 4, 0, 23, 1, 0, 2, 5, 0, 2, 0, 0, 3, 6, 0, 4, 22, 0, 0, 1, 0, 5, 1, 0, 1, 2, 0, 5, 5, 0, 0, 3, 0, 21, 4, 0, 0, 4, 0, 4, 0, 0, 1, 7, 0, 2, 0, 0, 3, 20, 0, 3, 3, 0, 0, 6, 0, 1, 0, 0, 6, 2, 0, 19, 1, 0, 0, 2, 0, 2, 0, 0, 19, 2, 0, 5, 5, 0, 1, 1, 0, 1, 18, 0, 0, 1, 0, 1]
private def w6 : Array ℕ := #[0, 0, 1, 18, 0, 1, 0, 0, 0, 4, 0, 4, 0, 0, 17, 6, 0, 3, 0, 0, 0, 3, 0, 1, 9, 0, 0, 16, 0, 5, 6, 0, 2, 2, 0, 18, 0, 0, 8, 4, 0, 5, 1, 0, 15, 1, 0, 1, 1, 0, 3, 17, 0, 15, 4, 0, 0, 7, 0, 6, 14, 0, 0, 2, 0, 16, 0, 0, 0, 14, 0, 3, 5, 0, 13, 15, 0, 6, 3, 0, 1, 1, 0, 13, 15, 0, 1, 2, 0, 4, 5, 0, 0, 12, 0, 14, 0, 0, 0, 5]
private def w7 : Array ℕ := #[0, 2, 12, 0, 14, 3, 0, 4, 0, 0, 1, 1, 0, 11, 6, 0, 1, 13, 0, 2, 0, 0, 0, 3, 0, 12, 10, 0, 5, 1, 0, 4, 0, 0, 12, 1, 0, 2, 1, 0, 0, 11, 0, 9, 3, 0, 0, 4, 0, 13, 11, 0, 0, 2, 0, 10, 1, 0, 0, 8, 0, 2, 12, 0, 10, 9, 0, 3, 2, 0, 1, 1, 0, 7, 9, 0, 0, 1, 0, 11, 2, 0, 0, 9, 0, 8, 0, 0, 0, 2, 0, 1, 6, 0, 8, 10, 0, 1, 7, 0]
private def w8 : Array ℕ := #[0, 6, 0, 8, 10, 0, 1, 7, 0, 2, 0, 0, 5, 2, 0, 5, 7, 0, 9, 1, 0, 8, 0, 0, 6, 4, 0, 1, 2, 0, 0, 4, 0, 6, 7, 0, 7, 8, 0, 8, 5, 0, 3, 1, 0, 3, 0, 0, 1, 5, 0, 6, 7, 0, 4, 6, 0, 7, 2, 0, 0, 1, 0, 4, 2, 0, 0, 5, 0, 6, 0, 0, 0, 3, 0, 5, 0, 0, 0, 6, 0, 1, 3, 0, 1, 5, 0, 1, 0, 0, 4, 20, 0, 2, 4, 0, 5, 4, 0, 4]
private def w9 : Array ℕ := #[0, 0, 2, 4, 0, 5, 0, 0, 4, 3, 0, 19, 0, 0, 1, 1, 0, 3, 4, 0, 2, 4, 0, 3, 18, 0, 15, 3, 0, 4, 0, 0, 0, 1, 0, 3, 2, 0, 3, 2, 0, 17, 3, 0, 15, 14, 0, 2, 0, 0, 0, 3, 0, 1, 2, 0, 1, 16, 0, 2, 2, 0, 15, 14, 0, 13, 6, 0, 2, 1, 0, 2, 0, 0, 1, 1, 0, 1, 0, 0, 15, 14, 0, 13, 3, 0, 0, 12, 0, 5, 1, 0, 0, 1, 0, 11, 0, 0, 0, 14]

private theorem chk0 : checkChunk 1001 w0 0 7 = true := by decide +kernel
private theorem chk1 : checkChunk 1101 w1 0 7 = true := by decide +kernel
private theorem chk2 : checkChunk 1201 w2 0 7 = true := by decide +kernel
private theorem chk3 : checkChunk 1301 w3 0 7 = true := by decide +kernel
private theorem chk4 : checkChunk 1401 w4 0 7 = true := by decide +kernel
private theorem chk5 : checkChunk 1501 w5 0 7 = true := by decide +kernel
private theorem chk6 : checkChunk 1601 w6 0 7 = true := by decide +kernel
private theorem chk7 : checkChunk 1701 w7 0 7 = true := by decide +kernel
private theorem chk8 : checkChunk 1801 w8 0 7 = true := by decide +kernel
private theorem chk9 : checkChunk 1901 w9 0 7 = true := by decide +kernel

end A113604Proof

theorem OMA.solution : OMA.R_oeis_a113604_R1_H2_R1_H3_R1.H1 := by
  intro n hlo hhi hcond
  have hnot3 : ¬ 3 ∣ n := (hcond 0).1
  have hmod3 : n % 3 ≠ 0 := by omega
  by_cases h0 : n < 1101
  · exact A113604Proof.solveChunk 1001 A113604Proof.w0 A113604Proof.chk0 n (by omega) h0 hmod3
  by_cases h1 : n < 1201
  · exact A113604Proof.solveChunk 1101 A113604Proof.w1 A113604Proof.chk1 n (by omega) h1 hmod3
  by_cases h2 : n < 1301
  · exact A113604Proof.solveChunk 1201 A113604Proof.w2 A113604Proof.chk2 n (by omega) h2 hmod3
  by_cases h3 : n < 1401
  · exact A113604Proof.solveChunk 1301 A113604Proof.w3 A113604Proof.chk3 n (by omega) h3 hmod3
  by_cases h4 : n < 1501
  · exact A113604Proof.solveChunk 1401 A113604Proof.w4 A113604Proof.chk4 n (by omega) h4 hmod3
  by_cases h5 : n < 1601
  · exact A113604Proof.solveChunk 1501 A113604Proof.w5 A113604Proof.chk5 n (by omega) h5 hmod3
  by_cases h6 : n < 1701
  · exact A113604Proof.solveChunk 1601 A113604Proof.w6 A113604Proof.chk6 n (by omega) h6 hmod3
  by_cases h7 : n < 1801
  · exact A113604Proof.solveChunk 1701 A113604Proof.w7 A113604Proof.chk7 n (by omega) h7 hmod3
  by_cases h8 : n < 1901
  · exact A113604Proof.solveChunk 1801 A113604Proof.w8 A113604Proof.chk8 n (by omega) h8 hmod3
  exact A113604Proof.solveChunk 1901 A113604Proof.w9 A113604Proof.chk9 n (by omega) (by omega) hmod3
