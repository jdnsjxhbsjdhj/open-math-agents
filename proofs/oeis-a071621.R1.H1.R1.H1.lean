import OMAReductions.R_oeis_a071621_R1_H1_R1

/-!
Proof of `oeis-a071621.R1.H1.R1.H1`: every prime `r` with `17 < r ≤ 300`
can be written as `a * b + c * d` with `a, b, c, d` prime.
-/

namespace A071621Proof

open OMA.S_oeis_a071621

private def noDivOdd18 (n : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => decide (n = 2 * j + 3 ∨ n % (2 * j + 3) ≠ 0) && noDivOdd18 n j

private theorem noDivOdd18_sound (n : ℕ) :
    ∀ k, noDivOdd18 n k = true → ∀ j, j < k → n = 2 * j + 3 ∨ n % (2 * j + 3) ≠ 0
  | 0, _, _, hj => by omega
  | k + 1, h, j, hj => by
      simp only [noDivOdd18, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hjk : j = k
      · subst hjk; exact h.1
      · exact noDivOdd18_sound n k h.2 j (by omega)

private theorem noDivOdd18_complete (n : ℕ) (hp : n.Prime) :
    ∀ k, noDivOdd18 n k = true
  | 0 => rfl
  | k + 1 => by
      simp only [noDivOdd18, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, noDivOdd18_complete n hp k⟩
      by_cases heq : n = 2 * k + 3
      · exact Or.inl heq
      · right
        intro hmod
        have hdvd : (2 * k + 3) ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hmod
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hself <;> omega

private def isPrime300 (n : ℕ) : Bool :=
  n == 2 || (decide (2 < n) && decide (n < 361) && decide (n % 2 ≠ 0) && noDivOdd18 n 8)

private theorem isPrime300_sound (n : ℕ) (h : isPrime300 n = true) : n.Prime := by
  simp only [isPrime300, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨⟨hgt, hlt⟩, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_two : 2 ≤ n.minFac := hmf_prime.two_le
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt_n : n.minFac < n := by nlinarith
    have hmf_lt : n.minFac < 19 := by nlinarith
    have hmf_odd : n.minFac % 2 = 1 := by
      by_contra hev
      have h2 : 2 ∣ n.minFac := by omega
      have h2n : 2 ∣ n := dvd_trans h2 hmf_dvd
      omega
    have hmf_ge3 : 3 ≤ n.minFac := by omega
    set j := (n.minFac - 3) / 2
    have hj_lt : j < 8 := by omega
    have hj_eq : 2 * j + 3 = n.minFac := by omega
    have hndj := noDivOdd18_sound n 8 hnd j hj_lt
    rw [hj_eq] at hndj
    rcases hndj with hne | hmod
    · omega
    · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hmf_dvd)

private theorem isPrime300_complete (n : ℕ) (hlt : n < 361) (hp : n.Prime) :
    isPrime300 n = true := by
  simp only [isPrime300, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h2 : n = 2
  · exact Or.inl h2
  · right
    have hgt : 2 < n := by have := hp.two_le; omega
    have hodd : n % 2 ≠ 0 := by
      intro hev
      have hdvd : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hev
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | hs <;> omega
    exact ⟨⟨⟨hgt, hlt⟩, hodd⟩, noDivOdd18_complete n hp 8⟩

private def checkOne (base : ℕ) (w : Array (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : Bool :=
  if 80 ≤ i then true
  else
    let r := base + i
    if 300 < r || r ≤ 17 || !isPrime300 r then true
    else
      let t := w.getD i (0, 0, 0, 0)
      isPrime300 t.1 && isPrime300 t.2.1 && isPrime300 t.2.2.1 && isPrime300 t.2.2.2 &&
      decide (t.1 * t.2.1 + t.2.2.1 * t.2.2.2 = r)

private def checkChunk (base : ℕ) (w : Array (ℕ × ℕ × ℕ × ℕ)) (lo : ℕ) : ℕ → Bool
  | 0 => checkOne base w lo
  | d + 1 => checkChunk base w lo d && checkChunk base w (lo + 2 ^ d) d

private theorem checkChunk_sound (base : ℕ) (w : Array (ℕ × ℕ × ℕ × ℕ)) :
    ∀ d lo, checkChunk base w lo d = true → ∀ i, lo ≤ i → i < lo + 2 ^ d → checkOne base w i = true
  | 0, lo, h, i, hlo, hhi => by
      have : i = lo := by omega
      subst this; exact h
  | d + 1, lo, h, i, hlo, hhi => by
      simp only [checkChunk, Bool.and_eq_true] at h
      by_cases hmid : i < lo + 2 ^ d
      · exact checkChunk_sound base w d lo h.1 i hlo hmid
      · exact checkChunk_sound base w d (lo + 2 ^ d) h.2 i (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem solveChunk (base : ℕ) (w : Array (ℕ × ℕ × ℕ × ℕ))
    (hchk : checkChunk base w 0 7 = true)
    (r : ℕ) (hlo : base ≤ r) (hhi : r < base + 80) (hr300 : r ≤ 300) (hr17 : 17 < r) (hp : r.Prime) :
    IsRepresentable r := by
  set i := r - base
  have hi : i < 128 := by omega
  have hnot80 : ¬ 80 ≤ i := by omega
  have hr : base + i = r := by omega
  have hpr : isPrime300 r = true := isPrime300_complete r (by omega) hp
  have hc := checkChunk_sound base w 7 0 hchk i (Nat.zero_le i) (by omega)
  have hcond : (300 < r || r ≤ 17 || !isPrime300 r) = false := by
    simp only [hpr, Bool.not_true, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [checkOne, hnot80, ↓reduceIte, hr, hcond, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨ha, hb⟩, hc'⟩, hd⟩, heq⟩
  exact ⟨(w.getD i (0, 0, 0, 0)).1, (w.getD i (0, 0, 0, 0)).2.1,
    (w.getD i (0, 0, 0, 0)).2.2.1, (w.getD i (0, 0, 0, 0)).2.2.2,
    isPrime300_sound _ ha, isPrime300_sound _ hb, isPrime300_sound _ hc', isPrime300_sound _ hd, heq⟩

private def w0 : Array (ℕ × ℕ × ℕ × ℕ) := #[(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 3, 5), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 7, 3, 3), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 5, 5), (0, 0, 0, 0), (2, 3, 5, 5), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 3, 11), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 3, 5, 7), (0, 0, 0, 0), (2, 2, 3, 13), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 7, 3, 11), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 7, 7), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 5, 11), (0, 0, 0, 0), (2, 2, 3, 19), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 5, 3, 19), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 3, 5, 13), (0, 0, 0, 0), (2, 2, 3, 23), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 5, 3, 23)]
private def w1 : Array (ℕ × ℕ × ℕ × ℕ) := #[(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 3, 7, 11), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 5, 17), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 3, 31), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 3, 5, 19), (0, 0, 0, 0), (2, 5, 3, 31), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 7, 3, 31), (0, 0, 0, 0), (2, 7, 5, 19), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 11, 7, 13), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 3, 41), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 5, 11, 11), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 7, 19), (0, 0, 0, 0), (2, 3, 7, 19), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 5, 29), (0, 0, 0, 0), (2, 3, 5, 29), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 7, 11, 13), (0, 0, 0, 0), (0, 0, 0, 0)]
private def w2 : Array (ℕ × ℕ × ℕ × ℕ) := #[(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 3, 53), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 3, 7, 23), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 13, 13), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 5, 13, 13), (0, 0, 0, 0), (2, 2, 3, 59), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 11, 17), (0, 0, 0, 0), (2, 3, 11, 17), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 5, 11, 17), (0, 0, 0, 0), (2, 7, 5, 37), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 3, 5, 41), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 3, 73), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 3, 13, 17), (0, 0, 0, 0), (2, 5, 3, 73), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 7, 3, 73), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 5, 47)]
private def w3 : Array (ℕ × ℕ × ℕ × ℕ) := #[(0, 0, 0, 0), (2, 2, 3, 79), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 13, 19), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 11, 23), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 7, 37), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 5, 53), (0, 0, 0, 0), (2, 2, 3, 89), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 5, 3, 89), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 7, 3, 89), (0, 0, 0, 0), (2, 17, 3, 83), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 2, 17, 17), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)]

private theorem chk0 : checkChunk 0 w0 0 7 = true := by decide +kernel
private theorem chk1 : checkChunk 80 w1 0 7 = true := by decide +kernel
private theorem chk2 : checkChunk 160 w2 0 7 = true := by decide +kernel
private theorem chk3 : checkChunk 240 w3 0 7 = true := by decide +kernel

end A071621Proof

theorem OMA.solution : OMA.R_oeis_a071621_R1_H1_R1.H1 := by
  intro r hle hp h17
  by_cases h0 : r < 80
  · exact A071621Proof.solveChunk 0 A071621Proof.w0 A071621Proof.chk0 r (by omega) h0 hle h17 hp
  by_cases h1 : r < 160
  · exact A071621Proof.solveChunk 80 A071621Proof.w1 A071621Proof.chk1 r (by omega) h1 hle h17 hp
  by_cases h2 : r < 240
  · exact A071621Proof.solveChunk 160 A071621Proof.w2 A071621Proof.chk2 r (by omega) h2 hle h17 hp
  exact A071621Proof.solveChunk 240 A071621Proof.w3 A071621Proof.chk3 r (by omega) (by omega) hle h17 hp
