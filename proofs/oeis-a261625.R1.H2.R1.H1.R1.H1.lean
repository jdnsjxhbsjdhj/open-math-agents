import OMAReductions.R_oeis_a261625_R1_H2_R1_H1_R1

-- Step oeis-a261625.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a261625.R1.H2.R1.H1.R1
-- Credit: @chrisneeley

private def trialOdd : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else trialOdd fuel n (d + 2)

private def fastPrime (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else trialOdd 400 n 3

private lemma trialOdd_true (fuel n d : ℕ) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (h : trialOdd fuel n d = true) :
    ∀ k, d ≤ k → k % 2 = 1 → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [trialOdd] at h
  | succ fuel ih =>
    simp only [trialOdd] at h
    split_ifs at h with h1 h2
    · intro k hk1 _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · intro k hk1 hkodd hk2
      rcases eq_or_lt_of_le hk1 with rfl | hlt
      · intro hdvd
        have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at h2
      · exact ih (d + 2) (by omega) (by omega) h k (by omega) hkodd hk2

private lemma fastPrime_sound (n : ℕ) (h : fastPrime n = true) : n.Prime := by
  unfold fastPrime at h
  split_ifs at h with h1 h2 h3
  · have : n = 2 := by simpa using h2
    subst this; decide
  · have hall := trialOdd_true 400 n 3 (by omega) (by omega) h
    have hn2 : 2 < n := by
      have : n ≠ 2 := by simpa using h2
      omega
    have hnodd : n % 2 ≠ 0 := by simpa using h3
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun m hmlt hm => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hm0 | hm1
    · have : m = 0 := by omega
      subst this; simp at hm; omega
    · obtain ⟨q, hq⟩ := hm
      have hq2 : 2 ≤ q := by nlinarith
      have hmodd : m % 2 = 1 := by
        by_contra hev
        have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
        have h2n : 2 ∣ n := h2m.trans ⟨q, hq⟩
        exact hnodd (Nat.mod_eq_zero_of_dvd h2n)
      have hqodd : q % 2 = 1 := by
        by_contra hev
        have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
        have h2n : 2 ∣ n := h2q.trans ⟨m, by rw [Nat.mul_comm]; exact hq⟩
        exact hnodd (Nat.mod_eq_zero_of_dvd h2n)
      rcases le_or_gt (m * m) n with hmm | hmm
      · exact hall m (by omega) hmodd hmm ⟨q, hq⟩
      · have hqq : q * q ≤ n := by nlinarith
        exact hall q (by omega) hqodd hqq ⟨m, by rw [Nat.mul_comm]; exact hq⟩

private lemma prime_coprime_sqrt_fact {p : ℕ} (hp : p.Prime) :
    p.Coprime p.sqrt.factorial := by
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  have hle : p ≤ p.sqrt := (hp.dvd_factorial).mp hdvd
  have hlt : p.sqrt < p := Nat.sqrt_lt_self hp.one_lt
  omega

private def witnessK : Array ℕ :=
  #[2, 1, 3, 0, 3, 0, 1, 1, 5, 0, 0, 11, 0, 0, 1, 0, 23, 0, 2, 1, 0, 3, 0, 5, 0, 3, 3, 3, 1, 1, 7, 5, 3, 0, 0, 2, 1, 1, 0, 0, 3, 1, 1, 0, 0, 2, 5, 1, 0, 1, 0, 13, 1, 7, 0, 0, 6, 0, 0, 2, 3, 21, 0, 1, 0, 0, 1, 0, 0, 0, 7, 16, 0, 0, 2, 0, 1, 1, 0, 13, 2, 3, 3, 5, 1, 7, 1, 0, 2, 0, 0, 13, 1, 1, 1, 0, 1, 0, 1, 16, 0, 11, 0, 1, 0, 3, 1, 1, 0, 0, 13, 5, 3, 0, 0, 0, 3, 0, 6, 1, 0, 5, 0, 2, 0, 12, 1, 1, 0, 2, 0, 3, 0, 1, 3, 0, 6, 2, 0, 0, 3, 1, 0, 1, 3, 0, 5, 2, 0, 0, 0, 3, 1, 0, 10, 0, 3, 6, 0, 0, 0, 1, 1, 16, 6, 0, 1, 0, 1, 0, 2, 1, 0, 5, 1, 18, 10, 3, 2, 0, 0, 1, 3, 1, 1, 0, 5, 1, 0, 3, 5, 1, 7, 0, 3, 2, 3, 0, 6, 0, 0, 1, 0, 1, 1, 2, 1, 0, 0, 1, 2, 10, 2, 1, 2, 0, 6, 1, 1, 0, 0, 6, 5, 0, 2, 0, 1, 0, 10, 7, 0, 13, 5, 0, 0, 2, 1, 3, 30, 5, 0, 11, 0, 0, 3, 7, 1, 0, 6, 2, 3, 3, 2, 0, 0, 0, 5, 1, 0, 1, 7, 1, 0, 2, 0, 2, 13, 1, 0, 0, 3, 1, 2, 1, 1, 0, 1, 0, 0, 1, 2, 1, 0, 1, 2, 0, 1, 2, 5, 2, 13, 5, 0, 0, 1, 0, 1, 2, 0, 0, 3, 1, 0, 7, 0, 2, 6, 0, 11, 0, 2, 5, 0, 11, 1, 3, 11, 0, 0, 0, 0, 3, 1, 0, 3, 37, 3, 3, 2, 2, 0, 21, 0]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private lemma checkAll :
    (List.range 333).all (fun i =>
      let n := 1004 + 3 * i
      let k := witnessK.getD i 0
      if k == 0 then fastPrime (n + 1) || fastPrime (2 * n + 1)
      else decide (0 < k ∧ 6 * k + 1 ≤ n) && fastPrime (6 * k + 1) && fastPrime (6 * k * n + 1)) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a261625_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi hmod hnp1 hnp2
  have hi_lt : (n - 1004) / 3 < 333 := by omega
  have hi_mem : (n - 1004) / 3 ∈ List.range 333 := List.mem_range.mpr hi_lt
  have hne : 1004 + 3 * ((n - 1004) / 3) = n := by omega
  have hcheck := List.all_eq_true.mp checkAll ((n - 1004) / 3) hi_mem
  simp only [hne] at hcheck
  set k := witnessK.getD ((n - 1004) / 3) 0
  by_cases hk0 : k = 0
  · simp only [hk0, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true] at hcheck
    rcases hcheck with hp1 | hp2
    · exact False.elim (hnp1 (fastPrime_sound _ hp1))
    · exact False.elim (hnp2 (fastPrime_sound _ hp2))
  · have hbeq : (k == 0) = false := beq_false_of_ne hk0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨hkpos, hkle⟩, hp1⟩, hp2⟩
    exact ⟨k, hkpos, hkle, fastPrime_sound _ hp1, prime_coprime_sqrt_fact (fastPrime_sound _ hp2)⟩
