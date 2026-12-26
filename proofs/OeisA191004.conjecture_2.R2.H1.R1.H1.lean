import OMAReductions.R_OeisA191004_conjecture_2_R2_H1_R1

/-!
Verification of the coprime Lemoine condition for odd m in (64, 364] excluding {105, 247, 255}.
We check explicit prime witnesses q in {2, 3, 5, 7, 11, 13, 19} via a sound trial-division
boolean predicate up to 19 (sufficient for all n < 23 * 23 = 529), split into five chunks of 30.
-/

private def checkSmallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < 529) &&
    (decide (n ≤ 2) || decide (n % 2 ≠ 0)) &&
    (decide (n ≤ 3) || decide (n % 3 ≠ 0)) &&
    (decide (n ≤ 5) || decide (n % 5 ≠ 0)) &&
    (decide (n ≤ 7) || decide (n % 7 ≠ 0)) &&
    (decide (n ≤ 11) || decide (n % 11 ≠ 0)) &&
    (decide (n ≤ 13) || decide (n % 13 ≠ 0)) &&
    (decide (n ≤ 17) || decide (n % 17 ≠ 0)) &&
    (decide (n ≤ 19) || decide (n % 19 ≠ 0))

private lemma prime_of_checkSmallPrime {n : ℕ} (h : checkSmallPrime n = true) : n.Prime := by
  unfold checkSmallPrime at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, hlt⟩, hc2⟩, hc3⟩, hc5⟩, hc7⟩, hc11⟩, hc13⟩, hc17⟩, hc19⟩ := h
  by_contra hnp
  have hp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hpdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hpsq : (Nat.minFac n) ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hp2 : 2 ≤ Nat.minFac n := hp.two_le
  have hplt : Nat.minFac n < 23 := by nlinarith
  have hpmod : n % Nat.minFac n = 0 := Nat.mod_eq_zero_of_dvd hpdvd
  have hcases : Nat.minFac n = 2 ∨ Nat.minFac n = 3 ∨ Nat.minFac n = 5 ∨
      Nat.minFac n = 7 ∨ Nat.minFac n = 11 ∨ Nat.minFac n = 13 ∨
      Nat.minFac n = 17 ∨ Nat.minFac n = 19 := by
    by_contra hnot
    push_neg at hnot
    set p := Nat.minFac n
    have hnd2 : p % 2 ≠ 0 := fun hm => by
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hm) with h1 | h1 <;> omega
    have hnd3 : p % 3 ≠ 0 := fun hm => by
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm) with h1 | h1 <;> omega
    interval_cases p <;> omega
  rcases hcases with he | he | he | he | he | he | he | he <;>
    rw [he] at hpsq hpmod <;> omega

private def checkValid (m q : ℕ) : Bool :=
  (decide (m = 105) || decide (m = 247) || decide (m = 255)) ||
    ((decide (q = 2) || decide (q = 3) || decide (q = 5) || decide (q = 7) ||
        decide (q = 11) || decide (q = 13) || decide (q = 19)) &&
      decide (m % q ≠ 0) &&
      checkSmallPrime (m - 2 * q))

private lemma checkValid_sound {m q : ℕ} (h65 : 65 ≤ m)
    (hne105 : m ≠ 105) (hne247 : m ≠ 247) (hne255 : m ≠ 255)
    (hv : checkValid m q = true) :
    2 ≤ q ∧ q ≤ m / 2 ∧ q.Prime ∧ (m - 2 * q).Prime ∧ Nat.Coprime q m := by
  unfold checkValid at hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ((h1 | h2) | h3) | ⟨⟨hq, hmod⟩, hpcheck⟩
  · exact absurd h1 hne105
  · exact absurd h2 hne247
  · exact absurd h3 hne255
  · have hq2 : 2 ≤ q := by omega
    have hqle : q ≤ m / 2 := by omega
    have hqprime : q.Prime := by
      rcases hq with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
        exact prime_of_checkSmallPrime rfl
    have hpprime : (m - 2 * q).Prime := prime_of_checkSmallPrime hpcheck
    have hcop : Nat.Coprime q m := by
      rcases hqprime.eq_one_or_self_of_dvd (Nat.gcd q m) (Nat.gcd_dvd_left q m) with h1 | hqeq
      · exact h1
      · exfalso
        have hqm : q ∣ m := hqeq ▸ Nat.gcd_dvd_right q m
        exact hmod (Nat.mod_eq_zero_of_dvd hqm)
    exact ⟨hq2, hqle, hqprime, hpprime, hcop⟩

private def checkPairs (m : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => checkValid m q && checkPairs (m + 2) qs

private lemma checkPairs_sound {m : ℕ} {qs : List ℕ} (h : checkPairs m qs = true)
    (n : ℕ) (hge : m ≤ n) (hlt : n < m + 2 * qs.length) (hmod : (n - m) % 2 = 0) :
    ∃ q, checkValid n q = true := by
  induction qs generalizing m with
  | nil =>
    simp at hlt
    omega
  | cons q qs ih =>
    simp only [checkPairs, Bool.and_eq_true] at h
    by_cases hnm : n = m
    · exact ⟨q, hnm ▸ h.1⟩
    · have hlt' : n < (m + 2) + 2 * qs.length := by
        simp only [List.length_cons] at hlt
        omega
      exact ih h.2 (by omega) hlt' (by omega)

private def qs0 : List ℕ :=
  [2, 3, 5, 2, 3, 2, 2, 3, 5, 2, 3, 2, 3, 19, 2, 3, 7, 5, 2, 3, 0, 2, 3, 2, 2, 3, 2, 3, 7, 5]

private def qs1 : List ℕ :=
  [11, 7, 11, 2, 3, 2, 3, 13, 2, 2, 3, 5, 5, 7, 2, 2, 3, 5, 2, 3, 7, 2, 3, 2, 3, 13, 2, 3, 7, 2]

private def qs2 : List ℕ :=
  [2, 3, 5, 5, 7, 2, 2, 3, 2, 2, 3, 5, 5, 7, 7, 2, 3, 11, 5, 13, 7, 2, 3, 2, 2, 3, 2, 3, 7, 2]

private def qs3 : List ℕ :=
  [2, 0, 5, 5, 7, 0, 3, 13, 2, 3, 7, 2, 3, 7, 2, 2, 3, 5, 2, 3, 2, 2, 3, 5, 5, 7, 2, 3, 19, 5]

private def qs4 : List ℕ :=
  [11, 7, 13, 2, 3, 2, 2, 3, 2, 3, 7, 5, 11, 7, 11, 2, 3, 11, 2, 3, 7, 5, 19, 2, 2, 3, 2, 3, 7, 2]

private lemma chunk0_ok : checkPairs 65 qs0 = true := rfl
private lemma chunk1_ok : checkPairs 125 qs1 = true := rfl
private lemma chunk2_ok : checkPairs 185 qs2 = true := rfl
private lemma chunk3_ok : checkPairs 245 qs3 = true := rfl
private lemma chunk4_ok : checkPairs 305 qs4 = true := rfl

theorem OMA.solution : OMA.R_OeisA191004_conjecture_2_R2_H1_R1.H1 := by
  intro m hgt hle hodd hnotmem
  have hodd_mod : m % 2 = 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have h65 : 65 ≤ m := by omega
  have hne105 : m ≠ 105 := by intro h; exact hnotmem (by simp [h])
  have hne247 : m ≠ 247 := by intro h; exact hnotmem (by simp [h])
  have hne255 : m ≠ 255 := by intro h; exact hnotmem (by simp [h])
  have hvalid : ∃ q, checkValid m q = true := by
    by_cases h1 : m < 125
    · exact checkPairs_sound chunk0_ok m h65 (by rw [show qs0.length = 30 from rfl]; omega) (by omega)
    · by_cases h2 : m < 185
      · exact checkPairs_sound chunk1_ok m (by omega) (by rw [show qs1.length = 30 from rfl]; omega) (by omega)
      · by_cases h3 : m < 245
        · exact checkPairs_sound chunk2_ok m (by omega) (by rw [show qs2.length = 30 from rfl]; omega) (by omega)
        · by_cases h4 : m < 305
          · exact checkPairs_sound chunk3_ok m (by omega) (by rw [show qs3.length = 30 from rfl]; omega) (by omega)
          · exact checkPairs_sound chunk4_ok m (by omega) (by rw [show qs4.length = 30 from rfl]; omega) (by omega)
  obtain ⟨q, hq⟩ := hvalid
  obtain ⟨hq2, hqle, hqprime, hpprime, hcop⟩ :=
    checkValid_sound h65 hne105 hne247 hne255 hq
  exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq2, hqle⟩, hqprime, hpprime, hcop⟩⟩
