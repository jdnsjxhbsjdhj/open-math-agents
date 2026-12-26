import OMAReductions.R_OeisA401006_eventually_prime_R2_H1_R1

namespace OMA.P_OeisA401006_eventually_prime_R2_H1_R1_H1

open OeisA401006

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
  else trialOdd 50 n 3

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
  · simp at h2
    subst h2
    exact Nat.prime_two
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun m hm1 hm2 hdvd => ?_⟩
    by_cases hsq : m * m ≤ n
    · have hm_odd : m % 2 = 1 := by
        by_contra hev
        have h2d : 2 ∣ m := by omega
        have h2n : 2 ∣ n := dvd_trans h2d hdvd
        have : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2n
        simp [this] at h3
      exact trialOdd_true 50 n 3 (by omega) (by omega) h m (by omega) hm_odd hsq hdvd
    · obtain ⟨k, hk⟩ := hdvd
      have hk_ge : 2 ≤ k := by
        by_contra hlt
        interval_cases k <;> omega
      have hk_sq : k * k ≤ n := by nlinarith
      have hk_dvd : k ∣ n := ⟨m, by linarith⟩
      have hk_odd : k % 2 = 1 := by
        by_contra hev
        have h2d : 2 ∣ k := by omega
        have h2n : 2 ∣ n := dvd_trans h2d hk_dvd
        have : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2n
        simp [this] at h3
      exact trialOdd_true 50 n 3 (by omega) (by omega) h k (by omega) hk_odd hk_sq hk_dvd

private lemma prime_dvd_prod_le {p : ℕ} :
    ∀ (ms : List ℕ), (∀ r ∈ ms, r.Prime ∧ r ≤ p) →
      ∀ q, q.Prime → q ∣ ms.prod → q ≤ p
  | [], _, q, hq, hdvd => by
    simp only [List.prod_nil] at hdvd
    exact absurd (Nat.eq_one_of_dvd_one hdvd) hq.ne_one
  | r :: rs, hall, q, hq, hdvd => by
    simp only [List.prod_cons] at hdvd
    have hr := hall r (List.mem_cons_self ..)
    rcases hq.dvd_mul.mp hdvd with hqr | hqrs
    · have hEq := (Nat.prime_dvd_prime_iff_eq hq hr.1).mp hqr
      omega
    · exact prime_dvd_prod_le rs (fun x hx => hall x (List.mem_cons_of_mem _ hx)) q hq hqrs

private def fastDigitPow (p : ℕ) : ℕ :=
  if p < 10 then 10 else if p < 100 then 100 else 1000

private lemma decimalDigitCount_eq_of_lt_10 {p : ℕ} (hp1 : 0 < p) (hp2 : p < 10) :
    decimalDigitCount p = 1 := by
  simp only [decimalDigitCount, hp1.ne', ↓reduceIte]
  rw [Nat.digits_of_lt 10 p hp1.ne' hp2]
  rfl

private lemma decimalDigitCount_eq_of_lt_100 {p : ℕ} (hp1 : 10 ≤ p) (hp2 : p < 100) :
    decimalDigitCount p = 2 := by
  have hp0 : p ≠ 0 := by omega
  simp only [decimalDigitCount, hp0, ↓reduceIte]
  rw [Nat.digits_def' (by decide) (by omega : 0 < p)]
  have hq0 : p / 10 ≠ 0 := by omega
  have hq10 : p / 10 < 10 := by omega
  rw [Nat.digits_of_lt 10 (p / 10) hq0 hq10]
  rfl

private lemma decimalAppend_eq_fast {m p : ℕ} (hp1 : 0 < p) (hp2 : p < 100) :
    decimalAppend m p = m * fastDigitPow p + p := by
  unfold decimalAppend fastDigitPow
  by_cases h10 : p < 10
  · simp [h10, decimalDigitCount_eq_of_lt_10 hp1 h10]
  · simp [h10, hp2, decimalDigitCount_eq_of_lt_100 (by omega) hp2]

private def allPrimeLe (p : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => fastPrime r && decide (r ≤ p) && allPrimeLe p rs

private lemma allPrimeLe_sound {p : ℕ} :
    ∀ (ms : List ℕ), allPrimeLe p ms = true → ∀ r ∈ ms, r.Prime ∧ r ≤ p
  | [], _, _, h => by simp at h
  | r :: rs, h, x, hx => by
    simp only [allPrimeLe, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨fastPrime_sound x h.1.1, h.1.2⟩
    · exact allPrimeLe_sound rs h.2 x hx'

private def checkStep (n m p next : ℕ) (ms : List ℕ) : Bool :=
  decide (1 < m) && decide (p < 100) && fastPrime p &&
    (n == m * p) && (ms.prod == m) && allPrimeLe p ms &&
    (m * fastDigitPow p + p == next)

private lemma checkStep_sound {n m p next : ℕ} {ms : List ℕ}
    (h : checkStep n m p next ms = true) : a n = next := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hm1, hp100⟩, hpp⟩, hprod⟩, hms⟩, hle⟩, hnext⟩
  have hp : p.Prime := fastPrime_sound p hpp
  have hn1 : 1 < n := by nlinarith [hp.two_le]
  have hnp : ¬ n.Prime := by
    rw [hprod]
    exact Nat.not_prime_mul (by omega) hp.ne_one
  have hmax : n.maxPrimeFac = p := by
    apply le_antisymm
    · have hqp := Nat.prime_maxPrimeFac_of_one_lt n hn1
      have hqd : n.maxPrimeFac ∣ m * p := hprod ▸ Nat.maxPrimeFac_dvd
      rcases hqp.dvd_mul.mp hqd with hqm | hqp_dvd
      · rw [← hms] at hqm
        exact prime_dvd_prod_le ms (allPrimeLe_sound ms hle) _ hqp hqm
      · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hqp_dvd)
    · exact Nat.le_maxPrimeFac (by omega) hp (hprod ▸ dvd_mul_left p m)
  have hdiv : n / p = m := by
    rw [hprod]
    exact Nat.mul_div_cancel m hp.pos
  simp only [a, not_le.mpr hn1, ↓reduceIte, hnp, hmax, hdiv]
  rw [decimalAppend_eq_fast hp.pos hp100, hnext]

private def checkOrbit (n : ℕ) (steps : List (ℕ × ℕ × ℕ × List ℕ)) (p q : ℕ) : Bool :=
  match steps with
  | [] =>
    if q == 0 then fastPrime n
    else decide (2 < p) && decide (p ≤ q) && fastPrime p && fastPrime q && (n == p * q)
  | (m, pf, next, ms) :: rest =>
    checkStep n m pf next ms && checkOrbit next rest p q

private lemma checkOrbit_sound :
    ∀ (steps : List (ℕ × ℕ × ℕ × List ℕ)) (n p q : ℕ),
      checkOrbit n steps p q = true →
      ∃ t : ℕ, ((a^[t]) n).Prime ∨
        ∃ p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ 2 < p' ∧ p' ≤ q' ∧ (a^[t]) n = p' * q'
  | [], n, p, q, h => by
    simp only [checkOrbit] at h
    split_ifs at h with hq
    · exact ⟨0, Or.inl (fastPrime_sound n h)⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨hp2, hpq⟩, hpp⟩, hqq⟩, hmul⟩
      exact ⟨0, Or.inr ⟨p, q, fastPrime_sound p hpp, fastPrime_sound q hqq, hp2, hpq, hmul⟩⟩
  | (m, pf, next, ms) :: rest, n, p, q, h => by
    simp only [checkOrbit, Bool.and_eq_true] at h
    have hstep : a n = next := checkStep_sound h.1
    obtain ⟨t, ht⟩ := checkOrbit_sound rest next p q h.2
    refine ⟨t + 1, ?_⟩
    rwa [Function.iterate_succ_apply, hstep]

private def checkList : ℕ → List (List (ℕ × ℕ × ℕ × List ℕ) × ℕ × ℕ) → Bool
  | _, [] => true
  | target, (steps, p, q) :: rest =>
    checkOrbit target steps p q && checkList (target + 2) rest

private lemma checkList_spec :
    ∀ (l : List (List (ℕ × ℕ × ℕ × List ℕ) × ℕ × ℕ)) (target k : ℕ),
      checkList target l = true → k < l.length →
      ∃ t : ℕ, ((a^[t]) (target + 2 * k)).Prime ∨
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p ≤ q ∧ (a^[t]) (target + 2 * k) = p * q
  | [], _, _, _, hk => by simp at hk
  | (steps, p, q) :: rest, target, 0, h, _ => by
    simp only [checkList, Bool.and_eq_true] at h
    simpa using checkOrbit_sound steps target p q h.1
  | (_, _, _) :: rest, target, k + 1, h, hk => by
    simp only [checkList, Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    have := checkList_spec rest (target + 2) k h.2 hk
    have heq : target + 2 + 2 * k = target + 2 * (k + 1) := by omega
    rwa [heq] at this

private def entries0 : List (List (ℕ × ℕ × ℕ × List ℕ) × ℕ × ℕ) := [
  ([], 0, 0),
  ([], 0, 0),
  ([], 0, 0),
  ([], 3, 3),
  ([], 0, 0),
  ([], 0, 0),
  ([], 3, 5),
  ([], 0, 0),
  ([], 0, 0),
  ([], 3, 7),
  ([], 0, 0),
  ([], 5, 5),
  ([(9, 3, 93, [3, 3])], 3, 31),
  ([], 0, 0),
  ([], 0, 0),
  ([], 3, 11),
  ([], 5, 7),
  ([], 0, 0),
  ([], 3, 13),
  ([], 0, 0),
  ([], 0, 0),
  ([(9, 5, 95, [3, 3])], 5, 19),
  ([], 0, 0),
  ([], 7, 7),
  ([], 3, 17),
  ([], 0, 0),
  ([], 5, 11),
  ([], 3, 19),
  ([], 0, 0),
  ([], 0, 0),
  ([(9, 7, 97, [3, 3])], 0, 0),
  ([], 5, 13),
  ([], 0, 0),
  ([], 3, 23),
  ([], 0, 0),
  ([], 0, 0),
  ([(15, 5, 155, [3, 5])], 5, 31),
  ([], 7, 11),
  ([], 0, 0),
  ([(27, 3, 273, [3, 3, 3]), (21, 13, 2113, [3, 7])], 0, 0)
]

private def entries1 : List (List (ℕ × ℕ × ℕ × List ℕ) × ℕ × ℕ) := [
  ([], 0, 0),
  ([], 5, 17),
  ([], 3, 29),
  ([], 0, 0),
  ([], 7, 13),
  ([], 3, 31),
  ([], 5, 19),
  ([], 0, 0),
  ([(9, 11, 911, [3, 3])], 0, 0),
  ([], 0, 0),
  ([], 0, 0),
  ([(15, 7, 157, [3, 5])], 0, 0),
  ([], 0, 0),
  ([], 0, 0),
  ([], 3, 37),
  ([], 0, 0),
  ([], 5, 23),
  ([(9, 13, 913, [3, 3])], 11, 83),
  ([], 7, 17),
  ([], 11, 11),
  ([], 3, 41),
  ([(25, 5, 255, [5, 5]), (15, 17, 1517, [3, 5])], 37, 41),
  ([], 0, 0),
  ([], 3, 43),
  ([], 0, 0),
  ([], 7, 19),
  ([(27, 5, 275, [3, 3, 3]), (25, 11, 2511, [5, 5]), (81, 31, 8131, [3, 3, 3, 3])], 47, 173),
  ([], 0, 0),
  ([], 0, 0),
  ([], 3, 47),
  ([], 11, 13),
  ([], 5, 29),
  ([(21, 7, 217, [3, 7])], 7, 31),
  ([], 0, 0),
  ([], 0, 0),
  ([(9, 17, 917, [3, 3])], 7, 131),
  ([], 5, 31),
  ([], 0, 0),
  ([], 3, 53),
  ([], 7, 23)
]

private def entries2 : List (List (ℕ × ℕ × ℕ × List ℕ) × ℕ × ℕ) := [
  ([], 0, 0),
  ([(15, 11, 1511, [3, 5])], 0, 0),
  ([], 0, 0),
  ([], 13, 13),
  ([(9, 19, 919, [3, 3])], 0, 0),
  ([], 0, 0),
  ([(25, 7, 257, [5, 5])], 0, 0),
  ([], 3, 59),
  ([], 0, 0),
  ([], 0, 0),
  ([], 3, 61),
  ([], 5, 37),
  ([], 11, 17),
  ([(27, 7, 277, [3, 3, 3])], 0, 0),
  ([], 0, 0),
  ([], 0, 0),
  ([(15, 13, 1513, [3, 5])], 17, 89),
  ([], 0, 0),
  ([], 0, 0),
  ([], 3, 67),
  ([], 7, 29),
  ([], 5, 41),
  ([(9, 23, 923, [3, 3])], 13, 71),
  ([], 11, 19),
  ([], 0, 0),
  ([], 3, 71),
  ([], 5, 43),
  ([], 7, 31),
  ([], 3, 73),
  ([], 13, 17),
  ([], 0, 0),
  ([(45, 5, 455, [3, 3, 5]), (35, 13, 3513, [5, 7])], 3, 1171),
  ([], 0, 0),
  ([], 0, 0),
  ([(21, 11, 2111, [3, 7])], 0, 0),
  ([], 0, 0),
  ([], 5, 47),
  ([], 3, 79),
  ([], 0, 0),
  ([], 0, 0)
]

private def entries3 : List (List (ℕ × ℕ × ℕ × List ℕ) × ℕ × ℕ) := [
  ([(81, 3, 813, [3, 3, 3, 3])], 3, 271),
  ([(35, 7, 357, [5, 7]), (21, 17, 2117, [3, 7])], 29, 73),
  ([], 13, 19),
  ([], 3, 83),
  ([], 0, 0),
  ([], 11, 23),
  ([(15, 17, 1517, [3, 5])], 37, 41),
  ([], 0, 0),
  ([], 7, 37),
  ([(9, 29, 929, [3, 3])], 0, 0),
  ([], 0, 0),
  ([], 5, 53),
  ([], 3, 89),
  ([], 0, 0),
  ([], 0, 0),
  ([(21, 13, 2113, [3, 7])], 0, 0),
  ([(25, 11, 2511, [5, 5]), (81, 31, 8131, [3, 3, 3, 3])], 47, 173),
  ([], 0, 0),
  ([(9, 31, 931, [3, 3]), (49, 19, 4919, [7, 7])], 0, 0),
  ([], 0, 0),
  ([], 0, 0),
  ([(15, 19, 1519, [3, 5]), (49, 31, 4931, [7, 7])], 0, 0),
  ([], 7, 41),
  ([], 17, 17),
  ([], 3, 97),
  ([], 0, 0),
  ([], 5, 59),
  ([(27, 11, 2711, [3, 3, 3])], 0, 0),
  ([], 13, 23),
  ([], 7, 43)
]

private theorem ok0 : checkList 3 entries0 = true ∧ entries0.length = 40 := by decide
private theorem ok1 : checkList 83 entries1 = true ∧ entries1.length = 40 := by decide
private theorem ok2 : checkList 163 entries2 = true ∧ entries2.length = 40 := by decide
private theorem ok3 : checkList 243 entries3 = true ∧ entries3.length = 30 := by decide

private theorem main : OMA.R_OeisA401006_eventually_prime_R2_H1_R1.H1 := by
  intro n hlo hhi hodd
  have hge3 : 3 ≤ n := by omega
  let k := (n - 3) / 2
  have hn : n = 3 + 2 * k := by omega
  rw [hn]
  by_cases h1 : k < 40
  · exact checkList_spec entries0 3 k ok0.1 (by rw [ok0.2]; exact h1)
  · by_cases h2 : k < 80
    · have := checkList_spec entries1 83 (k - 40) ok1.1 (by rw [ok1.2]; omega)
      have heq : 83 + 2 * (k - 40) = 3 + 2 * k := by omega
      rwa [heq] at this
    · by_cases h3 : k < 120
      · have := checkList_spec entries2 163 (k - 80) ok2.1 (by rw [ok2.2]; omega)
        have heq : 163 + 2 * (k - 80) = 3 + 2 * k := by omega
        rwa [heq] at this
      · have := checkList_spec entries3 243 (k - 120) ok3.1 (by rw [ok3.2]; omega)
        have heq : 243 + 2 * (k - 120) = 3 + 2 * k := by omega
        rwa [heq] at this

end OMA.P_OeisA401006_eventually_prime_R2_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA401006_eventually_prime_R2_H1_R1.H1 :=
  OMA.P_OeisA401006_eventually_prime_R2_H1_R1_H1.main
