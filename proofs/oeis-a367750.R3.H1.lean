import OMAReductions.R_oeis_a367750_R3

/-!
# Proof of `oeis-a367750.R3.H1`

Certifies the first 77 terms of OEIS A367750 (`terms 75`) via a fast computable mirror of `lnm`,
prime selection, and `next`, and deduces that every prime `p < a n` for `1 ≤ n ≤ 76` with
`(a n).Prime` appears at an earlier index `1 ≤ j < n`.
-/

namespace OMA.P_oeis_a367750_R3_H1

open OMA.S_oeis_a367750 OMA.R_oeis_a367750_R3

private def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDiv n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false else noDiv n 2 n

private lemma noDiv_eq_true_iff (n : ℕ) :
    ∀ (fuel d : ℕ), 2 ≤ d → n ≤ d + fuel →
      (noDiv n d fuel = true ↔ ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n)
  | 0, d, hd, hle => by
    simp only [noDiv, true_iff]
    intro k hdk hsq
    have h2k : 2 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    omega
  | fuel + 1, d, hd, hle => by
    unfold noDiv
    split_ifs with hgt hmod
    · simp only [true_iff]
      intro k hdk hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [false_iff, not_forall, not_not]
      have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      exact ⟨d, le_rfl, by omega, hdiv⟩
    · rw [noDiv_eq_true_iff n fuel (d + 1) (by omega) (by omega)]
      have hndiv : ¬ d ∣ n := by
        intro hdiv
        apply hmod
        exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdiv)
      constructor
      · intro h k hdk hsq
        by_cases hkd : k = d
        · subst hkd; exact hndiv
        · exact h k (by omega) hsq
      · intro h k hdk hsq
        exact h k (by omega) hsq

private lemma isPrimeB_eq_true_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  split_ifs with hlt
  · simp only [false_iff]
    intro hp
    have := hp.two_le
    omega
  · rw [noDiv_eq_true_iff n n 2 (by omega) (by omega)]
    constructor
    · intro h
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmin_ge2 : 2 ≤ n.minFac := (Nat.minFac_prime hne1).two_le
      have hmin_sq : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      exact h n.minFac hmin_ge2 hmin_sq (Nat.minFac_dvd n)
    · intro hp k hk hsq hdiv
      rcases hp.eq_one_or_self_of_dvd k hdiv with rfl | rfl
      · omega
      · have h2 : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
        omega

private def allMultsIn (l : List ℕ) (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | k, m + 1 => decide (k ∈ l) && allMultsIn l p (k + p) m

private lemma allMultsIn_eq_true (l : List ℕ) (p : ℕ) :
    ∀ (m k : ℕ), allMultsIn l p k m = true → ∀ t < m, k + t * p ∈ l
  | 0, _, _, _, ht => by omega
  | m + 1, k, h, t, ht => by
    simp only [allMultsIn, Bool.and_eq_true, decide_eq_true_eq] at h
    cases t with
    | zero => simpa using h.1
    | succ t =>
      have ih := allMultsIn_eq_true l p m (k + p) h.2 t (by omega)
      have heq : k + (t + 1) * p = k + p + t * p := by ring
      rwa [heq]

private def isLnmB (l : List ℕ) (p x : ℕ) : Bool :=
  decide (0 < p) && decide (0 < x) && (x % p == 0) &&
    !decide (x ∈ l) && allMultsIn l p p (x / p - 1)

private lemma lnm_eq_of_isLnmB (l : List ℕ) (p x : ℕ) (h : isLnmB l p x = true) :
    lnm l p = x := by
  simp only [isLnmB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hp, hx⟩, hmod⟩, hnot⟩, hall⟩ := h
  have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero hmod
  have hmem : x ∈ {k : ℕ | 0 < k ∧ p ∣ k ∧ k ∉ l} := ⟨hx, hdvd, hnot⟩
  unfold lnm
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨x, hmem⟩
    rintro y ⟨hy, hydvd, hynot⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨q, rfl⟩ := hydvd
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp at hy
      · exact hq
    have hx_eq : x = p * (x / p) := (Nat.mul_div_cancel' hdvd).symm
    have hq_lt : q < x / p := by
      by_contra hge
      push Not at hge
      have := Nat.mul_le_mul_left p hge
      omega
    have ht_lt : q - 1 < x / p - 1 := by omega
    have hin := allMultsIn_eq_true l p (x / p - 1) p hall (q - 1) ht_lt
    have heq : p + (q - 1) * p = p * q := by
      rcases Nat.exists_eq_succ_of_ne_zero hq_pos.ne' with ⟨q', rfl⟩
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      ring
    rw [heq] at hin
    exact hynot hin

private def allPrimesDiv (m : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 => (!isPrimeB q || (m % q == 0)) && allPrimesDiv m q

private lemma allPrimesDiv_eq_true (m : ℕ) :
    ∀ (n : ℕ), allPrimesDiv m n = true → ∀ r < n, r.Prime → r ∣ m
  | 0, _, _, hr, _ => by omega
  | n + 1, h, r, hr, hrp => by
    simp only [allPrimesDiv, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at h
    by_cases heq : r = n
    · subst heq
      rcases h.1 with hnp | hmod
      · exact absurd ((isPrimeB_eq_true_iff r).mpr hrp) (by simp [hnp])
      · exact Nat.dvd_of_mod_eq_zero hmod
    · exact allPrimesDiv_eq_true m n h.2 r (by omega) hrp

private def isFreshPrimeB (m q : ℕ) : Bool :=
  isPrimeB q && (m % q != 0) && allPrimesDiv m q

private lemma freshPrime_eq_of_isFreshPrimeB (m q : ℕ) (h : isFreshPrimeB m q = true) :
    sInf {r : ℕ | r.Prime ∧ ¬ r ∣ m} = q := by
  simp only [isFreshPrimeB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hqp, hmod⟩, hall⟩ := h
  have hprime : q.Prime := (isPrimeB_eq_true_iff q).mp hqp
  have hndiv : ¬ q ∣ m := fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
  have hmem : q ∈ {r : ℕ | r.Prime ∧ ¬ r ∣ m} := ⟨hprime, hndiv⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨q, hmem⟩
    rintro r ⟨hrp, hrnd⟩
    by_contra hlt
    push Not at hlt
    exact hrnd (allPrimesDiv_eq_true m q hall r hlt hrp)

private def findFreshPrime (m : ℕ) : ℕ → ℕ → ℕ
  | q, 0 => q
  | q, fuel + 1 => if isPrimeB q && (m % q != 0) then q else findFreshPrime m (q + 1) fuel

private def isNextB (l : List ℕ) (x : ℕ) : Bool :=
  let j := l.headD 0
  let i := l.tail.headD 0
  if isPrimeB i && !isPrimeB j then
    if j % i == 0 then x == i * j else isLnmB l i x
  else if isPrimeB j && !isPrimeB i then
    if i % j == 0 then x == i * j else isLnmB l j x
  else
    let q := findFreshPrime (i * j) 2 20
    isFreshPrimeB (i * j) q && isLnmB l q x

private lemma next_eq_of_isNextB (l : List ℕ) (x : ℕ) (h : isNextB l x = true) :
    next l = x := by
  unfold isNextB at h
  unfold next
  set j := l.headD 0
  set i := l.tail.headD 0
  by_cases hi : i.Prime
  · have hiB : isPrimeB i = true := (isPrimeB_eq_true_iff i).mpr hi
    by_cases hj : j.Prime
    · have hjB : isPrimeB j = true := (isPrimeB_eq_true_iff j).mpr hj
      simp only [hi, hj, hiB, hjB, not_true_eq_false, and_false, if_false,
        Bool.not_true, Bool.and_false, Bool.false_eq_true] at h ⊢
      simp only [Bool.and_eq_true] at h
      rw [freshPrime_eq_of_isFreshPrimeB (i * j) _ h.1]
      exact lnm_eq_of_isLnmB l _ x h.2
    · have hjB : isPrimeB j = false := by
        cases hc : isPrimeB j
        · rfl
        · exact absurd ((isPrimeB_eq_true_iff j).mp hc) hj
      simp only [hi, hj, hiB, hjB, not_false_eq_true, and_self, if_true,
        Bool.not_false, Bool.and_true] at h ⊢
      by_cases hd : i ∣ j
      · have hmod : (j % i == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
        simp only [hd, hmod, if_true, beq_iff_eq] at h ⊢
        exact h.symm
      · have hmod : (j % i == 0) = false := by
          cases hc : (j % i == 0)
          · rfl
          · exact absurd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hc)) hd
        simp only [hd, hmod, if_false, Bool.false_eq_true] at h ⊢
        exact lnm_eq_of_isLnmB l i x h
  · have hiB : isPrimeB i = false := by
      cases hc : isPrimeB i
      · rfl
      · exact absurd ((isPrimeB_eq_true_iff i).mp hc) hi
    by_cases hj : j.Prime
    · have hjB : isPrimeB j = true := (isPrimeB_eq_true_iff j).mpr hj
      simp only [hi, hj, hiB, hjB, not_false_eq_true, false_and, and_self, if_false, if_true,
        Bool.not_false, Bool.false_and, Bool.and_true, Bool.false_eq_true] at h ⊢
      by_cases hd : j ∣ i
      · have hmod : (i % j == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
        simp only [hd, hmod, if_true, beq_iff_eq] at h ⊢
        exact h.symm
      · have hmod : (i % j == 0) = false := by
          cases hc : (i % j == 0)
          · rfl
          · exact absurd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hc)) hd
        simp only [hd, hmod, if_false, Bool.false_eq_true] at h ⊢
        exact lnm_eq_of_isLnmB l j x h
    · have hjB : isPrimeB j = false := by
        cases hc : isPrimeB j
        · rfl
        · exact absurd ((isPrimeB_eq_true_iff j).mp hc) hj
      simp only [hi, hj, hiB, hjB, false_and, if_false, Bool.false_and, Bool.false_eq_true] at h ⊢
      simp only [Bool.and_eq_true] at h
      rw [freshPrime_eq_of_isFreshPrimeB (i * j) _ h.1]
      exact lnm_eq_of_isLnmB l _ x h.2

private def checkChain : List ℕ → Bool
  | [] => false
  | [_] => false
  | [a, b] => (a == 2) && (b == 1)
  | x :: y :: z :: rest => isNextB (y :: z :: rest) x && checkChain (y :: z :: rest)

private lemma terms_eq_of_checkChain :
    ∀ L : List ℕ, checkChain L = true → 2 ≤ L.length ∧ terms (L.length - 2) = L
  | [], h => by simp [checkChain] at h
  | [_], h => by simp [checkChain] at h
  | [a, b], h => by
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by decide, rfl⟩
  | x :: y :: z :: rest, h => by
    simp only [checkChain, Bool.and_eq_true] at h
    obtain ⟨hlen, hprev⟩ := terms_eq_of_checkChain (y :: z :: rest) h.2
    have hstep : next (y :: z :: rest) = x := next_eq_of_isNextB (y :: z :: rest) x h.1
    refine ⟨by simp, ?_⟩
    have hsub : (x :: y :: z :: rest).length - 2 = (y :: z :: rest).length - 2 + 1 := by
      simp only [List.length_cons] at hlen ⊢
      omega
    rw [hsub, terms, hprev, hstep]

private def terms75 : List ℕ :=
  [104, 13, 126, 110, 87, 58, 119, 81, 100, 112, 78, 95, 52, 99, 105, 90, 72, 46, 85, 69,
   38, 91, 57, 80, 88, 84, 75, 54, 77, 70, 51, 34, 65, 63, 66, 60, 56, 48, 55, 32, 39, 49,
   44, 45, 42, 36, 40, 26, 363, 33, 11, 35, 30, 22, 27, 25, 28, 24, 20, 16, 21, 15, 12, 98,
   14, 7, 9, 50, 10, 5, 18, 6, 3, 8, 4, 2, 1]

private lemma checkChain_terms75 : checkChain terms75 = true := by
  decide

private lemma terms_75_eq : terms 75 = terms75 := by
  have h := (terms_eq_of_checkChain terms75 checkChain_terms75).2
  simpa [terms75] using h

private lemma terms_rev_getD_mono (k : ℕ) :
    ∀ m i : ℕ, k ≤ m → i < k + 2 →
      (terms k).reverse.getD i 0 = (terms m).reverse.getD i 0 := by
  intro m i hkm hi
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hle ih =>
    rw [ih, terms, List.reverse_cons]
    have hlen : (terms m).reverse.length = m + 2 := by
      rw [List.length_reverse, length_terms]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]

private def seq76 : List ℕ := terms75.reverse

private lemma a_eq_seq76 (n : ℕ) (hn1 : 1 ≤ n) (hn76 : n ≤ 76) :
    a n = seq76.getD (n - 1) 0 := by
  unfold a seq76
  rw [← terms_75_eq]
  exact terms_rev_getD_mono (n - 1) 75 (n - 1) (by omega) (by omega)

private def checkH1B : Bool :=
  (List.range 77).all fun n =>
    if 1 ≤ n then
      let v := seq76.getD (n - 1) 0
      if isPrimeB v then
        (List.range v).all fun p =>
          if isPrimeB p then
            (List.range n).any fun j => decide (1 ≤ j) && (seq76.getD (j - 1) 0 == p)
          else true
      else true
    else true

private lemma checkH1B_eq_true : checkH1B = true := by
  decide

theorem prove_H1 : OMA.R_oeis_a367750_R3.H1 := by
  intro n hn1 hn76 hprime p hp hlt
  have hch := checkH1B_eq_true
  unfold checkH1B at hch
  rw [List.all_eq_true] at hch
  have hn_mem : n ∈ List.range 77 := List.mem_range.mpr (by omega)
  have h1 := hch n hn_mem
  rw [if_pos hn1] at h1
  have han : a n = seq76.getD (n - 1) 0 := a_eq_seq76 n hn1 hn76
  rw [han] at hprime hlt
  have hvB : isPrimeB (seq76.getD (n - 1) 0) = true := (isPrimeB_eq_true_iff _).mpr hprime
  rw [if_pos hvB, List.all_eq_true] at h1
  have hp_mem : p ∈ List.range (seq76.getD (n - 1) 0) := List.mem_range.mpr hlt
  have h2 := h1 p hp_mem
  have hpB : isPrimeB p = true := (isPrimeB_eq_true_iff p).mpr hp
  rw [if_pos hpB, List.any_eq_true] at h2
  obtain ⟨j, hj_mem, hj_prop⟩ := h2
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj_prop
  have hj_lt : j < n := List.mem_range.mp hj_mem
  refine ⟨j, hj_prop.1, hj_lt, ?_⟩
  rw [a_eq_seq76 j hj_prop.1 (by omega)]
  exact hj_prop.2

end OMA.P_oeis_a367750_R3_H1

theorem OMA.solution : OMA.R_oeis_a367750_R3.H1 :=
  OMA.P_oeis_a367750_R3_H1.prove_H1
