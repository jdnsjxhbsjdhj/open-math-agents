import OMAReductions.R_oeis_a236567_R1_H2_R1_H1_R1

namespace OMA.Proof_oeis_a236567_R1_H2_R1_H1_R1_H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 361) &&
    smallPrimes.all (fun d => decide (p ≤ d) || decide (p % d ≠ 0))

private lemma prime_of_isPrimeB {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨hge, hlt⟩, hall⟩ := h
  by_contra hnp
  have hm := Nat.minFac_prime (by omega : p ≠ 1)
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmlt : p.minFac < p := by nlinarith [hm.two_le]
  have hmle : p.minFac ≤ 18 := by nlinarith
  have hmem : p.minFac ∈ smallPrimes := by
    have h2 := hm.two_le
    interval_cases hq : p.minFac <;> first | (simp [smallPrimes]; done) | (exfalso; exact absurd hm (by norm_num))
  have hchk := hall p.minFac hmem
  rcases hchk with hle | hndvd
  · omega
  · exact hndvd (Nat.mod_eq_zero_of_dvd hdvd)

private def evalFac : ℕ → List (ℕ × ℕ) → Option (ℕ × ℕ)
  | _, [] => some (1, 1)
  | prev, (p, e) :: rest =>
    if decide (prev < p) && isPrimeB p && decide (1 ≤ e) then
      match evalFac p rest with
      | some (m, φ) => some (p ^ e * m, p ^ (e - 1) * (p - 1) * φ)
      | none => none
    else none

private lemma coprime_of_evalFac {prev : ℕ} {fs : List (ℕ × ℕ)} {m φ : ℕ}
    (h : evalFac prev fs = some (m, φ)) {q : ℕ} (hq : q.Prime) (hqle : q ≤ prev) :
    Nat.Coprime q m := by
  induction fs generalizing prev m φ with
  | nil =>
    simp [evalFac] at h
    rcases h with ⟨rfl, rfl⟩
    exact Nat.coprime_one_right q
  | cons hd rest ih =>
    rcases hd with ⟨p, e⟩
    unfold evalFac at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hprev, hpB⟩, _⟩ := hcond
      have hp : p.Prime := prime_of_isPrimeB hpB
      cases hrest : evalFac p rest with
      | none => simp [hrest] at h
      | some pair =>
        rcases pair with ⟨m', φ'⟩
        simp [hrest] at h
        rcases h with ⟨rfl, rfl⟩
        have hqp : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr (by omega)
        have hqpe : Nat.Coprime q (p ^ e) := hqp.pow_right e
        have hqm' : Nat.Coprime q m' := ih hrest (by omega)
        exact hqpe.mul_right hqm'
    · simp at h

private lemma totient_of_evalFac {prev : ℕ} {fs : List (ℕ × ℕ)} {m φ : ℕ}
    (h : evalFac prev fs = some (m, φ)) : Nat.totient m = φ := by
  induction fs generalizing prev m φ with
  | nil =>
    simp [evalFac] at h
    rcases h with ⟨rfl, rfl⟩
    exact Nat.totient_one
  | cons hd rest ih =>
    rcases hd with ⟨p, e⟩
    unfold evalFac at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨_, hpB⟩, he⟩ := hcond
      have hp : p.Prime := prime_of_isPrimeB hpB
      cases hrest : evalFac p rest with
      | none => simp [hrest] at h
      | some pair =>
        rcases pair with ⟨m', φ'⟩
        simp [hrest] at h
        rcases h with ⟨rfl, rfl⟩
        have hcop : Nat.Coprime (p ^ e) m' :=
          (coprime_of_evalFac hrest hp (le_refl p)).pow_left e
        rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega), ih hrest]
    · simp at h

private inductive Entry
  | pkill (p s : ℕ)
  | dkill (j s : ℕ)
  | surv (k r : ℕ) (fs : List (ℕ × ℕ))

private def checkEntry (n : ℕ) : Entry → Bool
  | .pkill p s =>
    isPrimeB p && decide (3 ≤ p) && decide (p < n) && decide (n = s ^ 2 + (p + 1) / 2)
  | .dkill j s =>
    decide (2 ^ j < s ^ 2) && decide (n = s ^ 2 + 3 * 2 ^ j)
  | .surv k r fs =>
    match evalFac 0 fs with
    | some (m, φ) =>
      decide (0 < k) && decide (k < n - 2) && decide (m = n - k) && decide (k + φ / 2 = r ^ 2)
    | none => false

private lemma checkEntry_sound {n : ℕ} {e : Entry} (h : checkEntry n e = true) :
    (∃ p s : ℕ, p.Prime ∧ 3 ≤ p ∧ p < n ∧ n = s ^ 2 + (p + 1) / 2) ∨
    (∃ j s : ℕ, 2 ^ j < s ^ 2 ∧ n = s ^ 2 + 3 * 2 ^ j) ∨
    (∃ k : ℕ, 0 < k ∧ k < n - 2 ∧ IsSquare (k + Nat.totient (n - k) / 2)) := by
  cases e with
  | pkill p s =>
    simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hpB, hp3⟩, hpn⟩, heq⟩ := h
    exact Or.inl ⟨p, s, prime_of_isPrimeB hpB, hp3, hpn, heq⟩
  | dkill j s =>
    simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr (Or.inl ⟨j, s, h.1, h.2⟩)
  | surv k r fs =>
    unfold checkEntry at h
    cases hf : evalFac 0 fs with
    | none => simp [hf] at h
    | some pair =>
      rcases pair with ⟨m, φ⟩
      simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hk0, hkn⟩, hm⟩, hsq⟩ := h
      have hφ : Nat.totient (n - k) = φ := by rw [← hm]; exact totient_of_evalFac hf
      exact Or.inr (Or.inr ⟨k, hk0, hkn, r, by rw [hφ, hsq, sq]⟩)

private def checkList : ℕ → List Entry → Bool
  | _, [] => true
  | n, e :: es => checkEntry n e && checkList (n + 1) es

private lemma checkList_sound {a : ℕ} {es : List Entry} (h : checkList a es = true)
    {n : ℕ} (hlo : a ≤ n) (hhi : n < a + es.length) :
    (∃ p s : ℕ, p.Prime ∧ 3 ≤ p ∧ p < n ∧ n = s ^ 2 + (p + 1) / 2) ∨
    (∃ j s : ℕ, 2 ^ j < s ^ 2 ∧ n = s ^ 2 + 3 * 2 ^ j) ∨
    (∃ k : ℕ, 0 < k ∧ k < n - 2 ∧ IsSquare (k + Nat.totient (n - k) / 2)) := by
  induction es generalizing a with
  | nil => simp at hhi; omega
  | cons e es ih =>
    simp only [checkList, Bool.and_eq_true] at h
    by_cases heq : n = a
    · subst heq; exact checkEntry_sound h.1
    · exact ih h.2 (by omega) (by simp at hhi; omega)

private def t0 : List Entry := [
  .pkill 3 2, .pkill 5 2, .pkill 7 2, .surv 3 2 [(2, 1), (3, 1)], .dkill 1 2, .pkill 3 3,
  .pkill 5 3, .pkill 7 3, .surv 2 2 [(2, 2), (3, 1)], .pkill 11 3, .pkill 13 3, .surv 7 3 [(2, 1), (5, 1)],
  .pkill 3 4, .pkill 5 4, .pkill 7 4, .dkill 2 3, .pkill 11 4, .pkill 13 4,
  .surv 3 3 [(3, 1), (7, 1)], .pkill 17 4, .pkill 19 4, .pkill 3 5, .pkill 5 5, .pkill 7 5,
  .surv 24 5 [(2, 1), (3, 1)], .pkill 11 5, .pkill 13 5, .dkill 3 3, .pkill 17 5, .pkill 19 5
]
private lemma t0_len : t0.length = 30 := by decide
private lemma t0_ok : checkList 6 t0 = true := by decide

private def t1 : List Entry := [
  .surv 10 4 [(2, 1), (13, 1)], .pkill 23 5, .pkill 3 6, .pkill 5 6, .pkill 7 6, .pkill 31 5,
  .pkill 11 6, .pkill 13 6, .pkill 37 5, .pkill 17 6, .pkill 19 6, .pkill 43 5,
  .pkill 23 6, .pkill 47 5, .surv 6 4 [(2, 2), (11, 1)], .pkill 3 7, .pkill 5 7, .pkill 7 7,
  .surv 16 5 [(2, 1), (19, 1)], .pkill 11 7, .pkill 13 7, .pkill 41 6, .pkill 17 7, .pkill 19 7,
  .pkill 47 6, .pkill 23 7, .surv 28 6 [(2, 1), (17, 1)], .pkill 53 6, .pkill 29 7, .pkill 31 7
]
private lemma t1_len : t1.length = 30 := by decide
private lemma t1_ok : checkList 36 t1 = true := by decide

private def t2 : List Entry := [
  .pkill 3 8, .pkill 5 8, .pkill 7 8, .surv 11 5 [(2, 1), (29, 1)], .pkill 11 8, .pkill 13 8,
  .pkill 71 6, .pkill 17 8, .pkill 19 8, .surv 18 6 [(3, 1), (19, 1)], .pkill 23 8, .surv 9 5 [(2, 2), (17, 1)],
  .surv 40 7 [(2, 1), (19, 1)], .pkill 29 8, .pkill 31 8, .surv 7 5 [(2, 1), (37, 1)], .surv 4 4 [(2, 1), (3, 1), (13, 1)], .pkill 3 9,
  .pkill 5 9, .pkill 7 9, .pkill 43 8, .pkill 11 9, .pkill 13 9, .pkill 79 7,
  .pkill 17 9, .pkill 19 9, .surv 18 6 [(2, 1), (37, 1)], .pkill 23 9, .pkill 59 8, .pkill 61 8
]
private lemma t2_len : t2.length = 30 := by decide
private lemma t2_ok : checkList 66 t2 = true := by decide

private def t3 : List Entry := [
  .pkill 29 9, .pkill 31 9, .pkill 67 8, .surv 6 6 [(3, 1), (31, 1)], .pkill 37 9, .pkill 73 8,
  .pkill 3 10, .pkill 5 10, .pkill 7 10, .pkill 47 9, .pkill 11 10, .pkill 13 10,
  .pkill 53 9, .pkill 17 10, .pkill 19 10, .pkill 59 9, .pkill 23 10, .pkill 97 8,
  .surv 24 6 [(2, 1), (3, 2), (5, 1)], .pkill 29 10, .pkill 31 10, .pkill 71 9, .pkill 73 9, .pkill 37 10,
  .surv 1 7 [(7, 1), (17, 1)], .pkill 41 10, .pkill 43 10, .pkill 3 11, .pkill 5 11, .pkill 7 11
]
private lemma t3_len : t3.length = 30 := by decide
private lemma t3_ok : checkList 96 t3 = true := by decide

private def t4 : List Entry := [
  .pkill 89 9, .pkill 11 11, .pkill 13 11, .dkill 4 9, .pkill 17 11, .pkill 19 11,
  .pkill 101 9, .pkill 23 11, .pkill 67 10, .pkill 107 9, .pkill 29 11, .pkill 31 11,
  .pkill 113 9, .surv 14 8 [(5, 3)], .pkill 37 11, .surv 1 5 [(2, 2), (5, 1), (7, 1)], .pkill 41 11, .pkill 43 11,
  .surv 3 7 [(3, 1), (47, 1)], .pkill 47 11, .pkill 3 12, .pkill 5 12, .pkill 7 12, .pkill 97 10,
  .pkill 11 12, .pkill 13 12, .pkill 61 11, .pkill 17 12, .pkill 19 12, .pkill 67 11
]
private lemma t4_len : t4.length = 30 := by decide
private lemma t4_ok : checkList 126 t4 = true := by decide

private def t5 : List Entry := [
  .pkill 23 12, .pkill 71 11, .pkill 73 11, .pkill 29 12, .pkill 31 12, .pkill 79 11,
  .surv 45 9 [(3, 2), (13, 1)], .pkill 37 12, .pkill 127 10, .pkill 41 12, .pkill 43 12, .surv 65 9 [(2, 1), (3, 1), (17, 1)],
  .pkill 47 12, .pkill 137 10, .pkill 97 11, .pkill 3 13, .pkill 5 13, .pkill 7 13,
  .pkill 59 12, .pkill 11 13, .pkill 13 13, .dkill 5 9, .pkill 17 13, .pkill 19 13,
  .pkill 71 12, .pkill 23 13, .pkill 163 10, .surv 5 7 [(2, 1), (89, 1)], .pkill 29 13, .pkill 31 13
]
private lemma t5_len : t5.length = 30 := by decide
private lemma t5_ok : checkList 156 t5 = true := by decide

private def t6 : List Entry := [
  .pkill 83 12, .pkill 131 11, .pkill 37 13, .pkill 89 12, .pkill 41 13, .pkill 43 13,
  .dkill 4 12, .pkill 47 13, .surv 9 9 [(5, 1), (37, 1)], .pkill 101 12, .pkill 53 13, .pkill 151 11,
  .pkill 3 14, .pkill 5 14, .pkill 7 14, .pkill 113 12, .pkill 11 14, .pkill 13 14,
  .surv 6 6 [(2, 1), (3, 2), (11, 1)], .pkill 17 14, .pkill 19 14, .surv 20 10 [(11, 1), (17, 1)], .pkill 23 14, .pkill 79 13,
  .pkill 131 12, .pkill 29 14, .pkill 31 14, .pkill 137 12, .pkill 89 13, .pkill 37 14
]
private lemma t6_len : t6.length = 30 := by decide
private lemma t6_ok : checkList 186 t6 = true := by decide

private def t7 : List Entry := [
  .surv 14 8 [(2, 1), (101, 1)], .pkill 41 14, .pkill 43 14, .pkill 149 12, .pkill 47 14, .pkill 103 13,
  .surv 12 6 [(2, 1), (3, 1), (5, 1), (7, 1)], .pkill 53 14, .pkill 109 13, .surv 1 7 [(2, 5), (7, 1)], .pkill 59 14, .pkill 3 15,
  .pkill 5 15, .pkill 7 15, .pkill 67 14, .pkill 11 15, .pkill 13 15, .pkill 73 14,
  .pkill 17 15, .pkill 19 15, .pkill 79 14, .pkill 23 15, .pkill 83 14, .pkill 139 13,
  .pkill 29 15, .pkill 31 15, .pkill 241 11, .pkill 197 12, .pkill 37 15, .pkill 97 14
]
private lemma t7_len : t7.length = 30 := by decide
private lemma t7_ok : checkList 216 t7 = true := by decide

private def t8 : List Entry := [
  .pkill 41 15, .pkill 43 15, .pkill 103 14, .pkill 47 15, .pkill 107 14, .pkill 109 14,
  .pkill 53 15, .pkill 113 14, .surv 16 8 [(2, 1), (7, 1), (17, 1)], .pkill 59 15, .pkill 61 15, .surv 17 7 [(2, 4), (3, 1), (5, 1)],
  .pkill 3 16, .pkill 5 16, .pkill 7 16, .pkill 71 15, .pkill 11 16, .pkill 13 16,
  .pkill 239 12, .pkill 17 16, .pkill 19 16, .pkill 83 15, .pkill 23 16, .pkill 199 13,
  .pkill 89 15, .pkill 29 16, .pkill 31 16, .pkill 257 12, .pkill 97 15, .pkill 37 16
]
private lemma t8_len : t8.length = 30 := by decide
private lemma t8_ok : checkList 246 t8 = true := by decide

private def t9 : List Entry := [
  .pkill 101 15, .pkill 41 16, .pkill 43 16, .pkill 107 15, .pkill 47 16, .pkill 223 13,
  .pkill 113 15, .pkill 53 16, .pkill 229 13, .pkill 281 12, .pkill 59 16, .pkill 61 16,
  .surv 1 11 [(7, 1), (41, 1)], .pkill 127 15, .pkill 67 16, .pkill 3 17, .pkill 5 17, .pkill 7 17,
  .pkill 137 15, .pkill 11 17, .pkill 13 17, .surv 8 12 [(17, 2)], .pkill 17 17, .pkill 19 17,
  .pkill 149 15, .pkill 23 17, .pkill 211 14, .surv 66 12 [(3, 1), (79, 1)], .pkill 29 17, .pkill 31 17
]
private lemma t9_len : t9.length = 30 := by decide
private lemma t9_ok : checkList 276 t9 = true := by decide

private lemma main_proof : OMA.R_oeis_a236567_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi _ hno1 hno2
  have h :
      (∃ p s : ℕ, p.Prime ∧ 3 ≤ p ∧ p < n ∧ n = s ^ 2 + (p + 1) / 2) ∨
      (∃ j s : ℕ, 2 ^ j < s ^ 2 ∧ n = s ^ 2 + 3 * 2 ^ j) ∨
      (∃ k : ℕ, 0 < k ∧ k < n - 2 ∧ IsSquare (k + Nat.totient (n - k) / 2)) := by
    if h0 : n < 36 then
      exact checkList_sound t0_ok (n := n) (by omega) (by rw [t0_len]; omega)
    else
    if h1 : n < 66 then
      exact checkList_sound t1_ok (n := n) (by omega) (by rw [t1_len]; omega)
    else
    if h2 : n < 96 then
      exact checkList_sound t2_ok (n := n) (by omega) (by rw [t2_len]; omega)
    else
    if h3 : n < 126 then
      exact checkList_sound t3_ok (n := n) (by omega) (by rw [t3_len]; omega)
    else
    if h4 : n < 156 then
      exact checkList_sound t4_ok (n := n) (by omega) (by rw [t4_len]; omega)
    else
    if h5 : n < 186 then
      exact checkList_sound t5_ok (n := n) (by omega) (by rw [t5_len]; omega)
    else
    if h6 : n < 216 then
      exact checkList_sound t6_ok (n := n) (by omega) (by rw [t6_len]; omega)
    else
    if h7 : n < 246 then
      exact checkList_sound t7_ok (n := n) (by omega) (by rw [t7_len]; omega)
    else
    if h8 : n < 276 then
      exact checkList_sound t8_ok (n := n) (by omega) (by rw [t8_len]; omega)
    else
      exact checkList_sound t9_ok (n := n) (by omega) (by rw [t9_len]; omega)
  rcases h with hp | hd | hs
  · exact False.elim (hno1 hp)
  · exact False.elim (hno2 hd)
  · exact hs

end OMA.Proof_oeis_a236567_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a236567_R1_H2_R1_H1_R1.H1 :=
  OMA.Proof_oeis_a236567_R1_H2_R1_H1_R1_H1.main_proof
