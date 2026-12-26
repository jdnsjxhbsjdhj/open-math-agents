import OMAReductions.R_OeisA261627_conjecture_2_R1_H2_R1

namespace OeisA261627H1Proof

private def isPrime841 (m : ℕ) : Bool :=
  m ≥ 2 &&
    (m == 2 || m == 3 || m == 5 || m == 7 || m == 11 || m == 13 || m == 17 || m == 19 || m == 23 ||
      (m % 2 != 0 && m % 3 != 0 && m % 5 != 0 && m % 7 != 0 && m % 11 != 0 &&
       m % 13 != 0 && m % 17 != 0 && m % 19 != 0 && m % 23 != 0))

private lemma isPrime841_prime (m : ℕ) (hm : m < 841) (h : isPrime841 m = true) : m.Prime := by
  unfold isPrime841 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨hm2, hsmall | hndiv⟩
  · rcases hsmall with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
  · rcases hndiv with ⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have hdvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
    have hlt : Nat.minFac m < 29 := by nlinarith
    have hge : 2 ≤ Nat.minFac m := hp.two_le
    interval_cases q : Nat.minFac m
    all_goals first
      | (exfalso; exact absurd hp (by decide))
      | (have := Nat.mod_eq_zero_of_dvd hdvd; omega)

private def isZero (n : ℕ) : Bool :=
  n == 0 || n == 1 || n == 2 || n == 3 || n == 4 || n == 6

private def isExc (n : ℕ) : Bool :=
  n == 5 || n == 7 || n == 10 || n == 11 || n == 12 || n == 19 || n == 22 || n == 30 || n == 34 || n == 44 || n == 46 || n == 72 || n == 142

private def checkPair (n p1 p2 : ℕ) : Bool :=
  if isZero n || isExc n then true
  else
    let np := if n % 2 == 1 then 1 else 2
    let k1 := p1 * np - 1
    let k2 := p2 * np - 1
    p1 < p2 && p2 ≤ n &&
    isPrime841 p1 && isPrime841 p2 &&
    k1 < n && k2 < n &&
    isPrime841 (n - k1) && isPrime841 (n + k1) &&
    isPrime841 (n - k2) && isPrime841 (n + k2)

private def checkList : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (p1, p2) :: rest => checkPair n p1 p2 && checkList (n + 1) rest

private lemma checkList_spec (lo : ℕ) (L : List (ℕ × ℕ)) (n : ℕ)
    (h : checkList lo L = true) (h1 : lo ≤ n) (h2 : n < lo + L.length) :
    ∃ p1 p2, checkPair n p1 p2 = true := by
  induction L generalizing lo with
  | nil => simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨p1, p2⟩
    simp only [checkList, Bool.and_eq_true] at h
    simp only [List.length_cons] at h2
    by_cases hne : n = lo
    · subst hne; exact ⟨p1, p2, h.1⟩
    · exact ih (lo + 1) h.2 (by omega) (by omega)

private def chunk0 : List (ℕ × ℕ) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,3), (3,5), (0,0), (0,0), (0,0), (7,11), (2,5), (3,5), (2,7), (7,13), (3,7), (0,0), (2,5), (3,11), (0,0), (7,19), (3,7), (7,13), (2,11), (5,11), (5,13), (13,19), (0,0), (13,29), (5,11), (5,11), (0,0), (7,13), (3,13), (7,31), (5,11), (3,23), (2,11), (13,19), (3,13), (31,37), (0,0), (3,17), (0,0), (7,37), (3,13), (13,19)]
private lemma check_0 : checkList 0 chunk0 = true := by decide

private def chunk1 : List (ℕ × ℕ) := [(2,5), (11,23), (5,11), (7,31), (7,13), (13,19), (2,17), (5,11), (11,23), (13,31), (7,19), (19,43), (5,11), (5,11), (2,17), (7,19), (3,7), (7,31), (11,23), (3,11), (2,5), (13,19), (0,0), (7,31), (17,29), (5,23), (2,17), (7,31), (3,13), (19,61), (5,11), (3,23), (11,23), (31,67), (3,7), (13,19), (2,23), (17,41), (5,11), (19,43), (19,31), (13,19), (5,11), (5,11), (17,29), (7,13), (7,43), (31,61), (5,41), (3,11)]
private lemma check_1 : checkList 50 chunk1 = true := by decide

private def chunk2 : List (ℕ × ℕ) := [(2,29), (13,31), (3,31), (7,37), (2,17), (3,5), (2,17), (7,61), (3,43), (31,43), (2,11), (3,29), (23,41), (61,67), (7,13), (13,37), (17,29), (11,47), (5,11), (13,19), (19,31), (19,43), (5,53), (17,41), (29,53), (13,43), (7,13), (31,67), (11,23), (3,23), (11,17), (19,43), (3,13), (7,31), (2,17), (5,23), (29,47), (31,37), (13,43), (13,43), (5,17), (11,41), (0,0), (7,31), (3,7), (7,19), (17,23), (11,17), (5,23), (19,43)]
private lemma check_2 : checkList 100 chunk2 = true := by decide

private def chunk3 : List (ℕ × ℕ) := [(7,31), (13,43), (11,23), (5,41), (2,23), (19,43), (13,37), (7,127), (5,11), (23,53), (2,11), (13,31), (3,31), (37,61), (17,47), (3,17), (29,53), (31,61), (3,31), (13,31), (2,11), (23,41), (5,11), (7,61), (13,19), (19,37), (2,47), (5,47), (11,53), (13,73), (7,67), (19,31), (5,23), (11,17), (23,29), (7,13), (3,7), (7,37), (5,41), (11,23), (5,17), (43,61), (43,61), (31,37), (2,23), (3,5), (2,17), (31,61), (13,43), (43,73)]
private lemma check_3 : checkList 150 chunk3 = true := by decide

private def chunk4 : List (ℕ × ℕ) := [(17,47), (11,23), (5,11), (31,37), (13,19), (7,67), (17,29), (17,71), (53,71), (19,31), (7,31), (13,19), (11,23), (17,101), (29,59), (19,37), (13,67), (7,61), (11,23), (23,53), (5,11), (31,43), (43,109), (61,127), (17,23), (3,47), (2,23), (31,37), (3,61), (79,103), (2,17), (3,41), (5,41), (7,37), (3,19), (7,37), (2,23), (5,41), (23,71), (13,43), (37,67), (31,43), (5,53), (71,107), (17,47), (7,13), (3,67), (37,67), (5,11), (23,59)]
private lemma check_4 : checkList 200 chunk4 = true := by decide

private def chunk5 : List (ℕ × ℕ) := [(11,29), (13,19), (13,31), (31,61), (2,29), (17,23), (29,47), (7,61), (13,61), (19,79), (2,5), (11,23), (11,53), (7,31), (7,37), (43,67), (2,47), (5,11), (23,53), (13,43), (7,19), (43,61), (5,11), (5,11), (2,17), (7,19), (3,19), (7,37), (41,53), (3,29), (2,29), (13,31), (13,43), (127,157), (17,53), (23,29), (23,47), (7,31), (3,13), (19,61), (11,29), (23,41), (11,41), (61,67), (7,19), (13,19), (29,53), (17,41), (71,101), (19,61)]
private lemma check_5 : checkList 250 chunk5 = true := by decide

private def chunk6 : List (ℕ × ℕ) := [(19,37)]
private lemma check_6 : checkList 300 chunk6 = true := by decide

private lemma exists_good_pair (n : ℕ) (hn : n ≤ 300) : ∃ p1 p2, checkPair n p1 p2 = true := by
  if h0 : n < 50 then
    exact checkList_spec 0 chunk0 n check_0 (by omega) (by simp [chunk0]; omega)
  else   if h1 : n < 100 then
    exact checkList_spec 50 chunk1 n check_1 (by omega) (by simp [chunk1]; omega)
  else   if h2 : n < 150 then
    exact checkList_spec 100 chunk2 n check_2 (by omega) (by simp [chunk2]; omega)
  else   if h3 : n < 200 then
    exact checkList_spec 150 chunk3 n check_3 (by omega) (by simp [chunk3]; omega)
  else   if h4 : n < 250 then
    exact checkList_spec 200 chunk4 n check_4 (by omega) (by simp [chunk4]; omega)
  else   if h5 : n < 300 then
    exact checkList_spec 250 chunk5 n check_5 (by omega) (by simp [chunk5]; omega)
  else   if h6 : n < 301 then
    exact checkList_spec 300 chunk6 n check_6 (by omega) (by simp [chunk6]; omega)
  else omega

private lemma a_ge_two_of_wits (n p1 p2 : ℕ)
    (hlt : p1 < p2) (hle : p2 ≤ n)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hk1 : p1 * (if n % 2 = 1 then 1 else 2) - 1 < n)
    (hk2 : p2 * (if n % 2 = 1 then 1 else 2) - 1 < n)
    (h1a : (n - (p1 * (if n % 2 = 1 then 1 else 2) - 1)).Prime)
    (h1b : (n + (p1 * (if n % 2 = 1 then 1 else 2) - 1)).Prime)
    (h2a : (n - (p2 * (if n % 2 = 1 then 1 else 2) - 1)).Prime)
    (h2b : (n + (p2 * (if n % 2 = 1 then 1 else 2) - 1)).Prime) :
    2 ≤ OeisA261627.a n := by
  unfold OeisA261627.a
  have hsub : ({p1, p2} : Finset ℕ) ⊆ (Finset.range (n + 1)).filter (fun p =>
      p.Prime ∧ let k := p * (if n % 2 = 1 then 1 else 2) - 1
      k < n ∧ Nat.Prime (n - k) ∧ Nat.Prime (n + k)) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hp with rfl | rfl
    · exact ⟨by omega, hp1, hk1, h1a, h1b⟩
    · exact ⟨by omega, hp2, hk2, h2a, h2b⟩
  have hcard : ({p1, p2} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  calc 2 = ({p1, p2} : Finset ℕ).card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

end OeisA261627H1Proof

open OeisA261627H1Proof in
theorem OMA.solution :
    OMA.R_OeisA261627_conjecture_2_R1_H2_R1.H1 := by
  intro n hn ha
  by_cases hz : isZero n = true
  · unfold isZero at hz
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> exact absurd ha (by decide)
  · by_cases hexc : isExc n = true
    · unfold isExc at hexc
      simp only [Bool.or_eq_true, beq_iff_eq] at hexc
      rcases hexc with ((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
    · exfalso
      obtain ⟨p1, p2, hchk⟩ := exists_good_pair n hn
      unfold checkPair at hchk
      have hcond : (isZero n || isExc n) = false := by simp [hz, hexc]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp12, hp2le⟩, hpr1⟩, hpr2⟩, hk1⟩, hk2⟩, h1a⟩, h1b⟩, h2a⟩, h2b⟩
      have hnp_eq : (if n % 2 == 1 then 1 else 2) = (if n % 2 = 1 then 1 else 2) := by
        by_cases h : n % 2 = 1 <;> simp [h]
      rw [hnp_eq] at hk1 hk2 h1a h1b h2a h2b
      have hge2 : 2 ≤ OeisA261627.a n := a_ge_two_of_wits n p1 p2 hp12 hp2le
        (isPrime841_prime p1 (by omega) hpr1)
        (isPrime841_prime p2 (by omega) hpr2)
        hk1 hk2
        (isPrime841_prime _ (by omega) h1a)
        (isPrime841_prime _ (by omega) h1b)
        (isPrime841_prime _ (by omega) h2a)
        (isPrime841_prime _ (by omega) h2b)
      omega
