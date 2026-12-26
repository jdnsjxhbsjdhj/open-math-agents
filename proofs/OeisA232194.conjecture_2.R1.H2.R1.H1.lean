import OMAReductions.R_OeisA232194_conjecture_2_R1_H2_R1

namespace OeisA232194H1Proof

private def primes307 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private def hasSmallDiv (p : ℕ) : Bool :=
  (2 < p && p % 2 == 0) || (3 < p && p % 3 == 0) || (5 < p && p % 5 == 0) ||
  (7 < p && p % 7 == 0) || (11 < p && p % 11 == 0) || (13 < p && p % 13 == 0) ||
  (17 < p && p % 17 == 0)

private def checkSmallPrime (p : ℕ) : Bool :=
  p < 2 || primes307.contains p || hasSmallDiv p

private def checkSmallRange : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, k + 1 => checkSmallPrime lo && checkSmallRange (lo + 1) k

private lemma checkSmallRange_spec (lo k p : ℕ) (h : checkSmallRange lo k = true)
    (h1 : lo ≤ p) (h2 : p < lo + k) : checkSmallPrime p = true := by
  induction k generalizing lo with
  | zero => omega
  | succ k ih =>
    simp only [checkSmallRange, Bool.and_eq_true] at h
    by_cases hne : p = lo
    · subst hne; exact h.1
    · exact ih (lo + 1) h.2 (by omega) (by omega)

private lemma csr0 : checkSmallRange 0 100 = true := by decide
private lemma csr1 : checkSmallRange 100 100 = true := by decide
private lemma csr2 : checkSmallRange 200 107 = true := by decide

private lemma prime_mem_primes307 (p : ℕ) (hp : p.Prime) (hlt : p < 307) : p ∈ primes307 := by
  have hchk : checkSmallPrime p = true := by
    by_cases h1 : p < 100
    · exact checkSmallRange_spec 0 100 p csr0 (by omega) h1
    · by_cases h2 : p < 200
      · exact checkSmallRange_spec 100 100 p csr1 (by omega) h2
      · exact checkSmallRange_spec 200 107 p csr2 (by omega) hlt
  unfold checkSmallPrime at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hchk
  rcases hchk with (hlt2 | hmem) | hdiv
  · have := hp.two_le; omega
  · exact hmem
  · exfalso
    unfold hasSmallDiv at hdiv
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
    rcases hdiv with (((((⟨hlt', hmod⟩ | ⟨hlt', hmod⟩) | ⟨hlt', hmod⟩) | ⟨hlt', hmod⟩) | ⟨hlt', hmod⟩) | ⟨hlt', hmod⟩) | ⟨hlt', hmod⟩
    all_goals
      have hdvd := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega

private def isPrime361 (m : ℕ) : Bool :=
  m ≥ 2 &&
    (m == 2 || m == 3 || m == 5 || m == 7 || m == 11 || m == 13 || m == 17 ||
      (m % 2 != 0 && m % 3 != 0 && m % 5 != 0 && m % 7 != 0 && m % 11 != 0 &&
       m % 13 != 0 && m % 17 != 0))

private lemma isPrime361_prime (m : ℕ) (hm : m < 361) (h : isPrime361 m = true) : m.Prime := by
  unfold isPrime361 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨hm2, hsmall | hndiv⟩
  · rcases hsmall with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
  · rcases hndiv with ⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have hdvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
    have hlt : Nat.minFac m < 19 := by nlinarith
    have hge : 2 ≤ Nat.minFac m := hp.two_le
    interval_cases q : Nat.minFac m
    all_goals first
      | (exfalso; exact absurd hp (by decide))
      | (have := Nat.mod_eq_zero_of_dvd hdvd; omega)

private lemma primes307_all_prime : primes307.all (fun p => p < 361 && isPrime361 p) = true := by decide

private def isPrime94249 (m : ℕ) : Bool :=
  m ≥ 2 && (primes307.contains m || primes307.all (fun p => m % p != 0))

private lemma isPrime94249_prime (m : ℕ) (hm : m < 307 * 307) (h : isPrime94249 m = true) : m.Prime := by
  unfold isPrime94249 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem,
    List.all_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨hm2, hmem | hndiv⟩
  · have hpm := List.all_eq_true.mp primes307_all_prime m hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpm
    exact isPrime361_prime m hpm.1 hpm.2
  · by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have hdvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
    have hlt : Nat.minFac m < 307 := by nlinarith
    have hmem := prime_mem_primes307 (Nat.minFac m) hp hlt
    have hne := hndiv (Nat.minFac m) hmem
    have hmod : m % Nat.minFac m = 0 := Nat.mod_eq_zero_of_dvd hdvd
    exact hne hmod

private def isZero (n : ℕ) : Bool :=
  n == 0 || n == 1 || n == 2

private def isExc (n : ℕ) : Bool :=
  n == 3 || n == 4 || n == 6 || n == 20 || n == 24

private def checkPair (n x1 x2 : ℕ) : Bool :=
  if isZero n || isExc n then true
  else
    let y1 := n - x1
    let y2 := n - x2
    1 ≤ x1 && x1 < x2 && x2 < n &&
    isPrime94249 (n * x1 + y1) && isPrime94249 (n * y1 - x1) &&
    isPrime94249 (n * x2 + y2) && isPrime94249 (n * y2 - x2)

private def checkList : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (x1, x2) :: rest => checkPair n x1 x2 && checkList (n + 1) rest

private lemma checkList_spec (lo : ℕ) (L : List (ℕ × ℕ)) (n : ℕ)
    (h : checkList lo L = true) (h1 : lo ≤ n) (h2 : n < lo + L.length) :
    ∃ x1 x2, checkPair n x1 x2 = true := by
  induction L generalizing lo with
  | nil => simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨x1, x2⟩
    simp only [checkList, Bool.and_eq_true] at h
    simp only [List.length_cons] at h2
    by_cases hne : n = lo
    · subst hne; exact ⟨x1, x2, h.1⟩
    · exact ih (lo + 1) h.2 (by omega) (by omega)

private def chunk0 : List (ℕ × ℕ) := [(0,0), (0,0), (0,0), (0,0), (0,0), (2,3), (0,0), (1,4), (3,5), (1,4), (1,3), (2,5), (1,5), (4,7), (3,9), (2,7), (1,9), (5,6), (5,7), (6,9), (0,0), (1,2), (1,9), (3,8), (0,0), (3,7), (5,9), (1,2), (9,15), (3,6), (7,17), (1,6), (9,11), (2,5), (13,19), (2,3), (1,19), (4,16), (3,5), (4,5), (1,21), (5,6), (1,17), (9,10), (3,9), (1,8), (21,25), (2,9), (13,19), (1,3)]
private lemma check_0 : checkList 0 chunk0 = true := by decide

private def chunk1 : List (ℕ × ℕ) := [(3,27), (1,4), (7,19), (5,12), (1,19), (1,4), (5,15), (1,7), (3,9), (3,5), (19,31), (9,16), (5,27), (10,20), (9,13), (2,3), (1,17), (4,9), (23,47), (1,8), (9,33), (12,35), (7,17), (12,15), (5,11), (16,23), (7,15), (9,15), (5,7), (10,18), (17,29), (2,7), (15,19), (8,9), (1,11), (3,16), (15,21), (1,10), (3,19), (14,15), (1,23), (12,24), (27,41), (2,4), (15,33), (9,12), (5,7), (1,6), (9,33), (8,13)]
private lemma check_1 : checkList 50 chunk1 = true := by decide

private def chunk2 : List (ℕ × ℕ) := [(3,9), (17,29), (77,79), (13,30), (9,11), (4,8), (9,31), (9,15), (5,13), (3,18), (21,23), (2,16), (25,37), (2,17), (29,31), (1,12), (51,65), (14,16), (9,37), (6,38), (7,17), (1,4), (21,29), (28,32), (9,13), (2,21), (1,5), (6,7), (23,39), (5,8), (79,87), (6,9), (1,5), (10,15), (21,51), (1,11), (21,91), (2,30), (29,47), (1,6), (11,17), (1,2), (1,7), (14,15), (5,19), (6,12), (9,11), (2,10), (9,33), (3,11)]
private lemma check_2 : checkList 100 chunk2 = true := by decide

private def chunk3 : List (ℕ × ℕ) := [(49,59), (4,7), (9,15), (13,19), (1,3), (3,12), (1,79), (19,31), (47,59), (1,8), (19,33), (12,47), (29,31), (4,15), (15,35), (4,47), (7,21), (6,11), (83,89), (3,16), (3,21), (14,17), (45,91), (5,8), (5,13), (1,18), (5,21), (1,65), (3,19), (23,30), (19,37), (9,12), (9,17), (5,10), (3,9), (17,21), (7,35), (1,36), (27,35), (4,25), (3,13), (2,11), (1,31), (28,37), (29,51), (7,8), (9,15), (12,15), (49,53), (21,78)]
private lemma check_3 : checkList 150 chunk3 = true := by decide

private def chunk4 : List (ℕ × ℕ) := [(3,17), (14,19), (7,9), (2,3), (29,41), (4,16), (17,27), (2,4), (7,15), (15,23), (1,13), (15,19), (21,57), (14,29), (63,75), (9,26), (1,7), (9,10), (17,23), (11,23), (1,3), (2,60), (55,79), (9,12), (11,29), (8,58), (9,21), (14,15), (49,77), (6,16), (11,21), (1,4), (1,15), (17,18), (1,41), (3,9), (27,41), (4,7), (9,33), (3,5), (23,31), (21,22), (5,9), (5,8), (19,51), (6,23), (5,29), (4,24), (5,17), (28,31)]
private lemma check_4 : checkList 200 chunk4 = true := by decide

private def chunk5 : List (ℕ × ℕ) := [(33,61), (2,15), (47,65), (3,9), (71,143), (19,22), (75,87), (29,30), (5,53), (3,4), (47,59), (4,11), (27,45), (35,65), (5,19), (12,19), (11,15), (17,31), (7,9), (5,14), (19,31), (7,12), (9,11), (4,22), (51,55), (3,8), (19,49), (4,21), (29,47), (5,25), (3,13), (9,14), (1,17), (70,75), (5,23), (29,43), (1,15), (9,11), (13,17), (1,3), (27,47), (5,10), (19,61), (15,29), (5,19), (19,21), (11,65), (1,5), (7,9), (29,35)]
private lemma check_5 : checkList 250 chunk5 = true := by decide

private def chunk6 : List (ℕ × ℕ) := [(23,67)]
private lemma check_6 : checkList 300 chunk6 = true := by decide

private lemma exists_good_pair (n : ℕ) (hn : n ≤ 300) : ∃ x1 x2, checkPair n x1 x2 = true := by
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

private lemma a_ge_two_of_wits (n x1 x2 : ℕ)
    (h1 : 1 ≤ x1) (h12 : x1 < x2) (h2n : x2 < n)
    (hp1a : (n * x1 + (n - x1)).Prime) (hp1b : (n * (n - x1) - x1).Prime)
    (hp2a : (n * x2 + (n - x2)).Prime) (hp2b : (n * (n - x2) - x2).Prime) :
    2 ≤ OeisA232194.a n := by
  unfold OeisA232194.a
  have hsub : ({x1, x2} : Finset ℕ) ⊆ Finset.Ico 1 n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Ico]
    rcases hx with rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun x => if (n * x + (n - x)).Prime ∧ (n * (n - x) - x).Prime then 1 else 0)
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (by omega)] at hle
  simp only [hp1a, hp1b, hp2a, hp2b, and_self, ↓reduceIte] at hle
  exact hle

end OeisA232194H1Proof

open OeisA232194H1Proof in
theorem OMA.solution :
    OMA.R_OeisA232194_conjecture_2_R1_H2_R1.H1 := by
  intro n hn ha
  by_cases hz : isZero n = true
  · unfold isZero at hz
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with ((rfl | rfl) | rfl) <;> exact absurd ha (by decide)
  · by_cases hexc : isExc n = true
    · unfold isExc at hexc
      simp only [Bool.or_eq_true, beq_iff_eq] at hexc
      rcases hexc with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide
    · exfalso
      obtain ⟨x1, x2, hchk⟩ := exists_good_pair n hn
      unfold checkPair at hchk
      have hcond : (isZero n || isExc n) = false := by simp [hz, hexc]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨h1, h12⟩, h2n⟩, hp1a⟩, hp1b⟩, hp2a⟩, hp2b⟩
      have hsub1 : n - x1 ≤ n := Nat.sub_le _ _
      have hsub2 : n - x2 ≤ n := Nat.sub_le _ _
      have hb1a : n * x1 + (n - x1) < 307 * 307 := by nlinarith
      have hb1b : n * (n - x1) - x1 < 307 * 307 := by
        have := Nat.sub_le (n * (n - x1)) x1; nlinarith
      have hb2a : n * x2 + (n - x2) < 307 * 307 := by nlinarith
      have hb2b : n * (n - x2) - x2 < 307 * 307 := by
        have := Nat.sub_le (n * (n - x2)) x2; nlinarith
      have hge2 : 2 ≤ OeisA232194.a n := a_ge_two_of_wits n x1 x2 h1 h12 h2n
        (isPrime94249_prime _ hb1a hp1a)
        (isPrime94249_prime _ hb1b hp1b)
        (isPrime94249_prime _ hb2a hp2a)
        (isPrime94249_prime _ hb2b hp2b)
      omega
