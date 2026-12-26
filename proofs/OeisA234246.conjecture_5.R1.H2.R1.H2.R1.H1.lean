import OMAReductions.R_OeisA234246_conjecture_5_R1_H2_R1_H2_R1

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, k) :: rest => p ^ k * prodPow rest

private def phiPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, k) :: rest => p ^ (k - 1) * (p - 1) * phiPow rest

private def allGt (p : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q, _) :: rest => decide (p < q) && allGt p rest

private def validFac : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, k) :: rest =>
      decide (p.Prime) && decide (0 < k) && allGt p rest && validFac rest

private lemma coprime_prodPow_of_allGt {p : ℕ} (hp : p.Prime) :
    ∀ (L : List (ℕ × ℕ)), allGt p L = true → validFac L = true → p.Coprime (prodPow L)
  | [], _, _ => Nat.coprime_one_right p
  | (q, k) :: rest, hgt, hv => by
    simp only [allGt, validFac, Bool.and_eq_true, decide_eq_true_eq] at hgt hv
    have hpq : p.Coprime q := (Nat.coprime_primes hp hv.1.1.1).mpr (ne_of_lt hgt.1)
    exact (hpq.pow_right k).mul_right (coprime_prodPow_of_allGt hp rest hgt.2 hv.2)

private lemma totient_prodPow :
    ∀ (L : List (ℕ × ℕ)), validFac L = true → (prodPow L).totient = phiPow L
  | [], _ => rfl
  | (p, k) :: rest, hv => by
    simp only [validFac, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hcop : (p ^ k).Coprime (prodPow rest) :=
      (coprime_prodPow_of_allGt hv.1.1.1 rest hv.1.2 hv.2).pow_left k
    simp only [prodPow, phiPow]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hv.1.1.1 hv.1.1.2,
      totient_prodPow rest hv.2]

private abbrev Entry := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ

private def checkEntry (n : ℕ) (e : Entry) : Bool :=
  let (kind, fa, fb, s) := e
  if kind == 1 then
    validFac fa && decide (prodPow fa = n - 1) && decide (phiPow fa + 1 = s * s)
  else if kind == 2 then
    validFac fa && decide (prodPow fa = n - 2) && decide (phiPow fa + 1 = s * s)
  else if kind == 3 then
    let a := prodPow fa
    let b := prodPow fb
    validFac fa && validFac fb && decide (0 < a) && decide (0 < b) &&
      decide (a + b = n) && decide (phiPow fb = phiPow fa + 2)
  else
    let a := prodPow fa
    let b := prodPow fb
    let pa := phiPow fa
    let pb := phiPow fb
    validFac fa && validFac fb && decide (2 < a) && decide (2 < b) &&
      decide (a + b = n) && decide (pa ≤ pb) &&
      decide (4 * (pa + pb) ≤ (pb - pa) ^ 2) && decide (pa * pb + 1 = s * s)

private def checkOddList : ℕ → List Entry → Bool
  | _, [] => true
  | n, e :: rest => checkEntry n e && checkOddList (n + 2) rest

private lemma checkOddList_spec :
    ∀ (start : ℕ) (L : List Entry) (k : ℕ),
      k < L.length → checkOddList start L = true → ∃ e, checkEntry (start + 2 * k) e = true
  | _, [], _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | start, e :: rest, 0, _, h => by
    simp only [checkOddList, Bool.and_eq_true, Nat.mul_zero, Nat.add_zero] at h ⊢
    exact ⟨e, h.1⟩
  | start, _ :: rest, k + 1, hk, h => by
    simp only [checkOddList, Bool.and_eq_true] at h
    have hk' : k < rest.length := by simpa using hk
    have := checkOddList_spec (start + 2) rest k hk' h.2
    rwa [show start + 2 + 2 * k = start + 2 * (k + 1) by omega] at this

private def w1 : List Entry := [
  (2, [(11, 1), (37, 1)], [], 19),
  (3, [(11, 2)], [(2, 1), (5, 1), (29, 1)], 0),
  (3, [(3, 2), (19, 1)], [(2, 1), (11, 2)], 0),
  (3, [(137, 1)], [(2, 1), (139, 1)], 0),
  (4, [(7, 1)], [(2, 1), (5, 1), (41, 1)], 31),
  (4, [(5, 1)], [(2, 1), (3, 2), (23, 1)], 23),
  (3, [(103, 1)], [(2, 1), (3, 1), (53, 1)], 0),
  (3, [(139, 1)], [(2, 2), (71, 1)], 0),
  (3, [(2, 1), (3, 1), (53, 1)], [(107, 1)], 0),
  (4, [(5, 1)], [(2, 1), (211, 1)], 29),
  (2, [(7, 1), (61, 1)], [], 19),
  (1, [(2, 1), (5, 1), (43, 1)], [], 13),
  (4, [(7, 1)], [(2, 1), (3, 1), (71, 1)], 29),
  (4, [(3, 1)], [(2, 4), (3, 3)], 17),
  (2, [(3, 1), (5, 1), (29, 1)], [], 15),
  (4, [(2, 1), (5, 1)], [(3, 1), (11, 1), (13, 1)], 31),
  (4, [(3, 1)], [(2, 1), (3, 1), (73, 1)], 17),
  (4, [(2, 2), (5, 1)], [(3, 2), (47, 1)], 47),
  (3, [(2, 2), (3, 4)], [(11, 2)], 0),
  (3, [(127, 1)], [(2, 6), (5, 1)], 0),
  (3, [(107, 1)], [(2, 1), (3, 2), (19, 1)], 0),
  (1, [(2, 1), (3, 2), (5, 2)], [], 11),
  (1, [(2, 2), (113, 1)], [], 15),
  (4, [(31, 1)], [(2, 3), (53, 1)], 79),
  (2, [(5, 1), (7, 1), (13, 1)], [], 17),
  (4, [(3, 1)], [(2, 3), (3, 1), (19, 1)], 17),
  (2, [(3, 3), (17, 1)], [], 17),
  (1, [(2, 1), (3, 1), (7, 1), (11, 1)], [], 11),
  (1, [(2, 4), (29, 1)], [], 15),
  (3, [(127, 1)], [(2, 2), (5, 1), (17, 1)], 0),
  (3, [(11, 2)], [(2, 2), (3, 1), (29, 1)], 0),
  (3, [(2, 2), (5, 1), (17, 1)], [(131, 1)], 0),
  (4, [(2, 3)], [(3, 1), (5, 1), (31, 1)], 31),
  (4, [(2, 2)], [(3, 1), (157, 1)], 25),
  (2, [(5, 2), (19, 1)], [], 19),
  (4, [(5, 1)], [(2, 1), (3, 1), (79, 1)], 25),
  (4, [(2, 2)], [(3, 2), (53, 1)], 25),
  (4, [(2, 1), (3, 1)], [(3, 2), (53, 1)], 25),
  (3, [(107, 1)], [(2, 1), (3, 3), (7, 1)], 0),
  (4, [(3, 1)], [(2, 2), (11, 2)], 21),
  (4, [(2, 1), (3, 1)], [(3, 1), (7, 1), (23, 1)], 23),
  (1, [(2, 1), (5, 1), (7, 2)], [], 13),
  (4, [(5, 1)], [(2, 3), (61, 1)], 31),
  (3, [(163, 1)], [(2, 2), (83, 1)], 0),
  (4, [(71, 1)], [(2, 1), (3, 1), (71, 1)], 99),
  (3, [(2, 2), (83, 1)], [(167, 1)], 0),
  (4, [(2, 2)], [(7, 1), (71, 1)], 29),
  (4, [(2, 1), (3, 1)], [(7, 1), (71, 1)], 29),
  (4, [(2, 3)], [(7, 1), (71, 1)], 41),
  (4, [(3, 1)], [(2, 3), (3, 2), (7, 1)], 17)
]

private def w2 : List Entry := [
  (3, [(2, 1), (127, 1)], [(3, 1), (5, 1), (17, 1)], 0),
  (3, [(127, 1)], [(2, 7), (3, 1)], 0),
  (3, [(11, 1), (17, 1)], [(2, 1), (163, 1)], 0),
  (3, [(2, 5), (11, 1)], [(163, 1)], 0),
  (1, [(2, 2), (3, 1), (43, 1)], [], 13),
  (4, [(2, 1), (7, 1)], [(5, 1), (101, 1)], 49),
  (4, [(13, 1)], [(2, 2), (127, 1)], 55),
  (1, [(2, 1), (3, 2), (29, 1)], [], 13),
  (4, [(2, 2), (7, 1)], [(7, 1), (71, 1)], 71),
  (4, [(11, 1)], [(2, 2), (3, 1), (43, 1)], 41),
  (4, [(3, 1), (7, 1)], [(2, 2), (127, 1)], 55),
  (3, [(5, 1), (41, 1)], [(2, 1), (163, 1)], 0),
  (3, [(131, 1)], [(2, 1), (3, 1), (67, 1)], 0),
  (3, [(127, 1)], [(2, 3), (3, 1), (17, 1)], 0),
  (3, [(2, 1), (167, 1)], [(7, 1), (29, 1)], 0),
  (3, [(2, 1), (179, 1)], [(181, 1)], 0),
  (3, [(179, 1)], [(2, 1), (181, 1)], 0),
  (4, [(3, 1)], [(2, 2), (3, 3), (5, 1)], 17),
  (2, [(3, 1), (181, 1)], [], 19),
  (3, [(2, 4), (23, 1)], [(179, 1)], 0),
  (3, [(2, 1), (167, 1)], [(5, 1), (43, 1)], 0),
  (2, [(3, 2), (61, 1)], [], 19),
  (4, [(5, 1)], [(2, 2), (137, 1)], 33),
  (4, [(2, 1), (19, 1)], [(11, 1), (47, 1)], 91),
  (2, [(3, 1), (5, 1), (37, 1)], [], 17),
  (3, [(167, 1)], [(2, 3), (7, 2)], 0),
  (4, [(3, 1)], [(2, 1), (3, 2), (31, 1)], 19),
  (3, [(2, 4), (5, 2)], [(163, 1)], 0),
  (3, [(139, 1)], [(2, 1), (3, 1), (71, 1)], 0),
  (3, [(2, 1), (179, 1)], [(11, 1), (19, 1)], 0),
  (4, [(7, 1)], [(2, 1), (281, 1)], 41),
  (3, [(2, 3), (41, 1)], [(3, 5)], 0),
  (3, [(167, 1)], [(2, 1), (7, 1), (29, 1)], 0),
  (3, [(3, 5)], [(2, 2), (83, 1)], 0),
  (2, [(5, 2), (23, 1)], [], 21),
  (3, [(191, 1)], [(2, 2), (97, 1)], 0),
  (1, [(2, 2), (5, 1), (29, 1)], [], 15),
  (3, [(3, 1), (83, 1)], [(2, 1), (167, 1)], 0),
  (1, [(2, 3), (73, 1)], [], 17),
  (2, [(3, 2), (5, 1), (13, 1)], [], 17),
  (1, [(2, 2), (3, 1), (7, 2)], [], 13),
  (4, [(3, 1), (13, 1)], [(2, 3), (3, 1), (23, 1)], 65),
  (1, [(2, 4), (37, 1)], [], 17),
  (3, [(197, 1)], [(2, 1), (199, 1)], 0),
  (3, [(167, 1)], [(2, 1), (5, 1), (43, 1)], 0),
  (4, [(11, 1)], [(2, 2), (3, 1), (7, 2)], 41),
  (4, [(3, 1)], [(2, 1), (13, 1), (23, 1)], 23),
  (3, [(199, 1)], [(2, 2), (101, 1)], 0),
  (4, [(23, 1)], [(2, 1), (3, 1), (97, 1)], 65),
  (2, [(5, 1), (11, 2)], [], 21)
]

private def w3 : List Entry := [
  (1, [(2, 5), (19, 1)], [], 17),
  (3, [(2, 5), (3, 1), (5, 1)], [(131, 1)], 0),
  (3, [(179, 1)], [(2, 1), (7, 1), (31, 1)], 0),
  (4, [(5, 1)], [(2, 1), (5, 1), (61, 1)], 31),
  (3, [(2, 1), (11, 1), (17, 1)], [(3, 5)], 0),
  (4, [(5, 1)], [(2, 1), (307, 1)], 35),
  (4, [(5, 1)], [(2, 3), (7, 1), (11, 1)], 31),
  (4, [(2, 2), (3, 1)], [(13, 1), (47, 1)], 47),
  (2, [(7, 1), (89, 1)], [], 23),
  (4, [(3, 2)], [(2, 1), (3, 1), (103, 1)], 35),
  (2, [(3, 1), (11, 1), (19, 1)], [], 19),
  (4, [(3, 1)], [(2, 2), (157, 1)], 25),
  (3, [(191, 1)], [(2, 1), (13, 1), (17, 1)], 0),
  (3, [(2, 3), (53, 1)], [(211, 1)], 0),
  (3, [(127, 1)], [(2, 1), (3, 1), (5, 1), (17, 1)], 0),
  (3, [(191, 1)], [(2, 6), (7, 1)], 0),
  (3, [(2, 1), (3, 1), (5, 1), (17, 1)], [(131, 1)], 0),
  (3, [(2, 4), (5, 2)], [(3, 5)], 0),
  (4, [(2, 1), (3, 1)], [(3, 2), (71, 1)], 29),
  (1, [(2, 1), (17, 1), (19, 1)], [], 17),
  (4, [(2, 1), (5, 1)], [(3, 2), (71, 1)], 41),
  (4, [(2, 2), (3, 1)], [(3, 2), (71, 1)], 41),
  (2, [(3, 1), (7, 1), (31, 1)], [], 19),
  (3, [(2, 1), (179, 1)], [(3, 3), (11, 1)], 0),
  (3, [(167, 1)], [(2, 1), (5, 1), (7, 2)], 0),
  (4, [(2, 1), (11, 1)], [(7, 2), (13, 1)], 71),
  (3, [(163, 1)], [(2, 1), (3, 1), (83, 1)], 0),
  (4, [(2, 1), (7, 1)], [(11, 1), (59, 1)], 59),
  (3, [(2, 1), (3, 1), (83, 1)], [(167, 1)], 0),
  (3, [(191, 1)], [(2, 2), (7, 1), (17, 1)], 0),
  (4, [(3, 2)], [(2, 2), (3, 1), (5, 1), (11, 1)], 31),
  (4, [(2, 1), (5, 2)], [(3, 3), (23, 1)], 89),
  (3, [(11, 1), (17, 1)], [(2, 1), (3, 5)], 0),
  (3, [(223, 1)], [(2, 2), (113, 1)], 0),
  (2, [(3, 3), (5, 2)], [], 19),
  (1, [(2, 1), (3, 1), (113, 1)], [], 15),
  (4, [(2, 1), (5, 1)], [(11, 1), (61, 1)], 49),
  (3, [(167, 1)], [(2, 2), (3, 1), (43, 1)], 0),
  (3, [(227, 1)], [(2, 1), (229, 1)], 0),
  (3, [(223, 1)], [(2, 4), (29, 1)], 0),
  (3, [(167, 1)], [(2, 1), (3, 2), (29, 1)], 0),
  (2, [(13, 1), (53, 1)], [], 25),
  (4, [(2, 1), (7, 2)], [(5, 1), (7, 1), (17, 1)], 127),
  (2, [(3, 2), (7, 1), (11, 1)], [], 19),
  (1, [(2, 3), (3, 1), (29, 1)], [], 15),
  (3, [(199, 1)], [(2, 2), (5, 3)], 0),
  (3, [(2, 1), (199, 1)], [(3, 1), (101, 1)], 0),
  (3, [(3, 1), (5, 1), (23, 1)], [(2, 1), (179, 1)], 0),
  (4, [(5, 1)], [(2, 2), (5, 2), (7, 1)], 31),
  (3, [(2, 2), (11, 2)], [(223, 1)], 0)
]

set_option maxRecDepth 4000 in
private lemma check_w1 : checkOddList 409 w1 = true := by decide
set_option maxRecDepth 4000 in
private lemma check_w2 : checkOddList 509 w2 = true := by decide
set_option maxRecDepth 4000 in
private lemma check_w3 : checkOddList 609 w3 = true := by decide

private lemma goal_of_checkEntry {n : ℕ} {e : Entry} (hc : checkEntry n e = true)
    (h1 : ¬ IsSquare ((n - 1).totient + 1))
    (h2 : ¬ IsSquare ((n - 2).totient + 1))
    (h3 : ∀ a b : ℕ, 0 < a → 0 < b → a + b = n → b.totient ≠ a.totient + 2) :
    ∃ a b : ℕ, 2 < a ∧ 2 < b ∧ a + b = n ∧ a.totient ≤ b.totient ∧
      4 * (a.totient + b.totient) ≤ (b.totient - a.totient) ^ 2 ∧
      IsSquare (a.totient * b.totient + 1) := by
  rcases e with ⟨kind, fa, fb, s⟩
  simp only [checkEntry] at hc
  split at hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hphi := totient_prodPow fa hc.1.1
    rw [hc.1.2] at hphi
    exact absurd ⟨s, by rw [hphi]; exact hc.2⟩ h1
  · split at hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hphi := totient_prodPow fa hc.1.1
      rw [hc.1.2] at hphi
      exact absurd ⟨s, by rw [hphi]; exact hc.2⟩ h2
    · split at hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hpa := totient_prodPow fa hc.1.1.1.1.1
        have hpb := totient_prodPow fb hc.1.1.1.1.2
        exact absurd (by rw [hpa, hpb]; exact hc.2) (h3 _ _ hc.1.1.1.2 hc.1.1.2 hc.1.2)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hpa := totient_prodPow fa hc.1.1.1.1.1.1.1
        have hpb := totient_prodPow fb hc.1.1.1.1.1.1.2
        refine ⟨prodPow fa, prodPow fb, hc.1.1.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.2, ?_, ?_, ?_⟩
        · rw [hpa, hpb]; exact hc.1.1.2
        · rw [hpa, hpb]; exact hc.1.2
        · rw [hpa, hpb]; exact ⟨s, hc.2⟩

theorem OMA.solution : OMA.R_OeisA234246_conjecture_5_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd h1 h2 h3
  rcases hodd with ⟨m, hm⟩
  by_cases ha : n < 509
  · obtain ⟨e, hc⟩ := checkOddList_spec 409 w1 ((n - 409) / 2)
      (by have : w1.length = 50 := rfl; omega) check_w1
    rw [show 409 + 2 * ((n - 409) / 2) = n by omega] at hc
    exact goal_of_checkEntry hc h1 h2 h3
  · by_cases hb : n < 609
    · obtain ⟨e, hc⟩ := checkOddList_spec 509 w2 ((n - 509) / 2)
        (by have : w2.length = 50 := rfl; omega) check_w2
      rw [show 509 + 2 * ((n - 509) / 2) = n by omega] at hc
      exact goal_of_checkEntry hc h1 h2 h3
    · obtain ⟨e, hc⟩ := checkOddList_spec 609 w3 ((n - 609) / 2)
        (by have : w3.length = 50 := rfl; omega) check_w3
      rw [show 609 + 2 * ((n - 609) / 2) = n by omega] at hc
      exact goal_of_checkEntry hc h1 h2 h3
