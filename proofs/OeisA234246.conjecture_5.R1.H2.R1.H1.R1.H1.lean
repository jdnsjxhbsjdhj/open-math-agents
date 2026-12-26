import OMAReductions.R_OeisA234246_conjecture_5_R1_H2_R1_H1_R1

-- Step OeisA234246.conjecture_5.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA234246.conjecture_5.R1.H2.R1.H1.R1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def isPrime707 (p : ℕ) : Bool :=
  2 ≤ p && p ≤ 707 && smallPrimes.all fun d => p == d || p % d != 0

private lemma prime_le_26_mem : ∀ q ∈ List.range 27, q.Prime → q ∈ smallPrimes := by
  decide

private lemma isPrime707_sound {p : ℕ} (h : isPrime707 p = true) : p.Prime := by
  simp only [isPrime707, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨hge, hle⟩, hall⟩
  by_contra hnp
  have hne1 : p ≠ 1 := by omega
  have hqp : p.minFac.Prime := Nat.minFac_prime hne1
  have hqdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hqsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hqlt27 : p.minFac < 27 := by nlinarith
  have hqmem : p.minFac ∈ smallPrimes :=
    prime_le_26_mem p.minFac (List.mem_range.mpr hqlt27) hqp
  rcases hall p.minFac hqmem with heq | hmod
  · exact hnp (heq ▸ hqp)
  · exact hmod (Nat.mod_eq_zero_of_dvd hqdvd)

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodPow rest

private def phiPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => (p - 1) * p ^ (e - 1) * phiPow rest

private def sortedStrict : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | (p, _) :: (q, e) :: rest => p < q && sortedStrict ((q, e) :: rest)

private lemma lt_of_sortedStrict {p e : ℕ} {rest : List (ℕ × ℕ)}
    (hs : sortedStrict ((p, e) :: rest) = true) :
    ∀ qe ∈ rest, p < qe.1 := by
  induction rest generalizing p e with
  | nil => simp
  | cons hd tl ih =>
    simp only [sortedStrict, Bool.and_eq_true, decide_eq_true_eq] at hs
    intro qe hqe
    rcases List.mem_cons.mp hqe with rfl | hmem
    · exact hs.1
    · exact lt_trans hs.1 (ih hs.2 qe hmem)

private lemma lt_prime_of_all_sorted {p e : ℕ} {rest : List (ℕ × ℕ)}
    (hs : sortedStrict ((p, e) :: rest) = true)
    (hall : rest.all (fun pe => isPrime707 pe.1 && 0 < pe.2) = true) :
    ∀ qe ∈ rest, p < qe.1 ∧ qe.1.Prime := by
  have hlt := lt_of_sortedStrict hs
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  intro qe hqe
  exact ⟨hlt qe hqe, isPrime707_sound (hall qe hqe).1⟩

private lemma coprime_prodPow {p : ℕ} (hp : p.Prime) :
    ∀ rest : List (ℕ × ℕ), (∀ qe ∈ rest, p < qe.1 ∧ qe.1.Prime) → Nat.Coprime p (prodPow rest)
  | [], _ => Nat.coprime_one_right p
  | (q, f) :: tl, hlt => by
    have ⟨h1, hq⟩ := hlt (q, f) List.mem_cons_self
    have hcp : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
    have htl : Nat.Coprime p (prodPow tl) :=
      coprime_prodPow hp tl fun qe hqe => hlt qe (List.mem_cons_of_mem _ hqe)
    exact (hcp.pow_right f).mul_right htl

private lemma totient_of_fac : ∀ fs : List (ℕ × ℕ),
    fs.all (fun pe => isPrime707 pe.1 && 0 < pe.2) = true →
    sortedStrict fs = true →
    (prodPow fs).totient = phiPow fs
  | [], _, _ => by simp [prodPow, phiPow]
  | [(p, e)], hall, _ => by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at hall
    have hp : p.Prime := isPrime707_sound hall.1
    simp only [prodPow, phiPow, mul_one]
    rw [Nat.totient_prime_pow hp hall.2, mul_comm]
  | (p, e) :: (q, f) :: tl, hall, hs => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hp : p.Prime := isPrime707_sound hall.1.1
    have hall_tail : ((q, f) :: tl).all (fun pe => isPrime707 pe.1 && 0 < pe.2) = true := by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact hall.2
    have hlt := lt_prime_of_all_sorted hs hall_tail
    have hcp : Nat.Coprime (p ^ e) (prodPow ((q, f) :: tl)) :=
      (coprime_prodPow hp ((q, f) :: tl) hlt).pow_left e
    have hs_tail : sortedStrict ((q, f) :: tl) = true := by
      simp only [sortedStrict, Bool.and_eq_true] at hs
      exact hs.2
    have ih := totient_of_fac ((q, f) :: tl) hall_tail hs_tail
    change (p ^ e * prodPow ((q, f) :: tl)).totient =
      (p - 1) * p ^ (e - 1) * phiPow ((q, f) :: tl)
    rw [Nat.totient_mul hcp, Nat.totient_prime_pow hp hall.1.2, ih, mul_comm (p ^ (e - 1))]

private def phiOk (n : ℕ) (fs : List (ℕ × ℕ)) (val : ℕ) : Bool :=
  (prodPow fs == n) && (phiPow fs == val) &&
    fs.all (fun pe => isPrime707 pe.1 && 0 < pe.2) && sortedStrict fs

private lemma phiOk_sound {n : ℕ} {fs : List (ℕ × ℕ)} {val : ℕ}
    (h : phiOk n fs val = true) : n.totient = val := by
  simp only [phiOk, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hprod, hphi⟩, hall⟩, hs⟩
  rw [← hprod, totient_of_fac fs hall hs, hphi]

private inductive Cert where
  | h1 (n : ℕ) (fs : List (ℕ × ℕ)) (s : ℕ)
  | h2 (n : ℕ) (fs : List (ℕ × ℕ)) (s : ℕ)
  | h3 (n a b : ℕ) (fsa fsb : List (ℕ × ℕ)) (pa : ℕ)
  | win (n a b : ℕ) (fsa fsb : List (ℕ × ℕ)) (pa pb s : ℕ)

private def Cert.n : Cert → ℕ
  | .h1 n _ _ => n
  | .h2 n _ _ => n
  | .h3 n _ _ _ _ _ => n
  | .win n _ _ _ _ _ _ _ => n

private def checkCert : Cert → Bool
  | .h1 n fs s => phiOk (n - 1) fs (s * s - 1) && (1 ≤ s * s)
  | .h2 n fs s => phiOk (n - 2) fs (s * s - 1) && (1 ≤ s * s)
  | .h3 n a b fsa fsb pa =>
      (0 < a) && (0 < b) && (a + b == n) && phiOk a fsa pa && phiOk b fsb (pa + 2)
  | .win n a b fsa fsb pa pb s =>
      (2 < a) && (2 < b) && (a + b == n) && (pa ≤ pb) &&
        (4 * (pa + pb) ≤ (pb - pa) ^ 2) && (pa * pb + 1 == s * s) &&
        phiOk a fsa pa && phiOk b fsb pb

private lemma checkCert_sound (c : Cert) (hc : checkCert c = true)
    (h1 : ¬ IsSquare ((c.n - 1).totient + 1))
    (h2 : ¬ IsSquare ((c.n - 2).totient + 1))
    (h3 : ∀ a b : ℕ, 0 < a → 0 < b → a + b = c.n → b.totient ≠ a.totient + 2) :
    ∃ a b : ℕ, 2 < a ∧ 2 < b ∧ a + b = c.n ∧ a.totient ≤ b.totient ∧
      4 * (a.totient + b.totient) ≤ (b.totient - a.totient) ^ 2 ∧
      IsSquare (a.totient * b.totient + 1) := by
  cases c with
  | h1 n fs s =>
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Cert.n] at h1
    have hphi := phiOk_sound hc.1
    exact absurd ⟨s, by rw [hphi]; omega⟩ h1
  | h2 n fs s =>
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Cert.n] at h2
    have hphi := phiOk_sound hc.1
    exact absurd ⟨s, by rw [hphi]; omega⟩ h2
  | h3 n a b fsa fsb pa =>
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    simp only [Cert.n] at h3
    rcases hc with ⟨⟨⟨⟨ha, hb⟩, hab⟩, hpa⟩, hpb⟩
    have h1a := phiOk_sound hpa
    have h1b := phiOk_sound hpb
    exact absurd (by rw [h1a, h1b]) (h3 a b ha hb hab)
  | win n a b fsa fsb pa pb s =>
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    simp only [Cert.n]
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hab⟩, hle⟩, hineq⟩, hsq⟩, hpa⟩, hpb⟩
    have h1a := phiOk_sound hpa
    have h1b := phiOk_sound hpb
    refine ⟨a, b, ha, hb, hab, by rw [h1a, h1b]; exact hle, by rw [h1a, h1b]; exact hineq, ?_⟩
    rw [h1a, h1b, hsq]
    exact ⟨s, by ring⟩

private def checkStream : ℕ → ℕ → List Cert → Bool
  | n, target, [] => n == target
  | n, target, c :: cs => (c.n == n) && checkCert c && checkStream (n + 2) target cs

private lemma checkStream_sound : ∀ (start target : ℕ) (cs : List Cert),
    checkStream start target cs = true →
    start % 2 = 0 →
    ∀ n : ℕ, start ≤ n → n < target → n % 2 = 0 →
      ∃ c ∈ cs, c.n = n ∧ checkCert c = true
  | start, target, [], h, _, n, hlo, hhi, _ => by
    simp only [checkStream, beq_iff_eq] at h
    omega
  | start, target, c :: cs, h, hsev, n, hlo, hhi, hev => by
    simp only [checkStream, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hcn, hcc⟩, hrest⟩
    by_cases heq : n = start
    · exact ⟨c, List.mem_cons_self, by rw [hcn, heq], hcc⟩
    · have hlo2 : start + 2 ≤ n := by omega
      obtain ⟨c2, hm, hn2, hcc2⟩ :=
        checkStream_sound (start + 2) target cs hrest (by omega) n hlo2 hhi hev
      exact ⟨c2, List.mem_cons_of_mem _ hm, hn2, hcc2⟩

private def certs1 : List Cert := [
  .h1 408 [(11, 1), (37, 1)] 19,
  .win 410 8 402 [(2, 3)] [(2, 1), (3, 1), (67, 1)] 4 132 23,
  .h3 412 142 270 [(2, 1), (71, 1)] [(2, 1), (3, 3), (5, 1)] 70,
  .win 414 12 402 [(2, 2), (3, 1)] [(2, 1), (3, 1), (67, 1)] 4 132 23,
  .h3 416 249 167 [(3, 1), (83, 1)] [(167, 1)] 164,
  .h3 418 206 212 [(2, 1), (103, 1)] [(2, 2), (53, 1)] 102,
  .win 420 24 396 [(2, 3), (3, 1)] [(2, 2), (3, 2), (11, 1)] 8 120 31,
  .h3 422 158 264 [(2, 1), (79, 1)] [(2, 3), (3, 1), (11, 1)] 78,
  .h3 424 166 258 [(2, 1), (83, 1)] [(2, 1), (3, 1), (43, 1)] 82,
  .h3 426 212 214 [(2, 2), (53, 1)] [(2, 1), (107, 1)] 104,
  .h1 428 [(7, 1), (61, 1)] 19,
  .h3 430 187 243 [(11, 1), (17, 1)] [(3, 5)] 160,
  .h2 432 [(2, 1), (5, 1), (43, 1)] 13,
  .win 434 5 429 [(5, 1)] [(3, 1), (11, 1), (13, 1)] 4 240 31,
  .h1 436 [(3, 1), (5, 1), (29, 1)] 15,
  .win 438 4 434 [(2, 2)] [(2, 1), (7, 1), (31, 1)] 2 180 19,
  .win 440 6 434 [(2, 1), (3, 1)] [(2, 1), (7, 1), (31, 1)] 2 180 19,
  .win 442 4 438 [(2, 2)] [(2, 1), (3, 1), (73, 1)] 2 144 17,
  .win 444 6 438 [(2, 1), (3, 1)] [(2, 1), (3, 1), (73, 1)] 2 144 17,
  .h3 446 267 179 [(3, 1), (89, 1)] [(179, 1)] 176,
  .h3 448 205 243 [(5, 1), (41, 1)] [(3, 5)] 160,
  .win 450 6 444 [(2, 1), (3, 1)] [(2, 2), (3, 1), (37, 1)] 2 144 17,
  .h2 452 [(2, 1), (3, 2), (5, 2)] 11,
  .h2 454 [(2, 2), (113, 1)] 15,
  .h1 456 [(5, 1), (7, 1), (13, 1)] 17,
  .h3 458 158 300 [(2, 1), (79, 1)] [(2, 2), (3, 1), (5, 2)] 78,
  .h1 460 [(3, 3), (17, 1)] 17,
  .win 462 6 456 [(2, 1), (3, 1)] [(2, 3), (3, 1), (19, 1)] 2 144 17,
  .h2 464 [(2, 1), (3, 1), (7, 1), (11, 1)] 11,
  .h2 466 [(2, 4), (29, 1)] 15,
  .h3 468 242 226 [(2, 1), (11, 2)] [(2, 1), (113, 1)] 110,
  .win 470 5 465 [(5, 1)] [(3, 1), (5, 1), (31, 1)] 4 240 31,
  .win 472 4 468 [(2, 2)] [(2, 2), (3, 2), (13, 1)] 2 144 17,
  .h3 474 199 275 [(199, 1)] [(5, 2), (11, 1)] 198,
  .h1 476 [(5, 2), (19, 1)] 19,
  .win 478 5 473 [(5, 1)] [(11, 1), (43, 1)] 4 420 41,
  .h3 480 214 266 [(2, 1), (107, 1)] [(2, 1), (7, 1), (19, 1)] 106,
  .h3 482 191 291 [(191, 1)] [(3, 1), (97, 1)] 190,
  .win 484 10 474 [(2, 1), (5, 1)] [(2, 1), (3, 1), (79, 1)] 4 156 25,
  .win 486 3 483 [(3, 1)] [(3, 1), (7, 1), (23, 1)] 2 264 23,
  .h3 488 158 330 [(2, 1), (79, 1)] [(2, 1), (3, 1), (5, 1), (11, 1)] 78,
  .win 490 6 484 [(2, 1), (3, 1)] [(2, 2), (11, 2)] 2 220 21,
  .h2 492 [(2, 1), (5, 1), (7, 2)] 13,
  .win 494 12 482 [(2, 2), (3, 1)] [(2, 1), (241, 1)] 4 240 31,
  .h3 496 330 166 [(2, 1), (3, 1), (5, 1), (11, 1)] [(2, 1), (83, 1)] 80,
  .win 498 10 488 [(2, 1), (5, 1)] [(2, 3), (61, 1)] 4 240 31,
  .win 500 3 497 [(3, 1)] [(7, 1), (71, 1)] 2 420 29,
  .h3 502 199 303 [(199, 1)] [(3, 1), (101, 1)] 198,
  .win 504 8 496 [(2, 3)] [(2, 4), (31, 1)] 4 240 31,
  .win 506 10 496 [(2, 1), (5, 1)] [(2, 4), (31, 1)] 4 240 31
]

private def certs2 : List Cert := [
  .h3 508 266 242 [(2, 1), (7, 1), (19, 1)] [(2, 1), (11, 2)] 108,
  .h3 510 254 256 [(2, 1), (127, 1)] [(2, 8)] 126,
  .win 512 6 506 [(2, 1), (3, 1)] [(2, 1), (11, 1), (23, 1)] 2 220 21,
  .win 514 9 505 [(3, 2)] [(5, 1), (101, 1)] 6 400 49,
  .win 516 25 491 [(5, 2)] [(491, 1)] 20 490 99,
  .h2 518 [(2, 2), (3, 1), (43, 1)] 13,
  .win 520 47 473 [(47, 1)] [(11, 1), (43, 1)] 46 420 139,
  .win 522 44 478 [(2, 2), (11, 1)] [(2, 1), (239, 1)] 20 238 69,
  .h2 524 [(2, 1), (3, 2), (29, 1)] 13,
  .h3 526 239 287 [(239, 1)] [(7, 1), (41, 1)] 238,
  .win 528 28 500 [(2, 2), (7, 1)] [(2, 2), (5, 3)] 12 200 49,
  .h3 530 262 268 [(2, 1), (131, 1)] [(2, 2), (67, 1)] 130,
  .h3 532 211 321 [(211, 1)] [(3, 1), (107, 1)] 210,
  .h3 534 272 262 [(2, 4), (17, 1)] [(2, 1), (131, 1)] 128,
  .win 536 3 533 [(3, 1)] [(13, 1), (41, 1)] 2 480 31,
  .h3 538 214 324 [(2, 1), (107, 1)] [(2, 2), (3, 4)] 106,
  .h3 540 269 271 [(269, 1)] [(271, 1)] 268,
  .win 542 3 539 [(3, 1)] [(7, 2), (11, 1)] 2 420 29,
  .h1 544 [(3, 1), (181, 1)] 19,
  .win 546 6 540 [(2, 1), (3, 1)] [(2, 2), (3, 3), (5, 1)] 2 144 17,
  .h3 548 191 357 [(191, 1)] [(3, 1), (7, 1), (17, 1)] 190,
  .h1 550 [(3, 2), (61, 1)] 19,
  .h3 552 251 301 [(251, 1)] [(7, 1), (43, 1)] 250,
  .win 554 38 516 [(2, 1), (19, 1)] [(2, 2), (3, 1), (43, 1)] 18 168 55,
  .h1 556 [(3, 1), (5, 1), (37, 1)] 17,
  .win 558 7 551 [(7, 1)] [(19, 1), (29, 1)] 6 504 55,
  .h3 560 271 289 [(271, 1)] [(17, 2)] 270,
  .h3 562 223 339 [(223, 1)] [(3, 1), (113, 1)] 222,
  .h3 564 239 325 [(239, 1)] [(5, 2), (13, 1)] 238,
  .h3 566 324 242 [(2, 2), (3, 4)] [(2, 1), (11, 2)] 108,
  .win 568 9 559 [(3, 2)] [(13, 1), (43, 1)] 6 504 55,
  .win 570 11 559 [(11, 1)] [(13, 1), (43, 1)] 10 504 71,
  .win 572 16 556 [(2, 4)] [(2, 2), (139, 1)] 8 276 47,
  .h3 574 199 375 [(199, 1)] [(3, 1), (5, 3)] 198,
  .h1 576 [(5, 2), (23, 1)] 21,
  .win 578 5 573 [(5, 1)] [(3, 1), (191, 1)] 4 380 39,
  .win 580 8 572 [(2, 3)] [(2, 2), (11, 1), (13, 1)] 4 240 31,
  .h2 582 [(2, 2), (5, 1), (29, 1)] 15,
  .h3 584 262 322 [(2, 1), (131, 1)] [(2, 1), (7, 1), (23, 1)] 130,
  .h1 586 [(3, 2), (5, 1), (13, 1)] 17,
  .win 588 10 578 [(2, 1), (5, 1)] [(2, 1), (17, 2)] 4 272 33,
  .h2 590 [(2, 2), (3, 1), (7, 2)] 13,
  .h3 592 214 378 [(2, 1), (107, 1)] [(2, 1), (3, 3), (7, 1)] 106,
  .h2 594 [(2, 4), (37, 1)] 17,
  .win 596 13 583 [(13, 1)] [(11, 1), (53, 1)] 12 520 79,
  .h3 598 263 335 [(263, 1)] [(5, 1), (67, 1)] 262,
  .h3 600 298 302 [(2, 1), (149, 1)] [(2, 1), (151, 1)] 148,
  .h3 602 319 283 [(11, 1), (29, 1)] [(283, 1)] 280,
  .win 604 6 598 [(2, 1), (3, 1)] [(2, 1), (13, 1), (23, 1)] 2 264 23,
  .h1 606 [(5, 1), (11, 2)] 21
]

private def certs3 : List Cert := [
  .h3 608 239 369 [(239, 1)] [(3, 2), (41, 1)] 238,
  .h2 610 [(2, 5), (19, 1)] 17,
  .win 612 23 589 [(23, 1)] [(19, 1), (31, 1)] 22 540 109,
  .win 614 14 600 [(2, 1), (7, 1)] [(2, 3), (3, 1), (5, 2)] 6 160 31,
  .win 616 3 613 [(3, 1)] [(613, 1)] 2 612 35,
  .win 618 8 610 [(2, 3)] [(2, 1), (5, 1), (61, 1)] 4 240 31,
  .h3 620 378 242 [(2, 1), (3, 3), (7, 1)] [(2, 1), (11, 2)] 108,
  .win 622 8 614 [(2, 3)] [(2, 1), (307, 1)] 4 306 35,
  .h1 624 [(7, 1), (89, 1)] 23,
  .win 626 10 616 [(2, 1), (5, 1)] [(2, 3), (7, 1), (11, 1)] 4 240 31,
  .h1 628 [(3, 1), (11, 1), (19, 1)] 19,
  .win 630 4 626 [(2, 2)] [(2, 1), (313, 1)] 2 312 25,
  .h3 632 251 381 [(251, 1)] [(3, 1), (127, 1)] 250,
  .win 634 4 630 [(2, 2)] [(2, 1), (3, 2), (5, 1), (7, 1)] 2 144 17,
  .h3 636 293 343 [(293, 1)] [(7, 3)] 292,
  .h3 638 251 387 [(251, 1)] [(3, 2), (43, 1)] 250,
  .win 640 91 549 [(7, 1), (13, 1)] [(3, 2), (61, 1)] 72 360 161,
  .win 642 3 639 [(3, 1)] [(3, 2), (71, 1)] 2 420 29,
  .win 644 5 639 [(5, 1)] [(3, 2), (71, 1)] 4 420 41,
  .h3 646 384 262 [(2, 7), (3, 1)] [(2, 1), (131, 1)] 128,
  .h2 648 [(2, 1), (17, 1), (19, 1)] 17,
  .win 650 6 644 [(2, 1), (3, 1)] [(2, 2), (7, 1), (23, 1)] 2 264 23,
  .h1 652 [(3, 1), (7, 1), (31, 1)] 19,
  .h3 654 328 326 [(2, 3), (41, 1)] [(2, 1), (163, 1)] 160,
  .h3 656 393 263 [(3, 1), (131, 1)] [(263, 1)] 260,
  .h3 658 223 435 [(223, 1)] [(3, 1), (5, 1), (29, 1)] 222,
  .win 660 10 650 [(2, 1), (5, 1)] [(2, 1), (5, 2), (13, 1)] 4 240 31,
  .h3 662 254 408 [(2, 1), (127, 1)] [(2, 3), (3, 1), (17, 1)] 126,
  .h3 664 262 402 [(2, 1), (131, 1)] [(2, 1), (3, 1), (67, 1)] 130,
  .h3 666 332 334 [(2, 2), (83, 1)] [(2, 1), (167, 1)] 164,
  .h3 668 239 429 [(239, 1)] [(3, 1), (11, 1), (13, 1)] 238,
  .h3 670 408 262 [(2, 3), (3, 1), (17, 1)] [(2, 1), (131, 1)] 128,
  .win 672 22 650 [(2, 1), (11, 1)] [(2, 1), (5, 2), (13, 1)] 10 240 49,
  .win 674 4 670 [(2, 2)] [(2, 1), (5, 1), (67, 1)] 2 264 23,
  .h1 676 [(3, 3), (5, 2)] 19,
  .h3 678 334 344 [(2, 1), (167, 1)] [(2, 3), (43, 1)] 166,
  .h2 680 [(2, 1), (3, 1), (113, 1)] 15,
  .h3 682 271 411 [(271, 1)] [(3, 1), (137, 1)] 270,
  .win 684 40 644 [(2, 3), (5, 1)] [(2, 2), (7, 1), (23, 1)] 16 264 65,
  .win 686 47 639 [(47, 1)] [(3, 2), (71, 1)] 46 420 139,
  .win 688 3 685 [(3, 1)] [(5, 1), (137, 1)] 2 544 33,
  .h1 690 [(13, 1), (53, 1)] 25,
  .h3 692 251 441 [(251, 1)] [(3, 2), (7, 2)] 250,
  .h1 694 [(3, 2), (7, 1), (11, 1)] 19,
  .h3 696 347 349 [(347, 1)] [(349, 1)] 346,
  .h2 698 [(2, 3), (3, 1), (29, 1)] 15,
  .h3 700 374 326 [(2, 1), (11, 1), (17, 1)] [(2, 1), (163, 1)] 160,
  .win 702 20 682 [(2, 2), (5, 1)] [(2, 1), (11, 1), (31, 1)] 8 300 49,
  .h3 704 239 465 [(239, 1)] [(3, 1), (5, 1), (31, 1)] 238,
  .h3 706 311 395 [(311, 1)] [(5, 1), (79, 1)] 310
]

private lemma certs1_ok : checkStream 408 508 certs1 = true := by decide
private lemma certs2_ok : checkStream 508 608 certs2 = true := by decide
private lemma certs3_ok : checkStream 608 708 certs3 = true := by decide

theorem OMA.solution : OMA.R_OeisA234246_conjecture_5_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi hev h1 h2 h3
  have hmod : n % 2 = 0 := by
    rcases hev with ⟨k, rfl⟩
    omega
  have hfound : ∃ c : Cert, c.n = n ∧ checkCert c = true := by
    by_cases h1b : n < 508
    · obtain ⟨c, _, hcn, hcc⟩ :=
        checkStream_sound 408 508 certs1 certs1_ok (by decide) n (by omega) h1b hmod
      exact ⟨c, hcn, hcc⟩
    · by_cases h2b : n < 608
      · obtain ⟨c, _, hcn, hcc⟩ :=
          checkStream_sound 508 608 certs2 certs2_ok (by decide) n (by omega) h2b hmod
        exact ⟨c, hcn, hcc⟩
      · obtain ⟨c, _, hcn, hcc⟩ :=
          checkStream_sound 608 708 certs3 certs3_ok (by decide) n (by omega) (by omega) hmod
        exact ⟨c, hcn, hcc⟩
  obtain ⟨c, hcn, hcc⟩ := hfound
  rw [← hcn] at h1 h2 h3 ⊢
  exact checkCert_sound c hcc h1 h2 h3
