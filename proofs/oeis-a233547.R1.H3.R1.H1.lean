import OMAReductions.R_oeis_a233547_R1_H3_R1

/-!
Proof of oeis-a233547.R1.H3.R1.H1: for every n with 5 < n <= 305 and n != 35,
there exists 0 < k < n such that q = phi(k) * phi(n - k) - 1 is a Sophie Germain prime.

Uses:
1. Trial-division primality checker isPrimeTD (sound for all p < 83 * 83 = 6889;
   the largest safe prime in our minimal-q witness table is 4799).
2. Certified prime-power factorizations for the 145 values of m whose totient is used,
   proved equal to Nat.totient m via Nat.totient_mul and Nat.totient_prime_pow.
3. The 23 distinct Sophie Germain primes q and their safe primes 2q + 1.
4. A 300-entry witness list indexed by n - 6 (entry for n = 35 unused), verified purely by decide.
-/

namespace OMA.Proof_oeis_a233547_R1_H3_R1_H1

private def noDivFrom (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if p < d * d then true
    else if p % d == 0 then false
    else noDivFrom p (d + 2) fuel

private lemma noDivFrom_sound {p d fuel : ℕ}
    (hd_odd : d % 2 = 1)
    (hfuel : p < (d + 2 * fuel) * (d + 2 * fuel))
    (h : noDivFrom p d fuel = true) :
    ∀ m, d ≤ m → m * m ≤ p → m % 2 = 1 → ¬ m ∣ p := by
  induction fuel generalizing d with
  | zero =>
    intro m hdm hmp _
    have hlt : p < d * d := by simpa using hfuel
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | succ fuel ih =>
    unfold noDivFrom at h
    split at h
    · rename_i hlt
      intro m hdm hmp _
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · split at h
      · cases h
      · rename_i _ hndiv
        have hfuel' : p < (d + 2 + 2 * fuel) * (d + 2 + 2 * fuel) := by
          have : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
          rw [this]
          exact hfuel
        have hd_odd' : (d + 2) % 2 = 1 := by omega
        intro m hdm hmp hmod hdvd
        by_cases hmeq : m = d
        · subst hmeq
          have : p % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [this] at hndiv
        · have hge2 : d + 2 ≤ m := by omega
          exact ih hd_odd' hfuel' h m hge2 hmp hmod hdvd

private def isPrimeTD (p : ℕ) : Bool :=
  if p < 2 then false
  else if p == 2 then true
  else if p % 2 == 0 then false
  else if p < 83 * 83 then noDivFrom p 3 40
  else false

private lemma isPrimeTD_sound {p : ℕ} (h : isPrimeTD p = true) : p.Prime := by
  unfold isPrimeTD at h
  split at h
  · cases h
  · rename_i hge2
    split at h
    · rename_i hp2
      have : p = 2 := by simpa using hp2
      subst this
      exact Nat.prime_two
    · rename_i hne2
      split at h
      · cases h
      · rename_i hpodd
        split at h
        · rename_i hlt
          by_contra hnp
          have hge2' : 2 ≤ p := by omega
          have hmp : p.minFac.Prime := Nat.minFac_prime (by omega)
          have hdvd : p.minFac ∣ p := Nat.minFac_dvd p
          have hsq : p.minFac * p.minFac ≤ p := by
            simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
          have hmne2 : p.minFac ≠ 2 := by
            intro heq
            rw [heq] at hdvd
            have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
            simp [this] at hpodd
          have hmge3 : 3 ≤ p.minFac := by
            have := hmp.two_le
            omega
          have hmodd : p.minFac % 2 = 1 := by
            rcases hmp.eq_two_or_odd with h2 | hodd
            · exact (hmne2 h2).elim
            · exact hodd
          have hfuel : p < (3 + 2 * 40) * (3 + 2 * 40) := by
            simpa using hlt
          exact noDivFrom_sound (by decide) hfuel h p.minFac hmge3 hsq hmodd hdvd
        · cases h

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: ps => p ^ e * prodPow ps

private def totPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: ps => p ^ (e - 1) * (p - 1) * totPow ps

private def allGt (bound : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: ps => decide (bound < p ∧ 0 < e) && isPrimeTD p && allGt p ps

private lemma allGt_mono {b1 b2 : ℕ} {ps : List (ℕ × ℕ)} (hle : b1 ≤ b2)
    (h : allGt b2 ps = true) : allGt b1 ps = true := by
  cases ps with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨p, e⟩
    simp only [allGt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨by omega, h.1.1.2⟩, h.1.2⟩, h.2⟩

private lemma coprime_prodPow {p e : ℕ} {ps : List (ℕ × ℕ)}
    (hp : p.Prime) (h : allGt p ps = true) : Nat.Coprime (p ^ e) (prodPow ps) := by
  induction ps with
  | nil =>
    simp [prodPow]
  | cons hd tl ih =>
    rcases hd with ⟨q, f⟩
    simp only [allGt, Bool.and_eq_true, decide_eq_true_eq] at h
    have hq : q.Prime := isPrimeTD_sound h.1.2
    have hlt : p < q := h.1.1.1
    have hcop_pq : Nat.Coprime p q := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      rcases (Nat.dvd_prime hq).mp hdvd with h1 | heq
      · exact hp.ne_one h1
      · omega
    have hcop_head : Nat.Coprime (p ^ e) (q ^ f) := hcop_pq.pow e f
    have htl : allGt p tl = true := allGt_mono (le_of_lt hlt) h.2
    have hcop_tail : Nat.Coprime (p ^ e) (prodPow tl) := ih htl
    simpa [prodPow] using hcop_head.mul_right hcop_tail

private lemma totient_prodPow {bound : ℕ} {ps : List (ℕ × ℕ)}
    (h : allGt bound ps = true) : Nat.totient (prodPow ps) = totPow ps := by
  induction ps generalizing bound with
  | nil =>
    simp [prodPow, totPow]
  | cons hd tl ih =>
    rcases hd with ⟨p, e⟩
    simp only [allGt, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : p.Prime := isPrimeTD_sound h.1.2
    have he : 0 < e := h.1.1.2
    have hcop : Nat.Coprime (p ^ e) (prodPow tl) := coprime_prodPow hp h.2
    simp only [prodPow, totPow]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp he, ih h.2]

private def lookupPhi : ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Option ℕ
  | _, [] => none
  | m, (x, v, _) :: rest => if m == x then some v else lookupPhi m rest

private def checkPhiCert (t : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let (m, v, ps) := t
  allGt 0 ps && (prodPow ps == m) && (totPow ps == v)

private lemma totient_of_lookupPhi {m v : ℕ} {certs : List (ℕ × ℕ × List (ℕ × ℕ))}
    (hc : certs.all checkPhiCert = true)
    (hl : lookupPhi m certs = some v) :
    Nat.totient m = v := by
  induction certs with
  | nil =>
    simp [lookupPhi] at hl
  | cons hd tl ih =>
    rcases hd with ⟨x, vx, ps⟩
    simp only [List.all_cons, Bool.and_eq_true] at hc
    simp only [lookupPhi] at hl
    split at hl
    · rename_i hmx
      have hm : m = x := by simpa using hmx
      have hv : vx = v := by simpa using hl
      subst hm
      subst hv
      have hchk := hc.1
      simp only [checkPhiCert, Bool.and_eq_true, beq_iff_eq] at hchk
      rw [← hchk.1.2, totient_prodPow hchk.1.1, hchk.2]
    · exact ih hc.2 hl

private def sgPrimes : List ℕ :=
[
  3, 5, 11, 23, 29, 41, 53, 83, 131, 179, 191, 239,
  251, 281, 359, 419, 431, 491, 659, 719, 1439, 1511, 2399
]

private def phiCerts : List (ℕ × ℕ × List (ℕ × ℕ)) :=
[
  (1, 1, []), (2, 1, [(2, 1)]), (3, 2, [(3, 1)]),
  (4, 2, [(2, 2)]), (5, 4, [(5, 1)]), (6, 2, [(2, 1), (3, 1)]),
  (7, 6, [(7, 1)]), (8, 4, [(2, 3)]), (9, 6, [(3, 2)]),
  (10, 4, [(2, 1), (5, 1)]), (11, 10, [(11, 1)]), (12, 4, [(2, 2), (3, 1)]),
  (13, 12, [(13, 1)]), (14, 6, [(2, 1), (7, 1)]), (15, 8, [(3, 1), (5, 1)]),
  (16, 8, [(2, 4)]), (17, 16, [(17, 1)]), (18, 6, [(2, 1), (3, 2)]),
  (21, 12, [(3, 1), (7, 1)]), (24, 8, [(2, 3), (3, 1)]), (25, 20, [(5, 2)]),
  (26, 12, [(2, 1), (13, 1)]), (27, 18, [(3, 3)]), (28, 12, [(2, 2), (7, 1)]),
  (31, 30, [(31, 1)]), (33, 20, [(3, 1), (11, 1)]), (34, 16, [(2, 1), (17, 1)]),
  (35, 24, [(5, 1), (7, 1)]), (36, 12, [(2, 2), (3, 2)]), (39, 24, [(3, 1), (13, 1)]),
  (40, 16, [(2, 3), (5, 1)]), (42, 12, [(2, 1), (3, 1), (7, 1)]), (43, 42, [(43, 1)]),
  (45, 24, [(3, 2), (5, 1)]), (46, 22, [(2, 1), (23, 1)]), (48, 16, [(2, 4), (3, 1)]),
  (49, 42, [(7, 2)]), (52, 24, [(2, 2), (13, 1)]), (54, 18, [(2, 1), (3, 3)]),
  (56, 24, [(2, 3), (7, 1)]), (60, 16, [(2, 2), (3, 1), (5, 1)]), (62, 30, [(2, 1), (31, 1)]),
  (64, 32, [(2, 6)]), (66, 20, [(2, 1), (3, 1), (11, 1)]), (67, 66, [(67, 1)]),
  (68, 32, [(2, 2), (17, 1)]), (70, 24, [(2, 1), (5, 1), (7, 1)]), (72, 24, [(2, 3), (3, 2)]),
  (78, 24, [(2, 1), (3, 1), (13, 1)]), (80, 32, [(2, 4), (5, 1)]), (81, 54, [(3, 4)]),
  (84, 24, [(2, 2), (3, 1), (7, 1)]), (86, 42, [(2, 1), (43, 1)]), (88, 40, [(2, 3), (11, 1)]),
  (90, 24, [(2, 1), (3, 2), (5, 1)]), (93, 60, [(3, 1), (31, 1)]), (96, 32, [(2, 5), (3, 1)]),
  (97, 96, [(97, 1)]), (98, 42, [(2, 1), (7, 2)]), (100, 40, [(2, 2), (5, 2)]),
  (102, 32, [(2, 1), (3, 1), (17, 1)]), (104, 48, [(2, 3), (13, 1)]), (105, 48, [(3, 1), (5, 1), (7, 1)]),
  (109, 108, [(109, 1)]), (110, 40, [(2, 1), (5, 1), (11, 1)]), (112, 48, [(2, 4), (7, 1)]),
  (117, 72, [(3, 2), (13, 1)]), (119, 96, [(7, 1), (17, 1)]), (120, 32, [(2, 3), (3, 1), (5, 1)]),
  (124, 60, [(2, 2), (31, 1)]), (127, 126, [(127, 1)]), (129, 84, [(3, 1), (43, 1)]),
  (130, 48, [(2, 1), (5, 1), (13, 1)]), (132, 40, [(2, 2), (3, 1), (11, 1)]), (133, 108, [(7, 1), (19, 1)]),
  (134, 66, [(2, 1), (67, 1)]), (135, 72, [(3, 3), (5, 1)]), (140, 48, [(2, 2), (5, 1), (7, 1)]),
  (142, 70, [(2, 1), (71, 1)]), (143, 120, [(11, 1), (13, 1)]), (144, 48, [(2, 4), (3, 2)]),
  (146, 72, [(2, 1), (73, 1)]), (147, 84, [(3, 1), (7, 2)]), (148, 72, [(2, 2), (37, 1)]),
  (152, 72, [(2, 3), (19, 1)]), (153, 96, [(3, 2), (17, 1)]), (154, 60, [(2, 1), (7, 1), (11, 1)]),
  (155, 120, [(5, 1), (31, 1)]), (156, 48, [(2, 2), (3, 1), (13, 1)]), (161, 132, [(7, 1), (23, 1)]),
  (162, 54, [(2, 1), (3, 4)]), (166, 82, [(2, 1), (83, 1)]), (168, 48, [(2, 3), (3, 1), (7, 1)]),
  (172, 84, [(2, 2), (43, 1)]), (175, 120, [(5, 2), (7, 1)]), (180, 48, [(2, 2), (3, 2), (5, 1)]),
  (181, 180, [(181, 1)]), (183, 120, [(3, 1), (61, 1)]), (186, 60, [(2, 1), (3, 1), (31, 1)]),
  (193, 192, [(193, 1)]), (194, 96, [(2, 1), (97, 1)]), (195, 96, [(3, 1), (5, 1), (13, 1)]),
  (196, 84, [(2, 2), (7, 2)]), (198, 60, [(2, 1), (3, 2), (11, 1)]), (201, 132, [(3, 1), (67, 1)]),
  (207, 132, [(3, 2), (23, 1)]), (208, 96, [(2, 4), (13, 1)]), (209, 180, [(11, 1), (19, 1)]),
  (210, 48, [(2, 1), (3, 1), (5, 1), (7, 1)]), (211, 210, [(211, 1)]), (216, 72, [(2, 3), (3, 3)]),
  (217, 180, [(7, 1), (31, 1)]), (218, 108, [(2, 1), (109, 1)]), (221, 192, [(13, 1), (17, 1)]),
  (222, 72, [(2, 1), (3, 1), (37, 1)]), (224, 96, [(2, 5), (7, 1)]), (225, 120, [(3, 2), (5, 2)]),
  (228, 72, [(2, 2), (3, 1), (19, 1)]), (231, 120, [(3, 1), (7, 1), (11, 1)]), (234, 72, [(2, 1), (3, 2), (13, 1)]),
  (238, 96, [(2, 1), (7, 1), (17, 1)]), (241, 240, [(241, 1)]), (242, 110, [(2, 1), (11, 2)]),
  (244, 120, [(2, 2), (61, 1)]), (246, 80, [(2, 1), (3, 1), (41, 1)]), (247, 216, [(13, 1), (19, 1)]),
  (248, 120, [(2, 3), (31, 1)]), (252, 72, [(2, 2), (3, 2), (7, 1)]), (254, 126, [(2, 1), (127, 1)]),
  (258, 84, [(2, 1), (3, 1), (43, 1)]), (259, 216, [(7, 1), (37, 1)]), (260, 96, [(2, 2), (5, 1), (13, 1)]),
  (266, 108, [(2, 1), (7, 1), (19, 1)]), (268, 132, [(2, 2), (67, 1)]), (270, 72, [(2, 1), (3, 3), (5, 1)]),
  (279, 180, [(3, 2), (31, 1)]), (280, 96, [(2, 3), (5, 1), (7, 1)]), (283, 282, [(283, 1)]),
  (286, 120, [(2, 1), (11, 1), (13, 1)]), (287, 240, [(7, 1), (41, 1)]), (288, 96, [(2, 5), (3, 2)]),
  (291, 192, [(3, 1), (97, 1)]), (294, 84, [(2, 1), (3, 1), (7, 2)]), (297, 180, [(3, 3), (11, 1)]),
  (301, 252, [(7, 1), (43, 1)])
]

private def witnesses : List ℕ :=
[
  1, 2, 4, 1, 2, 1, 2, 1, 2, 1, 2, 3, 4, 1, 2, 3, 1, 2, 6, 4,
  8, 1, 2, 1, 2, 3, 4, 2, 6, 0, 1, 1, 2, 3, 1, 2, 6, 1, 2, 3,
  1, 2, 6, 6, 1, 2, 3, 1, 2, 6, 11, 1, 2, 17, 14, 13, 28, 1, 2, 11,
  26, 15, 16, 7, 3, 1, 2, 1, 2, 7, 14, 9, 14, 1, 2, 21, 1, 2, 36, 1,
  2, 1, 2, 3, 4, 1, 2, 15, 14, 7, 24, 9, 18, 1, 2, 3, 4, 6, 6, 9,
  16, 7, 24, 5, 5, 9, 8, 8, 10, 10, 12, 5, 18, 9, 8, 12, 3, 4, 12, 6,
  9, 7, 18, 9, 1, 2, 8, 6, 14, 5, 12, 3, 4, 7, 6, 9, 12, 10, 9, 5,
  3, 4, 1, 2, 10, 9, 8, 7, 10, 7, 3, 4, 3, 6, 18, 5, 1, 1, 2, 72,
  10, 13, 12, 14, 18, 25, 18, 1, 2, 9, 8, 15, 10, 4, 12, 6, 1, 2, 3, 5,
  3, 4, 8, 6, 10, 5, 12, 7, 1, 2, 10, 1, 2, 4, 6, 6, 1, 2, 18, 7,
  8, 9, 1, 2, 1, 2, 4, 4, 6, 5, 18, 6, 1, 2, 10, 4, 1, 2, 26, 9,
  8, 3, 4, 4, 6, 6, 7, 11, 3, 4, 14, 6, 7, 11, 18, 3, 4, 2, 6, 11,
  18, 3, 4, 7, 6, 3, 4, 6, 6, 7, 14, 3, 4, 1, 2, 9, 3, 3, 4, 6,
  6, 33, 70, 1, 2, 5, 28, 27, 8, 21, 10, 7, 12, 9, 1, 2, 3, 3, 4, 2,
  6, 8, 1, 2, 4, 3, 1, 2, 6, 1, 2, 66, 1, 2, 3, 4, 1, 2, 18, 8
]

private lemma sgPrimes_ok :
    sgPrimes.all (fun q => isPrimeTD q && isPrimeTD (2 * q + 1)) = true := by
  decide +kernel

private lemma phiCerts_ok :
    phiCerts.all checkPhiCert = true := by
  decide +kernel

private lemma witnesses_len : witnesses.length = 300 := by
  decide +kernel

private def checkEntry (idx k : ℕ) : Bool :=
  let n := idx + 6
  if n == 35 then true
  else
    match lookupPhi k phiCerts, lookupPhi (n - k) phiCerts with
    | some pk, some pr =>
      decide (0 < k ∧ k < n) && sgPrimes.contains (pk * pr - 1)
    | _, _ => false

private def checkAll : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, k :: rest => checkEntry idx k && checkAll (idx + 1) rest

private lemma checkAll_ok : checkAll 0 witnesses = true := by
  decide +kernel

private lemma checkAll_sound {start : ℕ} {ws : List ℕ}
    (h : checkAll start ws = true) :
    ∀ j, (hj : j < ws.length) → checkEntry (start + j) ws[j] = true := by
  induction ws generalizing start with
  | nil =>
    intro j hj
    cases hj
  | cons k rest ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero =>
      simpa using h.1
    | succ j =>
      have hj' : j < rest.length := by simpa using hj
      have hidx : start + 1 + j = start + (j + 1) := by omega
      have hres := ih h.2 j hj'
      rw [hidx] at hres
      simpa using hres

private lemma sg_of_mem {q : ℕ} (hq : q ∈ sgPrimes) :
    q.Prime ∧ (2 * q + 1).Prime := by
  have h := List.all_eq_true.mp sgPrimes_ok q hq
  simp only [Bool.and_eq_true] at h
  exact ⟨isPrimeTD_sound h.1, isPrimeTD_sound h.2⟩

end OMA.Proof_oeis_a233547_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a233547_R1_H3_R1.H1 := by
  intro n hlo hhi hne35
  have hj : n - 6 < OMA.Proof_oeis_a233547_R1_H3_R1_H1.witnesses.length := by
    rw [OMA.Proof_oeis_a233547_R1_H3_R1_H1.witnesses_len]
    omega
  have hentry := OMA.Proof_oeis_a233547_R1_H3_R1_H1.checkAll_sound
    OMA.Proof_oeis_a233547_R1_H3_R1_H1.checkAll_ok (n - 6) hj
  have hn_eq : 0 + (n - 6) + 6 = n := by omega
  set k := OMA.Proof_oeis_a233547_R1_H3_R1_H1.witnesses[n - 6]
  unfold OMA.Proof_oeis_a233547_R1_H3_R1_H1.checkEntry at hentry
  rw [hn_eq] at hentry
  dsimp only at hentry
  have hne : (n == 35) = false := by
    simp [hne35]
  rw [hne] at hentry
  simp only [Bool.false_eq_true, ↓reduceIte] at hentry
  cases hlk : OMA.Proof_oeis_a233547_R1_H3_R1_H1.lookupPhi k
      OMA.Proof_oeis_a233547_R1_H3_R1_H1.phiCerts with
  | none =>
    simp [hlk] at hentry
  | some pk =>
    cases hlr : OMA.Proof_oeis_a233547_R1_H3_R1_H1.lookupPhi (n - k)
        OMA.Proof_oeis_a233547_R1_H3_R1_H1.phiCerts with
    | none =>
      simp [hlk, hlr] at hentry
    | some pr =>
      simp only [hlk, hlr, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hentry
      have hpk : Nat.totient k = pk :=
        OMA.Proof_oeis_a233547_R1_H3_R1_H1.totient_of_lookupPhi
          OMA.Proof_oeis_a233547_R1_H3_R1_H1.phiCerts_ok hlk
      have hpr : Nat.totient (n - k) = pr :=
        OMA.Proof_oeis_a233547_R1_H3_R1_H1.totient_of_lookupPhi
          OMA.Proof_oeis_a233547_R1_H3_R1_H1.phiCerts_ok hlr
      have hmem : pk * pr - 1 ∈ OMA.Proof_oeis_a233547_R1_H3_R1_H1.sgPrimes := by
        simpa using hentry.2
      have hsg := OMA.Proof_oeis_a233547_R1_H3_R1_H1.sg_of_mem hmem
      refine ⟨k, hentry.1.1, hentry.1.2, ?_, ?_⟩
      · rw [hpk, hpr]
        exact hsg.1
      · rw [hpk, hpr]
        exact hsg.2
