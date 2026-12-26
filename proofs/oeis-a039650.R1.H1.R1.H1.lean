import OMAReductions.R_oeis_a039650_R1_H1_R1

-- Step oeis-a039650.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a039650.R1.H1.R1
-- Credit: @seionwon

namespace OeisA039650H1Proof

open OMA.S_oeis_a039650

/-! ### Part 1: Sound & complete primality test -/

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
      if n < d * d then true
      else if n % d = 0 then false
      else noDivFrom n fuel (d + 1)

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false else noDivFrom n (Nat.sqrt n + 1) 2

private lemma noDivFrom_eq_true_iff (n : ℕ) :
    ∀ (fuel d : ℕ), n < (d + fuel) * (d + fuel) →
    (noDivFrom n fuel d = true ↔ ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
      intro d hlt
      simp only [add_zero] at hlt
      simp only [noDivFrom, true_iff]
      intro k hdk hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
  | succ fuel ih =>
      intro d hlt
      unfold noDivFrom
      split_ifs with h1 h2
      · simp only [true_iff]
        intro k hdk hk2
        have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
        omega
      · simp only [false_iff, not_forall, Classical.not_not]
        exact ⟨d, le_rfl, Nat.le_of_not_lt h1, Nat.dvd_of_mod_eq_zero h2⟩
      · have hlt' : n < (d + 1 + fuel) * (d + 1 + fuel) := by
          have : d + 1 + fuel = d + (fuel + 1) := by omega
          rw [this]; exact hlt
        rw [ih (d + 1) hlt']
        constructor
        · intro h k hdk hk2
          rcases eq_or_lt_of_le hdk with rfl | hgt
          · exact fun hdvd => h2 (Nat.mod_eq_zero_of_dvd hdvd)
          · exact h k hgt hk2
        · intro h k hdk hk2
          exact h k (by omega) hk2

private lemma isPrimeBool_eq_true_iff (n : ℕ) : isPrimeBool n = true ↔ n.Prime := by
  unfold isPrimeBool
  split_ifs with hlt
  · simp only [false_iff]
    intro hp; have := hp.two_le; omega
  · have hbound : n < (2 + (Nat.sqrt n + 1)) * (2 + (Nat.sqrt n + 1)) := by
      have hs := Nat.lt_succ_sqrt n
      have hle : Nat.sqrt n + 1 ≤ 2 + (Nat.sqrt n + 1) := by omega
      exact lt_of_lt_of_le hs (Nat.mul_le_mul hle hle)
    rw [noDivFrom_eq_true_iff n (Nat.sqrt n + 1) 2 hbound]
    constructor
    · intro h
      by_contra hnp
      have hn1 : n ≠ 1 := by omega
      have hm_prime : n.minFac.Prime := Nat.minFac_prime hn1
      have hm_sq : n.minFac * n.minFac ≤ n := by
        have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        simpa [sq] using this
      exact h n.minFac hm_prime.two_le hm_sq (Nat.minFac_dvd n)
    · intro hp k hk2 hk_sq hdvd
      rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl
      · omega
      · nlinarith

/-! ### Part 2: Complete divisor enumeration from a prime factorization -/

private def facProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * facProd rest

private def mulPowRange (p : ℕ) (ds : List ℕ) : ℕ → ℕ → List ℕ
  | 0, pow => ds.map (pow * ·)
  | e + 1, pow => ds.map (pow * ·) ++ mulPowRange p ds e (pow * p)

private def divsFromFac : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest => mulPowRange p (divsFromFac rest) e 1

private lemma mem_mulPowRange {p : ℕ} {ds : List ℕ} {x : ℕ} (hx : x ∈ ds) :
    ∀ (k e pow : ℕ), k ≤ e → pow * p ^ k * x ∈ mulPowRange p ds e pow := by
  intro k
  induction k with
  | zero =>
      intro e pow _
      cases e with
      | zero =>
          simp only [mulPowRange, pow_zero, mul_one, List.mem_map]
          exact ⟨x, hx, rfl⟩
      | succ e =>
          simp only [mulPowRange, pow_zero, mul_one, List.mem_append, List.mem_map]
          left; exact ⟨x, hx, rfl⟩
  | succ k ih =>
      intro e pow hke
      cases e with
      | zero => omega
      | succ e =>
          simp only [mulPowRange, List.mem_append]
          right
          have h := ih e (pow * p) (by omega)
          have heq : pow * p * p ^ k * x = pow * p ^ (k + 1) * x := by
            rw [pow_succ']; ring
          rwa [heq] at h

private lemma dvd_mem_divsFromFac :
    ∀ (fac : List (ℕ × ℕ)), (∀ pe ∈ fac, pe.1.Prime) →
    ∀ d : ℕ, d ∣ facProd fac → d ∈ divsFromFac fac := by
  intro fac
  induction fac with
  | nil =>
      intro _ d hd
      simp only [facProd, Nat.dvd_one] at hd
      subst hd; simp [divsFromFac]
  | cons pe rest ih =>
      obtain ⟨p, e⟩ := pe
      intro hpr d hd
      have hp : p.Prime := hpr (p, e) List.mem_cons_self
      have hrest : ∀ x ∈ rest, x.1.Prime := fun x hx => hpr x (List.mem_cons_of_mem _ hx)
      simp only [facProd] at hd
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
      obtain ⟨k, hke, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
      have hb_mem : b ∈ divsFromFac rest := ih hrest b hb
      simpa [divsFromFac] using mem_mulPowRange hb_mem k e 1 hke

/-! ### Part 3: Complete odd totient preimage enumeration -/

private def collectPows (q : ℕ) (f : ℕ → List ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, rem, qpow =>
      let here := (f rem).map (qpow * ·)
      if rem % q = 0 then
        here ++ collectPows q f fuel (rem / q) (qpow * q)
      else
        here

private def oddPreimagesAux : List ℕ → ℕ → List ℕ
  | [], M => if M = 1 then [1] else []
  | q :: qs, M =>
      oddPreimagesAux qs M ++
      (if M % (q - 1) = 0 then
         collectPows q (oddPreimagesAux qs) (M + 1) (M / (q - 1)) q
       else [])

private lemma mem_collectPows {q : ℕ} (hqpos : 0 < q) {f : ℕ → List ℕ} {m : ℕ} :
    ∀ (k fuel rem qpow : ℕ), k < fuel → q ^ k ∣ rem → m ∈ f (rem / q ^ k) →
    qpow * q ^ k * m ∈ collectPows q f fuel rem qpow := by
  intro k
  induction k with
  | zero =>
      intro fuel rem qpow hlt _ hm
      cases fuel with
      | zero => omega
      | succ fuel =>
          unfold collectPows
          simp only [pow_zero, mul_one, Nat.div_one] at hm ⊢
          split_ifs
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
          · exact List.mem_map.mpr ⟨m, hm, rfl⟩
  | succ k ih =>
      intro fuel rem qpow hlt hdvd hm
      cases fuel with
      | zero => omega
      | succ fuel =>
          unfold collectPows
          have hq_dvd : q ∣ rem := dvd_trans (dvd_pow_self q (Nat.succ_ne_zero k)) hdvd
          have hmod : rem % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
          rw [if_pos hmod]
          apply List.mem_append_right
          have hdvd' : q ^ k ∣ rem / q := by
            rcases hdvd with ⟨t, ht⟩
            refine ⟨t, ?_⟩
            rw [ht, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hqpos]
          have hdiv_eq : (rem / q) / q ^ k = rem / q ^ (k + 1) := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ']
          rw [← hdiv_eq] at hm
          have h := ih fuel (rem / q) (qpow * q) (by omega) hdvd' hm
          have heq : qpow * q * q ^ k * m = qpow * q ^ (k + 1) * m := by
            rw [pow_succ']; ring
          rwa [heq] at h

private lemma mem_oddPreimagesAux :
    ∀ (qs : List ℕ), (∀ q ∈ qs, q.Prime) →
    ∀ (n : ℕ), 0 < n → (∀ r ∈ n.primeFactors, r ∈ qs) →
    n ∈ oddPreimagesAux qs n.totient := by
  intro qs
  induction qs with
  | nil =>
      intro _ n hn hpf
      have hpf_empty : n.primeFactors = ∅ := by
        ext r; simp only [Finset.notMem_empty, iff_false]
        intro hr; exact List.not_mem_nil (hpf r hr)
      have hn1 : n = 1 := by
        by_contra h1
        have hp := Nat.minFac_prime h1
        have hmem : n.minFac ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn.ne'⟩
        rw [hpf_empty] at hmem; simp at hmem
      subst hn1; simp [oddPreimagesAux]
  | cons q qs ih =>
      intro hpr n hn hpf
      have hq : q.Prime := hpr q List.mem_cons_self
      have hqs : ∀ r ∈ qs, r.Prime := fun r hr => hpr r (List.mem_cons_of_mem q hr)
      unfold oddPreimagesAux
      by_cases hqn : q ∣ n
      · apply List.mem_append_right
        set e := n.factorization q
        have he1 : 1 ≤ e :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩))
        have hqe_dvd : q ^ e ∣ n := Nat.ordProj_dvd n q
        set m := n / q ^ e
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hqe_dvd) (pow_pos hq.pos e)
        have hn_eq : q ^ e * m = n := Nat.mul_div_cancel' hqe_dvd
        have hqm_not : ¬ q ∣ m := by
          intro hq_dvd_m
          have hqe1 : q ^ (e + 1) ∣ n := by
            rcases hq_dvd_m with ⟨t, ht⟩
            exact ⟨t, by rw [← hn_eq, ht, pow_succ]; ring⟩
          have hle := (hq.pow_dvd_iff_le_factorization hn.ne').mp hqe1
          omega
        have hcop : Nat.Coprime (q ^ e) m :=
          (hq.coprime_iff_not_dvd.mpr hqm_not).pow_left e
        have htot : n.totient = q ^ (e - 1) * (q - 1) * m.totient := by
          rw [← hn_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hq he1]
        have hq1_pos : 0 < q - 1 := by have := hq.two_le; omega
        have hq1_dvd : q - 1 ∣ n.totient := ⟨q ^ (e - 1) * m.totient, by rw [htot]; ring⟩
        rw [if_pos (Nat.mod_eq_zero_of_dvd hq1_dvd)]
        have hrem_eq : n.totient / (q - 1) = q ^ (e - 1) * m.totient := by
          rw [htot, show q ^ (e - 1) * (q - 1) * m.totient = (q - 1) * (q ^ (e - 1) * m.totient) by ring,
            Nat.mul_div_cancel_left _ hq1_pos]
        have hqk_dvd : q ^ (e - 1) ∣ n.totient / (q - 1) := ⟨m.totient, hrem_eq⟩
        have hdiv_eq : (n.totient / (q - 1)) / q ^ (e - 1) = m.totient := by
          rw [hrem_eq, Nat.mul_div_cancel_left _ (pow_pos hq.pos (e - 1))]
        have hpf_m : ∀ r ∈ m.primeFactors, r ∈ qs := by
          intro r hr
          have ⟨hrp, hrm, _⟩ := Nat.mem_primeFactors.mp hr
          have hrn : r ∈ n.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrm ⟨q ^ e, by rw [mul_comm, hn_eq]⟩, hn.ne'⟩
          rcases List.mem_cons.mp (hpf r hrn) with rfl | hmem
          · exact absurd hrm hqm_not
          · exact hmem
        have hm_in : m ∈ oddPreimagesAux qs ((n.totient / (q - 1)) / q ^ (e - 1)) := by
          rw [hdiv_eq]; exact ih hqs m hm_pos hpf_m
        have hlt_fuel : e - 1 < n.totient + 1 := by
          have h1 : e - 1 < 2 ^ (e - 1) := Nat.lt_two_pow_self
          have h2 : 2 ^ (e - 1) ≤ q ^ (e - 1) := Nat.pow_le_pow_left hq.two_le (e - 1)
          have h3 : q ^ (e - 1) ≤ q ^ (e - 1) * ((q - 1) * m.totient) :=
            Nat.le_mul_of_pos_right _ (Nat.mul_pos hq1_pos (Nat.totient_pos.mpr hm_pos))
          have h4 : q ^ (e - 1) * ((q - 1) * m.totient) = n.totient := by rw [htot]; ring
          omega
        have hcol := mem_collectPows (q := q) hq.pos (f := oddPreimagesAux qs) (m := m)
          (e - 1) (n.totient + 1) (n.totient / (q - 1)) q hlt_fuel hqk_dvd hm_in
        have hval : q * q ^ (e - 1) * m = n := by
          rw [← pow_succ', Nat.sub_add_cancel he1, hn_eq]
        rwa [hval] at hcol
      · apply List.mem_append_left
        have hpf' : ∀ r ∈ n.primeFactors, r ∈ qs := by
          intro r hr
          rcases List.mem_cons.mp (hpf r hr) with rfl | hmem
          · exact absurd (Nat.dvd_of_mem_primeFactors hr) hqn
          · exact hmem
        exact ih hqs n hn hpf'

private def candPrimes (fac : List (ℕ × ℕ)) : List ℕ :=
  (divsFromFac fac).filterMap fun d =>
    if 2 ≤ d ∧ d % 2 = 0 ∧ isPrimeBool (d + 1) then some (d + 1) else none

private def oddPreimagesFromFac (fac : List (ℕ × ℕ)) (M : ℕ) : List ℕ :=
  oddPreimagesAux (candPrimes fac) M

private lemma mem_oddPreimagesFromFac {fac : List (ℕ × ℕ)} {M n : ℕ}
    (hfac : facProd fac = M) (hfac_pr : ∀ pe ∈ fac, pe.1.Prime)
    (hodd : Odd n) (htot : n.totient = M) :
    n ∈ oddPreimagesFromFac fac M := by
  have hn_pos : 0 < n := by
    obtain ⟨k, rfl⟩ := hodd; omega
  have hcand_pr : ∀ q ∈ candPrimes fac, q.Prime := by
    intro q hq
    simp only [candPrimes, List.mem_filterMap] at hq
    obtain ⟨d, _, hd⟩ := hq
    split_ifs at hd with hc
    · injection hd with hq_eq
      subst hq_eq
      exact (isPrimeBool_eq_true_iff _).mp hc.2.2
  have hpf : ∀ r ∈ n.primeFactors, r ∈ candPrimes fac := by
    intro r hr
    have ⟨hrp, hrn, _⟩ := Nat.mem_primeFactors.mp hr
    have hr_odd : r ≠ 2 := by
      intro h2; subst h2
      obtain ⟨k, rfl⟩ := hodd
      omega
    have hr3 : 3 ≤ r := by have := hrp.two_le; omega
    have hr1_even : (r - 1) % 2 = 0 := by
      rcases hrp.eq_two_or_odd with h2 | hro
      · exact absurd h2 hr_odd
      · omega
    have hr1_dvd : r - 1 ∣ M := by
      rw [← htot]
      have hre := Nat.totient_dvd_of_dvd hrn
      rw [Nat.totient_prime hrp] at hre
      exact hre
    have hr1_mem : r - 1 ∈ divsFromFac fac :=
      dvd_mem_divsFromFac fac hfac_pr (r - 1) (hfac.symm ▸ hr1_dvd)
    simp only [candPrimes, List.mem_filterMap]
    refine ⟨r - 1, hr1_mem, ?_⟩
    have hr_eq : r - 1 + 1 = r := by omega
    rw [if_pos ⟨by omega, hr1_even, hr_eq.symm ▸ (isPrimeBool_eq_true_iff r).mpr hrp⟩, hr_eq]
  rw [← htot]
  exact mem_oddPreimagesAux (candPrimes fac) hcand_pr n hn_pos hpf

/-! ### Part 4: Certified finite odd preimage tree for all 26 non-Fermat primes p ≤ 300, p % 4 = 1 -/

private def levels : List (List ℕ) :=
  [
    [13, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 269, 277, 281, 293],
    [21, 55, 57, 63, 75, 77, 91, 93, 95, 99, 111, 115, 117, 119, 125, 133, 135, 145, 153, 169, 171, 189, 195, 209, 217, 221, 237, 279, 287, 291, 295, 297, 305, 319, 325, 329, 355, 357, 369, 385, 417, 423, 429, 465, 495, 525],
    [25, 33, 81, 87, 121, 141, 161, 177, 185, 201, 203, 207, 215, 219, 245, 247, 253, 259, 261, 265, 273, 285, 315, 327, 333, 343, 351, 363, 399, 405, 415, 447, 485, 489, 513, 537, 567, 579, 595, 663, 699, 705, 765, 789, 795, 885],
    [35, 39, 45, 51, 123, 143, 155, 165, 175, 183, 187, 205, 213, 225, 231, 235, 267, 275, 289, 299, 301, 303, 335, 345, 361, 375, 381, 387, 393, 411, 441, 483, 501, 771, 807, 1059, 1149, 1173, 1329, 1335],
    [69, 249, 309, 321, 323, 339, 341, 365, 403, 407, 427, 435, 453, 455, 459, 475, 519, 543, 549, 555, 573, 575, 585, 591, 605, 625, 627, 651, 675, 693, 753, 759, 1761, 2505],
    [425, 561, 615, 681, 689, 785, 845, 879, 939, 1041, 1113, 1185, 2057, 2225, 2643, 2829, 2937, 3795],
    [535, 725, 843, 865, 957, 985, 1065, 1325, 1563, 1671, 1749, 1779, 1965, 2235, 2785],
    [949, 1079, 1235, 1295, 1299, 1377, 1437, 1443, 1533, 1635, 1665, 1743, 1755, 1995, 2949, 3029, 3835, 4893, 5235, 6195],
    [2157, 2595, 2703, 7341],
    [11013],
    [16521],
    [20675, 27291]
  ]

private def nodeTable : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (13, 0, [(2, 2), (3, 1)]),
    (29, 0, [(2, 2), (7, 1)]),
    (37, 0, [(2, 2), (3, 2)]),
    (41, 0, [(2, 3), (5, 1)]),
    (53, 0, [(2, 2), (13, 1)]),
    (61, 0, [(2, 2), (3, 1), (5, 1)]),
    (73, 0, [(2, 3), (3, 2)]),
    (89, 0, [(2, 3), (11, 1)]),
    (97, 0, [(2, 5), (3, 1)]),
    (101, 0, [(2, 2), (5, 2)]),
    (109, 0, [(2, 2), (3, 3)]),
    (113, 0, [(2, 4), (7, 1)]),
    (137, 0, [(2, 3), (17, 1)]),
    (149, 0, [(2, 2), (37, 1)]),
    (157, 0, [(2, 2), (3, 1), (13, 1)]),
    (173, 0, [(2, 2), (43, 1)]),
    (181, 0, [(2, 2), (3, 2), (5, 1)]),
    (193, 0, [(2, 6), (3, 1)]),
    (197, 0, [(2, 2), (7, 2)]),
    (229, 0, [(2, 2), (3, 1), (19, 1)]),
    (233, 0, [(2, 3), (29, 1)]),
    (241, 0, [(2, 4), (3, 1), (5, 1)]),
    (269, 0, [(2, 2), (67, 1)]),
    (277, 0, [(2, 2), (3, 1), (23, 1)]),
    (281, 0, [(2, 3), (5, 1), (7, 1)]),
    (293, 0, [(2, 2), (73, 1)]),
    (21, 1, [(2, 2), (5, 1)]),
    (55, 1, [(2, 1), (3, 3)]),
    (57, 1, [(2, 3), (7, 1)]),
    (63, 1, [(2, 1), (31, 1)]),
    (75, 1, [(2, 1), (37, 1)]),
    (77, 1, [(2, 2), (19, 1)]),
    (91, 1, [(2, 1), (3, 2), (5, 1)]),
    (93, 1, [(2, 2), (23, 1)]),
    (95, 1, [(2, 1), (47, 1)]),
    (99, 1, [(2, 1), (7, 2)]),
    (111, 1, [(2, 1), (5, 1), (11, 1)]),
    (115, 1, [(2, 1), (3, 1), (19, 1)]),
    (117, 1, [(2, 2), (29, 1)]),
    (119, 1, [(2, 1), (59, 1)]),
    (125, 1, [(2, 2), (31, 1)]),
    (133, 1, [(2, 2), (3, 1), (11, 1)]),
    (135, 1, [(2, 1), (67, 1)]),
    (145, 1, [(2, 4), (3, 2)]),
    (153, 1, [(2, 3), (19, 1)]),
    (169, 1, [(2, 3), (3, 1), (7, 1)]),
    (171, 1, [(2, 1), (5, 1), (17, 1)]),
    (189, 1, [(2, 2), (47, 1)]),
    (195, 1, [(2, 1), (97, 1)]),
    (209, 1, [(2, 4), (13, 1)]),
    (217, 1, [(2, 3), (3, 3)]),
    (221, 1, [(2, 2), (5, 1), (11, 1)]),
    (237, 1, [(2, 2), (59, 1)]),
    (279, 1, [(2, 1), (139, 1)]),
    (287, 1, [(2, 1), (11, 1), (13, 1)]),
    (291, 1, [(2, 1), (5, 1), (29, 1)]),
    (295, 1, [(2, 1), (3, 1), (7, 2)]),
    (297, 1, [(2, 3), (37, 1)]),
    (305, 1, [(2, 4), (19, 1)]),
    (319, 1, [(2, 1), (3, 1), (53, 1)]),
    (325, 1, [(2, 2), (3, 4)]),
    (329, 1, [(2, 3), (41, 1)]),
    (355, 1, [(2, 1), (3, 1), (59, 1)]),
    (357, 1, [(2, 2), (89, 1)]),
    (369, 1, [(2, 4), (23, 1)]),
    (385, 1, [(2, 7), (3, 1)]),
    (417, 1, [(2, 5), (13, 1)]),
    (423, 1, [(2, 1), (211, 1)]),
    (429, 1, [(2, 2), (107, 1)]),
    (465, 1, [(2, 4), (29, 1)]),
    (495, 1, [(2, 1), (13, 1), (19, 1)]),
    (525, 1, [(2, 2), (131, 1)]),
    (25, 2, [(2, 3), (3, 1)]),
    (33, 2, [(2, 5)]),
    (81, 2, [(2, 4), (5, 1)]),
    (87, 2, [(2, 1), (43, 1)]),
    (121, 2, [(2, 3), (3, 1), (5, 1)]),
    (141, 2, [(2, 2), (5, 1), (7, 1)]),
    (161, 2, [(2, 5), (5, 1)]),
    (177, 2, [(2, 4), (11, 1)]),
    (185, 2, [(2, 3), (23, 1)]),
    (201, 2, [(2, 3), (5, 2)]),
    (203, 2, [(2, 1), (101, 1)]),
    (207, 2, [(2, 1), (103, 1)]),
    (215, 2, [(2, 1), (107, 1)]),
    (219, 2, [(2, 1), (109, 1)]),
    (245, 2, [(2, 2), (61, 1)]),
    (247, 2, [(2, 1), (3, 1), (41, 1)]),
    (253, 2, [(2, 2), (3, 2), (7, 1)]),
    (259, 2, [(2, 1), (3, 1), (43, 1)]),
    (261, 2, [(2, 2), (5, 1), (13, 1)]),
    (265, 2, [(2, 3), (3, 1), (11, 1)]),
    (273, 2, [(2, 4), (17, 1)]),
    (285, 2, [(2, 2), (71, 1)]),
    (315, 2, [(2, 1), (157, 1)]),
    (327, 2, [(2, 1), (163, 1)]),
    (333, 2, [(2, 2), (83, 1)]),
    (343, 2, [(2, 1), (3, 2), (19, 1)]),
    (351, 2, [(2, 1), (5, 2), (7, 1)]),
    (363, 2, [(2, 1), (181, 1)]),
    (399, 2, [(2, 1), (199, 1)]),
    (405, 2, [(2, 2), (101, 1)]),
    (415, 2, [(2, 1), (3, 2), (23, 1)]),
    (447, 2, [(2, 1), (223, 1)]),
    (485, 2, [(2, 2), (11, 2)]),
    (489, 2, [(2, 3), (61, 1)]),
    (513, 2, [(2, 9)]),
    (537, 2, [(2, 3), (67, 1)]),
    (567, 2, [(2, 1), (283, 1)]),
    (579, 2, [(2, 1), (17, 2)]),
    (595, 2, [(2, 1), (3, 3), (11, 1)]),
    (663, 2, [(2, 1), (331, 1)]),
    (699, 2, [(2, 1), (349, 1)]),
    (705, 2, [(2, 6), (11, 1)]),
    (765, 2, [(2, 2), (191, 1)]),
    (789, 2, [(2, 2), (197, 1)]),
    (795, 2, [(2, 1), (397, 1)]),
    (885, 2, [(2, 2), (13, 1), (17, 1)]),
    (35, 3, [(2, 1), (17, 1)]),
    (39, 3, [(2, 1), (19, 1)]),
    (45, 3, [(2, 2), (11, 1)]),
    (51, 3, [(2, 1), (5, 2)]),
    (123, 3, [(2, 1), (61, 1)]),
    (143, 3, [(2, 1), (71, 1)]),
    (155, 3, [(2, 1), (7, 1), (11, 1)]),
    (165, 3, [(2, 2), (41, 1)]),
    (175, 3, [(2, 1), (3, 1), (29, 1)]),
    (183, 3, [(2, 1), (7, 1), (13, 1)]),
    (187, 3, [(2, 1), (3, 1), (31, 1)]),
    (205, 3, [(2, 2), (3, 1), (17, 1)]),
    (213, 3, [(2, 2), (53, 1)]),
    (225, 3, [(2, 5), (7, 1)]),
    (231, 3, [(2, 1), (5, 1), (23, 1)]),
    (235, 3, [(2, 1), (3, 2), (13, 1)]),
    (267, 3, [(2, 1), (7, 1), (19, 1)]),
    (275, 3, [(2, 1), (137, 1)]),
    (289, 3, [(2, 5), (3, 2)]),
    (299, 3, [(2, 1), (149, 1)]),
    (301, 3, [(2, 2), (3, 1), (5, 2)]),
    (303, 3, [(2, 1), (151, 1)]),
    (335, 3, [(2, 1), (167, 1)]),
    (345, 3, [(2, 3), (43, 1)]),
    (361, 3, [(2, 3), (3, 2), (5, 1)]),
    (375, 3, [(2, 1), (11, 1), (17, 1)]),
    (381, 3, [(2, 2), (5, 1), (19, 1)]),
    (387, 3, [(2, 1), (193, 1)]),
    (393, 3, [(2, 3), (7, 2)]),
    (411, 3, [(2, 1), (5, 1), (41, 1)]),
    (441, 3, [(2, 3), (5, 1), (11, 1)]),
    (483, 3, [(2, 1), (241, 1)]),
    (501, 3, [(2, 2), (5, 3)]),
    (771, 3, [(2, 1), (5, 1), (7, 1), (11, 1)]),
    (807, 3, [(2, 1), (13, 1), (31, 1)]),
    (1059, 3, [(2, 1), (23, 2)]),
    (1149, 3, [(2, 2), (7, 1), (41, 1)]),
    (1173, 3, [(2, 2), (293, 1)]),
    (1329, 3, [(2, 4), (83, 1)]),
    (1335, 3, [(2, 1), (23, 1), (29, 1)]),
    (69, 4, [(2, 2), (17, 1)]),
    (249, 4, [(2, 3), (31, 1)]),
    (309, 4, [(2, 2), (7, 1), (11, 1)]),
    (321, 4, [(2, 6), (5, 1)]),
    (323, 4, [(2, 1), (7, 1), (23, 1)]),
    (339, 4, [(2, 1), (13, 2)]),
    (341, 4, [(2, 2), (5, 1), (17, 1)]),
    (365, 4, [(2, 2), (7, 1), (13, 1)]),
    (403, 4, [(2, 1), (3, 1), (67, 1)]),
    (407, 4, [(2, 1), (7, 1), (29, 1)]),
    (427, 4, [(2, 1), (3, 1), (71, 1)]),
    (435, 4, [(2, 1), (7, 1), (31, 1)]),
    (453, 4, [(2, 2), (113, 1)]),
    (455, 4, [(2, 1), (227, 1)]),
    (459, 4, [(2, 1), (229, 1)]),
    (475, 4, [(2, 1), (3, 1), (79, 1)]),
    (519, 4, [(2, 1), (7, 1), (37, 1)]),
    (543, 4, [(2, 1), (271, 1)]),
    (549, 4, [(2, 2), (137, 1)]),
    (555, 4, [(2, 1), (277, 1)]),
    (573, 4, [(2, 2), (11, 1), (13, 1)]),
    (575, 4, [(2, 1), (7, 1), (41, 1)]),
    (585, 4, [(2, 3), (73, 1)]),
    (591, 4, [(2, 1), (5, 1), (59, 1)]),
    (605, 4, [(2, 2), (151, 1)]),
    (625, 4, [(2, 4), (3, 1), (13, 1)]),
    (627, 4, [(2, 1), (313, 1)]),
    (651, 4, [(2, 1), (5, 2), (13, 1)]),
    (675, 4, [(2, 1), (337, 1)]),
    (693, 4, [(2, 2), (173, 1)]),
    (753, 4, [(2, 4), (47, 1)]),
    (759, 4, [(2, 1), (379, 1)]),
    (1761, 4, [(2, 5), (5, 1), (11, 1)]),
    (2505, 4, [(2, 3), (313, 1)]),
    (425, 5, [(2, 3), (53, 1)]),
    (561, 5, [(2, 4), (5, 1), (7, 1)]),
    (615, 5, [(2, 1), (307, 1)]),
    (681, 5, [(2, 3), (5, 1), (17, 1)]),
    (689, 5, [(2, 4), (43, 1)]),
    (785, 5, [(2, 4), (7, 2)]),
    (845, 5, [(2, 2), (211, 1)]),
    (879, 5, [(2, 1), (439, 1)]),
    (939, 5, [(2, 1), (7, 1), (67, 1)]),
    (1041, 5, [(2, 4), (5, 1), (13, 1)]),
    (1113, 5, [(2, 3), (139, 1)]),
    (1185, 5, [(2, 5), (37, 1)]),
    (2057, 5, [(2, 3), (257, 1)]),
    (2225, 5, [(2, 4), (139, 1)]),
    (2643, 5, [(2, 1), (1321, 1)]),
    (2829, 5, [(2, 2), (7, 1), (101, 1)]),
    (2937, 5, [(2, 3), (367, 1)]),
    (3795, 5, [(2, 1), (7, 1), (271, 1)]),
    (535, 6, [(2, 1), (3, 1), (89, 1)]),
    (725, 6, [(2, 2), (181, 1)]),
    (843, 6, [(2, 1), (421, 1)]),
    (865, 6, [(2, 5), (3, 3)]),
    (957, 6, [(2, 2), (239, 1)]),
    (985, 6, [(2, 3), (3, 1), (41, 1)]),
    (1065, 6, [(2, 3), (7, 1), (19, 1)]),
    (1325, 6, [(2, 2), (331, 1)]),
    (1563, 6, [(2, 1), (11, 1), (71, 1)]),
    (1671, 6, [(2, 1), (5, 1), (167, 1)]),
    (1749, 6, [(2, 2), (19, 1), (23, 1)]),
    (1779, 6, [(2, 1), (7, 1), (127, 1)]),
    (1965, 6, [(2, 2), (491, 1)]),
    (2235, 6, [(2, 1), (1117, 1)]),
    (2785, 6, [(2, 5), (3, 1), (29, 1)]),
    (949, 7, [(2, 2), (3, 1), (79, 1)]),
    (1079, 7, [(2, 1), (7, 2), (11, 1)]),
    (1235, 7, [(2, 1), (617, 1)]),
    (1295, 7, [(2, 1), (647, 1)]),
    (1299, 7, [(2, 1), (11, 1), (59, 1)]),
    (1377, 7, [(2, 5), (43, 1)]),
    (1437, 7, [(2, 2), (359, 1)]),
    (1443, 7, [(2, 1), (7, 1), (103, 1)]),
    (1533, 7, [(2, 2), (383, 1)]),
    (1635, 7, [(2, 1), (19, 1), (43, 1)]),
    (1665, 7, [(2, 7), (13, 1)]),
    (1743, 7, [(2, 1), (13, 1), (67, 1)]),
    (1755, 7, [(2, 1), (877, 1)]),
    (1995, 7, [(2, 1), (997, 1)]),
    (2949, 7, [(2, 2), (11, 1), (67, 1)]),
    (3029, 7, [(2, 2), (757, 1)]),
    (3835, 7, [(2, 1), (3, 3), (71, 1)]),
    (4893, 7, [(2, 2), (1223, 1)]),
    (5235, 7, [(2, 1), (2617, 1)]),
    (6195, 7, [(2, 1), (19, 1), (163, 1)]),
    (2157, 8, [(2, 2), (7, 2), (11, 1)]),
    (2595, 8, [(2, 1), (1297, 1)]),
    (2703, 8, [(2, 1), (7, 1), (193, 1)]),
    (7341, 8, [(2, 2), (5, 1), (367, 1)]),
    (11013, 9, [(2, 2), (2753, 1)]),
    (16521, 10, [(2, 3), (5, 1), (7, 1), (59, 1)]),
    (20675, 11, [(2, 1), (10337, 1)]),
    (27291, 11, [(2, 1), (5, 1), (2729, 1)])
  ]

private def checkRoots : Bool :=
  (List.range 301).all fun p =>
    if isPrimeBool p && decide (p % 4 = 1 ∧ p ≠ 5 ∧ p ≠ 17 ∧ p ≠ 257) then
      (levels.getD 0 []).contains p
    else true

private def checkNode (entry : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let (x, d, fac) := entry
  decide (3 ≤ x ∧ d ≤ 11 ∧ facProd fac = x - 1) &&
  fac.all (fun pe => isPrimeBool pe.1) &&
  (oddPreimagesFromFac fac (x - 1)).all fun y =>
    if y == x || y <= 1 then true else (levels.getD (d + 1) []).contains y

private def checkLevelsCovered : Bool :=
  (List.range 12).all fun d =>
    (levels.getD d []).all fun x =>
      nodeTable.any fun e => e.1 == x && e.2.1 == d

private def checkAll : Bool :=
  checkRoots && checkLevelsCovered && nodeTable.all checkNode

private lemma checkAll_ok : checkAll = true := by decide +kernel

private lemma roots_mem_level0 {p : ℕ} (hp300 : p ≤ 300) (hp : p.Prime)
    (hp4 : p % 4 = 1) (hfermat : ∀ a : ℕ, p ≠ 2 ^ (2 ^ a) + 1) :
    p ∈ levels.getD 0 [] := by
  have hcr : checkRoots = true := by
    have h := checkAll_ok
    simp only [checkAll, Bool.and_eq_true] at h
    exact h.1.1
  have h1 := List.all_eq_true.mp hcr p (List.mem_range.mpr (by omega))
  have h5 : p ≠ 5 := hfermat 1
  have h17 : p ≠ 17 := hfermat 2
  have h257 : p ≠ 257 := hfermat 3
  have hcond : (isPrimeBool p && decide (p % 4 = 1 ∧ p ≠ 5 ∧ p ≠ 17 ∧ p ≠ 257)) = true := by
    simp [(isPrimeBool_eq_true_iff p).mpr hp, hp4, h5, h17, h257]
  rw [if_pos hcond] at h1
  exact List.contains_iff_mem.mp h1

private lemma level_ge3_and_step {d x : ℕ} (hd : d ≤ 11) (hx : x ∈ levels.getD d []) :
    3 ≤ x ∧ ∀ y : ℕ, Odd y → y ≠ x → phiPlusOne y = x → y ∈ levels.getD (d + 1) [] := by
  have hall := checkAll_ok
  simp only [checkAll, Bool.and_eq_true] at hall
  have hcov := List.all_eq_true.mp hall.1.2 d (List.mem_range.mpr (by omega))
  have hany := List.all_eq_true.mp hcov x hx
  obtain ⟨⟨x', d', fac⟩, he_mem, he_eq⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true, beq_iff_eq] at he_eq
  obtain ⟨rfl, rfl⟩ := he_eq
  have hcn := List.all_eq_true.mp hall.2 (x', d', fac) he_mem
  simp only [checkNode, Bool.and_eq_true, decide_eq_true_eq] at hcn
  obtain ⟨⟨⟨hx3, _, hfac_eq⟩, hfac_pr_bool⟩, hy_all⟩ := hcn
  refine ⟨hx3, fun y hodd hyne hphi => ?_⟩
  have hfac_pr : ∀ pe ∈ fac, pe.1.Prime := fun pe hpe =>
    (isPrimeBool_eq_true_iff pe.1).mp (List.all_eq_true.mp hfac_pr_bool pe hpe)
  have hytot : y.totient = x' - 1 := by
    unfold phiPlusOne at hphi; omega
  have hy_in : y ∈ oddPreimagesFromFac fac (x' - 1) :=
    mem_oddPreimagesFromFac hfac_eq hfac_pr hodd hytot
  have hy_gt1 : ¬ y ≤ 1 := by
    intro hle
    have hy1 : y = 1 := by obtain ⟨k, rfl⟩ := hodd; omega
    subst hy1
    simp [phiPlusOne] at hphi
    omega
  have hcheck := List.all_eq_true.mp hy_all y hy_in
  have hcond : (y == x' || y <= 1) = false := by
    simp [beq_eq_false_iff_ne.mpr hyne, hy_gt1]
  rw [hcond] at hcheck
  exact List.contains_iff_mem.mp hcheck

/-! ### Part 5: Iteration dynamics and main theorem -/

private lemma phiPlusOne_iter_two (r : ℕ) : (phiPlusOne^[r]) 2 = 2 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl

private lemma phiPlusOne_iter_fixed {y : ℕ} (hfix : phiPlusOne y = y) (r : ℕ) :
    (phiPlusOne^[r]) y = y := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', ih, hfix]

private lemma odd_ge3_iter {n k p : ℕ} (hodd : Odd n) (hp3 : 3 ≤ p)
    (hreach : (phiPlusOne^[k]) n = p) :
    ∀ i : ℕ, Odd ((phiPlusOne^[i]) n) ∧ 3 ≤ (phiPlusOne^[i]) n := by
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by obtain ⟨m, rfl⟩ := hodd; omega
    subst hn1
    cases k with
    | zero => simp at hreach; omega
    | succ k =>
        rw [Function.iterate_succ_apply] at hreach
        have h1 : phiPlusOne 1 = 2 := rfl
        rw [h1, phiPlusOne_iter_two] at hreach
        omega
  intro i
  induction i with
  | zero => exact ⟨hodd, hn3⟩
  | succ i ih =>
      obtain ⟨hodd_x, h3⟩ := ih
      rw [Function.iterate_succ_apply']
      set x := (phiPlusOne^[i]) n
      have hev : Even x.totient := by
        have hq := Nat.minFac_prime (by omega : x ≠ 1)
        have hqd : x.minFac ∣ x := Nat.minFac_dvd x
        have hq_ne2 : x.minFac ≠ 2 := by
          intro h2; rw [h2] at hqd; obtain ⟨m, hm⟩ := hodd_x; omega
        have h2q1 : 2 ∣ x.minFac - 1 := by
          rcases hq.eq_two_or_odd with h2 | hro
          · exact absurd h2 hq_ne2
          · omega
        have htot_dvd : x.minFac - 1 ∣ x.totient := by
          rw [← Nat.totient_prime hq]; exact Nat.totient_dvd_of_dvd hqd
        exact even_iff_two_dvd.mpr (dvd_trans h2q1 htot_dvd)
      have hpos : 0 < x.totient := Nat.totient_pos.mpr (by omega)
      obtain ⟨t, ht⟩ := hev
      refine ⟨⟨t, by unfold phiPlusOne; omega⟩, ?_⟩
      unfold phiPlusOne; omega

theorem solve_H1 : OMA.R_oeis_a039650_R1_H1_R1.H1 := by
  intro p hp300 hp hp4 hfermat
  have hp_mem : p ∈ levels.getD 0 [] := roots_mem_level0 hp300 hp hp4 hfermat
  have hp3 : 3 ≤ p := (level_ge3_and_step (by omega) hp_mem).1
  refine ⟨11, fun n k hodd hreach hmin => ?_⟩
  have hiter_mem : ∀ d : ℕ, d ≤ k → d ≤ 12 → (phiPlusOne^[k - d]) n ∈ levels.getD d [] := by
    intro d
    induction d with
    | zero =>
        intro _ _
        simpa [hreach] using hp_mem
    | succ d ih =>
        intro hdk hd12
        have hx_mem : (phiPlusOne^[k - d]) n ∈ levels.getD d [] := ih (by omega) (by omega)
        set y := (phiPlusOne^[k - (d + 1)]) n
        set x := (phiPlusOne^[k - d]) n
        have hstep_eq : phiPlusOne y = x := by
          have hk : k - d = (k - (d + 1)) + 1 := by omega
          change phiPlusOne ((phiPlusOne^[k - (d + 1)]) n) = (phiPlusOne^[k - d]) n
          rw [hk, Function.iterate_succ_apply']
        have hy_odd : Odd y := (odd_ge3_iter hodd hp3 hreach (k - (d + 1))).1
        have hy_ne : y ≠ x := by
          intro hxy
          have hfix : phiPlusOne y = y := hstep_eq.trans hxy.symm
          have hfp : (phiPlusOne^[k]) n = y := by
            have hk : k = (k - (d + 1)) + (d + 1) := by omega
            conv_lhs => rw [hk, add_comm, Function.iterate_add_apply]
            exact phiPlusOne_iter_fixed hfix (d + 1)
          have hne_p : y ≠ p := hmin (k - (d + 1)) (by omega)
          exact hne_p (hfp.symm.trans hreach)
        exact (level_ge3_and_step (by omega) hx_mem).2 y hy_odd hy_ne hstep_eq
  by_contra hgt
  have h12 : 12 ≤ k := by omega
  have hmem12 : (phiPlusOne^[k - 12]) n ∈ levels.getD 12 [] := hiter_mem 12 h12 le_rfl
  have hempty : levels.getD 12 [] = [] := rfl
  rw [hempty] at hmem12
  exact List.not_mem_nil hmem12

end OeisA039650H1Proof

theorem OMA.solution : OMA.R_oeis_a039650_R1_H1_R1.H1 :=
  OeisA039650H1Proof.solve_H1
