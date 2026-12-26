import OMAReductions.R_oeis_a280801_R1_H1_R1

-- Step oeis-a280801.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a280801.R1.H1.R1
-- Credit: @justinehler

namespace OeisA280801R1H1R1H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def isSmallPrime (p : ℕ) : Bool :=
  2 ≤ p && p < 361 && smallPrimes.all (fun d => d ≥ p || p % d != 0)

private theorem smallPrimes_complete : ∀ p ≤ 18, p.Prime → p ∈ smallPrimes := by
  intro p hle hp
  interval_cases p <;> simp [smallPrimes] at hp ⊢ <;> norm_num at hp

private theorem prime_of_isSmallPrime {p : ℕ} (h : isSmallPrime p = true) : p.Prime := by
  simp only [isSmallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne] at h
  rcases h with ⟨⟨h2, hlt⟩, hdiv⟩
  by_contra hnp
  have hp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have hsq : Nat.minFac p ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hle : Nat.minFac p ≤ 18 := by nlinarith
  have hmem : Nat.minFac p ∈ smallPrimes := smallPrimes_complete _ hle hp
  have hd := hdiv _ hmem
  have hmin_lt : Nat.minFac p < p :=
    lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hp))
  have hmod : p % Nat.minFac p = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hd with hge | hne
  · omega
  · exact hne hmod

private def powModStep (fuel base exp acc n : ℕ) : ℕ × ℕ × ℕ :=
  match fuel with
  | 0 => (base, exp, acc)
  | fuel + 1 =>
    if exp == 0 then (base, 0, acc)
    else
      let acc' := if exp % 2 == 1 then (acc * base) % n else acc
      powModStep fuel ((base * base) % n) (exp / 2) acc' n

private theorem powModStep_inv (fuel base exp acc n : ℕ) :
    let t := powModStep fuel base exp acc n
    (t.2.2 * t.1 ^ t.2.1) % n = (acc * base ^ exp) % n := by
  induction fuel generalizing base exp acc with
  | zero => rfl
  | succ k ih =>
    unfold powModStep
    by_cases he : exp = 0
    · simp [he]
    · simp only [beq_iff_eq, he, ↓reduceIte]
      rw [ih ((base * base) % n) (exp / 2) _]
      have hpow_mod : ((base * base) % n) ^ (exp / 2) % n = (base * base) ^ (exp / 2) % n := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hdecomp : exp = 2 * (exp / 2) + 1 := by omega
        calc (((acc * base) % n) * ((base * base) % n) ^ (exp / 2)) % n
            = (((acc * base) % n) * (((base * base) % n) ^ (exp / 2) % n)) % n := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (((acc * base) % n) * ((base * base) ^ (exp / 2) % n)) % n := by
                rw [hpow_mod]
          _ = ((acc * base) * (base * base) ^ (exp / 2)) % n := by
                rw [← Nat.mul_mod]
          _ = (acc * base ^ (2 * (exp / 2) + 1)) % n := by
                congr 1; rw [pow_add, pow_one, pow_mul, sq]; ring
          _ = (acc * base ^ exp) % n := by rw [← hdecomp]
      · simp only [hodd, ↓reduceIte]
        have hdecomp : exp = 2 * (exp / 2) := by omega
        calc (acc * ((base * base) % n) ^ (exp / 2)) % n
            = (acc * (((base * base) % n) ^ (exp / 2) % n)) % n := by
                simp only [Nat.mul_mod, Nat.mod_mod]
          _ = (acc * ((base * base) ^ (exp / 2) % n)) % n := by
                rw [hpow_mod]
          _ = (acc * (base * base) ^ (exp / 2)) % n := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (acc * base ^ (2 * (exp / 2))) % n := by
                congr 1; rw [pow_mul, sq]
          _ = (acc * base ^ exp) % n := by rw [← hdecomp]

private theorem powModStep_exp (fuel base exp acc n : ℕ) :
    (powModStep fuel base exp acc n).2.1 = exp / 2 ^ fuel := by
  induction fuel generalizing base exp acc with
  | zero => simp [powModStep]
  | succ k ih =>
    unfold powModStep
    by_cases he : exp = 0
    · simp [he]
    · simp only [beq_iff_eq, he, ↓reduceIte]
      rw [ih, Nat.div_div_eq_div_mul, pow_succ']

private theorem pow_mod_init (a e q : ℕ) : a ^ e % q = (1 * a ^ e) % q := by
  rw [one_mul]

private theorem pow_mod_zero {a b q r : ℕ} (h : a % q = r) : (a * b ^ 0) % q = r := by
  simpa only [pow_zero, mul_one] using h

private theorem powModStep_chain_eq {n b1 e1 a1 b2 e2 a2 : ℕ}
    (h : powModStep 16 b1 e1 a1 n = (b2, e2, a2)) :
    (a1 * b1 ^ e1) % n = (a2 * b2 ^ e2) % n := by
  have hi := powModStep_inv 16 b1 e1 a1 n
  dsimp only at hi
  rw [h] at hi
  exact hi.symm

private def powModAcc (outer base exp acc n : ℕ) : ℕ :=
  match outer with
  | 0 => acc % n
  | outer + 1 =>
    if exp == 0 then acc % n
    else
      let t := powModStep 16 base exp acc n
      powModAcc outer t.1 t.2.1 t.2.2 n

private theorem powModAcc_eq (outer base exp acc n : ℕ) (h : exp < 2 ^ (16 * outer)) :
    powModAcc outer base exp acc n = (acc * base ^ exp) % n := by
  induction outer generalizing base exp acc with
  | zero =>
    have he : exp = 0 := by omega
    simp [powModAcc, he]
  | succ k ih =>
    unfold powModAcc
    by_cases he : exp = 0
    · simp [he]
    · simp only [beq_iff_eq, he, ↓reduceIte]
      set t := powModStep 16 base exp acc n
      have hdiv : t.2.1 < 2 ^ (16 * k) := by
        rw [powModStep_exp]
        have : 2 ^ (16 * (k + 1)) = 2 ^ (16 * k) * 2 ^ 16 := by
          rw [← pow_add]; congr 1
        exact Nat.div_lt_of_lt_mul (by omega)
      rw [ih t.1 t.2.1 t.2.2 hdiv]
      exact powModStep_inv 16 base exp acc n

private def powMod (a e n : ℕ) : ℕ :=
  powModAcc 6 (a % n) e 1 n

private theorem powMod_eq (a e n : ℕ) (he : e < 2 ^ 96) : powMod a e n = a ^ e % n := by
  unfold powMod
  rw [powModAcc_eq 6 (a % n) e 1 n (by simpa using he), one_mul, Nat.pow_mod, Nat.mod_mod,
    ← Nat.pow_mod]

private abbrev Row := ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)

private def prodPfs : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, k) :: rest => p ^ k * prodPfs rest

private theorem prime_dvd_of_dvd_prodPfs {q : ℕ} (hq : q.Prime) :
    ∀ {fs : List (ℕ × ℕ)},
      (∀ pk ∈ fs, pk.1.Prime) →
      q ∣ prodPfs fs →
      ∃ pk ∈ fs, q = pk.1
  | [], _, hd => absurd (Nat.eq_one_of_dvd_one hd) hq.ne_one
  | (p, k) :: rest, hp, hd => by
    simp only [prodPfs] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · have hqd : q ∣ p := hq.dvd_of_dvd_pow h1
      have hp' : p.Prime := hp (p, k) (by simp)
      exact ⟨(p, k), by simp, (Nat.prime_dvd_prime_iff_eq hq hp').mp hqd⟩
    · rcases prime_dvd_of_dvd_prodPfs hq (fun pk hm => hp pk (by simp [hm])) h2 with
        ⟨pk, hm, heq⟩
      exact ⟨pk, by simp [hm], heq⟩

private def checkRow (r : Row) : Bool :=
  let (n, a, b, g, pfs) := r
  let qm1 := 2 ^ a * n ^ b
  let q := qm1 + 1
  1 ≤ a &&
  a ≤ b &&
  1 ≤ n &&
  qm1 < 2 ^ 96 &&
  prodPfs pfs == n &&
  pfs.all (fun pk => isSmallPrime pk.1) &&
  powMod g qm1 q == 1 &&
  powMod g (qm1 / 2) q != 1 &&
  pfs.all (fun pk => powMod g (qm1 / pk.1) q != 1)

private theorem totient_of_prime_form {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hq : (2 ^ a * n ^ b + 1).Prime) :
    Nat.totient (2 ^ (b - a + 1) * (2 ^ a * n ^ b + 1)) = (2 * n) ^ b := by
  have hodd : (2 ^ a * n ^ b + 1) % 2 = 1 := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ', mul_assoc]
    omega
  have hcop2 : Nat.Coprime 2 (2 ^ a * n ^ b + 1) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop : Nat.Coprime (2 ^ (b - a + 1)) (2 ^ a * n ^ b + 1) := hcop2.pow_left _
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos _),
    Nat.totient_prime hq]
  simp only [Nat.add_sub_cancel, show (2 : ℕ) - 1 = 1 from rfl, mul_one]
  calc 2 ^ (b - a) * (2 ^ a * n ^ b)
      = (2 ^ (b - a) * 2 ^ a) * n ^ b := by ring
    _ = 2 ^ (b - a + a) * n ^ b := by rw [← pow_add]
    _ = 2 ^ b * n ^ b := by rw [Nat.sub_add_cancel hab]
    _ = (2 * n) ^ b := by rw [mul_pow]

private theorem zmod_pow_eq_one_iff {g e q : ℕ} (hq2 : 1 < q) :
    (g : ZMod q) ^ e = 1 ↔ g ^ e % q = 1 := by
  have hcast : ((g ^ e : ℕ) : ZMod q) = (g : ZMod q) ^ e := Nat.cast_pow g e
  rw [← hcast, show (1 : ZMod q) = ((1 : ℕ) : ZMod q) from Nat.cast_one.symm,
    ZMod.natCast_eq_natCast_iff]
  change g ^ e % q = 1 % q ↔ g ^ e % q = 1
  rw [Nat.mod_eq_of_lt hq2]

private theorem witness_of_checkRow {r : Row} (h : checkRow r = true) :
    ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * r.1) ^ k := by
  rcases r with ⟨n, a, b, g, pfs⟩
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨ha, hab⟩, hn1⟩, hlt⟩, hprod⟩, hsmall⟩, hfermat⟩, hdiv2⟩, hdivs⟩
  set qm1 := 2 ^ a * n ^ b
  set q := qm1 + 1
  have hqm1_pos : 0 < qm1 := mul_pos (pow_pos (by decide) a) (pow_pos (by omega) b)
  have hq2 : 1 < q := by omega
  have : Fact (1 < q) := ⟨hq2⟩
  have hfermat_zmod : (g : ZMod q) ^ (q - 1) = 1 := by
    have hsub : q - 1 = qm1 := by omega
    rw [hsub, zmod_pow_eq_one_iff hq2, ← powMod_eq g qm1 q hlt]
    exact hfermat
  have hq_prime : q.Prime := by
    refine lucas_primality q (g : ZMod q) hfermat_zmod ?_
    intro p hp hdvd
    have hsub : q - 1 = qm1 := by omega
    rw [hsub] at hdvd ⊢
    rw [ne_eq, zmod_pow_eq_one_iff hq2, ← powMod_eq g (qm1 / p) q (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)]
    rcases hp.dvd_mul.mp hdvd with h2 | hn_pow
    · have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      rw [hp2]
      exact hdiv2
    · have hpn : p ∣ n := hp.dvd_of_dvd_pow hn_pow
      rw [← hprod] at hpn
      rcases prime_dvd_of_dvd_prodPfs hp (fun pk hm => prime_of_isSmallPrime (hsmall pk hm)) hpn with
        ⟨pk, hm, rfl⟩
      exact hdivs pk hm
  exact ⟨b, 2 ^ (b - a + 1) * q, by omega, totient_of_prime_form ha hab hq_prime⟩

private def chunk0 : List Row := [
  (3, 1, 1, 3, [(3, 1)]),
  (5, 1, 1, 2, [(5, 1)]),
  (7, 2, 2, 2, [(7, 1)]),
  (9, 1, 1, 2, [(3, 2)]),
  (11, 1, 1, 5, [(11, 1)]),
  (13, 2, 2, 2, [(13, 1)]),
  (15, 1, 1, 3, [(3, 1), (5, 1)]),
  (19, 2, 3, 2, [(19, 1)]),
  (21, 1, 1, 3, [(3, 1), (7, 1)]),
  (23, 1, 1, 5, [(23, 1)]),
  (25, 2, 3, 2, [(5, 2)]),
  (27, 1, 2, 3, [(3, 3)]),
  (29, 1, 1, 2, [(29, 1)]),
  (31, 4, 5, 3, [(31, 1)]),
  (33, 1, 1, 2, [(3, 1), (11, 1)]),
  (35, 1, 1, 7, [(5, 1), (7, 1)]),
  (37, 2, 2, 2, [(37, 1)]),
  (39, 1, 1, 3, [(3, 1), (13, 1)]),
  (41, 1, 1, 2, [(41, 1)]),
  (43, 4, 15, 3, [(43, 1)])
]

private theorem chunk0_ok : chunk0.all checkRow = true := by decide

private def chunk1 : List Row := [
  (45, 1, 2, 10, [(3, 2), (5, 1)]),
  (47, 2, 2, 2, [(47, 1)]),
  (49, 2, 3, 2, [(7, 2)]),
  (51, 1, 1, 5, [(3, 1), (17, 1)]),
  (53, 1, 1, 2, [(53, 1)]),
  (55, 2, 2, 3, [(5, 1), (11, 1)]),
  (57, 1, 3, 5, [(3, 1), (19, 1)]),
  (59, 1, 3, 13, [(59, 1)]),
  (61, 4, 7, 3, [(61, 1)]),
  (63, 1, 1, 3, [(3, 2), (7, 1)]),
  (65, 1, 1, 2, [(5, 1), (13, 1)]),
  (67, 2, 2, 2, [(67, 1)]),
  (69, 1, 1, 2, [(3, 1), (23, 1)]),
  (71, 1, 3, 5, [(71, 1)]),
  (73, 2, 2, 2, [(73, 1)]),
  (75, 1, 1, 6, [(3, 1), (5, 2)]),
  (77, 1, 3, 2, [(7, 1), (11, 1)]),
  (79, 4, 8, 3, [(79, 1)]),
  (81, 1, 1, 2, [(3, 4)]),
  (83, 1, 1, 5, [(83, 1)])
]

private theorem chunk1_ok : chunk1.all checkRow = true := by decide

private def chunk2 : List Row := [
  (85, 2, 2, 3, [(5, 1), (17, 1)]),
  (87, 1, 2, 2, [(3, 1), (29, 1)]),
  (89, 1, 1, 2, [(89, 1)]),
  (91, 4, 6, 3, [(7, 1), (13, 1)]),
  (93, 1, 2, 2, [(3, 1), (31, 1)]),
  (95, 1, 1, 19, [(5, 1), (19, 1)]),
  (97, 4, 4, 3, [(97, 1)]),
  (99, 1, 1, 3, [(3, 2), (11, 1)]),
  (103, 2, 2, 2, [(103, 1)]),
  (105, 1, 1, 2, [(3, 1), (5, 1), (7, 1)]),
  (107, 1, 3, 5, [(107, 1)]),
  (109, 2, 3, 2, [(109, 1)]),
  (111, 1, 1, 3, [(3, 1), (37, 1)]),
  (113, 1, 1, 2, [(113, 1)]),
  (115, 2, 2, 3, [(5, 1), (23, 1)]),
  (117, 5, 12, 15, [(3, 2), (13, 1)]),
  (119, 1, 1, 7, [(7, 1), (17, 1)]),
  (121, 4, 4, 3, [(11, 2)]),
  (123, 1, 2, 3, [(3, 1), (41, 1)]),
  (125, 1, 1, 6, [(5, 3)])
]

private theorem chunk2_ok : chunk2.all checkRow = true := by decide

private def chunk3 : List Row := [
  (127, 4, 4, 3, [(127, 1)]),
  (129, 1, 6, 3, [(3, 1), (43, 1)]),
  (131, 1, 1, 5, [(131, 1)]),
  (133, 4, 4, 3, [(7, 1), (19, 1)]),
  (135, 1, 1, 6, [(3, 3), (5, 1)]),
  (137, 3, 5, 3, [(137, 1)]),
  (139, 4, 4, 3, [(139, 1)]),
  (141, 1, 1, 3, [(3, 1), (47, 1)]),
  (143, 1, 5, 5, [(11, 1), (13, 1)]),
  (145, 6, 7, 14, [(5, 1), (29, 1)]),
  (147, 2, 3, 15, [(3, 1), (7, 2)]),
  (149, 1, 3, 2, [(149, 1)]),
  (151, 4, 9, 3, [(151, 1)]),
  (153, 1, 1, 5, [(3, 2), (17, 1)]),
  (155, 1, 1, 17, [(5, 1), (31, 1)]),
  (157, 2, 2, 2, [(157, 1)]),
  (159, 1, 3, 3, [(3, 1), (53, 1)]),
  (161, 1, 7, 5, [(7, 1), (23, 1)]),
  (163, 2, 2, 2, [(163, 1)]),
  (165, 1, 1, 3, [(3, 1), (5, 1), (11, 1)])
]

private theorem chunk3_ok : chunk3.all checkRow = true := by decide

private def chunk4 : List Row := [
  (167, 4, 4, 3, [(167, 1)]),
  (169, 2, 9, 2, [(13, 2)]),
  (171, 3, 4, 7, [(3, 2), (19, 1)]),
  (173, 1, 1, 2, [(173, 1)]),
  (175, 2, 2, 2, [(5, 2), (7, 1)]),
  (177, 1, 2, 3, [(3, 1), (59, 1)]),
  (179, 1, 1, 7, [(179, 1)]),
  (181, 4, 11, 3, [(181, 1)]),
  (183, 1, 1, 6, [(3, 1), (61, 1)]),
  (185, 1, 3, 2, [(5, 1), (37, 1)]),
  (187, 4, 4, 3, [(11, 1), (17, 1)]),
  (189, 1, 1, 2, [(3, 3), (7, 1)]),
  (191, 1, 1, 5, [(191, 1)]),
  (193, 2, 2, 3, [(193, 1)]),
  (195, 2, 3, 6, [(3, 1), (5, 1), (13, 1)]),
  (197, 1, 3, 2, [(197, 1)]),
  (201, 1, 2, 2, [(3, 1), (67, 1)]),
  (203, 2, 2, 2, [(7, 1), (29, 1)]),
  (207, 3, 4, 7, [(3, 2), (23, 1)]),
  (209, 1, 1, 2, [(11, 1), (19, 1)])
]

private theorem chunk4_ok : chunk4.all checkRow = true := by decide

private def chunk5 : List Row := [
  (211, 4, 8, 3, [(211, 1)]),
  (213, 4, 5, 11, [(3, 1), (71, 1)]),
  (215, 1, 1, 7, [(5, 1), (43, 1)]),
  (217, 2, 6, 2, [(7, 1), (31, 1)]),
  (219, 1, 1, 15, [(3, 1), (73, 1)]),
  (221, 1, 1, 2, [(13, 1), (17, 1)]),
  (223, 2, 6, 2, [(223, 1)]),
  (225, 1, 4, 2, [(3, 2), (5, 2)]),
  (227, 1, 3, 5, [(227, 1)]),
  (229, 4, 6, 3, [(229, 1)]),
  (231, 1, 1, 3, [(3, 1), (7, 1), (11, 1)]),
  (233, 1, 1, 2, [(233, 1)]),
  (235, 2, 2, 2, [(5, 1), (47, 1)]),
  (237, 1, 2, 2, [(3, 1), (79, 1)]),
  (239, 1, 1, 13, [(239, 1)]),
  (241, 4, 6, 3, [(241, 1)]),
  (243, 1, 1, 3, [(3, 5)]),
  (245, 1, 1, 2, [(5, 1), (7, 2)]),
  (247, 2, 3, 2, [(13, 1), (19, 1)]),
  (249, 1, 1, 7, [(3, 1), (83, 1)])
]

private theorem chunk5_ok : chunk5.all checkRow = true := by decide

private def chunk6 : List Row := [
  (251, 1, 1, 5, [(251, 1)]),
  (253, 2, 3, 2, [(11, 1), (23, 1)]),
  (255, 1, 2, 3, [(3, 1), (5, 1), (17, 1)]),
  (261, 1, 1, 2, [(3, 2), (29, 1)]),
  (263, 4, 4, 3, [(263, 1)]),
  (265, 2, 5, 3, [(5, 1), (53, 1)]),
  (267, 2, 3, 7, [(3, 1), (89, 1)]),
  (269, 1, 3, 2, [(269, 1)]),
  (271, 8, 8, 5, [(271, 1)]),
  (273, 1, 1, 2, [(3, 1), (7, 1), (13, 1)]),
  (275, 1, 3, 22, [(5, 2), (11, 1)]),
  (277, 4, 4, 3, [(277, 1)]),
  (279, 2, 3, 6, [(3, 2), (31, 1)]),
  (281, 1, 1, 2, [(281, 1)]),
  (283, 4, 4, 3, [(283, 1)]),
  (285, 1, 1, 3, [(3, 1), (5, 1), (19, 1)]),
  (287, 2, 6, 2, [(7, 1), (41, 1)]),
  (289, 2, 3, 2, [(17, 2)]),
  (291, 3, 4, 11, [(3, 1), (97, 1)]),
  (293, 1, 1, 2, [(293, 1)])
]

private theorem chunk6_ok : chunk6.all checkRow = true := by decide

private def chunk7 : List Row := [
  (295, 2, 7, 2, [(5, 1), (59, 1)]),
  (297, 1, 2, 2, [(3, 3), (11, 1)]),
  (299, 1, 1, 7, [(13, 1), (23, 1)]),
  (303, 1, 1, 3, [(3, 1), (101, 1)])
]

private theorem chunk7_ok : chunk7.all checkRow = true := by decide

private def skipStep (cur : ℕ) : ℕ :=
  let c1 := if cur == 17 || cur == 101 || cur == 199 || cur == 205 || cur == 257 || cur == 259 || cur == 301 then cur + 2 else cur
  if c1 == 17 || c1 == 101 || c1 == 199 || c1 == 205 || c1 == 257 || c1 == 259 || c1 == 301 then c1 + 2 else c1

private theorem skipStep_odd (cur : ℕ) (hcur : cur % 2 = 1) : skipStep cur % 2 = 1 := by
  unfold skipStep
  dsimp only
  split_ifs <;> omega

private theorem ne_of_skip_pred {c n : ℕ} (h : (c == 17 || c == 101 || c == 199 || c == 205 || c == 257 || c == 259 || c == 301) = true)
    (hle : c ≤ n) (hodd : n % 2 = 1) (h17 : n ≠ 17) (h101 : n ≠ 101) (h199 : n ≠ 199) (h205 : n ≠ 205) (h257 : n ≠ 257) (h259 : n ≠ 259) (h301 : n ≠ 301) : c + 2 ≤ n := by
  have hc : c = 17 ∨ c = 101 ∨ c = 199 ∨ c = 205 ∨ c = 257 ∨ c = 259 ∨ c = 301 := by
    simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using h
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem skipStep_le (cur n : ℕ) (hlo : cur ≤ n) (hodd : n % 2 = 1)
    (h17 : n ≠ 17) (h101 : n ≠ 101) (h199 : n ≠ 199) (h205 : n ≠ 205) (h257 : n ≠ 257) (h259 : n ≠ 259) (h301 : n ≠ 301) : skipStep cur ≤ n := by
  unfold skipStep
  dsimp only
  cases h1 : (cur == 17 || cur == 101 || cur == 199 || cur == 205 || cur == 257 || cur == 259 || cur == 301)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact hlo
  · simp only [h1, ↓reduceIte]
    have hlo1 : cur + 2 ≤ n := ne_of_skip_pred h1 hlo hodd h17 h101 h199 h205 h257 h259 h301
    cases h2 : ((cur + 2) == 17 || (cur + 2) == 101 || (cur + 2) == 199 || (cur + 2) == 205 || (cur + 2) == 257 || (cur + 2) == 259 || (cur + 2) == 301)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact hlo1
    · simp only [h2, ↓reduceIte]
      exact ne_of_skip_pred h2 hlo1 hodd h17 h101 h199 h205 h257 h259 h301

private def checkCoverFrom (cur : ℕ) : List Row → Option ℕ
  | [] => some cur
  | r :: rs =>
    let cur' := skipStep cur
    if r.1 == cur' then checkCoverFrom (cur' + 2) rs else none

private theorem checkCoverFrom_append (cur mid : ℕ) (xs ys : List Row)
    (hx : checkCoverFrom cur xs = some mid) :
    checkCoverFrom cur (xs ++ ys) = checkCoverFrom mid ys := by
  induction xs generalizing cur with
  | nil =>
    simp only [checkCoverFrom, Option.some.injEq] at hx
    rw [List.nil_append, hx]
  | cons r rs ih =>
    simp only [List.cons_append, checkCoverFrom] at hx ⊢
    by_cases h : (r.1 == skipStep cur) = true
    · simp only [h, ↓reduceIte] at hx ⊢
      exact ih (skipStep cur + 2) hx
    · simp only [h] at hx
      cases hx

private theorem mem_of_checkCoverFrom (cur endCur : ℕ) (rs : List Row)
    (h : checkCoverFrom cur rs = some endCur) (hcur : cur % 2 = 1) :
    ∀ n, cur ≤ n → n < endCur → n % 2 = 1 → n ≠ 17 → n ≠ 101 → n ≠ 199 → n ≠ 205 → n ≠ 257 → n ≠ 259 → n ≠ 301 → ∃ r ∈ rs, r.1 = n := by
  induction rs generalizing cur with
  | nil =>
    simp only [checkCoverFrom, Option.some.injEq] at h
    intro n hlo hhi _ _ _ _ _ _ _ _
    omega
  | cons r rs ih =>
    simp only [checkCoverFrom] at h
    by_cases hmatch : (r.1 == skipStep cur) = true
    · simp only [hmatch, ↓reduceIte] at h
      have hrn : r.1 = skipStep cur := beq_iff_eq.mp hmatch
      have hodd' : skipStep cur % 2 = 1 := skipStep_odd cur hcur
      intro n hlo hhi hodd h17 h101 h199 h205 h257 h259 h301
      have hle' : skipStep cur ≤ n := skipStep_le cur n hlo hodd h17 h101 h199 h205 h257 h259 h301
      by_cases heq : n = skipStep cur
      · exact ⟨r, by simp, hrn.trans heq.symm⟩
      · rcases ih (skipStep cur + 2) h (by omega) n (by omega) hhi hodd h17 h101 h199 h205 h257 h259 h301 with ⟨r', hm, hr'⟩
        exact ⟨r', by simp [hm], hr'⟩
    · simp only [hmatch] at h
      cases h

private theorem chunk0_cov : checkCoverFrom 3 chunk0 = some 45 := by decide
private theorem chunk1_cov : checkCoverFrom 45 chunk1 = some 85 := by decide
private theorem chunk2_cov : checkCoverFrom 85 chunk2 = some 127 := by decide
private theorem chunk3_cov : checkCoverFrom 127 chunk3 = some 167 := by decide
private theorem chunk4_cov : checkCoverFrom 167 chunk4 = some 211 := by decide
private theorem chunk5_cov : checkCoverFrom 211 chunk5 = some 251 := by decide
private theorem chunk6_cov : checkCoverFrom 251 chunk6 = some 295 := by decide
private theorem chunk7_cov : checkCoverFrom 295 chunk7 = some 305 := by decide

private def rows : List Row :=
  chunk0 ++ (chunk1 ++ (chunk2 ++ (chunk3 ++ (chunk4 ++ (chunk5 ++ (chunk6 ++ (chunk7)))))))

private theorem rows_all_ok : rows.all checkRow = true := by
  simp only [rows, List.all_append, Bool.and_eq_true, chunk0_ok, chunk1_ok, chunk2_ok, chunk3_ok, chunk4_ok, chunk5_ok, chunk6_ok, chunk7_ok, and_self]

private theorem cover_ok : checkCoverFrom 3 rows = some 305 := by
  unfold rows
  rw [checkCoverFrom_append _ _ chunk0 _ chunk0_cov]
  rw [checkCoverFrom_append _ _ chunk1 _ chunk1_cov]
  rw [checkCoverFrom_append _ _ chunk2 _ chunk2_cov]
  rw [checkCoverFrom_append _ _ chunk3 _ chunk3_cov]
  rw [checkCoverFrom_append _ _ chunk4 _ chunk4_cov]
  rw [checkCoverFrom_append _ _ chunk5 _ chunk5_cov]
  rw [checkCoverFrom_append _ _ chunk6 _ chunk6_cov]
  exact chunk7_cov

private theorem fermat_17 : ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * 17) ^ k := by
  refine ⟨4, 2 * 17 ^ 5, by decide, ?_⟩
  have h17 : Nat.Prime 17 := by norm_num
  have hcop : Nat.Coprime 2 (17 ^ 5) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)).pow_right 5
  rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_two, Nat.totient_prime_pow h17 (by decide)]
  norm_num

private theorem fermat_257 : ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * 257) ^ k := by
  refine ⟨8, 2 * 257 ^ 9, by decide, ?_⟩
  have h257 : Nat.Prime 257 := by norm_num
  have hcop : Nat.Coprime 2 (257 ^ 9) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)).pow_right 9
  rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_two, Nat.totient_prime_pow h257 (by decide)]
  norm_num

private theorem pow_l101_2 : (3 ^ 47372177254917420228952474725446804) % 94744354509834840457904949450893609 = 94744354509834840457904949450893608 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 47372177254917420228952474725446804 1 94744354509834840457904949450893609 = (3112429925450257436800880650933848, 722842060164145206130256267172, 49392408959966436639228959688643221))]
  rw [powModStep_chain_eq (by decide : powModStep 16 3112429925450257436800880650933848 722842060164145206130256267172 49392408959966436639228959688643221 94744354509834840457904949450893609 = (39281394051119611436146135109136221, 11029694521547625825962162, 30202912279082117397922911938769471))]
  rw [powModStep_chain_eq (by decide : powModStep 16 39281394051119611436146135109136221 11029694521547625825962162 30202912279082117397922911938769471 94744354509834840457904949450893609 = (42397784697219248564043615482407186, 168299782128107083526, 62652938582037356973523806071307536))]
  rw [powModStep_chain_eq (by decide : powModStep 16 42397784697219248564043615482407186 168299782128107083526 62652938582037356973523806071307536 94744354509834840457904949450893609 = (24150227319285189836741118208172969, 2568050874757493, 8646013013643510056305281489400101))]
  rw [powModStep_chain_eq (by decide : powModStep 16 24150227319285189836741118208172969 2568050874757493 8646013013643510056305281489400101 94744354509834840457904949450893609 = (6348812351534274017179329475482023, 39185346599, 93604910211678274489625956893248363))]
  rw [powModStep_chain_eq (by decide : powModStep 16 6348812351534274017179329475482023 39185346599 93604910211678274489625956893248363 94744354509834840457904949450893609 = (60137241727570981521059935948857377, 597920, 74148542217045143845900548210610813))]
  rw [powModStep_chain_eq (by decide : powModStep 16 60137241727570981521059935948857377 597920 74148542217045143845900548210610813 94744354509834840457904949450893609 = (69660729762776628065497201553365471, 9, 677883097530635768511960697017011))]
  rw [powModStep_chain_eq (by decide : powModStep 16 69660729762776628065497201553365471 9 677883097530635768511960697017011 94744354509834840457904949450893609 = (61701932939133230087650377409688925, 0, 94744354509834840457904949450893608))]
  exact pow_mod_zero (by norm_num)

private theorem pow_l101_101 : (3 ^ 938062915938958816414900489612808) % 94744354509834840457904949450893609 = 62594128480756264308947339752915054 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 938062915938958816414900489612808 1 94744354509834840457904949450893609 = (3112429925450257436800880650933848, 14313704161666241705549629052, 44682165451238000253311710081514334))]
  rw [powModStep_chain_eq (by decide : powModStep 16 3112429925450257436800880650933848 14313704161666241705549629052 44682165451238000253311710081514334 94744354509834840457904949450893609 = (39281394051119611436146135109136221, 218409792505893580712122, 67332321256711161279622713314216610))]
  rw [powModStep_chain_eq (by decide : powModStep 16 39281394051119611436146135109136221 218409792505893580712122 67332321256711161279622713314216610 94744354509834840457904949450893609 = (42397784697219248564043615482407186, 3332668953031823436, 6032534651082352915723821293172401))]
  rw [powModStep_chain_eq (by decide : powModStep 16 42397784697219248564043615482407186 3332668953031823436 6032534651082352915723821293172401 94744354509834840457904949450893609 = (24150227319285189836741118208172969, 50852492569455, 82812490032302182897325667106774993))]
  rw [powModStep_chain_eq (by decide : powModStep 16 24150227319285189836741118208172969 50852492569455 82812490032302182897325667106774993 94744354509834840457904949450893609 = (6348812351534274017179329475482023, 775947457, 31814531051748738638864428213863352))]
  rw [powModStep_chain_eq (by decide : powModStep 16 6348812351534274017179329475482023 775947457 31814531051748738638864428213863352 94744354509834840457904949450893609 = (60137241727570981521059935948857377, 11840, 40315957134208765717331573327894138))]
  rw [powModStep_chain_eq (by decide : powModStep 16 60137241727570981521059935948857377 11840 40315957134208765717331573327894138 94744354509834840457904949450893609 = (71713190650123591224213828123634492, 0, 62594128480756264308947339752915054))]
  exact pow_mod_zero (by norm_num)

private theorem pow_l101_full : (3 ^ 94744354509834840457904949450893608) % 94744354509834840457904949450893609 = 1 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 94744354509834840457904949450893608 1 94744354509834840457904949450893609 = (3112429925450257436800880650933848, 1445684120328290412260512534345, 70962498581539565801543583104060012))]
  rw [powModStep_chain_eq (by decide : powModStep 16 3112429925450257436800880650933848 1445684120328290412260512534345 70962498581539565801543583104060012 94744354509834840457904949450893609 = (39281394051119611436146135109136221, 22059389043095251651924324, 56745514656618506274449988957140434))]
  rw [powModStep_chain_eq (by decide : powModStep 16 39281394051119611436146135109136221 22059389043095251651924324 56745514656618506274449988957140434 94744354509834840457904949450893609 = (42397784697219248564043615482407186, 336599564256214167052, 52843759452031960595087710095832186))]
  rw [powModStep_chain_eq (by decide : powModStep 16 42397784697219248564043615482407186 336599564256214167052 52843759452031960595087710095832186 94744354509834840457904949450893609 = (24150227319285189836741118208172969, 5136101749514986, 10160669250551211874182364664121952))]
  rw [powModStep_chain_eq (by decide : powModStep 16 24150227319285189836741118208172969 5136101749514986 10160669250551211874182364664121952 94744354509834840457904949450893609 = (6348812351534274017179329475482023, 78370693199, 84692944276308441826088572022628955))]
  rw [powModStep_chain_eq (by decide : powModStep 16 6348812351534274017179329475482023 78370693199 84692944276308441826088572022628955 94744354509834840457904949450893609 = (60137241727570981521059935948857377, 1195841, 90536527894331280063758747427841858))]
  rw [powModStep_chain_eq (by decide : powModStep 16 60137241727570981521059935948857377 1195841 90536527894331280063758747427841858 94744354509834840457904949450893609 = (69660729762776628065497201553365471, 18, 44392236425095733970199749135315448))]
  rw [powModStep_chain_eq (by decide : powModStep 16 69660729762776628065497201553365471 18 44392236425095733970199749135315448 94744354509834840457904949450893609 = (9798109344065404877265814899220784, 0, 1))]
  exact pow_mod_zero (by norm_num)

private theorem large_101 : ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * 101) ^ k := by
  have hqm1 : 2 ^ 3 * 101 ^ 17 = 94744354509834840457904949450893608 := by norm_num
  have hq_eq : 2 ^ 3 * 101 ^ 17 + 1 = 94744354509834840457904949450893609 := by omega
  have hq2 : 1 < 94744354509834840457904949450893609 := by norm_num
  have : Fact (1 < 94744354509834840457904949450893609) := ⟨hq2⟩
  have hfermat : ((3 : ℕ) : ZMod 94744354509834840457904949450893609) ^ (94744354509834840457904949450893609 - 1) = 1 := by
    rw [show 94744354509834840457904949450893609 - 1 = 94744354509834840457904949450893608 by norm_num, zmod_pow_eq_one_iff hq2]
    exact pow_l101_full
  have hqp : Nat.Prime 94744354509834840457904949450893609 := by
    refine lucas_primality 94744354509834840457904949450893609 ((3 : ℕ) : ZMod 94744354509834840457904949450893609) hfermat ?_
    intro p hp hdvd
    rw [show 94744354509834840457904949450893609 - 1 = 94744354509834840457904949450893608 by norm_num] at hdvd ⊢
    rw [show (94744354509834840457904949450893608 : ℕ) = 2 ^ 3 * 101 ^ 17 from hqm1.symm] at hdvd
    rw [ne_eq, zmod_pow_eq_one_iff hq2]
    rcases hp.dvd_mul.mp hdvd with h2 | hn_pow
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      rw [hp2, show 94744354509834840457904949450893608 / 2 = 47372177254917420228952474725446804 by norm_num, pow_l101_2]; norm_num
    · have hpn : p ∣ 101 := hp.dvd_of_dvd_pow hn_pow
      have hpr0 : Nat.Prime 101 := prime_of_isSmallPrime (by decide : isSmallPrime 101 = true)
      have hpe : p = 101 := (Nat.prime_dvd_prime_iff_eq hp hpr0).mp hpn
      rw [hpe, show 94744354509834840457904949450893608 / 101 = 938062915938958816414900489612808 by norm_num, pow_l101_101]; norm_num
  rw [← hq_eq] at hqp
  exact ⟨17, 2 ^ (17 - 3 + 1) * (2 ^ 3 * 101 ^ 17 + 1), by decide, totient_of_prime_form (by decide) (by decide) hqp⟩

private theorem pow_l199_2 : (3 ^ 156765562951493104072918521944171206871079769673060002562048) % 313531125902986208145837043888342413742159539346120005124097 = 313531125902986208145837043888342413742159539346120005124096 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 156765562951493104072918521944171206871079769673060002562048 1 313531125902986208145837043888342413742159539346120005124097 = (300362873610269438325631301786938852198097428938783730897037, 2392052657340898194472023345095385847031856837052307168, 1))]
  rw [powModStep_chain_eq (by decide : powModStep 16 300362873610269438325631301786938852198097428938783730897037 2392052657340898194472023345095385847031856837052307168 1 313531125902986208145837043888342413742159539346120005124097 = (213399884385635950333314474520186787480577435468913339748901, 36499826924757357703735707780386136581906995194279, 152333415390599933515205901700716064258243509641282312647816))]
  rw [powModStep_chain_eq (by decide : powModStep 16 213399884385635950333314474520186787480577435468913339748901 36499826924757357703735707780386136581906995194279 152333415390599933515205901700716064258243509641282312647816 313531125902986208145837043888342413742159539346120005124097 = (106238848608322076208940974359117600339318949364917207884091, 556943159862630580196162533270052132902633593, 155586406405042260902572926440779206173915281534167155733870))]
  rw [powModStep_chain_eq (by decide : powModStep 16 106238848608322076208940974359117600339318949364917207884091 556943159862630580196162533270052132902633593 155586406405042260902572926440779206173915281534167155733870 313531125902986208145837043888342413742159539346120005124097 = (288792384545041166489153830915830413935569694806328767993162, 8498278196146096499575233967133363844339, 68604846151770241291073956525424716673457245395272894034729))]
  rw [powModStep_chain_eq (by decide : powModStep 16 288792384545041166489153830915830413935569694806328767993162 8498278196146096499575233967133363844339 68604846151770241291073956525424716673457245395272894034729 313531125902986208145837043888342413742159539346120005124097 = (261404721154512426340173147018244347507303324394042105201016, 129673434389436286919788115953573056, 43047300714655318256143249938342601800970422088943849714596))]
  rw [powModStep_chain_eq (by decide : powModStep 16 261404721154512426340173147018244347507303324394042105201016 129673434389436286919788115953573056 43047300714655318256143249938342601800970422088943849714596 313531125902986208145837043888342413742159539346120005124097 = (119262309377022141581150984311350880292232648373741515759187, 1978659582358341780392274718529, 88274405215582572901665434459375328958987030142812224115372))]
  rw [powModStep_chain_eq (by decide : powModStep 16 119262309377022141581150984311350880292232648373741515759187 1978659582358341780392274718529 88274405215582572901665434459375328958987030142812224115372 313531125902986208145837043888342413742159539346120005124097 = (241539578512923036776332192500742204980482407879740932039426, 30191949193700283514286418, 114226981527614484310124735280209632433712272996636838453472))]
  rw [powModStep_chain_eq (by decide : powModStep 16 241539578512923036776332192500742204980482407879740932039426 30191949193700283514286418 114226981527614484310124735280209632433712272996636838453472 313531125902986208145837043888342413742159539346120005124097 = (54906292187809437459274130740000621273521592696670905189998, 460692584132389579990, 30535836263836127589726393518476798347796203110620547203152))]
  rw [powModStep_chain_eq (by decide : powModStep 16 54906292187809437459274130740000621273521592696670905189998 460692584132389579990 30535836263836127589726393518476798347796203110620547203152 313531125902986208145837043888342413742159539346120005124097 = (165449705746674429624195996615320928997652199925604770307657, 7029610963934167, 285175296165138988501501506696490036969643202718498615314105))]
  rw [powModStep_chain_eq (by decide : powModStep 16 165449705746674429624195996615320928997652199925604770307657 7029610963934167 285175296165138988501501506696490036969643202718498615314105 313531125902986208145837043888342413742159539346120005124097 = (28921527337797946836152123381575063758581193834327912222313, 107263350890, 144327790781172138746398455747915654520890607693719010151761))]
  rw [powModStep_chain_eq (by decide : powModStep 16 28921527337797946836152123381575063758581193834327912222313 107263350890 144327790781172138746398455747915654520890607693719010151761 313531125902986208145837043888342413742159539346120005124097 = (269352459194694732468788716302641658599068856730158194334203, 1636708, 95790558869604051242924366171059282666538870353759797866235))]
  rw [powModStep_chain_eq (by decide : powModStep 16 269352459194694732468788716302641658599068856730158194334203 1636708 95790558869604051242924366171059282666538870353759797866235 313531125902986208145837043888342413742159539346120005124097 = (252928703407499522189894451483832743460632958385949025123331, 24, 311120285487305036267310786196890283675252030555024807417551))]
  rw [powModStep_chain_eq (by decide : powModStep 16 252928703407499522189894451483832743460632958385949025123331 24 311120285487305036267310786196890283675252030555024807417551 313531125902986208145837043888342413742159539346120005124097 = (63065120724116463509056850298981349014562928345596489318002, 0, 313531125902986208145837043888342413742159539346120005124096))]
  exact pow_mod_zero (by norm_num)

private theorem pow_l199_199 : (3 ^ 1575533295994905568572045446675087506242007735407638216704) % 313531125902986208145837043888342413742159539346120005124097 = 240047330770498477289583016832542237806730085309878722939761 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 1575533295994905568572045446675087506242007735407638216704 1 313531125902986208145837043888342413742159539346120005124097 = (300362873610269438325631301786938852198097428938783730897037, 24040730224531640145447470804978752231475948111078464, 1))]
  rw [powModStep_chain_eq (by decide : powModStep 16 300362873610269438325631301786938852198097428938783730897037 24040730224531640145447470804978752231475948111078464 1 313531125902986208145837043888342413742159539346120005124097 = (213399884385635950333314474520186787480577435468913339748901, 366832431404596559836539776687297855094542665269, 307455180078009279917692599001105998245846424762948526533493))]
  rw [powModStep_chain_eq (by decide : powModStep 16 213399884385635950333314474520186787480577435468913339748901 366832431404596559836539776687297855094542665269 307455180078009279917692599001105998245846424762948526533493 313531125902986208145837043888342413742159539346120005124097 = (106238848608322076208940974359117600339318949364917207884091, 5597418692086739499458919932362332993996317, 168947749854302905322861629843242210287789673402676866656672))]
  rw [powModStep_chain_eq (by decide : powModStep 16 106238848608322076208940974359117600339318949364917207884091 5597418692086739499458919932362332993996317 168947749854302905322861629843242210287789673402676866656672 313531125902986208145837043888342413742159539346120005124097 = (288792384545041166489153830915830413935569694806328767993162, 85409831117046195975630492131993606475, 131489623852511162198008701638289456774201005355551106941489))]
  rw [powModStep_chain_eq (by decide : powModStep 16 288792384545041166489153830915830413935569694806328767993162 85409831117046195975630492131993606475 131489623852511162198008701638289456774201005355551106941489 313531125902986208145837043888342413742159539346120005124097 = (261404721154512426340173147018244347507303324394042105201016, 1303250596878756652460182069885156, 211268890194509798075791160973328616158920672137546961880059))]
  rw [powModStep_chain_eq (by decide : powModStep 16 261404721154512426340173147018244347507303324394042105201016 1303250596878756652460182069885156 211268890194509798075791160973328616158920672137546961880059 313531125902986208145837043888342413742159539346120005124097 = (119262309377022141581150984311350880292232648373741515759187, 19886025953350168647158539884, 51873729656140681984461145983267910468187126918053089304599))]
  rw [powModStep_chain_eq (by decide : powModStep 16 119262309377022141581150984311350880292232648373741515759187 19886025953350168647158539884 51873729656140681984461145983267910468187126918053089304599 313531125902986208145837043888342413742159539346120005124097 = (241539578512923036776332192500742204980482407879740932039426, 303436675313570688585793, 270833344172010835256167798622515376790770787783579195936900))]
  rw [powModStep_chain_eq (by decide : powModStep 16 241539578512923036776332192500742204980482407879740932039426 303436675313570688585793 270833344172010835256167798622515376790770787783579195936900 313531125902986208145837043888342413742159539346120005124097 = (54906292187809437459274130740000621273521592696670905189998, 4630076222436076180, 181362634707347320695807324123304139957165205428547296512717))]
  rw [powModStep_chain_eq (by decide : powModStep 16 54906292187809437459274130740000621273521592696670905189998 4630076222436076180 181362634707347320695807324123304139957165205428547296512717 313531125902986208145837043888342413742159539346120005124097 = (165449705746674429624195996615320928997652199925604770307657, 70649356421448, 36215767912009413441929669983728989135401821265863369937190))]
  rw [powModStep_chain_eq (by decide : powModStep 16 165449705746674429624195996615320928997652199925604770307657 70649356421448 36215767912009413441929669983728989135401821265863369937190 313531125902986208145837043888342413742159539346120005124097 = (28921527337797946836152123381575063758581193834327912222313, 1078023627, 208280305692144066189700937409154065637013987413456025651949))]
  rw [powModStep_chain_eq (by decide : powModStep 16 28921527337797946836152123381575063758581193834327912222313 1078023627 208280305692144066189700937409154065637013987413456025651949 313531125902986208145837043888342413742159539346120005124097 = (269352459194694732468788716302641658599068856730158194334203, 16449, 142009840652559499141932054417945674305533144458419681448229))]
  rw [powModStep_chain_eq (by decide : powModStep 16 269352459194694732468788716302641658599068856730158194334203 16449 142009840652559499141932054417945674305533144458419681448229 313531125902986208145837043888342413742159539346120005124097 = (249639340647921357620556814730708584570955752947932924790751, 0, 240047330770498477289583016832542237806730085309878722939761))]
  exact pow_mod_zero (by norm_num)

private theorem pow_l199_full : (3 ^ 313531125902986208145837043888342413742159539346120005124096) % 313531125902986208145837043888342413742159539346120005124097 = 1 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 313531125902986208145837043888342413742159539346120005124096 1 313531125902986208145837043888342413742159539346120005124097 = (300362873610269438325631301786938852198097428938783730897037, 4784105314681796388944046690190771694063713674104614336, 1))]
  rw [powModStep_chain_eq (by decide : powModStep 16 300362873610269438325631301786938852198097428938783730897037 4784105314681796388944046690190771694063713674104614336 1 313531125902986208145837043888342413742159539346120005124097 = (213399884385635950333314474520186787480577435468913339748901, 72999653849514715407471415560772273163813990388559, 288358075031622925706543605740030352832212886038578200009101))]
  rw [powModStep_chain_eq (by decide : powModStep 16 213399884385635950333314474520186787480577435468913339748901 72999653849514715407471415560772273163813990388559 288358075031622925706543605740030352832212886038578200009101 313531125902986208145837043888342413742159539346120005124097 = (106238848608322076208940974359117600339318949364917207884091, 1113886319725261160392325066540104265805267187, 34797943299735619443180591446848034087909137015528654542952))]
  rw [powModStep_chain_eq (by decide : powModStep 16 106238848608322076208940974359117600339318949364917207884091 1113886319725261160392325066540104265805267187 34797943299735619443180591446848034087909137015528654542952 313531125902986208145837043888342413742159539346120005124097 = (288792384545041166489153830915830413935569694806328767993162, 16996556392292192999150467934266727688679, 228596922652313272136596341016417361813876842312469318679381))]
  rw [powModStep_chain_eq (by decide : powModStep 16 288792384545041166489153830915830413935569694806328767993162 16996556392292192999150467934266727688679 228596922652313272136596341016417361813876842312469318679381 313531125902986208145837043888342413742159539346120005124097 = (261404721154512426340173147018244347507303324394042105201016, 259346868778872573839576231907146113, 78318059641147467252997083091686611907503316560324025688482))]
  rw [powModStep_chain_eq (by decide : powModStep 16 261404721154512426340173147018244347507303324394042105201016 259346868778872573839576231907146113 78318059641147467252997083091686611907503316560324025688482 313531125902986208145837043888342413742159539346120005124097 = (119262309377022141581150984311350880292232648373741515759187, 3957319164716683560784549437059, 28502087078883805291671341593419577520074379481829196637338))]
  rw [powModStep_chain_eq (by decide : powModStep 16 119262309377022141581150984311350880292232648373741515759187 3957319164716683560784549437059 28502087078883805291671341593419577520074379481829196637338 313531125902986208145837043888342413742159539346120005124097 = (241539578512923036776332192500742204980482407879740932039426, 60383898387400567028572836, 42603293873029298309093889965390598504621071155559036623820))]
  rw [powModStep_chain_eq (by decide : powModStep 16 241539578512923036776332192500742204980482407879740932039426 60383898387400567028572836 42603293873029298309093889965390598504621071155559036623820 313531125902986208145837043888342413742159539346120005124097 = (54906292187809437459274130740000621273521592696670905189998, 921385168264779159981, 95552194424812689436323778884422320052496263449387838485102))]
  rw [powModStep_chain_eq (by decide : powModStep 16 54906292187809437459274130740000621273521592696670905189998 921385168264779159981 95552194424812689436323778884422320052496263449387838485102 313531125902986208145837043888342413742159539346120005124097 = (165449705746674429624195996615320928997652199925604770307657, 14059221927868334, 232376289804174536701450248678205843976760438467662085387491))]
  rw [powModStep_chain_eq (by decide : powModStep 16 165449705746674429624195996615320928997652199925604770307657 14059221927868334 232376289804174536701450248678205843976760438467662085387491 313531125902986208145837043888342413742159539346120005124097 = (28921527337797946836152123381575063758581193834327912222313, 214526701780, 74256288496103608526018219685153618161604255636366740900828))]
  rw [powModStep_chain_eq (by decide : powModStep 16 28921527337797946836152123381575063758581193834327912222313 214526701780 74256288496103608526018219685153618161604255636366740900828 313531125902986208145837043888342413742159539346120005124097 = (269352459194694732468788716302641658599068856730158194334203, 3273417, 62534506656669458517707286036714183812806539072739392528570))]
  rw [powModStep_chain_eq (by decide : powModStep 16 269352459194694732468788716302641658599068856730158194334203 3273417 62534506656669458517707286036714183812806539072739392528570 313531125902986208145837043888342413742159539346120005124097 = (252928703407499522189894451483832743460632958385949025123331, 49, 20988433985711744434573761683415530226865219393722905316618))]
  rw [powModStep_chain_eq (by decide : powModStep 16 252928703407499522189894451483832743460632958385949025123331 49 20988433985711744434573761683415530226865219393722905316618 313531125902986208145837043888342413742159539346120005124097 = (1873136274998856958040512670189650211285603281729294253046, 0, 1))]
  exact pow_mod_zero (by norm_num)

private theorem large_199 : ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * 199) ^ k := by
  have hqm1 : 2 ^ 22 * 199 ^ 23 = 313531125902986208145837043888342413742159539346120005124096 := by norm_num
  have hq_eq : 2 ^ 22 * 199 ^ 23 + 1 = 313531125902986208145837043888342413742159539346120005124097 := by omega
  have hq2 : 1 < 313531125902986208145837043888342413742159539346120005124097 := by norm_num
  have : Fact (1 < 313531125902986208145837043888342413742159539346120005124097) := ⟨hq2⟩
  have hfermat : ((3 : ℕ) : ZMod 313531125902986208145837043888342413742159539346120005124097) ^ (313531125902986208145837043888342413742159539346120005124097 - 1) = 1 := by
    rw [show 313531125902986208145837043888342413742159539346120005124097 - 1 = 313531125902986208145837043888342413742159539346120005124096 by norm_num, zmod_pow_eq_one_iff hq2]
    exact pow_l199_full
  have hqp : Nat.Prime 313531125902986208145837043888342413742159539346120005124097 := by
    refine lucas_primality 313531125902986208145837043888342413742159539346120005124097 ((3 : ℕ) : ZMod 313531125902986208145837043888342413742159539346120005124097) hfermat ?_
    intro p hp hdvd
    rw [show 313531125902986208145837043888342413742159539346120005124097 - 1 = 313531125902986208145837043888342413742159539346120005124096 by norm_num] at hdvd ⊢
    rw [show (313531125902986208145837043888342413742159539346120005124096 : ℕ) = 2 ^ 22 * 199 ^ 23 from hqm1.symm] at hdvd
    rw [ne_eq, zmod_pow_eq_one_iff hq2]
    rcases hp.dvd_mul.mp hdvd with h2 | hn_pow
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      rw [hp2, show 313531125902986208145837043888342413742159539346120005124096 / 2 = 156765562951493104072918521944171206871079769673060002562048 by norm_num, pow_l199_2]; norm_num
    · have hpn : p ∣ 199 := hp.dvd_of_dvd_pow hn_pow
      have hpr0 : Nat.Prime 199 := prime_of_isSmallPrime (by decide : isSmallPrime 199 = true)
      have hpe : p = 199 := (Nat.prime_dvd_prime_iff_eq hp hpr0).mp hpn
      rw [hpe, show 313531125902986208145837043888342413742159539346120005124096 / 199 = 1575533295994905568572045446675087506242007735407638216704 by norm_num, pow_l199_199]; norm_num
  rw [← hq_eq] at hqp
  exact ⟨23, 2 ^ (23 - 22 + 1) * (2 ^ 22 * 199 ^ 23 + 1), by decide, totient_of_prime_form (by decide) (by decide) hqp⟩

private theorem pow_l205_2 : (2 ^ 463003261656684067409191894531250) % 926006523313368134818383789062501 = 926006523313368134818383789062500 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 2 463003261656684067409191894531250 1 926006523313368134818383789062501 = (191346573713461175993713217953704, 7064869104868836477801389992, 809832440677460227218175369327107))]
  rw [powModStep_chain_eq (by decide : powModStep 16 191346573713461175993713217953704 7064869104868836477801389992 809832440677460227218175369327107 926006523313368134818383789062501 = (119342856721113250542520542132401, 107801347425366767544576, 453079231934415330928177832608025))]
  rw [powModStep_chain_eq (by decide : powModStep 16 119342856721113250542520542132401 107801347425366767544576 453079231934415330928177832608025 926006523313368134818383789062501 = (598169204524682194651141508478065, 1644918021016948967, 806052785573050247673602512440524))]
  rw [powModStep_chain_eq (by decide : powModStep 16 598169204524682194651141508478065 1644918021016948967 806052785573050247673602512440524 926006523313368134818383789062501 = (58495021194981493124081965345422, 25099457107802, 438275879636996492076747693988112))]
  rw [powModStep_chain_eq (by decide : powModStep 16 58495021194981493124081965345422 25099457107802 438275879636996492076747693988112 926006523313368134818383789062501 = (208804878333955997751416925661189, 382987321, 46252284067430859242371000604707))]
  rw [powModStep_chain_eq (by decide : powModStep 16 208804878333955997751416925661189 382987321 46252284067430859242371000604707 926006523313368134818383789062501 = (769792719271211436642540318834115, 5843, 827363126109644394985716858690869))]
  rw [powModStep_chain_eq (by decide : powModStep 16 769792719271211436642540318834115 5843 827363126109644394985716858690869 926006523313368134818383789062501 = (921284061175469031905501565383640, 0, 926006523313368134818383789062500))]
  exact pow_mod_zero (by norm_num)

private theorem pow_l205_5 : (2 ^ 185201304662673626963676757812500) % 926006523313368134818383789062501 = 459520737442102893920723170898882 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 2 185201304662673626963676757812500 1 926006523313368134818383789062501 = (191346573713461175993713217953704, 2825947641947534591120555996, 638244502448582992824829229714579))]
  rw [powModStep_chain_eq (by decide : powModStep 16 191346573713461175993713217953704 2825947641947534591120555996 638244502448582992824829229714579 926006523313368134818383789062501 = (119342856721113250542520542132401, 43120538970146707017830, 614503601811927473882907339680438))]
  rw [powModStep_chain_eq (by decide : powModStep 16 119342856721113250542520542132401 43120538970146707017830 614503601811927473882907339680438 926006523313368134818383789062501 = (598169204524682194651141508478065, 657967208406779587, 689758852830690320416078072431283))]
  rw [powModStep_chain_eq (by decide : powModStep 16 598169204524682194651141508478065 657967208406779587 689758852830690320416078072431283 926006523313368134818383789062501 = (58495021194981493124081965345422, 10039782843121, 579114254411996746745344355119149))]
  rw [powModStep_chain_eq (by decide : powModStep 16 58495021194981493124081965345422 10039782843121 579114254411996746745344355119149 926006523313368134818383789062501 = (208804878333955997751416925661189, 153194928, 388193621895877209145799803279038))]
  rw [powModStep_chain_eq (by decide : powModStep 16 208804878333955997751416925661189 153194928 388193621895877209145799803279038 926006523313368134818383789062501 = (769792719271211436642540318834115, 2337, 646008395834707755174802777758551))]
  rw [powModStep_chain_eq (by decide : powModStep 16 769792719271211436642540318834115 2337 646008395834707755174802777758551 926006523313368134818383789062501 = (752217994620262893838794148474214, 0, 459520737442102893920723170898882))]
  exact pow_mod_zero (by norm_num)

private theorem pow_l205_41 : (2 ^ 22585524958862637434594726562500) % 926006523313368134818383789062501 = 246325182444914238370091501982371 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 2 22585524958862637434594726562500 1 926006523313368134818383789062501 = (191346573713461175993713217953704, 344627761213113974526897072, 749202768706722408222928233291824))]
  rw [powModStep_chain_eq (by decide : powModStep 16 191346573713461175993713217953704 344627761213113974526897072 749202768706722408222928233291824 926006523313368134818383789062501 = (119342856721113250542520542132401, 5258602313432525246076, 316091405823176969949108550999429))]
  rw [powModStep_chain_eq (by decide : powModStep 16 119342856721113250542520542132401 5258602313432525246076 316091405823176969949108550999429 926006523313368134818383789062501 = (598169204524682194651141508478065, 80239903464241413, 616509756568875457923125965582377))]
  rw [powModStep_chain_eq (by decide : powModStep 16 598169204524682194651141508478065 80239903464241413 616509756568875457923125965582377 926006523313368134818383789062501 = (58495021194981493124081965345422, 1224363761356, 504830491224769528316028223143305))]
  rw [powModStep_chain_eq (by decide : powModStep 16 58495021194981493124081965345422 1224363761356 504830491224769528316028223143305 926006523313368134818383789062501 = (208804878333955997751416925661189, 18682308, 755583042113777572174450402120319))]
  rw [powModStep_chain_eq (by decide : powModStep 16 208804878333955997751416925661189 18682308 755583042113777572174450402120319 926006523313368134818383789062501 = (769792719271211436642540318834115, 285, 742888118168545372231900292337593))]
  rw [powModStep_chain_eq (by decide : powModStep 16 769792719271211436642540318834115 285 742888118168545372231900292337593 926006523313368134818383789062501 = (294117341287889113728880290139784, 0, 246325182444914238370091501982371))]
  exact pow_mod_zero (by norm_num)

private theorem pow_l205_full : (2 ^ 926006523313368134818383789062500) % 926006523313368134818383789062501 = 1 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 2 926006523313368134818383789062500 1 926006523313368134818383789062501 = (191346573713461175993713217953704, 14129738209737672955602779984, 129826332850499417032222452514298))]
  rw [powModStep_chain_eq (by decide : powModStep 16 191346573713461175993713217953704 14129738209737672955602779984 129826332850499417032222452514298 926006523313368134818383789062501 = (119342856721113250542520542132401, 215602694850733535089153, 261409511235036668722319103740916))]
  rw [powModStep_chain_eq (by decide : powModStep 16 119342856721113250542520542132401 215602694850733535089153 261409511235036668722319103740916 926006523313368134818383789062501 = (598169204524682194651141508478065, 3289836042033897935, 259769471869269294211611860696950))]
  rw [powModStep_chain_eq (by decide : powModStep 16 598169204524682194651141508478065 3289836042033897935 259769471869269294211611860696950 926006523313368134818383789062501 = (58495021194981493124081965345422, 50198914215605, 734956893936497245048104594271858))]
  rw [powModStep_chain_eq (by decide : powModStep 16 58495021194981493124081965345422 50198914215605 734956893936497245048104594271858 926006523313368134818383789062501 = (208804878333955997751416925661189, 765974643, 137006344138981559621916629307594))]
  rw [powModStep_chain_eq (by decide : powModStep 16 208804878333955997751416925661189 765974643 137006344138981559621916629307594 926006523313368134818383789062501 = (769792719271211436642540318834115, 11687, 62814741825429357521917121032405))]
  rw [powModStep_chain_eq (by decide : powModStep 16 769792719271211436642540318834115 11687 62814741825429357521917121032405 926006523313368134818383789062501 = (736939626230412033915395716420980, 0, 1))]
  exact pow_mod_zero (by norm_num)

private theorem large_205 : ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * 205) ^ k := by
  have hqm1 : 2 ^ 2 * 205 ^ 14 = 926006523313368134818383789062500 := by norm_num
  have hq_eq : 2 ^ 2 * 205 ^ 14 + 1 = 926006523313368134818383789062501 := by omega
  have hq2 : 1 < 926006523313368134818383789062501 := by norm_num
  have : Fact (1 < 926006523313368134818383789062501) := ⟨hq2⟩
  have hfermat : ((2 : ℕ) : ZMod 926006523313368134818383789062501) ^ (926006523313368134818383789062501 - 1) = 1 := by
    rw [show 926006523313368134818383789062501 - 1 = 926006523313368134818383789062500 by norm_num, zmod_pow_eq_one_iff hq2]
    exact pow_l205_full
  have hqp : Nat.Prime 926006523313368134818383789062501 := by
    refine lucas_primality 926006523313368134818383789062501 ((2 : ℕ) : ZMod 926006523313368134818383789062501) hfermat ?_
    intro p hp hdvd
    rw [show 926006523313368134818383789062501 - 1 = 926006523313368134818383789062500 by norm_num] at hdvd ⊢
    rw [show (926006523313368134818383789062500 : ℕ) = 2 ^ 2 * 205 ^ 14 from hqm1.symm] at hdvd
    rw [ne_eq, zmod_pow_eq_one_iff hq2]
    rcases hp.dvd_mul.mp hdvd with h2 | hn_pow
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      rw [hp2, show 926006523313368134818383789062500 / 2 = 463003261656684067409191894531250 by norm_num, pow_l205_2]; norm_num
    · have hpn : p ∣ 205 := hp.dvd_of_dvd_pow hn_pow
      rw [show (205 : ℕ) = 5 * 41 by norm_num] at hpn
      rcases hp.dvd_mul.mp hpn with hd_5 | hpn
      · have hpr : Nat.Prime 5 := prime_of_isSmallPrime (by decide : isSmallPrime 5 = true)
        have hpe : p = 5 := (Nat.prime_dvd_prime_iff_eq hp hpr).mp (hd_5)
        rw [hpe, show 926006523313368134818383789062500 / 5 = 185201304662673626963676757812500 by norm_num, pow_l205_5]; norm_num
      ·
        have hpr : Nat.Prime 41 := prime_of_isSmallPrime (by decide : isSmallPrime 41 = true)
        have hpe : p = 41 := (Nat.prime_dvd_prime_iff_eq hp hpr).mp (hpn)
        rw [hpe, show 926006523313368134818383789062500 / 41 = 22585524958862637434594726562500 by norm_num, pow_l205_41]; norm_num
  rw [← hq_eq] at hqp
  exact ⟨14, 2 ^ (14 - 2 + 1) * (2 ^ 2 * 205 ^ 14 + 1), by decide, totient_of_prime_form (by decide) (by decide) hqp⟩

private theorem pow_l259_2 : (3 ^ 291987180007313736632546555784539080777569938100294936894302186897408) % 583974360014627473265093111569078161555139876200589873788604373794817 = 583974360014627473265093111569078161555139876200589873788604373794816 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 291987180007313736632546555784539080777569938100294936894302186897408 1 583974360014627473265093111569078161555139876200589873788604373794817 = (453625867956413322787151800873256175209048586186218121547028125609453, 4455370788685817514534706966927171032372588166813582411106905928, 1))]
  rw [powModStep_chain_eq (by decide : powModStep 16 453625867956413322787151800873256175209048586186218121547028125609453 4455370788685817514534706966927171032372588166813582411106905928 1 583974360014627473265093111569078161555139876200589873788604373794817 = (332076469082857629569246577271500825146253739437133840337992066799977, 67983563059781151039653121443590866582833681744592016771040, 145754639173052743144677073597353671231407051375343944416712072866492))]
  rw [powModStep_chain_eq (by decide : powModStep 16 332076469082857629569246577271500825146253739437133840337992066799977 67983563059781151039653121443590866582833681744592016771040 145754639173052743144677073597353671231407051375343944416712072866492 583974360014627473265093111569078161555139876200589873788604373794817 = (225648318930887563317642454293219568691851333595720904811919402501253, 1037346848446367661127519553277448525739039333260986584, 77323056143513984881622933046162789562189258217312120883844748782676))]
  rw [powModStep_chain_eq (by decide : powModStep 16 225648318930887563317642454293219568691851333595720904811919402501253 1037346848446367661127519553277448525739039333260986584 77323056143513984881622933046162789562189258217312120883844748782676 583974360014627473265093111569078161555139876200589873788604373794817 = (291526024215391732878541231461804280298435462556361106510008570105679, 15828656745092279985466301777304817592453603107620, 246106229826843165493811825306440608236180794317931232743282158248006))]
  rw [powModStep_chain_eq (by decide : powModStep 16 291526024215391732878541231461804280298435462556361106510008570105679 15828656745092279985466301777304817592453603107620 246106229826843165493811825306440608236180794317931232743282158248006 583974360014627473265093111569078161555139876200589873788604373794817 = (189197468218288916741791317311168147943791293625060166243786983860255, 241526134416080932395420864521863061408288621, 406260290605361146534314769488534664224436949971333598250404076291420))]
  rw [powModStep_chain_eq (by decide : powModStep 16 189197468218288916741791317311168147943791293625060166243786983860255 241526134416080932395420864521863061408288621 406260290605361146534314769488534664224436949971333598250404076291420 583974360014627473265093111569078161555139876200589873788604373794817 = (58660408157603563055834277578918144147085625599493182365459777092278, 3685396338136000555350049812650498373539, 282501888799895453486353843762040023432739264574522149942269698857941))]
  rw [powModStep_chain_eq (by decide : powModStep 16 58660408157603563055834277578918144147085625599493182365459777092278 3685396338136000555350049812650498373539 282501888799895453486353843762040023432739264574522149942269698857941 583974360014627473265093111569078161555139876200589873788604373794817 = (291543957468313979996199740701376648560122328552210756694514683845393, 56234685335327156911469265940101598, 99662997470356567925275574602209447843670365851732857311494497297454))]
  rw [powModStep_chain_eq (by decide : powModStep 16 291543957468313979996199740701376648560122328552210756694514683845393 56234685335327156911469265940101598 99662997470356567925275574602209447843670365851732857311494497297454 583974360014627473265093111569078161555139876200589873788604373794817 = (80343154702873060312435172522678245136726945558290526502573602394909, 858073201527819166739948515931, 161116333292785657731821274382997517345601307880471116297693385270997))]
  rw [powModStep_chain_eq (by decide : powModStep 16 80343154702873060312435172522678245136726945558290526502573602394909 858073201527819166739948515931 161116333292785657731821274382997517345601307880471116297693385270997 583974360014627473265093111569078161555139876200589873788604373794817 = (388578128121333711446888218318486478748196773433229502962161873653051, 13093157982297045390929390, 538171347699479162935184350546261877091987389170600434453491799855149))]
  rw [powModStep_chain_eq (by decide : powModStep 16 388578128121333711446888218318486478748196773433229502962161873653051 13093157982297045390929390 538171347699479162935184350546261877091987389170600434453491799855149 583974360014627473265093111569078161555139876200589873788604373794817 = (268801184304162871857074453512823518183670720077316327869290120942066, 199785735813858724837, 378276496706465843146806080155532168884084584650637105949053125767102))]
  rw [powModStep_chain_eq (by decide : powModStep 16 268801184304162871857074453512823518183670720077316327869290120942066 199785735813858724837 378276496706465843146806080155532168884084584650637105949053125767102 583974360014627473265093111569078161555139876200589873788604373794817 = (176103156479315693976934283619297661091188924805447639948828445777119, 3048488400480022, 571633571465341928702129731357123659694613527136440584693129491027677))]
  rw [powModStep_chain_eq (by decide : powModStep 16 176103156479315693976934283619297661091188924805447639948828445777119 3048488400480022 571633571465341928702129731357123659694613527136440584693129491027677 583974360014627473265093111569078161555139876200589873788604373794817 = (580137181513563147834468062401236154585689405466783739434034175000545, 46516241462, 406397206690091374008042081244064253516171493584102244492860001356885))]
  rw [powModStep_chain_eq (by decide : powModStep 16 580137181513563147834468062401236154585689405466783739434034175000545 46516241462 406397206690091374008042081244064253516171493584102244492860001356885 583974360014627473265093111569078161555139876200589873788604373794817 = (256520106013582083580812458117250187975068111797221855185465733369606, 709781, 240470905571492571373150548917824668202587802427175559531970185164058))]
  rw [powModStep_chain_eq (by decide : powModStep 16 256520106013582083580812458117250187975068111797221855185465733369606 709781 240470905571492571373150548917824668202587802427175559531970185164058 583974360014627473265093111569078161555139876200589873788604373794817 = (347493456824028817076817943862824111861286860375661942283384857210791, 10, 466470245210022511991463521664668330932363397548786740740306716113613))]
  rw [powModStep_chain_eq (by decide : powModStep 16 347493456824028817076817943862824111861286860375661942283384857210791 10 466470245210022511991463521664668330932363397548786740740306716113613 583974360014627473265093111569078161555139876200589873788604373794817 = (220126904600979347006492234196903563948106106092194531990821326528200, 0, 583974360014627473265093111569078161555139876200589873788604373794816))]
  exact pow_mod_zero (by norm_num)

private theorem pow_l259_7 : (3 ^ 83424908573518210466441873081296880222162839457227124826943481970688) % 583974360014627473265093111569078161555139876200589873788604373794817 = 488754439842380223465016138612011982815711367809565300913493370415879 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 83424908573518210466441873081296880222162839457227124826943481970688 1 583974360014627473265093111569078161555139876200589873788604373794817 = (453625867956413322787151800873256175209048586186218121547028125609453, 1272963082481662147009916276264906009249310904803880688887687408, 1))]
  rw [powModStep_chain_eq (by decide : powModStep 16 453625867956413322787151800873256175209048586186218121547028125609453 1272963082481662147009916276264906009249310904803880688887687408 1 583974360014627473265093111569078161555139876200589873788604373794817 = (332076469082857629569246577271500825146253739437133840337992066799977, 19423875159937471725615177555311676166523909069883433363154, 5077773436428129521762909985068283306375840227770273283967123895034))]
  rw [powModStep_chain_eq (by decide : powModStep 16 332076469082857629569246577271500825146253739437133840337992066799977 19423875159937471725615177555311676166523909069883433363154 5077773436428129521762909985068283306375840227770273283967123895034 583974360014627473265093111569078161555139876200589873788604373794817 = (225648318930887563317642454293219568691851333595720904811919402501253, 296384813841819331750719872364985293068296952360281881, 345669087416684553325467729853409756591774713329538646094142712858044))]
  rw [powModStep_chain_eq (by decide : powModStep 16 225648318930887563317642454293219568691851333595720904811919402501253 296384813841819331750719872364985293068296952360281881 345669087416684553325467729853409756591774713329538646094142712858044 583974360014627473265093111569078161555139876200589873788604373794817 = (291526024215391732878541231461804280298435462556361106510008570105679, 4522473355740651424418943364944233597843886602177, 95745977589857884959908327907287383310053587733665638000895223299252))]
  rw [powModStep_chain_eq (by decide : powModStep 16 291526024215391732878541231461804280298435462556361106510008570105679 4522473355740651424418943364944233597843886602177 95745977589857884959908327907287383310053587733665638000895223299252 583974360014627473265093111569078161555139876200589873788604373794817 = (189197468218288916741791317311168147943791293625060166243786983860255, 69007466976023123541548818434818017545225320, 160616294934457343156607144054800762240436132632529267293000890149283))]
  rw [powModStep_chain_eq (by decide : powModStep 16 189197468218288916741791317311168147943791293625060166243786983860255 69007466976023123541548818434818017545225320 160616294934457343156607144054800762240436132632529267293000890149283 583974360014627473265093111569078161555139876200589873788604373794817 = (58660408157603563055834277578918144147085625599493182365459777092278, 1052970382324571587242871375042999535297, 468751149235275642616397656030940043867604956995591751690702285490719))]
  rw [powModStep_chain_eq (by decide : powModStep 16 58660408157603563055834277578918144147085625599493182365459777092278 1052970382324571587242871375042999535297 468751149235275642616397656030940043867604956995591751690702285490719 583974360014627473265093111569078161555139876200589873788604373794817 = (291543957468313979996199740701376648560122328552210756694514683845393, 16067052952950616260419790268600456, 164316418517433149602423054434567822750480518268368263613951889930497))]
  rw [powModStep_chain_eq (by decide : powModStep 16 291543957468313979996199740701376648560122328552210756694514683845393 16067052952950616260419790268600456 164316418517433149602423054434567822750480518268368263613951889930497 583974360014627473265093111569078161555139876200589873788604373794817 = (80343154702873060312435172522678245136726945558290526502573602394909, 245163771865091190497128147409, 426582348068918162254590629815208042440937846645379683224456155896189))]
  rw [powModStep_chain_eq (by decide : powModStep 16 80343154702873060312435172522678245136726945558290526502573602394909 245163771865091190497128147409 426582348068918162254590629815208042440937846645379683224456155896189 583974360014627473265093111569078161555139876200589873788604373794817 = (388578128121333711446888218318486478748196773433229502962161873653051, 3740902280656298683122682, 203735085462817718327382021621017373586924938780003527121707944963629))]
  rw [powModStep_chain_eq (by decide : powModStep 16 388578128121333711446888218318486478748196773433229502962161873653051 3740902280656298683122682 203735085462817718327382021621017373586924938780003527121707944963629 583974360014627473265093111569078161555139876200589873788604373794817 = (268801184304162871857074453512823518183670720077316327869290120942066, 57081638803959635667, 182149321555268605961706584631083544455468096217235565407858988420298))]
  rw [powModStep_chain_eq (by decide : powModStep 16 268801184304162871857074453512823518183670720077316327869290120942066 57081638803959635667 182149321555268605961706584631083544455468096217235565407858988420298 583974360014627473265093111569078161555139876200589873788604373794817 = (176103156479315693976934283619297661091188924805447639948828445777119, 870996685851434, 42516526402737352327953997498657108462585464707736574742348113045113))]
  rw [powModStep_chain_eq (by decide : powModStep 16 176103156479315693976934283619297661091188924805447639948828445777119 870996685851434 42516526402737352327953997498657108462585464707736574742348113045113 583974360014627473265093111569078161555139876200589873788604373794817 = (580137181513563147834468062401236154585689405466783739434034175000545, 13290354703, 104776782356773957367917856371575427401084310120149081804255585082061))]
  rw [powModStep_chain_eq (by decide : powModStep 16 580137181513563147834468062401236154585689405466783739434034175000545 13290354703 104776782356773957367917856371575427401084310120149081804255585082061 583974360014627473265093111569078161555139876200589873788604373794817 = (256520106013582083580812458117250187975068111797221855185465733369606, 202794, 515146257338509178678020173500816995485632303939031682191848428201270))]
  rw [powModStep_chain_eq (by decide : powModStep 16 256520106013582083580812458117250187975068111797221855185465733369606 202794 515146257338509178678020173500816995485632303939031682191848428201270 583974360014627473265093111569078161555139876200589873788604373794817 = (347493456824028817076817943862824111861286860375661942283384857210791, 3, 296494112878756218239267387013842319902289155171658596937070457889432))]
  rw [powModStep_chain_eq (by decide : powModStep 16 347493456824028817076817943862824111861286860375661942283384857210791 3 296494112878756218239267387013842319902289155171658596937070457889432 583974360014627473265093111569078161555139876200589873788604373794817 = (454984690512118152563207224167372876607378157703969247769586218774356, 0, 488754439842380223465016138612011982815711367809565300913493370415879))]
  exact pow_mod_zero (by norm_num)

private theorem pow_l259_37 : (3 ^ 15783090811206147926083597609975085447436212870286212805097415507968) % 583974360014627473265093111569078161555139876200589873788604373794817 = 271024826646198583896230247650647480687319565385195233136293204294363 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 15783090811206147926083597609975085447436212870286212805097415507968 1 583974360014627473265093111569078161555139876200589873788604373794817 = (453625867956413322787151800873256175209048586186218121547028125609453, 240830853442476622407281457671738974722842603611544995194967888, 1))]
  rw [powModStep_chain_eq (by decide : powModStep 16 453625867956413322787151800873256175209048586186218121547028125609453 240830853442476622407281457671738974722842603611544995194967888 1 583974360014627473265093111569078161555139876200589873788604373794817 = (332076469082857629569246577271500825146253739437133840337992066799977, 3674787192420602758900168726680587382855874688896865771407, 321079626696746684703112280163705548020964936822779993594958768348384))]
  rw [powModStep_chain_eq (by decide : powModStep 16 332076469082857629569246577271500825146253739437133840337992066799977 3674787192420602758900168726680587382855874688896865771407 321079626696746684703112280163705548020964936822779993594958768348384 583974360014627473265093111569078161555139876200589873788604373794817 = (225648318930887563317642454293219568691851333595720904811919402501253, 56072802618722576277163219096078298688596720716810085, 21564845132105542035599460216498452923922094985703054027804632869091))]
  rw [powModStep_chain_eq (by decide : powModStep 16 225648318930887563317642454293219568691851333595720904811919402501253 56072802618722576277163219096078298688596720716810085 21564845132105542035599460216498452923922094985703054027804632869091 583974360014627473265093111569078161555139876200589873788604373794817 = (291526024215391732878541231461804280298435462556361106510008570105679, 855603067302285404619800096070530680673167735547, 39314028514420771147445921355772952824063032618718055329712829209346))]
  rw [powModStep_chain_eq (by decide : powModStep 16 291526024215391732878541231461804280298435462556361106510008570105679 855603067302285404619800096070530680673167735547 39314028514420771147445921355772952824063032618718055329712829209346 583974360014627473265093111569078161555139876200589873788604373794817 = (189197468218288916741791317311168147943791293625060166243786983860255, 13055466725193563913265992676857462778826411, 411351588849854744121134400719783611847088392812818962220943601527929))]
  rw [powModStep_chain_eq (by decide : powModStep 16 189197468218288916741791317311168147943791293625060166243786983860255 13055466725193563913265992676857462778826411 411351588849854744121134400719783611847088392812818962220943601527929 583974360014627473265093111569078161555139876200589873788604373794817 = (58660408157603563055834277578918144147085625599493182365459777092278, 199210612872216246235137827710837749921, 11416861847413527463952007054166411667738262031459945059872863117831))]
  rw [powModStep_chain_eq (by decide : powModStep 16 58660408157603563055834277578918144147085625599493182365459777092278 199210612872216246235137827710837749921 11416861847413527463952007054166411667738262031459945059872863117831 583974360014627473265093111569078161555139876200589873788604373794817 = (291543957468313979996199740701376648560122328552210756694514683845393, 3039712720828494968187527888654140, 252844641560926507954243724043392374658093736727481367581138405448647))]
  rw [powModStep_chain_eq (by decide : powModStep 16 291543957468313979996199740701376648560122328552210756694514683845393 3039712720828494968187527888654140 252844641560926507954243724043392374658093736727481367581138405448647 583974360014627473265093111569078161555139876200589873788604373794817 = (80343154702873060312435172522678245136726945558290526502573602394909, 46382335217719954958916135996, 435027938017305509947308491871274509317000942997401740899718760021809))]
  rw [powModStep_chain_eq (by decide : powModStep 16 80343154702873060312435172522678245136726945558290526502573602394909 46382335217719954958916135996 435027938017305509947308491871274509317000942997401740899718760021809 583974360014627473265093111569078161555139876200589873788604373794817 = (388578128121333711446888218318486478748196773433229502962161873653051, 707738269313353804915102, 375869404725845379348663850887269771722062419505749309027785905868132))]
  rw [powModStep_chain_eq (by decide : powModStep 16 388578128121333711446888218318486478748196773433229502962161873653051 707738269313353804915102 375869404725845379348663850887269771722062419505749309027785905868132 583974360014627473265093111569078161555139876200589873788604373794817 = (268801184304162871857074453512823518183670720077316327869290120942066, 10799228962911282423, 8035059535728229269036986104543690639581331134882807247947615964228))]
  rw [powModStep_chain_eq (by decide : powModStep 16 268801184304162871857074453512823518183670720077316327869290120942066 10799228962911282423 8035059535728229269036986104543690639581331134882807247947615964228 583974360014627473265093111569078161555139876200589873788604373794817 = (176103156479315693976934283619297661091188924805447639948828445777119, 164783156782703, 6984035655108376921112848281858034107042009106505421393110615890605))]
  rw [powModStep_chain_eq (by decide : powModStep 16 176103156479315693976934283619297661091188924805447639948828445777119 164783156782703 6984035655108376921112848281858034107042009106505421393110615890605 583974360014627473265093111569078161555139876200589873788604373794817 = (580137181513563147834468062401236154585689405466783739434034175000545, 2514391430, 129190259202882138018995534338464887518603851979700383615455460029353))]
  rw [powModStep_chain_eq (by decide : powModStep 16 580137181513563147834468062401236154585689405466783739434034175000545 2514391430 129190259202882138018995534338464887518603851979700383615455460029353 583974360014627473265093111569078161555139876200589873788604373794817 = (256520106013582083580812458117250187975068111797221855185465733369606, 38366, 128612947356385260645309536892541031968375065787687402054827989428677))]
  rw [powModStep_chain_eq (by decide : powModStep 16 256520106013582083580812458117250187975068111797221855185465733369606 38366 128612947356385260645309536892541031968375065787687402054827989428677 583974360014627473265093111569078161555139876200589873788604373794817 = (347493456824028817076817943862824111861286860375661942283384857210791, 0, 271024826646198583896230247650647480687319565385195233136293204294363))]
  exact pow_mod_zero (by norm_num)

private theorem pow_l259_full : (3 ^ 583974360014627473265093111569078161555139876200589873788604373794816) % 583974360014627473265093111569078161555139876200589873788604373794817 = 1 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 583974360014627473265093111569078161555139876200589873788604373794816 1 583974360014627473265093111569078161555139876200589873788604373794817 = (453625867956413322787151800873256175209048586186218121547028125609453, 8910741577371635029069413933854342064745176333627164822213811856, 1))]
  rw [powModStep_chain_eq (by decide : powModStep 16 453625867956413322787151800873256175209048586186218121547028125609453 8910741577371635029069413933854342064745176333627164822213811856 1 583974360014627473265093111569078161555139876200589873788604373794817 = (332076469082857629569246577271500825146253739437133840337992066799977, 135967126119562302079306242887181733165667363489184033542080, 378795098047429796357168518225547646435919492769929787658639320132986))]
  rw [powModStep_chain_eq (by decide : powModStep 16 332076469082857629569246577271500825146253739437133840337992066799977 135967126119562302079306242887181733165667363489184033542080 378795098047429796357168518225547646435919492769929787658639320132986 583974360014627473265093111569078161555139876200589873788604373794817 = (225648318930887563317642454293219568691851333595720904811919402501253, 2074693696892735322255039106554897051478078666521973168, 75847991795710827652853789378641463127228553876862303809061058303110))]
  rw [powModStep_chain_eq (by decide : powModStep 16 225648318930887563317642454293219568691851333595720904811919402501253 2074693696892735322255039106554897051478078666521973168 75847991795710827652853789378641463127228553876862303809061058303110 583974360014627473265093111569078161555139876200589873788604373794817 = (291526024215391732878541231461804280298435462556361106510008570105679, 31657313490184559970932603554609635184907206215240, 116660452880665764644452322821047928386127279434183497588170663011766))]
  rw [powModStep_chain_eq (by decide : powModStep 16 291526024215391732878541231461804280298435462556361106510008570105679 31657313490184559970932603554609635184907206215240 116660452880665764644452322821047928386127279434183497588170663011766 583974360014627473265093111569078161555139876200589873788604373794817 = (189197468218288916741791317311168147943791293625060166243786983860255, 483052268832161864790841729043726122816577243, 6138147153210073941356722295603548418453869789447447089725231233722))]
  rw [powModStep_chain_eq (by decide : powModStep 16 189197468218288916741791317311168147943791293625060166243786983860255 483052268832161864790841729043726122816577243 6138147153210073941356722295603548418453869789447447089725231233722 583974360014627473265093111569078161555139876200589873788604373794817 = (58660408157603563055834277578918144147085625599493182365459777092278, 7370792676272001110700099625300996747079, 465098146745326674235371131363753960063397127151592695618453572228478))]
  rw [powModStep_chain_eq (by decide : powModStep 16 58660408157603563055834277578918144147085625599493182365459777092278 7370792676272001110700099625300996747079 465098146745326674235371131363753960063397127151592695618453572228478 583974360014627473265093111569078161555139876200589873788604373794817 = (291543957468313979996199740701376648560122328552210756694514683845393, 112469370670654313822938531880203197, 118487489935420342589944040358041839782504368319209781216470584412627))]
  rw [powModStep_chain_eq (by decide : powModStep 16 291543957468313979996199740701376648560122328552210756694514683845393 112469370670654313822938531880203197 118487489935420342589944040358041839782504368319209781216470584412627 583974360014627473265093111569078161555139876200589873788604373794817 = (80343154702873060312435172522678245136726945558290526502573602394909, 1716146403055638333479897031863, 203567862861113071104338066309697293850350185479000971603124995551666))]
  rw [powModStep_chain_eq (by decide : powModStep 16 80343154702873060312435172522678245136726945558290526502573602394909 1716146403055638333479897031863 203567862861113071104338066309697293850350185479000971603124995551666 583974360014627473265093111569078161555139876200589873788604373794817 = (388578128121333711446888218318486478748196773433229502962161873653051, 26186315964594090781858780, 352366114081155607131580108928191981108095139256604413609034102906834))]
  rw [powModStep_chain_eq (by decide : powModStep 16 388578128121333711446888218318486478748196773433229502962161873653051 26186315964594090781858780 352366114081155607131580108928191981108095139256604413609034102906834 583974360014627473265093111569078161555139876200589873788604373794817 = (268801184304162871857074453512823518183670720077316327869290120942066, 399571471627717449674, 103412698719625376375237093711283276448722617519089091486904328432398))]
  rw [powModStep_chain_eq (by decide : powModStep 16 268801184304162871857074453512823518183670720077316327869290120942066 399571471627717449674 103412698719625376375237093711283276448722617519089091486904328432398 583974360014627473265093111569078161555139876200589873788604373794817 = (176103156479315693976934283619297661091188924805447639948828445777119, 6096976800960044, 83425773921247551664324209933267080191653370752571075310902123218683))]
  rw [powModStep_chain_eq (by decide : powModStep 16 176103156479315693976934283619297661091188924805447639948828445777119 6096976800960044 83425773921247551664324209933267080191653370752571075310902123218683 583974360014627473265093111569078161555139876200589873788604373794817 = (580137181513563147834468062401236154585689405466783739434034175000545, 93032482924, 51988264751726611425699100497712423868189435045409949759101428898743))]
  rw [powModStep_chain_eq (by decide : powModStep 16 580137181513563147834468062401236154585689405466783739434034175000545 93032482924 51988264751726611425699100497712423868189435045409949759101428898743 583974360014627473265093111569078161555139876200589873788604373794817 = (256520106013582083580812458117250187975068111797221855185465733369606, 1419563, 124863744231289272622923941373451669361657204654421476624370482566626))]
  rw [powModStep_chain_eq (by decide : powModStep 16 256520106013582083580812458117250187975068111797221855185465733369606 1419563 124863744231289272622923941373451669361657204654421476624370482566626 583974360014627473265093111569078161555139876200589873788604373794817 = (347493456824028817076817943862824111861286860375661942283384857210791, 21, 259430775036628150587694959613308732842573472845770828048369032369027))]
  rw [powModStep_chain_eq (by decide : powModStep 16 347493456824028817076817943862824111861286860375661942283384857210791 21 259430775036628150587694959613308732842573472845770828048369032369027 583974360014627473265093111569078161555139876200589873788604373794817 = (182355059257804043641287283154598802692732496058043415767215009917730, 0, 1))]
  exact pow_mod_zero (by norm_num)

private theorem large_259 : ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * 259) ^ k := by
  have hqm1 : 2 ^ 20 * 259 ^ 26 = 583974360014627473265093111569078161555139876200589873788604373794816 := by norm_num
  have hq_eq : 2 ^ 20 * 259 ^ 26 + 1 = 583974360014627473265093111569078161555139876200589873788604373794817 := by omega
  have hq2 : 1 < 583974360014627473265093111569078161555139876200589873788604373794817 := by norm_num
  have : Fact (1 < 583974360014627473265093111569078161555139876200589873788604373794817) := ⟨hq2⟩
  have hfermat : ((3 : ℕ) : ZMod 583974360014627473265093111569078161555139876200589873788604373794817) ^ (583974360014627473265093111569078161555139876200589873788604373794817 - 1) = 1 := by
    rw [show 583974360014627473265093111569078161555139876200589873788604373794817 - 1 = 583974360014627473265093111569078161555139876200589873788604373794816 by norm_num, zmod_pow_eq_one_iff hq2]
    exact pow_l259_full
  have hqp : Nat.Prime 583974360014627473265093111569078161555139876200589873788604373794817 := by
    refine lucas_primality 583974360014627473265093111569078161555139876200589873788604373794817 ((3 : ℕ) : ZMod 583974360014627473265093111569078161555139876200589873788604373794817) hfermat ?_
    intro p hp hdvd
    rw [show 583974360014627473265093111569078161555139876200589873788604373794817 - 1 = 583974360014627473265093111569078161555139876200589873788604373794816 by norm_num] at hdvd ⊢
    rw [show (583974360014627473265093111569078161555139876200589873788604373794816 : ℕ) = 2 ^ 20 * 259 ^ 26 from hqm1.symm] at hdvd
    rw [ne_eq, zmod_pow_eq_one_iff hq2]
    rcases hp.dvd_mul.mp hdvd with h2 | hn_pow
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      rw [hp2, show 583974360014627473265093111569078161555139876200589873788604373794816 / 2 = 291987180007313736632546555784539080777569938100294936894302186897408 by norm_num, pow_l259_2]; norm_num
    · have hpn : p ∣ 259 := hp.dvd_of_dvd_pow hn_pow
      rw [show (259 : ℕ) = 7 * 37 by norm_num] at hpn
      rcases hp.dvd_mul.mp hpn with hd_7 | hpn
      · have hpr : Nat.Prime 7 := prime_of_isSmallPrime (by decide : isSmallPrime 7 = true)
        have hpe : p = 7 := (Nat.prime_dvd_prime_iff_eq hp hpr).mp (hd_7)
        rw [hpe, show 583974360014627473265093111569078161555139876200589873788604373794816 / 7 = 83424908573518210466441873081296880222162839457227124826943481970688 by norm_num, pow_l259_7]; norm_num
      ·
        have hpr : Nat.Prime 37 := prime_of_isSmallPrime (by decide : isSmallPrime 37 = true)
        have hpe : p = 37 := (Nat.prime_dvd_prime_iff_eq hp hpr).mp (hpn)
        rw [hpe, show 583974360014627473265093111569078161555139876200589873788604373794816 / 37 = 15783090811206147926083597609975085447436212870286212805097415507968 by norm_num, pow_l259_37]; norm_num
  rw [← hq_eq] at hqp
  exact ⟨26, 2 ^ (26 - 20 + 1) * (2 ^ 20 * 259 ^ 26 + 1), by decide, totient_of_prime_form (by decide) (by decide) hqp⟩

private theorem pow_l301_2 : (3 ^ 1930667133829491420971578029925690176128) % 3861334267658982841943156059851380352257 = 3861334267658982841943156059851380352256 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 1930667133829491420971578029925690176128 1 3861334267658982841943156059851380352257 = (3626396247934227277745762878513438718284, 29459642545005667434258697966395418, 3216398763138264070772772365126480510789))]
  rw [powModStep_chain_eq (by decide : powModStep 16 3626396247934227277745762878513438718284 29459642545005667434258697966395418 3216398763138264070772772365126480510789 3861334267658982841943156059851380352257 = (2329172002758100391622112542387884345817, 449518471450892142246379058325, 1294927244480872921704475147126785344476))]
  rw [powModStep_chain_eq (by decide : powModStep 16 2329172002758100391622112542387884345817 449518471450892142246379058325 1294927244480872921704475147126785344476 3861334267658982841943156059851380352257 = (664177779149996154094977025581716901808, 6859107535566591525976242, 2225129313046856039098759229779140379141))]
  rw [powModStep_chain_eq (by decide : powModStep 16 664177779149996154094977025581716901808 6859107535566591525976242 2225129313046856039098759229779140379141 3861334267658982841943156059851380352257 = (2221699136671466357776442901913829729809, 104661675042214836516, 576034763602259371192951043623617063477))]
  rw [powModStep_chain_eq (by decide : powModStep 16 2221699136671466357776442901913829729809 104661675042214836516 576034763602259371192951043623617063477 3861334267658982841943156059851380352257 = (871750874268274255247538813516931453710, 1597010422397076, 2720332189891961949534210352705877767064))]
  rw [powModStep_chain_eq (by decide : powModStep 16 871750874268274255247538813516931453710 1597010422397076 2720332189891961949534210352705877767064 3861334267658982841943156059851380352257 = (364774647948852200367861481159550220623, 24368445165, 2834221996051297492279531224849798034119))]
  rw [powModStep_chain_eq (by decide : powModStep 16 364774647948852200367861481159550220623 24368445165 2834221996051297492279531224849798034119 3861334267658982841943156059851380352257 = (2187885614880406377642345102448985074730, 371832, 137460964316749169627841677867196460797))]
  rw [powModStep_chain_eq (by decide : powModStep 16 2187885614880406377642345102448985074730 371832 137460964316749169627841677867196460797 3861334267658982841943156059851380352257 = (1085586519274868202154374740987263863769, 5, 2162375151139369074516048951673545377228))]
  rw [powModStep_chain_eq (by decide : powModStep 16 1085586519274868202154374740987263863769 5 2162375151139369074516048951673545377228 3861334267658982841943156059851380352257 = (3401241215417647062158102893128674000205, 0, 3861334267658982841943156059851380352256))]
  exact pow_mod_zero (by norm_num)

private theorem pow_l301_7 : (3 ^ 551619181094140405991879437121625764608) % 3861334267658982841943156059851380352257 = 259218260069240497441391965849447134479 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 551619181094140405991879437121625764608 1 3861334267658982841943156059851380352257 = (3626396247934227277745762878513438718284, 8417040727144476409788199418970119, 408415175647984920119741043438928721632))]
  rw [powModStep_chain_eq (by decide : powModStep 16 3626396247934227277745762878513438718284 8417040727144476409788199418970119 408415175647984920119741043438928721632 3861334267658982841943156059851380352257 = (2329172002758100391622112542387884345817, 128433848985969183498965445235, 776328676592945747264956929796600877377))]
  rw [powModStep_chain_eq (by decide : powModStep 16 2329172002758100391622112542387884345817 128433848985969183498965445235 776328676592945747264956929796600877377 3861334267658982841943156059851380352257 = (664177779149996154094977025581716901808, 1959745010161883293136069, 824437627776701221405938650206652183071))]
  rw [powModStep_chain_eq (by decide : powModStep 16 664177779149996154094977025581716901808 1959745010161883293136069 824437627776701221405938650206652183071 3861334267658982841943156059851380352257 = (2221699136671466357776442901913829729809, 29903335726347096147, 158843868699721269349014131685571065513))]
  rw [powModStep_chain_eq (by decide : powModStep 16 2221699136671466357776442901913829729809 29903335726347096147 158843868699721269349014131685571065513 3861334267658982841943156059851380352257 = (871750874268274255247538813516931453710, 456288692113450, 2462215454203734213989010721047434378125))]
  rw [powModStep_chain_eq (by decide : powModStep 16 871750874268274255247538813516931453710 456288692113450 2462215454203734213989010721047434378125 3861334267658982841943156059851380352257 = (364774647948852200367861481159550220623, 6962412904, 3011892536402537346196375870684746532402))]
  rw [powModStep_chain_eq (by decide : powModStep 16 364774647948852200367861481159550220623 6962412904 3011892536402537346196375870684746532402 3861334267658982841943156059851380352257 = (2187885614880406377642345102448985074730, 106237, 875107658586938187445872554255262061066))]
  rw [powModStep_chain_eq (by decide : powModStep 16 2187885614880406377642345102448985074730 106237 875107658586938187445872554255262061066 3861334267658982841943156059851380352257 = (1085586519274868202154374740987263863769, 1, 1950171091215285563315319533240118505654))]
  rw [powModStep_chain_eq (by decide : powModStep 16 1085586519274868202154374740987263863769 1 1950171091215285563315319533240118505654 3861334267658982841943156059851380352257 = (2258577047663074767513100751504895708323, 0, 259218260069240497441391965849447134479))]
  exact pow_mod_zero (by norm_num)

private theorem pow_l301_43 : (3 ^ 89798471340906577719608280461660008192) % 3861334267658982841943156059851380352257 = 27446598996368206350669277060509846081 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 89798471340906577719608280461660008192 1 3861334267658982841943156059851380352257 = (3626396247934227277745762878513438718284, 1370215932325844996942265021692810, 3073235841996740560684510960129694497068))]
  rw [powModStep_chain_eq (by decide : powModStep 16 3626396247934227277745762878513438718284 1370215932325844996942265021692810 3073235841996740560684510960129694497068 3861334267658982841943156059851380352257 = (2329172002758100391622112542387884345817, 20907835881436843825412979456, 1644991335457253899870300617882450521616))]
  rw [powModStep_chain_eq (by decide : powModStep 16 2329172002758100391622112542387884345817 20907835881436843825412979456 1644991335457253899870300617882450521616 3861334267658982841943156059851380352257 = (664177779149996154094977025581716901808, 319028257468213559347732, 1179670487910652213331999297984440062772))]
  rw [powModStep_chain_eq (by decide : powModStep 16 664177779149996154094977025581716901808 319028257468213559347732 1179670487910652213331999297984440062772 3861334267658982841943156059851380352257 = (2221699136671466357776442901913829729809, 4867984885684411000, 2294964690492479649635651740436928473867))]
  rw [powModStep_chain_eq (by decide : powModStep 16 2221699136671466357776442901913829729809 4867984885684411000 2294964690492479649635651740436928473867 3861334267658982841943156059851380352257 = (871750874268274255247538813516931453710, 74279554530096, 2839852001963405988179692920267510304900))]
  rw [powModStep_chain_eq (by decide : powModStep 16 871750874268274255247538813516931453710 74279554530096 2839852001963405988179692920267510304900 3861334267658982841943156059851380352257 = (364774647948852200367861481159550220623, 1133416054, 3595473738819963478562214268399921168759))]
  rw [powModStep_chain_eq (by decide : powModStep 16 364774647948852200367861481159550220623 1133416054 3595473738819963478562214268399921168759 3861334267658982841943156059851380352257 = (2187885614880406377642345102448985074730, 17294, 291023664345703814253251008107940054000))]
  rw [powModStep_chain_eq (by decide : powModStep 16 2187885614880406377642345102448985074730 17294 291023664345703814253251008107940054000 3861334267658982841943156059851380352257 = (20334911399193817282252406334507991614, 0, 27446598996368206350669277060509846081))]
  exact pow_mod_zero (by norm_num)

private theorem pow_l301_full : (3 ^ 3861334267658982841943156059851380352256) % 3861334267658982841943156059851380352257 = 1 := by
  rw [pow_mod_init]
  rw [powModStep_chain_eq (by decide : powModStep 16 3 3861334267658982841943156059851380352256 1 3861334267658982841943156059851380352257 = (3626396247934227277745762878513438718284, 58919285090011334868517395932790837, 286819860953936013707236608715242079930))]
  rw [powModStep_chain_eq (by decide : powModStep 16 3626396247934227277745762878513438718284 58919285090011334868517395932790837 286819860953936013707236608715242079930 3861334267658982841943156059851380352257 = (2329172002758100391622112542387884345817, 899036942901784284492758116650, 1873462611467450743093657768256615107287))]
  rw [powModStep_chain_eq (by decide : powModStep 16 2329172002758100391622112542387884345817 899036942901784284492758116650 1873462611467450743093657768256615107287 3861334267658982841943156059851380352257 = (664177779149996154094977025581716901808, 13718215071133183051952485, 444393095147197392420394109494425624048))]
  rw [powModStep_chain_eq (by decide : powModStep 16 664177779149996154094977025581716901808 13718215071133183051952485 444393095147197392420394109494425624048 3861334267658982841943156059851380352257 = (2221699136671466357776442901913829729809, 209323350084429673033, 1272903582368095713979231916853611695946))]
  rw [powModStep_chain_eq (by decide : powModStep 16 2221699136671466357776442901913829729809 209323350084429673033 1272903582368095713979231916853611695946 3861334267658982841943156059851380352257 = (871750874268274255247538813516931453710, 3194020844794153, 1486755826952949313669217993689124288627))]
  rw [powModStep_chain_eq (by decide : powModStep 16 871750874268274255247538813516931453710 3194020844794153 1486755826952949313669217993689124288627 3861334267658982841943156059851380352257 = (364774647948852200367861481159550220623, 48736890331, 1055031147316165154123887390264904181206))]
  rw [powModStep_chain_eq (by decide : powModStep 16 364774647948852200367861481159550220623 48736890331 1055031147316165154123887390264904181206 3861334267658982841943156059851380352257 = (2187885614880406377642345102448985074730, 743665, 159652579328573088260781917164547324055))]
  rw [powModStep_chain_eq (by decide : powModStep 16 2187885614880406377642345102448985074730 743665 159652579328573088260781917164547324055 3861334267658982841943156059851380352257 = (1085586519274868202154374740987263863769, 11, 2620431533159786640229437327807622413881))]
  rw [powModStep_chain_eq (by decide : powModStep 16 1085586519274868202154374740987263863769 11 2620431533159786640229437327807622413881 3861334267658982841943156059851380352257 = (2904650246287714200714150787533659378771, 0, 1))]
  exact pow_mod_zero (by norm_num)

private theorem large_301 : ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * 301) ^ k := by
  have hqm1 : 2 ^ 8 * 301 ^ 15 = 3861334267658982841943156059851380352256 := by norm_num
  have hq_eq : 2 ^ 8 * 301 ^ 15 + 1 = 3861334267658982841943156059851380352257 := by omega
  have hq2 : 1 < 3861334267658982841943156059851380352257 := by norm_num
  have : Fact (1 < 3861334267658982841943156059851380352257) := ⟨hq2⟩
  have hfermat : ((3 : ℕ) : ZMod 3861334267658982841943156059851380352257) ^ (3861334267658982841943156059851380352257 - 1) = 1 := by
    rw [show 3861334267658982841943156059851380352257 - 1 = 3861334267658982841943156059851380352256 by norm_num, zmod_pow_eq_one_iff hq2]
    exact pow_l301_full
  have hqp : Nat.Prime 3861334267658982841943156059851380352257 := by
    refine lucas_primality 3861334267658982841943156059851380352257 ((3 : ℕ) : ZMod 3861334267658982841943156059851380352257) hfermat ?_
    intro p hp hdvd
    rw [show 3861334267658982841943156059851380352257 - 1 = 3861334267658982841943156059851380352256 by norm_num] at hdvd ⊢
    rw [show (3861334267658982841943156059851380352256 : ℕ) = 2 ^ 8 * 301 ^ 15 from hqm1.symm] at hdvd
    rw [ne_eq, zmod_pow_eq_one_iff hq2]
    rcases hp.dvd_mul.mp hdvd with h2 | hn_pow
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      rw [hp2, show 3861334267658982841943156059851380352256 / 2 = 1930667133829491420971578029925690176128 by norm_num, pow_l301_2]; norm_num
    · have hpn : p ∣ 301 := hp.dvd_of_dvd_pow hn_pow
      rw [show (301 : ℕ) = 7 * 43 by norm_num] at hpn
      rcases hp.dvd_mul.mp hpn with hd_7 | hpn
      · have hpr : Nat.Prime 7 := prime_of_isSmallPrime (by decide : isSmallPrime 7 = true)
        have hpe : p = 7 := (Nat.prime_dvd_prime_iff_eq hp hpr).mp (hd_7)
        rw [hpe, show 3861334267658982841943156059851380352256 / 7 = 551619181094140405991879437121625764608 by norm_num, pow_l301_7]; norm_num
      ·
        have hpr : Nat.Prime 43 := prime_of_isSmallPrime (by decide : isSmallPrime 43 = true)
        have hpe : p = 43 := (Nat.prime_dvd_prime_iff_eq hp hpr).mp (hpn)
        rw [hpe, show 3861334267658982841943156059851380352256 / 43 = 89798471340906577719608280461660008192 by norm_num, pow_l301_43]; norm_num
  rw [← hq_eq] at hqp
  exact ⟨15, 2 ^ (15 - 8 + 1) * (2 ^ 8 * 301 ^ 15 + 1), by decide, totient_of_prime_form (by decide) (by decide) hqp⟩

end OeisA280801R1H1R1H1

theorem OMA.solution : OMA.R_oeis_a280801_R1_H1_R1.H1 := by
  intro n hlo hhi hodd
  by_cases h17 : n = 17
  · subst h17; exact OeisA280801R1H1R1H1.fermat_17
  by_cases h101 : n = 101
  · subst h101; exact OeisA280801R1H1R1H1.large_101
  by_cases h199 : n = 199
  · subst h199; exact OeisA280801R1H1R1H1.large_199
  by_cases h205 : n = 205
  · subst h205; exact OeisA280801R1H1R1H1.large_205
  by_cases h257 : n = 257
  · subst h257; exact OeisA280801R1H1R1H1.fermat_257
  by_cases h259 : n = 259
  · subst h259; exact OeisA280801R1H1R1H1.large_259
  by_cases h301 : n = 301
  · subst h301; exact OeisA280801R1H1R1H1.large_301
  rcases OeisA280801R1H1R1H1.mem_of_checkCoverFrom 3 305 OeisA280801R1H1R1H1.rows
      OeisA280801R1H1R1H1.cover_ok (by decide) n hlo (by omega) hodd h17 h101 h199 h205 h257 h259 h301 with ⟨r, hm, hrn⟩
  have hok : OeisA280801R1H1R1H1.checkRow r = true :=
    List.all_eq_true.mp OeisA280801R1H1R1H1.rows_all_ok r hm
  rw [← hrn]
  exact OeisA280801R1H1R1H1.witness_of_checkRow hok
