import OMAReductions.R_oeis_a387947_R1_H2_R1_H2_R1

/-
Proof of oeis-a387947.R1.H2.R1.H2.R1.H1.

Every `n ∈ (100, 400]` admits primes `s < r ≤ n` and factors `a * b = n` with
`a ∣ r - s` and `b ∣ r + s - 2`. Certified by trial-division primality up to `19`
(`400 < 23^2 = 529`) and six 50-element witness blocks checked by kernel `rfl`.

Credit: @seionwon
-/

namespace OeisA387947Proof

def smallPrimes20 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

def checkSmall22 (q : ℕ) : Bool :=
  Nat.blt q 2 ||
  smallPrimes20.any (fun p => Nat.beq p q) ||
  ([2, 3] : List ℕ).any (fun d => Nat.blt d q && Nat.beq (q % d) 0)

lemma checkSmall22_all : (List.range 23).all checkSmall22 = true := rfl

lemma mem_smallPrimes20_of_prime {q : ℕ} (hq : q.Prime) (hle : q ≤ 22) :
    q ∈ smallPrimes20 := by
  have h := List.all_eq_true.mp checkSmall22_all q (List.mem_range.mpr (by omega))
  simp only [checkSmall22, Bool.or_eq_true, Nat.blt_eq, List.any_eq_true,
    Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with (hlt | ⟨p, hp, rfl⟩) | ⟨d, hd, hdlt, hdmod⟩
  · have := hq.two_le; omega
  · exact hp
  · have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> omega
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hdmod
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | heq <;> omega

def isPrime20 (m : ℕ) : Bool :=
  Nat.ble 2 m && smallPrimes20.all (fun p => Nat.ble m p || !(Nat.beq (m % p) 0))

lemma isPrime20_sound {m : ℕ} (hm : m < 529) (h : isPrime20 m = true) : m.Prime := by
  unfold isPrime20 at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.ble_eq] at h
  obtain ⟨hm2, hall⟩ := h
  by_contra hnp
  have hq_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hq_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hq_le : m.minFac ≤ 22 := by nlinarith
  have hq_lt : m.minFac < m := by
    have h2 := hq_prime.two_le
    nlinarith
  have hq_mem : m.minFac ∈ smallPrimes20 := mem_smallPrimes20_of_prime hq_prime hq_le
  rcases hall m.minFac hq_mem with hle | hmod
  · omega
  · have h0 : Nat.beq (m % m.minFac) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hq_dvd)
    rw [h0] at hmod
    cases hmod

def checkTuple (n r s a b : ℕ) : Bool :=
  isPrime20 r && isPrime20 s &&
  Nat.blt s r && Nat.ble r n &&
  Nat.beq (a * b) n &&
  Nat.beq ((r - s) % a) 0 &&
  Nat.beq ((r + s - 2) % b) 0

def checkList (lo : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (r, s, a, b) :: rest => checkTuple lo r s a b && checkList (lo + 1) rest

lemma checkList_sound :
    ∀ (xs : List (ℕ × ℕ × ℕ × ℕ)) (lo : ℕ),
      lo + xs.length ≤ 401 →
      checkList lo xs = true →
      ∀ n, lo ≤ n → n < lo + xs.length →
        ∃ r s a b : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r ≤ n ∧
          a * b = n ∧ a ∣ r - s ∧ b ∣ r + s - 2
  | [], _, _, _, _, hlo, hhi => by simp at hhi; omega
  | (r, s, a, b) :: rest, lo, hbd, hchk, n, hlo, hhi => by
      simp only [checkList, Bool.and_eq_true] at hchk
      by_cases hEq : n = lo
      · subst hEq
        have h := hchk.1
        simp only [checkTuple, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨hrp, hsp⟩, hsr⟩, hrn⟩, hab⟩, hda⟩, hdb⟩ := h
        exact ⟨r, s, a, b, isPrime20_sound (by omega) hrp, isPrime20_sound (by omega) hsp,
          hsr, hrn, hab, Nat.dvd_of_mod_eq_zero hda, Nat.dvd_of_mod_eq_zero hdb⟩
      · exact checkList_sound rest (lo + 1) (by simp at hbd; omega) hchk.2 n (by omega)
          (by simp at hhi; omega)

def w1 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (101, 2, 1, 101), (41, 29, 6, 17), (103, 2, 1, 103), (31, 23, 8, 13), (37, 7, 15, 7),
  (61, 47, 2, 53), (107, 2, 1, 107), (13, 7, 6, 18), (109, 2, 1, 109), (17, 7, 10, 11),
  (47, 29, 3, 37), (17, 13, 4, 28), (113, 2, 1, 113), (23, 17, 6, 19), (29, 19, 5, 23),
  (31, 29, 2, 58), (23, 5, 9, 13), (61, 59, 2, 59), (53, 19, 17, 7), (17, 5, 12, 10),
  (67, 23, 11, 11), (71, 53, 2, 61), (41, 2, 3, 41), (41, 23, 2, 62), (41, 11, 5, 25),
  (17, 3, 14, 9), (127, 2, 1, 127), (13, 5, 8, 16), (47, 41, 3, 43), (29, 3, 26, 5),
  (131, 2, 1, 131), (29, 17, 12, 11), (41, 3, 19, 7), (83, 53, 2, 67), (43, 13, 15, 9),
  (41, 29, 4, 34), (137, 2, 1, 137), (53, 41, 6, 23), (139, 2, 1, 139), (13, 3, 10, 14),
  (47, 2, 3, 47), (73, 71, 2, 71), (13, 2, 11, 13), (19, 7, 12, 12), (89, 29, 5, 29),
  (89, 59, 2, 73), (53, 47, 3, 49), (47, 29, 2, 74), (149, 2, 1, 149), (29, 23, 6, 25)
]
lemma w1_len : w1.length = 50 := rfl
lemma w1_ok : checkList 101 w1 = true := rfl

def w2 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (151, 2, 1, 151), (41, 37, 4, 38), (53, 17, 9, 17), (19, 5, 14, 11), (47, 17, 5, 31),
  (17, 11, 6, 26), (157, 2, 1, 157), (89, 71, 2, 79), (53, 2, 3, 53), (19, 3, 16, 10),
  (23, 2, 7, 23), (37, 19, 18, 9), (163, 2, 1, 163), (43, 41, 2, 82), (59, 53, 3, 55),
  (89, 79, 2, 83), (167, 2, 1, 167), (41, 17, 24, 7), (79, 53, 13, 13), (23, 13, 10, 17),
  (29, 11, 9, 19), (47, 41, 2, 86), (173, 2, 1, 173), (71, 47, 6, 29), (41, 31, 5, 35),
  (29, 17, 4, 44), (59, 2, 3, 59), (97, 83, 2, 89), (179, 2, 1, 179), (19, 13, 6, 30),
  (181, 2, 1, 181), (41, 13, 14, 13), (71, 53, 3, 61), (53, 41, 4, 46), (37, 2, 5, 37),
  (41, 23, 6, 31), (29, 7, 11, 17), (53, 43, 2, 94), (31, 13, 9, 21), (59, 19, 10, 19),
  (191, 2, 1, 191), (23, 11, 12, 16), (193, 2, 1, 193), (107, 89, 2, 97), (29, 3, 13, 15),
  (43, 29, 14, 14), (197, 2, 1, 197), (37, 31, 6, 33), (199, 2, 1, 199), (31, 11, 20, 10)
]
lemma w2_len : w2.length = 50 := rfl
lemma w2_ok : checkList 151 w2 = true := rfl

def w3 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (83, 53, 3, 67), (103, 101, 2, 101), (37, 23, 7, 29), (41, 29, 12, 17), (47, 37, 5, 41),
  (107, 101, 2, 103), (73, 67, 3, 69), (31, 23, 8, 26), (61, 17, 11, 19), (37, 7, 30, 7),
  (211, 2, 1, 211), (61, 47, 2, 106), (71, 2, 3, 71), (109, 107, 2, 107), (59, 29, 5, 43),
  (31, 7, 24, 9), (53, 11, 7, 31), (113, 107, 2, 109), (89, 59, 3, 73), (17, 7, 10, 22),
  (31, 5, 13, 17), (47, 29, 6, 37), (223, 2, 1, 223), (19, 11, 8, 28), (53, 3, 25, 9),
  (127, 101, 2, 113), (227, 2, 1, 227), (23, 17, 6, 38), (229, 2, 1, 229), (29, 19, 10, 23),
  (83, 17, 33, 7), (71, 47, 8, 29), (233, 2, 1, 233), (23, 5, 18, 13), (47, 2, 5, 47),
  (61, 59, 2, 118), (89, 71, 3, 79), (53, 19, 34, 7), (239, 2, 1, 239), (17, 5, 12, 20),
  (241, 2, 1, 241), (67, 23, 22, 11), (37, 19, 9, 27), (71, 53, 2, 122), (43, 29, 7, 35),
  (107, 59, 6, 41), (97, 19, 13, 19), (67, 59, 8, 31), (83, 2, 3, 83), (41, 11, 10, 25)
]
lemma w3_len : w3.length = 50 := rfl
lemma w3_ok : checkList 201 w3 = true := rfl

def w4 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (251, 2, 1, 251), (17, 3, 14, 18), (103, 37, 11, 23), (149, 107, 2, 127), (17, 2, 15, 17),
  (29, 5, 8, 32), (257, 2, 1, 257), (47, 41, 6, 43), (37, 2, 7, 37), (29, 3, 26, 10),
  (29, 2, 9, 29), (137, 127, 2, 131), (263, 2, 1, 263), (29, 17, 12, 22), (79, 29, 5, 53),
  (41, 3, 38, 7), (89, 2, 3, 89), (83, 53, 2, 134), (269, 2, 1, 269), (43, 13, 30, 9),
  (271, 2, 1, 271), (41, 29, 4, 68), (61, 19, 21, 13), (139, 137, 2, 137), (71, 41, 5, 55),
  (53, 41, 12, 23), (277, 2, 1, 277), (149, 131, 2, 139), (41, 23, 9, 31), (59, 3, 56, 5),
  (281, 2, 1, 281), (101, 89, 6, 47), (283, 2, 1, 283), (73, 71, 2, 142), (73, 43, 15, 19),
  (71, 19, 26, 11), (167, 3, 41, 7), (19, 7, 12, 24), (137, 103, 17, 17), (89, 29, 10, 29),
  (107, 89, 3, 97), (89, 59, 2, 146), (293, 2, 1, 293), (53, 47, 6, 49), (149, 89, 5, 59),
  (79, 71, 8, 37), (61, 7, 27, 11), (151, 149, 2, 149), (37, 11, 13, 23), (29, 23, 6, 50)
]
lemma w4_len : w4.length = 50 := rfl
lemma w4_ok : checkList 251 w4 = true := rfl

def w5 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (101, 73, 7, 43), (167, 137, 2, 151), (101, 2, 3, 101), (41, 37, 4, 76), (107, 17, 5, 61),
  (53, 17, 18, 17), (307, 2, 1, 307), (19, 5, 14, 22), (107, 101, 3, 103), (47, 17, 10, 31),
  (311, 2, 1, 311), (59, 47, 12, 26), (313, 2, 1, 313), (167, 149, 2, 157), (37, 7, 15, 21),
  (89, 71, 2, 158), (317, 2, 1, 317), (113, 101, 6, 53), (41, 19, 11, 29), (19, 3, 16, 20),
  (107, 2, 3, 107), (31, 17, 14, 23), (19, 2, 17, 19), (37, 19, 18, 18), (71, 61, 5, 65),
  (179, 149, 2, 163), (113, 107, 3, 109), (107, 59, 8, 41), (83, 13, 7, 47), (59, 53, 6, 55),
  (331, 2, 1, 331), (89, 79, 2, 166), (47, 29, 9, 37), (173, 163, 2, 167), (67, 2, 5, 67),
  (41, 17, 24, 14), (337, 2, 1, 337), (79, 53, 26, 13), (113, 2, 3, 113), (23, 13, 10, 34),
  (107, 19, 11, 31), (29, 11, 18, 19), (71, 29, 7, 49), (101, 73, 4, 86), (131, 101, 15, 23),
  (181, 167, 2, 173), (347, 2, 1, 347), (71, 47, 12, 29), (349, 2, 1, 349), (41, 31, 10, 35)
]
lemma w5_len : w5.length = 50 := rfl
lemma w5_ok : checkList 301 w5 = true := rfl

def w6 : List (ℕ × ℕ × ℕ × ℕ) :=
[
  (67, 13, 27, 13), (43, 3, 8, 44), (353, 2, 1, 353), (131, 107, 6, 59), (97, 47, 5, 71),
  (97, 83, 2, 178), (73, 31, 21, 17), (181, 179, 2, 179), (359, 2, 1, 359), (43, 19, 24, 15),
  (229, 191, 19, 19), (191, 173, 2, 181), (89, 23, 33, 11), (41, 13, 28, 13), (89, 59, 5, 73),
  (71, 53, 6, 61), (367, 2, 1, 367), (53, 41, 4, 92), (137, 29, 9, 41), (53, 23, 10, 37),
  (61, 47, 7, 53), (41, 23, 6, 62), (373, 2, 1, 373), (29, 7, 22, 17), (41, 11, 15, 25),
  (101, 89, 4, 94), (43, 17, 13, 29), (31, 13, 18, 21), (379, 2, 1, 379), (59, 19, 20, 19),
  (149, 107, 3, 127), (193, 191, 2, 191), (383, 2, 1, 383), (23, 11, 12, 32), (83, 73, 5, 77),
  (197, 191, 2, 193), (71, 17, 9, 43), (107, 89, 2, 194), (389, 2, 1, 389), (29, 3, 26, 15),
  (41, 7, 17, 23), (71, 43, 28, 14), (131, 2, 3, 131), (199, 197, 2, 197), (179, 139, 5, 79),
  (37, 31, 6, 66), (397, 2, 1, 397), (227, 173, 2, 199), (41, 3, 19, 21), (31, 11, 20, 20)
]
lemma w6_len : w6.length = 50 := rfl
lemma w6_ok : checkList 351 w6 = true := rfl

end OeisA387947Proof

theorem OMA.solution : OMA.R_oeis_a387947_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ _ _
  by_cases h1 : n ≤ 150
  · exact OeisA387947Proof.checkList_sound _ 101
      (by rw [OeisA387947Proof.w1_len]; omega) OeisA387947Proof.w1_ok n
      (by omega) (by rw [OeisA387947Proof.w1_len]; omega)
  · by_cases h2 : n ≤ 200
    · exact OeisA387947Proof.checkList_sound _ 151
        (by rw [OeisA387947Proof.w2_len]; omega) OeisA387947Proof.w2_ok n
        (by omega) (by rw [OeisA387947Proof.w2_len]; omega)
    · by_cases h3 : n ≤ 250
      · exact OeisA387947Proof.checkList_sound _ 201
          (by rw [OeisA387947Proof.w3_len]; omega) OeisA387947Proof.w3_ok n
          (by omega) (by rw [OeisA387947Proof.w3_len]; omega)
      · by_cases h4 : n ≤ 300
        · exact OeisA387947Proof.checkList_sound _ 251
            (by rw [OeisA387947Proof.w4_len]; omega) OeisA387947Proof.w4_ok n
            (by omega) (by rw [OeisA387947Proof.w4_len]; omega)
        · by_cases h5 : n ≤ 350
          · exact OeisA387947Proof.checkList_sound _ 301
              (by rw [OeisA387947Proof.w5_len]; omega) OeisA387947Proof.w5_ok n
              (by omega) (by rw [OeisA387947Proof.w5_len]; omega)
          · exact OeisA387947Proof.checkList_sound _ 351
              (by rw [OeisA387947Proof.w6_len]) OeisA387947Proof.w6_ok n
              (by omega) (by rw [OeisA387947Proof.w6_len]; omega)
