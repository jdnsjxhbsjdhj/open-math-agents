import OMAReductions.R_oeis_a287299_R1_H2_R1_H1_R1
import Mathlib

-- Step oeis-a287299.R1.H2.R1.H1.R1.H1
-- Credit: @Falcury

/-
Two finite results on A287299. Outside 1 modulo 4 the prime squares
through 41^2 suffice on 109..2097151 except at exactly six indices.
No larger prime helps there. The bound 41 is attained at 1733688.
With higher powers allowed, the whole interval is covered, including
the exceptional indices and the entire residue class 1 modulo 4.
The two sieves mark composites and multiples of prime squares. Shifting
the difference of the sieves constructs the sumset.
-/

namespace OMA.Range287299

open OMA.S_oeis_a287299

-- The sieve is adapted from my A396527 and Selfridge proofs, based on the
-- earlier forward sieve for A396527.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc70a562b9e609cfe39e4d1504392875d5b8fd9b/proofs/oeis-a396527.R1.H1.lean (via LTS Wiki)

/-- Trial division of `n` by `d, d + 1, …`, with fuel. -/
def tdiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else if n % d = 0 then false else tdiv n fuel (d + 1)

/-- A primality test by trial division. -/
def prB (n : ℕ) : Bool := decide (2 ≤ n) && tdiv n n 2

theorem tdiv_iff (n : ℕ) (hn : 2 ≤ n) : ∀ fuel d, 2 ≤ d → n < fuel + d →
    (∀ e, 2 ≤ e → e < d → ¬ e ∣ n) → (tdiv n fuel d = true ↔ n.Prime) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hf hno
    exact absurd (dvd_refl n) (hno n hn (by omega))
  | succ f ih =>
    intro d hd hf hno
    simp only [tdiv]
    by_cases h1 : n < d * d
    · rw [if_pos h1]
      simp only [true_iff]
      by_contra hp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      have h2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
      have hlt : n.minFac < d := by
        by_contra hc
        replace hc := not_lt.mp hc
        have : d * d ≤ n.minFac ^ 2 := by nlinarith
        omega
      exact hno _ h2 hlt (Nat.minFac_dvd n)
    · rw [if_neg h1]
      by_cases h2 : n % d = 0
      · rw [if_pos h2]
        simp only [Bool.false_eq_true, false_iff]
        intro hp
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h2) with h | h
        · omega
        · subst h
          have : d < d * d := by nlinarith
          omega
      · rw [if_neg h2]
        apply ih (d + 1) (by omega) (by omega)
        intro e he1 he2
        rcases Nat.lt_succ_iff_lt_or_eq.mp he2 with h | h
        · exact hno e he1 h
        · subst h
          exact fun hd' => h2 (Nat.mod_eq_zero_of_dvd hd')

theorem prB_iff (n : ℕ) : prB n = true ↔ n.Prime := by
  unfold prB
  by_cases hn : 2 ≤ n
  · simp only [hn, decide_true, Bool.true_and]
    exact tdiv_iff n hn n 2 le_rfl (by omega) (fun e h1 h2 => by omega)
  · simp only [hn, decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
    exact fun hp => hn hp.two_le

/-- The multiples `m, m + p, …, m + (2^k - 1) p` as a bit mask, by doubling. -/
def rep (p m : ℕ) : ℕ → ℕ
  | 0 => 2 ^ m
  | k + 1 => let r := rep p m k; r ||| (r <<< (p * 2 ^ k))

theorem testBit_rep (p m : ℕ) : ∀ k x, (rep p m k).testBit x = true ↔
    ∃ j, j < 2 ^ k ∧ x = m + j * p := by
  intro k
  induction k with
  | zero =>
    intro x
    simp only [rep, Nat.testBit_two_pow, decide_eq_true_eq, pow_zero]
    constructor
    · rintro rfl
      exact ⟨0, by norm_num, by simp⟩
    · rintro ⟨j, hj, hx⟩
      have : j = 0 := by omega
      subst this
      simp at hx
      omega
  | succ k ih =>
    intro x
    simp only [rep, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ih]
    constructor
    · rintro (⟨j, hj, hx⟩ | ⟨hle, j, hj, hx⟩)
      · exact ⟨j, by rw [pow_succ]; omega, hx⟩
      · refine ⟨2 ^ k + j, by rw [pow_succ]; omega, ?_⟩
        have h2 : (2 ^ k + j) * p = p * 2 ^ k + j * p := by ring
        rw [h2]
        omega
    · rintro ⟨j, hj, hx⟩
      by_cases h : j < 2 ^ k
      · exact Or.inl ⟨j, h, hx⟩
      · obtain ⟨i, rfl⟩ : ∃ i, j = 2 ^ k + i := ⟨j - 2 ^ k, by omega⟩
        have h2 : (2 ^ k + i) * p = p * 2 ^ k + i * p := by ring
        rw [h2] at hx
        rw [pow_succ] at hj
        exact Or.inr ⟨by omega, i, by omega, by omega⟩

/-- The union of the multiple masks of a list of (prime, doublings) pairs. -/
def cmask : List (ℕ × ℕ) → ℕ
  | [] => 0
  | pk :: rest => rep pk.1 (2 * pk.1) pk.2 ||| cmask rest

theorem testBit_cmask (x : ℕ) : ∀ D : List (ℕ × ℕ), (cmask D).testBit x = true ↔
    ∃ pk ∈ D, ∃ j, j < 2 ^ pk.2 ∧ x = 2 * pk.1 + j * pk.1 := by
  intro D
  induction D with
  | nil => simp [cmask]
  | cons pk rest ih =>
    simp only [cmask, Nat.testBit_or, Bool.or_eq_true, testBit_rep, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, h⟩)
      · exact ⟨pk, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, h⟩
    · rintro ⟨q, hq | hq, h⟩
      · subst hq
        exact Or.inl h
      · exact Or.inr ⟨q, hq, h⟩

def Dlist : List (ℕ × ℕ) :=
  [(2, 20), (3, 20), (5, 19), (7, 19), (11, 18), (13, 18), (17, 17), (19, 17),
   (23, 17), (29, 17), (31, 17), (37, 16), (41, 16), (43, 16), (47, 16), (53, 16),
   (59, 16), (61, 16), (67, 15), (71, 15), (73, 15), (79, 15), (83, 15), (89, 15),
   (97, 15), (101, 15), (103, 15), (107, 15), (109, 15), (113, 15), (127, 15), (131, 14),
   (137, 14), (139, 14), (149, 14), (151, 14), (157, 14), (163, 14), (167, 14), (173, 14),
   (179, 14), (181, 14), (191, 14), (193, 14), (197, 14), (199, 14), (211, 14), (223, 14),
   (227, 14), (229, 14), (233, 14), (239, 14), (241, 14), (251, 14), (257, 13), (263, 13),
   (269, 13), (271, 13), (277, 13), (281, 13), (283, 13), (293, 13), (307, 13), (311, 13),
   (313, 13), (317, 13), (331, 13), (337, 13), (347, 13), (349, 13), (353, 13), (359, 13),
   (367, 13), (373, 13), (379, 13), (383, 13), (389, 13), (397, 13), (401, 13), (409, 13),
   (419, 13), (421, 13), (431, 13), (433, 13), (439, 13), (443, 13), (449, 13), (457, 13),
   (461, 13), (463, 13), (467, 13), (479, 13), (487, 13), (491, 13), (499, 13), (503, 13),
   (509, 13), (521, 12), (523, 12), (541, 12), (547, 12), (557, 12), (563, 12), (569, 12),
   (571, 12), (577, 12), (587, 12), (593, 12), (599, 12), (601, 12), (607, 12), (613, 12),
   (617, 12), (619, 12), (631, 12), (641, 12), (643, 12), (647, 12), (653, 12), (659, 12),
   (661, 12), (673, 12), (677, 12), (683, 12), (691, 12), (701, 12), (709, 12), (719, 12),
   (727, 12), (733, 12), (739, 12), (743, 12), (751, 12), (757, 12), (761, 12), (769, 12),
   (773, 12), (787, 12), (797, 12), (809, 12), (811, 12), (821, 12), (823, 12), (827, 12),
   (829, 12), (839, 12), (853, 12), (857, 12), (859, 12), (863, 12), (877, 12), (881, 12),
   (883, 12), (887, 12), (907, 12), (911, 12), (919, 12), (929, 12), (937, 12), (941, 12),
   (947, 12), (953, 12), (967, 12), (971, 12), (977, 12), (983, 12), (991, 12), (997, 12),
   (1009, 12), (1013, 12), (1019, 12), (1021, 12), (1031, 11), (1033, 11), (1039, 11), (1049, 11),
   (1051, 11), (1061, 11), (1063, 11), (1069, 11), (1087, 11), (1091, 11), (1093, 11), (1097, 11),
   (1103, 11), (1109, 11), (1117, 11), (1123, 11), (1129, 11), (1151, 11), (1153, 11), (1163, 11),
   (1171, 11), (1181, 11), (1187, 11), (1193, 11), (1201, 11), (1213, 11), (1217, 11), (1223, 11),
   (1229, 11), (1231, 11), (1237, 11), (1249, 11), (1259, 11), (1277, 11), (1279, 11), (1283, 11),
   (1289, 11), (1291, 11), (1297, 11), (1301, 11), (1303, 11), (1307, 11), (1319, 11), (1321, 11),
   (1327, 11), (1361, 11), (1367, 11), (1373, 11), (1381, 11), (1399, 11), (1409, 11), (1423, 11),
   (1427, 11), (1429, 11), (1433, 11), (1439, 11), (1447, 11)]

set_option maxRecDepth 100000 in
theorem dlist_ok : Dlist.all (fun pk => decide (2 ≤ pk.1) && decide (2097151 / pk.1 < 2 ^ pk.2 + 2))
    = true := by
  decide +kernel


/-- The union of the square multiple masks of a list of (prime, doublings) pairs. -/
def smask : List (ℕ × ℕ) → ℕ
  | [] => 0
  | pk :: rest => rep (pk.1 ^ 2) ((pk.1 ^ 2)) pk.2 ||| smask rest

theorem testBit_smask (x : ℕ) : ∀ D : List (ℕ × ℕ), (smask D).testBit x = true ↔
    ∃ pk ∈ D, ∃ j, j < 2 ^ pk.2 ∧ x = (pk.1 ^ 2) + j * pk.1 ^ 2 := by
  intro D
  induction D with
  | nil => simp [smask]
  | cons pk rest ih =>
    simp only [smask, Nat.testBit_or, Bool.or_eq_true, testBit_rep, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, h⟩)
      · exact ⟨pk, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, h⟩
    · rintro ⟨q, hq | hq, h⟩
      · subst hq
        exact Or.inl h
      · exact Or.inr ⟨q, hq, h⟩

def Slist : List (ℕ × ℕ) :=
  [(2, 19), (3, 18), (5, 17), (7, 16), (11, 15), (13, 14), (17, 13), (19, 13),
   (23, 12), (29, 12), (31, 12), (37, 11), (41, 11), (43, 11), (47, 10), (53, 10),
   (59, 10), (61, 10), (67, 9), (71, 9), (73, 9), (79, 9), (83, 9), (89, 9),
   (97, 8), (101, 8), (103, 8), (107, 8), (109, 8), (113, 8), (127, 8), (131, 7),
   (137, 7), (139, 7), (149, 7), (151, 7), (157, 7), (163, 7), (167, 7), (173, 7),
   (179, 7), (181, 7), (191, 6), (193, 6), (197, 6), (199, 6), (211, 6), (223, 6),
   (227, 6), (229, 6), (233, 6), (239, 6), (241, 6), (251, 6), (257, 5), (263, 5),
   (269, 5), (271, 5), (277, 5), (281, 5), (283, 5), (293, 5), (307, 5), (311, 5),
   (313, 5), (317, 5), (331, 5), (337, 5), (347, 5), (349, 5), (353, 5), (359, 5),
   (367, 4), (373, 4), (379, 4), (383, 4), (389, 4), (397, 4), (401, 4), (409, 4),
   (419, 4), (421, 4), (431, 4), (433, 4), (439, 4), (443, 4), (449, 4), (457, 4),
   (461, 4), (463, 4), (467, 4), (479, 4), (487, 4), (491, 4), (499, 4), (503, 4),
   (509, 4), (521, 3), (523, 3), (541, 3), (547, 3), (557, 3), (563, 3), (569, 3),
   (571, 3), (577, 3), (587, 3), (593, 3), (599, 3), (601, 3), (607, 3), (613, 3),
   (617, 3), (619, 3), (631, 3), (641, 3), (643, 3), (647, 3), (653, 3), (659, 3),
   (661, 3), (673, 3), (677, 3), (683, 3), (691, 3), (701, 3), (709, 3), (719, 3),
   (727, 2), (733, 2), (739, 2), (743, 2), (751, 2), (757, 2), (761, 2), (769, 2),
   (773, 2), (787, 2), (797, 2), (809, 2), (811, 2), (821, 2), (823, 2), (827, 2),
   (829, 2), (839, 2), (853, 2), (857, 2), (859, 2), (863, 2), (877, 2), (881, 2),
   (883, 2), (887, 2), (907, 2), (911, 2), (919, 2), (929, 2), (937, 2), (941, 2),
   (947, 2), (953, 2), (967, 2), (971, 2), (977, 2), (983, 2), (991, 2), (997, 2),
   (1009, 2), (1013, 2), (1019, 2), (1021, 2), (1031, 1), (1033, 1), (1039, 1), (1049, 1),
   (1051, 1), (1061, 1), (1063, 1), (1069, 1), (1087, 1), (1091, 1), (1093, 1), (1097, 1),
   (1103, 1), (1109, 1), (1117, 1), (1123, 1), (1129, 1), (1151, 1), (1153, 1), (1163, 1),
   (1171, 1), (1181, 1), (1187, 1), (1193, 1), (1201, 1), (1213, 1), (1217, 1), (1223, 1),
   (1229, 1), (1231, 1), (1237, 1), (1249, 1), (1259, 1), (1277, 1), (1279, 1), (1283, 1),
   (1289, 1), (1291, 1), (1297, 1), (1301, 1), (1303, 1), (1307, 1), (1319, 1), (1321, 1),
   (1327, 1), (1361, 1), (1367, 1), (1373, 1), (1381, 1), (1399, 1), (1409, 1), (1423, 1),
   (1427, 1), (1429, 1), (1433, 1), (1439, 1), (1447, 1)]

set_option maxRecDepth 100000 in
theorem slist_ok : Slist.all (fun pk => decide (2 ≤ pk.1) && decide (2097151 / pk.1 ^ 2 < 2 ^ pk.2 + 1))
    = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem slist_primes : (List.range 1449).all (fun p => !prB p || (Slist.map Prod.fst).contains p)
    = true := by
  decide +kernel

def good : ℕ := cmask Dlist ^^^ (cmask Dlist &&& smask Slist)

def cover (m : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | pe :: rest => (m <<< (pe.1 ^ pe.2)) ||| cover m rest

def squares : List (ℕ × ℕ) :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41].map fun p => (p,2)

def powers : List (ℕ × ℕ) :=
  squares ++ [(2,3),(2,4),(3,3),(2,5),(2,6),(3,4),(5,3),(2,7),(3,5),(2,8),(7,3),(2,9)]

def holes : List ℕ := [188,200,248,392,668,1592]

def flag : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ x ||| flag xs

def target : ℕ := (2 ^ 2097152 - 1) ^^^ (2 ^ 109 - 1)

set_option maxRecDepth 100000 in
theorem sqCheck :
    ((cover good squares ||| rep 4 1 19 ||| flag holes) &&& target) = target := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ppCheck : (cover good powers &&& target) = target := by
  decide +kernel

theorem good_sound (x : ℕ) (hx : x ≤ 2097151) (h : good.testBit x = true) :
    IsNonprimeSquarefree x := by
  have hc : (cmask Dlist).testBit x = true ∧ (smask Slist).testBit x = false := by
    simp only [good, Nat.testBit_xor, Nat.testBit_and] at h
    revert h
    cases (cmask Dlist).testBit x <;> cases (smask Slist).testBit x <;> decide
  obtain ⟨pk, hpk, j, -, he⟩ := (testBit_cmask x _).mp hc.1
  have hd := List.all_eq_true.mp dlist_ok pk hpk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  have hp : 0 < x := by omega
  refine ⟨hp, Nat.squarefree_iff_prime_squarefree.mpr ?_, ?_⟩
  · intro p hpr hdiv
    rw [← pow_two] at hdiv
    have hs := Nat.le_of_dvd hp hdiv
    have hlt : p < 1449 := by
      by_contra! hge
      nlinarith
    have hin : p ∈ Slist.map Prod.fst := by
      have := List.all_eq_true.mp slist_primes p (List.mem_range.mpr hlt)
      simpa only [Bool.or_eq_true, (prB_iff _).mpr hpr, Bool.not_true, Bool.false_eq_true,
        false_or, List.contains_iff_mem] using this
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp hin
    have hq' := List.all_eq_true.mp slist_ok q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, eq] at hq'
    have hQ : x / p ^ 2 ≤ 2097151 / p ^ 2 := Nat.div_le_div_right hx
    have hpos : 1 ≤ x / p ^ 2 := (Nat.le_div_iff_mul_le (pow_pos hpr.pos 2)).mpr (by simpa using hs)
    suffices (smask Slist).testBit x = true by simp [hc.2] at this
    rw [testBit_smask]
    refine ⟨q,hq,x / p ^ 2 - 1,by omega,?_⟩
    rw [eq, ← one_add_mul, Nat.add_sub_of_le hpos, Nat.div_mul_cancel hdiv]
  · rw [show x = (j + 2) * pk.1 by rw [he]; ring]
    exact Nat.not_prime_mul (by omega) (by omega)

def fails (n m : ℕ) : Bool :=
  (List.range m).all fun p => !prB p || (prB (n - p^2) ||
    (List.range 40).any fun q => prB q && decide (q*q ∣ n - p^2))

theorem fails_sound {n m : ℕ} (h : fails n m = true) {p b : ℕ}
    (hp : p.Prime) (hb : IsNonprimeSquarefree b) (he : n = p^2 + b) : m ≤ p := by
  by_contra! hlt
  have hh := List.all_eq_true.mp h p (List.mem_range.mpr hlt)
  simp only [(prB_iff _).mpr hp, Bool.not_true, Bool.false_or, he, Nat.add_sub_cancel_left,
    Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
  rcases hh with hpr | ⟨q, hq⟩
  · exact hb.2.2 ((prB_iff _).mp hpr)
  · exact Nat.squarefree_iff_prime_squarefree.mp hb.2.1 q ((prB_iff _).mp hq.2.1) hq.2.2

theorem holeCheck : holes.all (fun n => fails n 40) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sharp : fails 1733688 41 = true := by decide +kernel

theorem cover_sound {n : ℕ} (hn : n ≤ 2097151) (L : List (ℕ × ℕ))
    (h : (cover good L).testBit n = true) :
    ∃ pe ∈ L, ∃ b, IsNonprimeSquarefree b ∧ n = pe.1 ^ pe.2 + b := by
  induction L with
  | nil => simp [cover] at h
  | cons pe tail ih =>
    simp only [cover, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hl, hh⟩ | ht
    · exact ⟨pe, List.mem_cons_self, _, good_sound _ (le_trans (Nat.sub_le ..) hn) hh,
        (Nat.add_sub_of_le hl).symm⟩
    · obtain ⟨q,hq,hb⟩ := ih ht
      exact ⟨q,List.mem_cons_of_mem _ hq,hb⟩

theorem flag_sound (n : ℕ) (xs : List ℕ) (h : (flag xs).testBit n = true) : n ∈ xs := by
  induction xs with
  | nil => simp [flag] at h
  | cons x xs ih =>
    simp only [flag, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with ha | hb
    · subst x; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hb)

theorem covered (n : ℕ) (hl : 108 < n) (hu : n ≤ 2097151) {M : ℕ}
    (h : M &&& target = target) : M.testBit n = true := by
  have ht : target.testBit n = true := by
    simp only [target, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show n < 2097152 by omega), decide_eq_false (show ¬n < 109 by omega)]
    rfl
  have := congrArg (fun x : ℕ => x.testBit n) h
  simpa only [Nat.testBit_and, ht, Bool.and_true] using this

theorem no_square_at_holes {n : ℕ} (hm : n ∈ holes) :
    ¬ ∃ p b : ℕ, p.Prime ∧ IsNonprimeSquarefree b ∧ n = p^2 + b := by
  rintro ⟨p,b,hp,hb,he⟩
  have h := fails_sound (List.all_eq_true.mp holeCheck n hm) hp hb he
  have hn : n ≤ 1592 := by simp [holes] at hm; omega
  nlinarith

theorem lower_bound {p b : ℕ} (hp : p.Prime) (hb : IsNonprimeSquarefree b)
    (he : 1733688 = p^2 + b) : 41 ≤ p := fails_sound sharp hp hb he

theorem squares_exact (n : ℕ) (hl : 108 < n) (hu : n ≤ 2097151) (hr : n % 4 ≠ 1) :
    (∃ p b : ℕ, p.Prime ∧ p ≤ 41 ∧ IsNonprimeSquarefree b ∧ n = p^2 + b) ↔ n ∉ holes := by
  constructor
  · rintro ⟨p,b,hp,-,hb,he⟩ hmem
    exact no_square_at_holes hmem ⟨p,b,hp,hb,he⟩
  · intro hn
    have h := covered n hl hu sqCheck
    simp only [Nat.testBit_or, Bool.or_eq_true, testBit_rep] at h
    rcases h with ((h | ⟨j, -, hj⟩) | hf)
    · obtain ⟨pe,hpe,b,hb,he⟩ := cover_sound hu squares h
      have hlist : squares.all (fun t => prB t.1 && decide (t.1 ≤ 41) && decide (t.2 = 2))
          = true := by decide +kernel
      have ht := List.all_eq_true.mp hlist pe hpe
      simp only [Bool.and_eq_true, prB_iff, decide_eq_true_eq] at ht
      exact ⟨pe.1,b,ht.1.1,ht.1.2,hb,by rwa [ht.2] at he⟩
    · omega
    · exact (hn (flag_sound _ _ hf)).elim

theorem positive_range (n : ℕ) (hl : 108 < n) (hu : n ≤ 2097151) : 0 < a n := by
  obtain ⟨pe,hpe,b,hb,he⟩ := cover_sound hu powers (covered n hl hu ppCheck)
  have hlist : powers.all (fun t => prB t.1 && decide (2 ≤ t.2)) = true := by decide +kernel
  have ht := List.all_eq_true.mp hlist pe hpe
  simp only [Bool.and_eq_true, prB_iff, decide_eq_true_eq] at ht
  exact (OMA.R_oeis_a287299_R1_H2_R1.positive_iff n).mpr ⟨_,_,b,ht.1,ht.2,hb,he⟩

end OMA.Range287299

open OMA.Range287299 in
theorem OMA.solution : OMA.R_oeis_a287299_R1_H2_R1_H1_R1.H1 := by
  intro n hl hu hr
  have hn : n ∉ holes := by simp [holes]; omega
  obtain ⟨p,b,hp,-,hb,he⟩ := (squares_exact n (by omega) (by omega) hr).mpr hn
  exact ⟨p,b,hp,hb,he⟩
