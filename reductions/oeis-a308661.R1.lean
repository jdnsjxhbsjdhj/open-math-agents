import OMAStatements.S_oeis_a308661
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Reduction oeis-a308661.R1 of A308661: every 12*n + 5 is (2^a*5^b)^2 + c^2 + d^2
-- with a > 0 and c <= d.
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A308661
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658 (bit_union)

/- Two complementary reductions are combined:
1. Writing `a = a0 + 1`, `c = 2*u`, `d = 2*v + 1` with `u = 3*r + 1` or `3*r + 2` and
   `v = 3*s + 1` turns `12*n + 5 = (2^a*5^b)^2 + c^2 + d^2` into
   `n = ((2^a0*5^b)^2 - 1)/3 + (3*r^2 + 2*r or 3*r^2 + 4*r + 1) + (3*s^2 + 3*s + 1)`.
   A bitmask convolution (`r, s < 817`) with all 35 such `(a0, b)` values, plus explicit
   witnesses for the 76 remaining values, closes all `n ≤ 2000000`.
2. For `n > 2000000`, factoring out `a = a0 + 1` and applying Fermat's two-squares theorem
   (`Nat.eq_sq_add_sq_iff`) eliminates `a > 0`, `c`, `d`, `c ≤ d`, `Set.ncard`, and `a n`,
   reducing the conjecture to the exact equivalent prime-factorization criterion on
   `4 * (3 * n + 1 - (2 ^ a0 * 5 ^ b) ^ 2) + 1`. -/

namespace OMA.R_oeis_a308661_R1

private theorem bit_union (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (xs.foldr (fun t u => f t ||| u) 0).testBit i = true ↔
      ∃ t ∈ xs, (f t).testBit i = true := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨s, hs, hh⟩)
      · exact ⟨t, Or.inl rfl, h⟩
      · exact ⟨s, Or.inr hs, hh⟩
    · rintro ⟨s, rfl | hs, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, hs, h⟩

private theorem take_shift (m n b : ℕ) (f : ℕ → ℕ)
    (h : ((List.range b).foldr (fun i acc => (m <<< f i) ||| acc) 0).testBit n = true) :
    ∃ j t : ℕ, j < b ∧ n = f j + t ∧ m.testBit t = true := by
  obtain ⟨j, hj, hit⟩ := (bit_union (List.range b) (fun i => m <<< f i) n).mp h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
  exact ⟨j, n - f j, List.mem_range.mp hj, by omega, hit.2⟩

private theorem take_one_shift (n b : ℕ) (f : ℕ → ℕ)
    (h : ((List.range b).foldr (fun i acc => ((1 : ℕ) <<< f i) ||| acc) 0).testBit n = true) :
    ∃ j : ℕ, j < b ∧ n = f j := by
  obtain ⟨j, t, hj, heq, ht⟩ := take_shift 1 n b f h
  change (2 ^ 0 : ℕ).testBit t = true at ht
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at ht
  exact ⟨j, hj, by omega⟩

private theorem take_mask (a mask n : ℕ) (h : (a &&& mask).testBit n = true) :
    a.testBit n = true := by
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

private def qList : List ℕ :=
  [0, 1, 5, 8, 21, 33, 85, 133, 208, 341, 533, 833, 1365, 2133, 3333, 5208, 5461, 8533, 13333, 20833, 21845, 34133, 53333, 83333, 87381, 130208, 136533, 213333, 333333, 349525, 520833, 546133, 853333, 1333333, 1398101]

private theorem qList_valid (i : ℕ) (hi : i < 35) :
    ∃ a b : ℕ, (2 ^ a * 5 ^ b) ^ 2 = 3 * qList[i]! + 1 := by
  interval_cases i
  · exact ⟨0, 0, by norm_num [qList]⟩
  · exact ⟨1, 0, by norm_num [qList]⟩
  · exact ⟨2, 0, by norm_num [qList]⟩
  · exact ⟨0, 1, by norm_num [qList]⟩
  · exact ⟨3, 0, by norm_num [qList]⟩
  · exact ⟨1, 1, by norm_num [qList]⟩
  · exact ⟨4, 0, by norm_num [qList]⟩
  · exact ⟨2, 1, by norm_num [qList]⟩
  · exact ⟨0, 2, by norm_num [qList]⟩
  · exact ⟨5, 0, by norm_num [qList]⟩
  · exact ⟨3, 1, by norm_num [qList]⟩
  · exact ⟨1, 2, by norm_num [qList]⟩
  · exact ⟨6, 0, by norm_num [qList]⟩
  · exact ⟨4, 1, by norm_num [qList]⟩
  · exact ⟨2, 2, by norm_num [qList]⟩
  · exact ⟨0, 3, by norm_num [qList]⟩
  · exact ⟨7, 0, by norm_num [qList]⟩
  · exact ⟨5, 1, by norm_num [qList]⟩
  · exact ⟨3, 2, by norm_num [qList]⟩
  · exact ⟨1, 3, by norm_num [qList]⟩
  · exact ⟨8, 0, by norm_num [qList]⟩
  · exact ⟨6, 1, by norm_num [qList]⟩
  · exact ⟨4, 2, by norm_num [qList]⟩
  · exact ⟨2, 3, by norm_num [qList]⟩
  · exact ⟨9, 0, by norm_num [qList]⟩
  · exact ⟨0, 4, by norm_num [qList]⟩
  · exact ⟨7, 1, by norm_num [qList]⟩
  · exact ⟨5, 2, by norm_num [qList]⟩
  · exact ⟨3, 3, by norm_num [qList]⟩
  · exact ⟨10, 0, by norm_num [qList]⟩
  · exact ⟨1, 4, by norm_num [qList]⟩
  · exact ⟨8, 1, by norm_num [qList]⟩
  · exact ⟨6, 2, by norm_num [qList]⟩
  · exact ⟨4, 3, by norm_num [qList]⟩
  · exact ⟨11, 0, by norm_num [qList]⟩

private def excList : List ℕ :=
  [0, 4, 5, 26, 51, 81, 88, 516, 649, 901, 1019, 1353, 1621, 2216, 5444, 6206, 8276, 9126, 9469, 12290, 15524, 25538, 29209, 29699, 37069, 39167, 39884, 40616, 44074, 45309, 46279, 58881, 64724, 71159, 71636, 75259, 84066, 89406, 116562, 133646, 165216, 171519, 192357, 213971, 218909, 279568, 287184, 310916, 317679, 324279, 332504, 343704, 459071, 463801, 471706, 481301, 512241, 541469, 574376, 587101, 595016, 637842, 676562, 761688, 780966, 1006184, 1111854, 1126374, 1228854, 1246033, 1305729, 1328044, 1335653, 1453454, 1631711, 1770526]

private theorem exc_witness (n : ℕ) (hn : n ∈ excList) :
    ∃ a b c d : ℕ, OMA.S_oeis_a308661.P n a b c d := by
  simp only [excList, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 0, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 5, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 12, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 17, 18, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 0, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 6, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 7, 78, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 30, 83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 12, 103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 13, 108, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 19, 126, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 42, 133, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 17, 162, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 138, 215, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 102, 253, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 18, 313, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 72, 323, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 0, 337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 5, 384, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 210, 377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 229, 504, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 216, 551, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 48, 595, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 216, 631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 108, 677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 257, 642, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 66, 695, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 486, 541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12, 737, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 18, 745, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 31, 840, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 137, 870, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 11, 924, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 167, 912, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 497, 810, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 253, 972, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 101, 1026, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 37, 1182, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 301, 1230, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 961, 1026, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 750, 1223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 330, 1483, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 66, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 372, 1577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 864, 1615, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 72, 1855, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 594, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 462, 1897, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 960, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1014, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 679, 1914, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 71, 2346, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 576, 2279, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 461, 2334, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 438, 2363, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 516, 2425, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 1391, 2136, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 1681, 2016, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 1224, 2321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 282, 2657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 1722, 2165, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 517, 2802, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 570, 2969, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 2010, 2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1271, 3234, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 1230, 3437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 1309, 3426, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1992, 3283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 246, 3859, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 348, 3943, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2783, 2862, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 2041, 3444, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 2706, 3181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 636, 4379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 3043, 3462, by norm_num, by norm_num, by norm_num⟩

private theorem pos_a_of_exists (n : ℕ)
    (h : ∃ a b c d : ℕ, OMA.S_oeis_a308661.P n a b c d) :
    0 < OMA.S_oeis_a308661.a n := by
  obtain ⟨a, b, c, d, hP⟩ := h
  unfold OMA.S_oeis_a308661.a
  let S : Set (ℕ × ℕ × ℕ × ℕ) :=
    {t : ℕ × ℕ × ℕ × ℕ | OMA.S_oeis_a308661.P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  let B : Finset (ℕ × ℕ × ℕ × ℕ) :=
    Finset.Iic (12 * n + 5) ×ˢ Finset.Iic (12 * n + 5) ×ˢ
      Finset.Iic (12 * n + 5) ×ˢ Finset.Iic (12 * n + 5)
  have hsub : S ⊆ (B : Set (ℕ × ℕ × ℕ × ℕ)) := by
    rintro ⟨a', b', c', d'⟩ ⟨_, _, heq⟩
    dsimp only at heq
    have hpow : 2 ^ a' * 5 ^ b' ≤ (2 ^ a' * 5 ^ b') ^ 2 := by nlinarith
    have ha_le : a' ≤ 2 ^ a' := le_of_lt (Nat.lt_two_pow_self)
    have hb_le : b' ≤ 5 ^ b' := le_of_lt (Nat.lt_pow_self (by decide : 1 < 5))
    have h2p : 1 ≤ 2 ^ a' := Nat.one_le_two_pow
    have h5p : 1 ≤ 5 ^ b' := Nat.one_le_pow b' 5 (by decide)
    have ha' : a' ≤ 12 * n + 5 := by nlinarith
    have hb' : b' ≤ 12 * n + 5 := by nlinarith
    have hc' : c' ≤ 12 * n + 5 := by nlinarith
    have hd' : d' ≤ 12 * n + 5 := by nlinarith
    simp [B, ha', hb', hc', hd']
  exact (Set.ncard_pos (B.finite_toSet.subset hsub)).mpr ⟨(a, b, c, d), hP⟩

private theorem mk_witness_cd (n a b u v : ℕ)
    (heq : 4 * (2 ^ a * 5 ^ b) ^ 2 + (2 * u) ^ 2 + (2 * v + 1) ^ 2 = 12 * n + 5) :
    ∃ a' b' c d : ℕ, OMA.S_oeis_a308661.P n a' b' c d := by
  refine ⟨a + 1, b, min (2 * u) (2 * v + 1), max (2 * u) (2 * v + 1),
    Nat.succ_pos a, min_le_max, ?_⟩
  have hmin : min (2 * u) (2 * v + 1) ^ 2 + max (2 * u) (2 * v + 1) ^ 2 =
      (2 * u) ^ 2 + (2 * v + 1) ^ 2 := by
    rcases le_total (2 * u) (2 * v + 1) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; ring
  calc (2 ^ (a + 1) * 5 ^ b) ^ 2 + min (2 * u) (2 * v + 1) ^ 2 + max (2 * u) (2 * v + 1) ^ 2
      = 4 * (2 ^ a * 5 ^ b) ^ 2 + (min (2 * u) (2 * v + 1) ^ 2 + max (2 * u) (2 * v + 1) ^ 2) := by ring
    _ = 4 * (2 ^ a * 5 ^ b) ^ 2 + ((2 * u) ^ 2 + (2 * v + 1) ^ 2) := by rw [hmin]
    _ = 12 * n + 5 := by linarith

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem checked (n : ℕ) (hhi : n ≤ 2000000) :
    ∃ a b c d : ℕ, OMA.S_oeis_a308661.P n a b c d := by
  by_cases hexc : n ∈ excList
  · exact exc_witness n hexc
  let want : ℕ := 2 ^ 2000001 - 1
  let add := fun (m : ℕ) (f : ℕ → ℕ) (b : ℕ) =>
    ((List.range b).foldr (fun i acc => (m <<< f i) ||| acc) 0) &&& want
  let Au1 := add 1 (fun r => 3 * r ^ 2 + 2 * r) 817
  let Au2 := add 1 (fun r => 3 * r ^ 2 + 4 * r + 1) 817
  let Tc := add (Au1 ||| Au2) (fun s => 3 * s ^ 2 + 3 * s + 1) 817
  let D := add Tc (fun i => qList[i]!) 35
  let E := excList.foldr (fun e acc => ((1 : ℕ) <<< e) ||| acc) 0
  have cert : want &&& (D ||| E) = want := by decide +kernel
  have goal : want.testBit n = true := by
    change ((2 ^ 2000001 - 1 : ℕ).testBit n) = true
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have hE : E.testBit n = false := by
    by_contra hne
    have htrue : E.testBit n = true := by cases h : E.testBit n <;> simp_all
    obtain ⟨e, he, hit⟩ := (bit_union excList (fun e => (1 : ℕ) <<< e) n).mp htrue
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
    have ht : (1 : ℕ).testBit (n - e) = true := hit.2
    change (2 ^ 0 : ℕ).testBit (n - e) = true at ht
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at ht
    have hne_eq : n = e := by omega
    exact hexc (hne_eq ▸ he)
  have hit := congrArg (fun t : ℕ => t.testBit n) cert
  change (want &&& (D ||| E)).testBit n = want.testBit n at hit
  rw [Nat.testBit_and, Nat.testBit_or, goal, Bool.true_and, hE, Bool.or_false] at hit
  obtain ⟨i, r1, hi, e1, h1⟩ := take_shift Tc n 35 (fun i => qList[i]!) (take_mask _ want n hit)
  obtain ⟨s, r2, _, e2, h2⟩ :=
    take_shift (Au1 ||| Au2) r1 817 (fun s => 3 * s ^ 2 + 3 * s + 1) (take_mask _ want r1 h1)
  obtain ⟨a, b, hab⟩ := qList_valid i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at h2
  rcases h2 with hu1 | hu2
  · obtain ⟨r, _, e3⟩ := take_one_shift r2 817 (fun r => 3 * r ^ 2 + 2 * r) (take_mask _ want r2 hu1)
    exact mk_witness_cd n a b (3 * r + 1) (3 * s + 1) (by nlinarith)
  · obtain ⟨r, _, e3⟩ := take_one_shift r2 817 (fun r => 3 * r ^ 2 + 4 * r + 1) (take_mask _ want r2 hu2)
    exact mk_witness_cd n a b (3 * r + 2) (3 * s + 1) (by nlinarith)

private theorem exists_of_fac (n : ℕ)
    (h : ∃ a b : ℕ, (2 ^ a * 5 ^ b) ^ 2 ≤ 3 * n + 1 ∧
      ∀ q ∈ (4 * (3 * n + 1 - (2 ^ a * 5 ^ b) ^ 2) + 1).primeFactors, q % 4 = 3 →
        Even (padicValNat q (4 * (3 * n + 1 - (2 ^ a * 5 ^ b) ^ 2) + 1))) :
    ∃ a b c d : ℕ, OMA.S_oeis_a308661.P n a b c d := by
  obtain ⟨a, b, hle, hfac⟩ := h
  obtain ⟨c, d, hcd⟩ := Nat.eq_sq_add_sq_iff.mpr hfac
  refine ⟨a + 1, b, min c d, max c d, Nat.succ_pos a, min_le_max, ?_⟩
  have hmin : min c d ^ 2 + max c d ^ 2 = c ^ 2 + d ^ 2 := by
    rcases le_total c d with hle' | hle'
    · rw [min_eq_left hle', max_eq_right hle']
    · rw [min_eq_right hle', max_eq_left hle']; ring
  calc (2 ^ (a + 1) * 5 ^ b) ^ 2 + min c d ^ 2 + max c d ^ 2
      = 4 * (2 ^ a * 5 ^ b) ^ 2 + (min c d ^ 2 + max c d ^ 2) := by ring
    _ = 4 * (2 ^ a * 5 ^ b) ^ 2 + (4 * (3 * n + 1 - (2 ^ a * 5 ^ b) ^ 2) + 1) := by rw [hmin, ← hcd]
    _ = 12 * n + 5 := by omega

/-- Two-squares prime-factorization reduction on (2000000, 1000000000]. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000000 < n → n ≤ 1000000000 →
    ∃ a b : ℕ, (2 ^ a * 5 ^ b) ^ 2 ≤ 3 * n + 1 ∧
      ∀ q ∈ (4 * (3 * n + 1 - (2 ^ a * 5 ^ b) ^ 2) + 1).primeFactors, q % 4 = 3 →
        Even (padicValNat q (4 * (3 * n + 1 - (2 ^ a * 5 ^ b) ^ 2) + 1))

/-- Two-squares prime-factorization reduction above 1000000000. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000 < n →
    ∃ a b : ℕ, (2 ^ a * 5 ^ b) ^ 2 ≤ 3 * n + 1 ∧
      ∀ q ∈ (4 * (3 * n + 1 - (2 ^ a * 5 ^ b) ^ 2) + 1).primeFactors, q % 4 = 3 →
        Even (padicValNat q (4 * (3 * n + 1 - (2 ^ a * 5 ^ b) ^ 2) + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308661.main := by
  intro h1 h2 n
  apply pos_a_of_exists
  by_cases hle : n ≤ 2000000
  · exact checked n hle
  by_cases hmid : n ≤ 1000000000
  · exact exists_of_fac n (h1 n (by omega) hmid)
  · exact exists_of_fac n (h2 n (by omega))

end OMA.R_oeis_a308661_R1
