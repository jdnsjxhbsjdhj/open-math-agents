import OMAReductions.R_oeis_a284026_R2

namespace OMA.Proof.oeis_a284026_H3

open OMA.S_oeis_a284026 (a cell)

private lemma cell_neg_left (code : ℕ) : ∀ t i j, cell code t (-i) j = cell code t i j
  | 0, i, j => by simp [cell]
  | t + 1, i, j => by
    have h1 : -i + 1 = -(i - 1) := by omega
    have h2 : -i - 1 = -(i + 1) := by omega
    simp only [cell, h1, h2, cell_neg_left code t]
    congr 1; omega

private lemma cell_neg_right (code : ℕ) : ∀ t i j, cell code t i (-j) = cell code t i j
  | 0, i, j => by simp [cell]
  | t + 1, i, j => by
    have h1 : -j + 1 = -(j - 1) := by omega
    have h2 : -j - 1 = -(j + 1) := by omega
    simp only [cell, h1, h2, cell_neg_right code t]
    congr 1; omega

private lemma cell_outside (code : ℕ) (h0 : code.testBit 0 = false) :
    ∀ t i j, t < i.natAbs + j.natAbs → cell code t i j = false
  | 0, i, j, h => by simp [cell]; omega
  | t + 1, i, j, h => by
    simp only [cell]
    rw [cell_outside code h0 t i j (by omega),
        cell_outside code h0 t (i + 1) j (by omega),
        cell_outside code h0 t (i - 1) j (by omega),
        cell_outside code h0 t i (j + 1) (by omega),
        cell_outside code h0 t i (j - 1) (by omega)]
    exact h0

private lemma rule782_bit (c u d e w : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + u.toNat + d.toNat)) =
      let p1 := xor u d
      let g1 := u && d
      let p2 := xor e w
      let g2 := e && w
      let s0 := xor p1 p2
      let c1 := p1 && p2
      let s1 := xor (xor g1 g2) c1
      let s2 := (g1 && g2) || (xor g1 g2 && c1)
      s2 || (!s1 && (s0 || c)) := by
  cases c <;> cases u <;> cases d <;> cases e <;> cases w <;> decide

private lemma xor_true_left (b : Bool) : xor true b = !b := by cases b <;> rfl

private lemma testBit_shl1_zero (x : ℕ) : (x <<< 1).testBit 0 = false := by
  simp

private lemma testBit_shl1_succ (x i : ℕ) : (x <<< 1).testBit (i + 1) = x.testBit i := by
  simp [Nat.testBit_shiftLeft]

private lemma testBit_shr1 (x i : ℕ) : (x >>> 1).testBit i = x.testBit (i + 1) := by
  simp [Nat.testBit_shiftRight, Nat.add_comm]

private lemma testBit_one_succ (i : ℕ) : (1 : ℕ).testBit (i + 1) = false := by
  rw [Nat.testBit_eq_false_of_lt]
  have : 2 ≤ 2 ^ (i + 1) := Nat.le_self_pow (Nat.succ_ne_zero i) 2
  omega

private lemma testBit_zero_eq (x : ℕ) : (if x.testBit 0 then 1 else 0) = x % 2 := by
  have h : x.testBit 0 = (x % 2 != 0) := by
    simp [Nat.testBit, Nat.shiftRight_zero]
  rw [h]
  have hm : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hm with hm | hm <;> simp [hm]

private def getRow : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, j + 1 => getRow xs j

private def buildRows (f : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | j, k + 1 => f j :: buildRows f (j + 1) k

private lemma getRow_buildRows (f : ℕ → ℕ) :
    ∀ (j k m : ℕ), getRow (buildRows f j k) m = if m < k then f (j + m) else 0
  | _, 0, _ => by simp [buildRows, getRow]
  | j, k + 1, 0 => by simp [buildRows, getRow]
  | j, k + 1, m + 1 => by
    show getRow (buildRows f (j + 1) k) m = if m + 1 < k + 1 then f (j + (m + 1)) else 0
    rw [getRow_buildRows f (j + 1) k m]
    by_cases h : m < k
    · rw [if_pos h, if_pos (by omega)]
      congr 1; omega
    · rw [if_neg h, if_neg (by omega)]

private def rowStep (mask c u d : ℕ) : ℕ :=
  let e := c >>> 1
  let w := ((c <<< 1) ||| ((c >>> 1) &&& 1)) &&& mask
  let p1 := u ^^^ d
  let g1 := u &&& d
  let p2 := e ^^^ w
  let g2 := e &&& w
  let s0 := p1 ^^^ p2
  let c1 := p1 &&& p2
  let s1 := (g1 ^^^ g2) ^^^ c1
  let s2 := (g1 &&& g2) ||| ((g1 ^^^ g2) &&& c1)
  (s2 ||| ((mask ^^^ s1) &&& (s0 ||| c))) &&& mask

private lemma rowStep_lt (n c u d : ℕ) : rowStep (2 ^ n - 1) c u d < 2 ^ n := by
  unfold rowStep
  exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)

private lemma rowStep_testBit_lt (n c u d i : ℕ) (hi : i < n) :
    (rowStep (2 ^ n - 1) c u d).testBit i =
      let e := (c >>> 1).testBit i
      let w := (c <<< 1).testBit i || ((c >>> 1).testBit i && (1 : ℕ).testBit i)
      let p1 := xor (u.testBit i) (d.testBit i)
      let g1 := u.testBit i && d.testBit i
      let p2 := xor e w
      let g2 := e && w
      let s0 := xor p1 p2
      let c1 := p1 && p2
      let s1 := xor (xor g1 g2) c1
      let s2 := (g1 && g2) || (xor g1 g2 && c1)
      s2 || (!s1 && (s0 || c.testBit i)) := by
  unfold rowStep
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true, xor_true_left]

private lemma rowStep_testBit_ge (n c u d i : ℕ) (hi : ¬ i < n) :
    (rowStep (2 ^ n - 1) c u d).testBit i = false := by
  unfold rowStep
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false hi, Bool.and_false]

private def stepRows (t : ℕ) (r : List ℕ) : List ℕ :=
  let mask := 2 ^ (t + 2) - 1
  buildRows (fun j =>
    let c := getRow r j
    let u := getRow r (j + 1)
    let d := if j = 0 then u else getRow r (j - 1)
    rowStep mask c u d) 0 (t + 2)

private def sim : ℕ → List ℕ
  | 0 => [1]
  | t + 1 => stepRows t (sim t)

private lemma sim_lt : ∀ t j, getRow (sim t) j < 2 ^ (t + 1)
  | 0, 0 => by decide
  | 0, _ + 1 => by simp [sim, getRow]
  | t + 1, j => by
    simp only [sim, stepRows, getRow_buildRows, Nat.zero_add]
    split
    · exact rowStep_lt (t + 2) _ _ _
    · exact Nat.two_pow_pos (t + 2)

private lemma sim_spec : ∀ t i j, (getRow (sim t) j).testBit i = cell 782 t (i : ℤ) (j : ℤ)
  | 0, 0, 0 => by simp [sim, getRow, cell]
  | 0, 0, j + 1 => by simp [sim, getRow, cell]; omega
  | 0, i + 1, 0 => by simp [sim, getRow, cell, testBit_one_succ]; omega
  | 0, i + 1, j + 1 => by simp [sim, getRow, cell]; omega
  | t + 1, i, j => by
    have h0 : (782 : ℕ).testBit 0 = false := by decide
    simp only [sim, stepRows, getRow_buildRows, Nat.zero_add]
    by_cases hj : j < t + 2
    · rw [if_pos hj]
      by_cases hi : i < t + 2
      · rw [rowStep_testBit_lt (t + 2) _ _ _ i hi]
        have hc : (getRow (sim t) j).testBit i = cell 782 t (i : ℤ) (j : ℤ) := sim_spec t i j
        have hu : (getRow (sim t) (j + 1)).testBit i = cell 782 t (i : ℤ) ((j : ℤ) + 1) := by
          simpa [Nat.cast_add] using sim_spec t i (j + 1)
        have hd : (if j = 0 then getRow (sim t) (j + 1) else getRow (sim t) (j - 1)).testBit i =
            cell 782 t (i : ℤ) ((j : ℤ) - 1) := by
          cases j with
          | zero =>
            simp only [ite_true, Nat.zero_add, Nat.cast_zero, zero_sub]
            rw [cell_neg_right, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl]
            exact sim_spec t i 1
          | succ j' =>
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            rw [show (j' : ℤ) + 1 - 1 = (j' : ℤ) by omega]
            exact sim_spec t i j'
        have he : (getRow (sim t) j >>> 1).testBit i = cell 782 t ((i : ℤ) + 1) (j : ℤ) := by
          rw [testBit_shr1]
          simpa [Nat.cast_add] using sim_spec t (i + 1) j
        have hw : ((getRow (sim t) j <<< 1).testBit i ||
            ((getRow (sim t) j >>> 1).testBit i && (1 : ℕ).testBit i)) =
            cell 782 t ((i : ℤ) - 1) (j : ℤ) := by
          cases i with
          | zero =>
            rw [testBit_shl1_zero, testBit_shr1, show (1 : ℕ).testBit 0 = true by decide]
            simp only [Bool.false_or, Bool.and_true, Nat.cast_zero, zero_sub]
            rw [cell_neg_left, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl]
            exact sim_spec t 1 j
          | succ i' =>
            rw [testBit_shl1_succ, testBit_one_succ]
            simp only [Bool.and_false, Bool.or_false, Nat.cast_add, Nat.cast_one]
            rw [show (i' : ℤ) + 1 - 1 = (i' : ℤ) by omega]
            exact sim_spec t i' j
        dsimp only
        rw [hc, hu, hd, hw, he]
        exact (rule782_bit _ _ _ _ _).symm
      · rw [rowStep_testBit_ge (t + 2) _ _ _ i hi]
        exact (cell_outside 782 h0 (t + 1) (i : ℤ) (j : ℤ)
          (by simp only [Int.natAbs_natCast]; omega)).symm
    · rw [if_neg hj, Nat.zero_testBit]
      exact (cell_outside 782 h0 (t + 1) (i : ℤ) (j : ℤ)
        (by simp only [Int.natAbs_natCast]; omega)).symm

private lemma sum_testBit_nat :
    ∀ (n x : ℕ), ∑ m ∈ Finset.range n, (if x.testBit m then 2 ^ m else 0) = x % 2 ^ n
  | 0, x => by simp [Nat.mod_one]
  | n + 1, x => by
    rw [Finset.sum_range_succ']
    have hshift : ∀ k : ℕ, (if x.testBit (k + 1) then 2 ^ (k + 1) else 0) =
        2 * (if (x / 2).testBit k then 2 ^ k else 0) := by
      intro k
      have htb : x.testBit (k + 1) = (x / 2).testBit k := by
        rw [← testBit_shr1, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [htb, Nat.pow_succ]
      split <;> omega
    simp_rw [hshift, ← Finset.mul_sum, sum_testBit_nat n (x / 2), Nat.pow_zero]
    rw [testBit_zero_eq x, Nat.pow_succ]
    have h1 : x = 2 * (x / 2) + x % 2 := by omega
    have h2 : x / 2 = 2 ^ n * ((x / 2) / 2 ^ n) + (x / 2) % 2 ^ n :=
      (Nat.div_add_mod (x / 2) (2 ^ n)).symm
    have hmod : (x / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have hrem : x % 2 < 2 := Nat.mod_lt _ (by omega)
    have hlt : 2 * ((x / 2) % 2 ^ n) + x % 2 < 2 ^ n * 2 := by omega
    have hdiv : x = (2 ^ n * 2) * ((x / 2) / 2 ^ n) + (2 * ((x / 2) % 2 ^ n) + x % 2) := by
      have h12 : x = 2 * (2 ^ n * ((x / 2) / 2 ^ n) + (x / 2) % 2 ^ n) + x % 2 :=
        h1.trans (congrArg (fun q => 2 * q + x % 2) h2)
      exact h12.trans (by ring)
    have hrhs : x % (2 ^ n * 2) = 2 * ((x / 2) % 2 ^ n) + x % 2 := by
      conv_lhs => rw [hdiv]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact hrhs.symm

private lemma a_eq_sim (n : ℕ) : a n = (getRow (sim n) 0 : ℤ) := by
  unfold a
  have hstep : ∀ k ∈ Finset.range (n + 1),
      (if cell 782 n ((k : ℤ) - (n : ℤ)) 0 then (2 : ℤ) ^ (n - k) else 0) =
        (if (getRow (sim n) 0).testBit (n - k) then (2 : ℤ) ^ (n - k) else 0) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : (k : ℤ) - (n : ℤ) = -(((n - k : ℕ) : ℤ)) := by omega
    rw [hsub, cell_neg_left, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, ← sim_spec]
  rw [Finset.sum_congr rfl hstep]
  have hrefl := Finset.sum_range_reflect
    (fun m => if (getRow (sim n) 0).testBit m then (2 : ℤ) ^ m else 0) (n + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [hrefl]
  have hcast : ∀ m : ℕ,
      (if (getRow (sim n) 0).testBit m then (2 : ℤ) ^ m else 0) =
        ((if (getRow (sim n) 0).testBit m then 2 ^ m else 0 : ℕ) : ℤ) := by
    intro m; split <;> norm_num
  simp_rw [hcast, ← Nat.cast_sum]
  rw [sum_testBit_nat (n + 1) (getRow (sim n) 0), Nat.mod_eq_of_lt (sim_lt n 0)]

private lemma hsim_0 : sim 0 = [1] := rfl
private lemma hsim_1 : sim 1 = [3, 1] := by change stepRows 0 (sim 0) = _; rw [hsim_0]; rfl
private lemma hsim_2 : sim 2 = [7, 1, 1] := by change stepRows 1 (sim 1) = _; rw [hsim_1]; rfl
private lemma hsim_3 : sim 3 = [13, 4, 3, 1] := by change stepRows 2 (sim 2) = _; rw [hsim_2]; rfl
private lemma hsim_4 : sim 4 = [25, 4, 2, 1, 1] := by change stepRows 3 (sim 3) = _; rw [hsim_3]; rfl
private lemma hsim_5 : sim 5 = [59, 21, 2, 1, 3, 1] := by change stepRows 4 (sim 4) = _; rw [hsim_4]; rfl
private lemma hsim_6 : sim 6 = [127, 23, 19, 1, 7, 1, 1] := by change stepRows 5 (sim 5) = _; rw [hsim_5]; rfl
private lemma hsim_7 : sim 7 = [215, 67, 57, 20, 13, 4, 3, 1] := by change stepRows 6 (sim 6) = _; rw [hsim_6]; rfl
private lemma hsim_8 : sim 8 = [407, 73, 41, 30, 9, 4, 2, 1, 1] := by change stepRows 7 (sim 7) = _; rw [hsim_7]; rfl
private lemma hsim_9 : sim 9 = [957, 328, 33, 27, 9, 5, 2, 1, 3, 1] := by change stepRows 8 (sim 8) = _; rw [hsim_8]; rfl
private lemma hsim_10 : sim 10 = [2029, 328, 289, 19, 8, 5, 3, 1, 7, 1, 1] := by change stepRows 9 (sim 9) = _; rw [hsim_9]; rfl
private lemma hsim_11 : sim 11 = [3429, 1112, 937, 278, 10, 5, 3, 4, 13, 4, 3, 1] := by change stepRows 10 (sim 10) = _; rw [hsim_10]; rfl
private lemma hsim_12 : sim 12 = [6437, 1136, 697, 284, 270, 7, 2, 4, 25, 4, 2, 1, 1] := by change stepRows 11 (sim 11) = _; rw [hsim_11]; rfl
private lemma hsim_13 : sim 13 = [15245, 5476, 659, 265, 900, 258, 2, 21, 59, 21, 2, 1, 3, 1] := by change stepRows 12 (sim 12) = _; rw [hsim_12]; rfl
private lemma hsim_14 : sim 14 = [32665, 6116, 5010, 265, 1989, 258, 274, 23, 127, 23, 19, 1, 7, 1, 1] := by change stepRows 13 (sim 13) = _; rw [hsim_13]; rfl
private lemma hsim_15 : sim 15 = [55067, 17317, 14610, 5193, 3429, 1106, 952, 322, 215, 67, 57, 20, 13, 4, 3, 1] := by change stepRows 14 (sim 14) = _; rw [hsim_14]; rfl
private lemma hsim_16 : sim 16 = [103967, 18855, 10579, 7881, 2341, 1138, 748, 458, 150, 73, 41, 30, 9, 4, 2, 1, 1] := by change stepRows 15 (sim 15) = _; rw [hsim_15]; rfl
private lemma hsim_17 : sim 17 = [245271, 84131, 8657, 7048, 2341, 1330, 580, 398, 188, 73, 33, 27, 9, 5, 2, 1, 3, 1] := by change stepRows 16 (sim 16) = _; rw [hsim_16]; rfl
private lemma hsim_18 : sim 18 = [518935, 84641, 73937, 4904, 2149, 1434, 596, 294, 169, 75, 32, 19, 8, 5, 3, 1, 7, 1, 1] := by change stepRows 17 (sim 17) = _; rw [hsim_17]; rfl
private lemma hsim_19 : sim 19 = [876821, 285348, 239731, 71464, 2629, 1422, 596, 290, 169, 90, 40, 22, 10, 5, 3, 4, 13, 4, 3, 1] := by change stepRows 18 (sim 18) = _; rw [hsim_18]; rfl
private lemma hsim_20 : sim 20 = [1646865, 291500, 178546, 73130, 69189, 1934, 596, 298, 173, 114, 56, 28, 14, 7, 2, 4, 25, 4, 2, 1, 1] := by change stepRows 19 (sim 19) = _; rw [hsim_19]; rfl
private lemma hsim_21 : sim 21 = [3899667, 1402813, 168434, 67818, 230471, 66190, 604, 302, 135, 98, 18, 8, 4, 2, 2, 21, 59, 21, 2, 1, 3, 1] := by change stepRows 20 (sim 20) = _; rw [hsim_20]; rfl
private lemma hsim_22 : sim 22 = [8355843, 1568023, 1283234, 67656, 508994, 66180, 67160, 292, 130, 96, 86, 10, 4, 2, 18, 23, 127, 23, 19, 1, 7, 1, 1] := by change stepRows 21 (sim 21) = _; rw [hsim_21]; rfl
private lemma hsim_23 : sim 23 = [14090241, 4434198, 3743402, 1329244, 877674, 279188, 232536, 66852, 130, 36, 212, 78, 4, 18, 56, 66, 215, 67, 57, 20, 13, 4, 3, 1] := by change stepRows 22 (sim 22) = _; rw [hsim_22]; rfl
private lemma hsim_24 : sim 24 = [26607617, 4827412, 2710206, 2017916, 603198, 281244, 170312, 66852, 66754, 44, 400, 110, 84, 18, 44, 74, 406, 73, 41, 30, 9, 4, 2, 1, 1] := by change stepRows 23 (sim 23) = _; rw [hsim_23]; rfl
private lemma hsim_25 : sim 25 = [62783491, 21540117, 2216598, 1805176, 605342, 346760, 176456, 70964, 233162, 66860, 914, 314, 212, 82, 36, 334, 956, 329, 33, 27, 9, 5, 2, 1, 3, 1] := by change stepRows 24 (sim 24) = _; rw [hsim_24]; rfl
private lemma hsim_26 : sim 26 = [132841475, 21671223, 18928514, 1255888, 535690, 346754, 238920, 70972, 511950, 67364, 66514, 314, 132, 90, 292, 326, 2025, 331, 288, 19, 8, 5, 3, 1, 7, 1, 1] := by change stepRows 25 (sim 25) = _; rw [hsim_25]; rfl
private lemma hsim_27 : sim 27 = [224460801, 73051510, 61371170, 18294992, 664586, 351878, 238922, 282664, 879942, 279076, 229746, 65834, 164, 350, 932, 1090, 3433, 1114, 936, 278, 10, 5, 3, 4, 13, 4, 3, 1] := by change stepRows 26 (sim 26) = _; rw [hsim_26]; rfl
private lemma hsim_28 : sim 28 = [421593089, 74624340, 45707810, 18713296, 17704010, 489092, 189786, 290856, 1649986, 281132, 164210, 66314, 65700, 502, 740, 1098, 6445, 1138, 696, 284, 270, 7, 2, 4, 25, 4, 2, 1, 1] := by change stepRows 27 (sim 27) = _; rw [hsim_27]; rfl
private lemma hsim_29 : sim 29 = [998309891, 359116117, 43111074, 17336976, 59024490, 16986772, 183634, 1388588, 3908930, 1399340, 166226, 67146, 230052, 65970, 580, 5470, 15271, 5474, 658, 264, 900, 258, 2, 21, 59, 21, 2, 1, 3, 1] := by change stepRows 28 (sim 28) = _; rw [hsim_28]; rfl
private lemma hsim_30 : sim 30 = [2139095043, 401419607, 328520354, 17312400, 130327674, 16847508, 18074962, 1511468, 8365378, 1561132, 1280338, 66634, 508580, 65818, 70212, 5972, 32738, 6080, 5014, 266, 1988, 258, 274, 23, 127, 23, 19, 1, 7, 1, 1] := by change stepRows 29 (sim 29) = _; rw [hsim_29]; rfl
private lemma hsim_31 : sim 31 = [3607101441, 1135160662, 958329506, 340273808, 224830554, 72700548, 62483794, 21123116, 14101826, 4444716, 3737938, 1328458, 877220, 282974, 244452, 82452, 55138, 17300, 14644, 5198, 3428, 1106, 952, 322, 215, 67, 57, 20, 13, 4, 3, 1] := by change stepRows 30 (sim 30) = _; rw [hsim_30]; rfl
private lemma hsim_32 : sim 32 = [6811549697, 1235823956, 693809826, 516426384, 153265226, 74805892, 48840018, 30076972, 9846082, 4805164, 2689362, 2016586, 599012, 291318, 191136, 116884, 38498, 18836, 10528, 7886, 2340, 1138, 748, 458, 150, 73, 41, 30, 9, 4, 2, 1, 1] := by change stepRows 31 (sim 31) = _; rw [hsim_31]; rfl

end OMA.Proof.oeis_a284026_H3

theorem OMA.solution : OMA.R_oeis_a284026_R2.H3 := by
  intro n hn
  rw [OMA.Proof.oeis_a284026_H3.a_eq_sim n]
  interval_cases n
  · rw [OMA.Proof.oeis_a284026_H3.hsim_0]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_1]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_2]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_3]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_4]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_5]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_6]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_7]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_8]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_9]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_10]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_11]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_12]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_13]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_14]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_15]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_16]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_17]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_18]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_19]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_20]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_21]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_22]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_23]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_24]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_25]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_26]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_27]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_28]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_29]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_30]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_31]; rfl
  · rw [OMA.Proof.oeis_a284026_H3.hsim_32]; rfl
