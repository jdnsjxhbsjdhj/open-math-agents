-- Credit: certificate verification engine adapted from sibling H3 proof
-- Source: proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.lean
import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1

namespace E19Leaf_H3_H2

open Finset E19H21Shared_H3
open scoped Classical

def encode12 (A : Finset (Fin 12)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode12 (mask : Nat) : Finset (Fin 12) :=
  univ.filter (fun i => mask.testBit i.val)

def count12 (mask : Nat) : Nat := mask.bitIndices.length

theorem testBit_encode12_nat (A : Finset (Fin 12)) (j : Nat) :
    (encode12 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

theorem testBit_encode12 (A : Finset (Fin 12)) (i : Fin 12) :
    (encode12 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode12_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

theorem encode12_lt_of_dom {A : Finset (Fin 12)} (hdom : ∀ x ∈ A, x.val < 10) :
    encode12 A < 1024 := by
  change encode12 A < 2 ^ 10
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha]
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (hdom a (mem_insert_self _ _)))
      (ih (fun x hx => hdom x (mem_insert_of_mem hx)))

theorem decode12_dom {mask : Nat} (hlt : mask < 1024) :
    ∀ x ∈ decode12 mask, x.val < 10 := by
  intro x hx
  have ht : mask.testBit x.val = true := (mem_filter.mp hx).2
  by_contra hge
  have := Nat.testBit_lt_two_pow
    (hlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ x.val)))
  rw [this] at ht; contradiction

theorem decode12_encode12 (A : Finset (Fin 12)) : decode12 (encode12 A) = A := by
  ext i; simp [decode12, testBit_encode12]

theorem encode12_injective : Function.Injective encode12 := by
  intro A B eq; simpa only [decode12_encode12] using congrArg decode12 eq

theorem encode12_decode12 {mask : Nat} (lt : mask < 4096) : encode12 (decode12 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode12_nat]
  by_cases hj : j < 12
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

theorem encode12_inter (A B : Finset (Fin 12)) : encode12 (A ∩ B) = encode12 A &&& encode12 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode12_nat, testBit_encode12_nat, testBit_encode12_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

theorem count12_encode12 (A : Finset (Fin 12)) : count12 (encode12 A) = A.card := by
  have eq : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count12, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode12_eq_zero (A : Finset (Fin 12)) : encode12 A = 0 ↔ A = ∅ := by
  have zero : encode12 (∅ : Finset (Fin 12)) = 0 := rfl
  rw [← zero, encode12_injective.eq_iff]

theorem inter12_nonzero_iff (A B : Finset (Fin 12)) :
    (encode12 A &&& encode12 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode12_inter, ne_eq, encode12_eq_zero, nonempty_iff_ne_empty]

theorem encode12_pair (i j : Fin 12) (hne : i ≠ j) : encode12 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode12, fold_insert, hne]

theorem pair12_mask_iff (A : Finset (Fin 12)) :
    A.card = 2 ↔ ∃ i j : Fin 12, i < j ∧ encode12 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode12_pair i j hn⟩
    · exact ⟨j, i, hi, (encode12_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode12_injective (e.trans (encode12_pair i j (ne_of_lt lo)).symm)
    rw [eq, card_pair (ne_of_lt lo)]

def clearBit (x : Nat) : Nat := x &&& (x - 1)

theorem count12_clear (x : Nat) : count12 (clearBit x) = count12 x - 1 := by
  induction x using Nat.binaryRec with
  | zero => simp [count12, clearBit]
  | bit b x ih =>
    cases b
    · by_cases h : x = 0
      · subst x; simp [count12, clearBit]
      have pred : Nat.bit false x - 1 = Nat.bit true (x - 1) := by change 2 * x - 1 = 2 * (x - 1) + 1; omega
      have eq : clearBit (Nat.bit false x) = Nat.bit false (clearBit x) := by
        simp only [clearBit, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count12, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true x - 1 = Nat.bit false x := by change 2 * x + 1 - 1 = 2 * x; omega
      have eq : clearBit (Nat.bit true x) = Nat.bit false x := by
        simp only [clearBit, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count12, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false,
        List.length_cons, List.length_map, Nat.add_sub_cancel]

theorem count12_zero_iff (x : Nat) : count12 x = 0 ↔ x = 0 := by
  constructor
  · intro h; have empty : x.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices x
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count12]

theorem clearBit_zero_iff (x : Nat) : (clearBit x == 0) = true ↔ count12 x ≤ 1 := by
  rw [beq_iff_eq, ← count12_zero_iff, count12_clear]; omega

def eligible12 (F : Finset (Finset (Fin 12))) (A : Finset (Fin 12)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

def stateOf12 (blocks : List Nat) : Finset (Finset (Fin 12)) :=
  blocks.toFinset.image decode12

def quickFits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clearBit (u &&& b) == 0)

def allPairs12 : List Nat := [3,5,9,17,33,65,129,257,513,1025,2049,6,10,18,34,66,130,258,514,1026,2050,12,20,36,68,132,260,516,1028,2052,24,40,72,136,264,520,1032,2056,48,80,144,272,528,1040,2064,96,160,288,544,1056,2080,192,320,576,1088,2112,384,640,1152,2176,768,1280,2304,1536,2560,3072]

theorem mem_allPairs12 (i j : Fin 12) (hij : i < j) :
    2 ^ i.val ||| 2 ^ j.val ∈ allPairs12 := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

def cand3 : List Nat := [7,11,19,35,67,131,259,515,13,21,37,69,133,261,517,25,41,73,137,265,521,49,81,145,273,529,97,161,289,545,193,321,577,385,641,769,14,22,38,70,134,262,518,26,42,74,138,266,522,50,82,146,274,530,98,162,290,546,194,322,578,386,642,770,28,44,76,140,268,524,52,84,148,276,532,100,164,292,548,196,324,580,388,644,772,56,88,152,280,536,104,168,296,552,200,328,584,392,648,776,112,176,304,560,208,336,592,400,656,784,224,352,608,416,672,800,448,704,832,896]
def cand4 : List Nat := [15,23,39,71,135,263,519,27,43,75,139,267,523,51,83,147,275,531,99,163,291,547,195,323,579,387,643,771,29,45,77,141,269,525,53,85,149,277,533,101,165,293,549,197,325,581,389,645,773,57,89,153,281,537,105,169,297,553,201,329,585,393,649,777,113,177,305,561,209,337,593,401,657,785,225,353,609,417,673,801,449,705,833,897,30,46,78,142,270,526,54,86,150,278,534,102,166,294,550,198,326,582,390,646,774,58,90,154,282,538,106,170,298,554,202,330,586,394,650,778,114,178,306,562,210,338,594,402,658,786,226,354,610,418,674,802,450,706,834,898,60,92,156,284,540,108,172,300,556,204,332,588,396,652,780,116,180,308,564,212,340,596,404,660,788,228,356,612,420,676,804,452,708,836,900,120,184,312,568,216,344,600,408,664,792,232,360,616,424,680,808,456,712,840,904,240,368,624,432,688,816,464,720,848,912,480,736,864,928,960]
def cand5 : List Nat := [31,47,79,143,271,527,55,87,151,279,535,103,167,295,551,199,327,583,391,647,775,59,91,155,283,539,107,171,299,555,203,331,587,395,651,779,115,179,307,563,211,339,595,403,659,787,227,355,611,419,675,803,451,707,835,899,61,93,157,285,541,109,173,301,557,205,333,589,397,653,781,117,181,309,565,213,341,597,405,661,789,229,357,613,421,677,805,453,709,837,901,121,185,313,569,217,345,601,409,665,793,233,361,617,425,681,809,457,713,841,905,241,369,625,433,689,817,465,721,849,913,481,737,865,929,961,62,94,158,286,542,110,174,302,558,206,334,590,398,654,782,118,182,310,566,214,342,598,406,662,790,230,358,614,422,678,806,454,710,838,902,122,186,314,570,218,346,602,410,666,794,234,362,618,426,682,810,458,714,842,906,242,370,626,434,690,818,466,722,850,914,482,738,866,930,962,124,188,316,572,220,348,604,412,668,796,236,364,620,428,684,812,460,716,844,908,244,372,628,436,692,820,468,724,852,916,484,740,868,932,964,248,376,632,440,696,824,472,728,856,920,488,744,872,936,968,496,752,880,944,976,992]

def candOfSz : Nat → List Nat
  | 3 => cand3
  | 4 => cand4
  | 5 => cand5
  | _ => []

set_option maxHeartbeats 8000000 in
theorem mem_candOfSz (x s : Nat) (hlt : x < 1024) (hs : s = 3 ∨ s = 4 ∨ s = 5) (hc : count12 x = s) :
    x ∈ candOfSz s := by
  rcases hs with rfl | rfl | rfl
  · have hall : (List.range 1024).all (fun y => !(count12 y == 3) || cand3.contains y) = true := by
      decide +kernel
    have hmem := (List.all_eq_true.mp hall) x (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, List.contains_iff_mem] at hmem
    rcases hmem with hne | hm
    · exact (hne hc).elim
    · exact hm
  · have hall : (List.range 1024).all (fun y => !(count12 y == 4) || cand4.contains y) = true := by
      decide +kernel
    have hmem := (List.all_eq_true.mp hall) x (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, List.contains_iff_mem] at hmem
    rcases hmem with hne | hm
    · exact (hne hc).elim
    · exact hm
  · have hall : (List.range 1024).all (fun y => !(count12 y == 5) || cand5.contains y) = true := by
      decide +kernel
    have hmem := (List.all_eq_true.mp hall) x (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, List.contains_iff_mem] at hmem
    rcases hmem with hne | hm
    · exact (hne hc).elim
    · exact hm

inductive BTree (α : Type) where
  | nil : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .nil, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ => none
  | .node l r, idx =>
      if (idx &&& 1) == 0 then l.get? (idx >>> 1) else r.get? (idx >>> 1)

def posM (w i : Nat) : Nat := (w >>> (4 * i)) &&& 15

def permuteM (pos : Nat → Nat) (mask : Nat) : Nat :=
  (decode12 mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

def permuteMBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 x : Nat) : Nat :=
  (if (x &&& 1) != 0 then b0 else 0) |||
  (if (x &&& 2) != 0 then b1 else 0) |||
  (if (x &&& 4) != 0 then b2 else 0) |||
  (if (x &&& 8) != 0 then b3 else 0) |||
  (if (x &&& 16) != 0 then b4 else 0) |||
  (if (x &&& 32) != 0 then b5 else 0) |||
  (if (x &&& 64) != 0 then b6 else 0) |||
  (if (x &&& 128) != 0 then b7 else 0) |||
  (if (x &&& 256) != 0 then b8 else 0) |||
  (if (x &&& 512) != 0 then b9 else 0)

theorem and_two_pow_ne_zero (x i : Nat) :
    ((x &&& (1 <<< i)) != 0) = x.testBit i := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Bool.eq_iff_iff.mpr; rw [bne_iff_ne, ne_eq]
  constructor
  · intro hne; by_contra hf; apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : i = k
    · subst hik; simp [Bool.eq_false_iff.mpr hf]
    · simp [hik]
  · intro ht h0; have := congrArg (fun t => t.testBit i) h0
    simp [Nat.testBit_and, ht] at this

theorem ite_mask_testBit (x i k d j : Nat) (hk : k = 1 <<< i) :
    ((if (x &&& k) != 0 then 1 <<< d else 0)).testBit j = true ↔ x.testBit i = true ∧ d = j := by
  subst hk; rw [and_two_pow_ne_zero]
  cases x.testBit i <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem testBit_permuteM (pos : Nat → Nat) (x j : Nat) (hx : x < 1024) :
    (permuteM pos x).testBit j = true ↔ ∃ i < 10, x.testBit i = true ∧ pos i = j := by
  have bits (A : Finset (Fin 12)) :
      (A.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin 12 => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
      simp
  rw [permuteM, bits]
  constructor
  · rintro ⟨i, hi, h2⟩
    have ht : x.testBit i.val = true := (mem_filter.mp hi).2
    have hlt : i.val < 10 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ i.val)))
      rw [this] at ht; contradiction
    exact ⟨i.val, hlt, ht, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩

theorem permuteMBits_eq (w x : Nat) (hx : x < 1024) :
    permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4)
      (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) x =
      permuteM (posM w) x := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [testBit_permuteM _ _ _ hx]
  simp only [permuteMBits, Nat.testBit_or, Bool.or_eq_true,
    ite_mask_testBit x 0 1 _ j rfl,
    ite_mask_testBit x 1 2 _ j rfl,
    ite_mask_testBit x 2 4 _ j rfl,
    ite_mask_testBit x 3 8 _ j rfl,
    ite_mask_testBit x 4 16 _ j rfl,
    ite_mask_testBit x 5 32 _ j rfl,
    ite_mask_testBit x 6 64 _ j rfl,
    ite_mask_testBit x 7 128 _ j rfl,
    ite_mask_testBit x 8 256 _ j rfl,
    ite_mask_testBit x 9 512 _ j rfl]
  constructor
  · intro h; rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
    · exact ⟨9, by decide, h⟩
  · rintro ⟨i, hi, h1, h2⟩; interval_cases i <;> simp [h1, h2]

theorem witness_equiv12 (w : Nat)
    (h : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) |||
          (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9)) = 1023) :
    ∃ e : Fin 12 ≃ Fin 12,
      (∀ i : Fin 12, i.val < 10 → (e i).val = posM w i.val) ∧
      (∀ i : Fin 12, i.val < 10 → (e i).val < 10) := by
  have hlt_m : ∀ k < 10, posM w k < 10 := by
    intro k hk; by_contra hge
    have hbit : (1023 : Nat).testBit (posM w k) = false :=
      Nat.testBit_lt_two_pow (by
        have h1 : 2 ^ 10 ≤ 2 ^ posM w k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega)
    have hbit2 : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) |||
          (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9)).testBit (posM w k) = true := by
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      interval_cases k <;> simp
    rw [h] at hbit2; rw [hbit] at hbit2; contradiction
  let f : Fin 10 → Fin 10 := fun i => ⟨posM w i.val, hlt_m i.val i.isLt⟩
  have hsurj : Function.Surjective f := by
    intro j
    have hj : (1023 : Nat).testBit j.val = true := by fin_cases j <;> rfl
    rw [← h] at hj
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rcases hj with (((((((((hk | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk)
    · exact ⟨⟨0, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨1, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨2, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨3, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨4, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨5, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨6, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨7, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨8, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨9, by decide⟩, Fin.ext hk⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  let g : Fin 12 → Fin 12 := fun i =>
    if hi : i.val < 10 then ⟨(f ⟨i.val, hi⟩).val, by have := (f ⟨i.val, hi⟩).isLt; omega⟩ else i
  have hginj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val < 10 <;> by_cases hb : b.val < 10
    · simp only [g, dif_pos ha, dif_pos hb] at hab
      have hv : (f ⟨a.val, ha⟩).val = (f ⟨b.val, hb⟩).val := congrArg (Fin.val (n := 12)) hab
      have := hinj (Fin.ext hv)
      exact Fin.ext (congrArg (Fin.val (n := 10)) this)
    · simp only [g, dif_pos ha, dif_neg hb] at hab
      have hv : (f ⟨a.val, ha⟩).val = b.val := congrArg (Fin.val (n := 12)) hab
      have := (f ⟨a.val, ha⟩).isLt; omega
    · simp only [g, dif_neg ha, dif_pos hb] at hab
      have hv : a.val = (f ⟨b.val, hb⟩).val := congrArg (Fin.val (n := 12)) hab
      have := (f ⟨b.val, hb⟩).isLt; omega
    · simp only [g, dif_neg ha, dif_neg hb] at hab; exact hab
  refine ⟨Equiv.ofBijective g ⟨hginj, Finite.injective_iff_surjective.mp hginj⟩, ?_, ?_⟩
  · intro i hi; change (g i).val = posM w i.val; simp [g, hi, f]
  · intro i hi; change (g i).val < 10; simp [g, hi, f]; exact hlt_m i.val hi

theorem encode12_map_dom (A : Finset (Fin 12)) (e : Fin 12 ≃ Fin 12) (pos : Nat → Nat)
    (hdom : ∀ x ∈ A, x.val < 10) (he : ∀ x : Fin 12, x.val < 10 → (e x).val = pos x.val) :
    encode12 (A.map e.toEmbedding) = permuteM pos (encode12 A) := by
  rw [permuteM, decode12_encode12]
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    have ha10 : a.val < 10 := hdom a (mem_insert_self _ _)
    have hA10 : ∀ x ∈ A, x.val < 10 := fun x hx => hdom x (mem_insert_of_mem hx)
    rw [Finset.map_insert, Equiv.coe_toEmbedding, show encode12 (insert (e a) (A.map e.toEmbedding)) =
        2 ^ (e a).val ||| encode12 (A.map e.toEmbedding) from fold_insert (by simpa using ha),
      fold_insert ha, he a ha10, ih hA10]

def checkColorGo12 : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | x :: xs, code, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11 =>
      let d := code &&& 15
      let next := code >>> 4
      match d with
      | 0  => (c0  &&& x) == 0 && checkColorGo12 xs next (c0  ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 1  => (c1  &&& x) == 0 && checkColorGo12 xs next c0 (c1  ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 2  => (c2  &&& x) == 0 && checkColorGo12 xs next c0 c1 (c2  ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 3  => (c3  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 (c3  ||| x) c4 c5 c6 c7 c8 c9 c10 c11
      | 4  => (c4  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 (c4  ||| x) c5 c6 c7 c8 c9 c10 c11
      | 5  => (c5  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 (c5  ||| x) c6 c7 c8 c9 c10 c11
      | 6  => (c6  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 (c6  ||| x) c7 c8 c9 c10 c11
      | 7  => (c7  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 (c7  ||| x) c8 c9 c10 c11
      | 8  => (c8  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 (c8  ||| x) c9 c10 c11
      | 9  => (c9  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9  ||| x) c10 c11
      | 10 => (c10 &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11
      | _  => (c11 &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x)

def checkColor12 (blocks : List Nat) (col : Nat) : Bool :=
  checkColorGo12 (blocks ++ allPairs12.filter (quickFits blocks)) col 0 0 0 0 0 0 0 0 0 0 0 0

def getAcc12 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat) (k : Fin 12) : Nat :=
  if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else if k.val = 3 then c3 else if k.val = 4 then c4 else if k.val = 5 then c5 else if k.val = 6 then c6 else if k.val = 7 then c7 else if k.val = 8 then c8 else if k.val = 9 then c9 else if k.val = 10 then c10 else c11

theorem getAcc12_upd0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 (c0 ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨0, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨0, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 (c1 ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨1, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨1, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd2 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 (c2 ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨2, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨2, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd3 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 (c3 ||| x) c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨3, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨3, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd4 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 (c4 ||| x) c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨4, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨4, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 (c5 ||| x) c6 c7 c8 c9 c10 c11 k =
      if k = ⟨5, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨5, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd6 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 (c6 ||| x) c7 c8 c9 c10 c11 k =
      if k = ⟨6, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨6, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd7 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 (c7 ||| x) c8 c9 c10 c11 k =
      if k = ⟨7, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨7, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 (c8 ||| x) c9 c10 c11 k =
      if k = ⟨8, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨8, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9 ||| x) c10 c11 k =
      if k = ⟨9, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨9, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11 k =
      if k = ⟨10, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨10, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x) k =
      if k = ⟨11, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨11, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

def colorOf12 (code i : Nat) : Fin 12 :=
  ⟨min 11 ((code >>> (4 * i)) &&& 15), by omega⟩

theorem colorOf12_succ (code i : Nat) :
    colorOf12 code (i + 1) = colorOf12 (code >>> 4) i := by
  apply Fin.ext; simp only [colorOf12]
  rw [show 4 * (i + 1) = 4 + 4 * i by omega, Nat.shiftRight_add]

theorem land_or_zero_left {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (a &&& x) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun t => t.testBit k) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hx : x.testBit k <;> simp_all

theorem land_or_zero_right {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (b &&& x) = 0 := by
  rw [Nat.or_comm] at h; exact land_or_zero_left h

theorem checkColorGo12_step {xs : List Nat} {x next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat}
    {d : Fin 12}
    (hhead : (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 d &&& x) = 0)
    (h1 : ∀ (i : Nat) (hi : i < xs.length),
      ((if colorOf12 next i = d then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 d ||| x
        else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (colorOf12 next i)) &&& xs[i]) = 0)
    (h2 : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf12 next i = colorOf12 next j → (xs[i] &&& xs[j]) = 0) :
    (∀ (i : Nat) (hi : i < (x :: xs).length),
      (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
        (if i = 0 then d else colorOf12 next (i - 1)) &&& (x :: xs)[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < (x :: xs).length) (hj : j < (x :: xs).length),
      i < j → (if i = 0 then d else colorOf12 next (i - 1)) = (if j = 0 then d else colorOf12 next (j - 1)) →
      ((x :: xs)[i] &&& (x :: xs)[j]) = 0) := by
  constructor
  · intro i hi
    cases i with
    | zero => simpa using hhead
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      have hspec := h1 i' hi'
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ]
      split_ifs at hspec with heq
      · rw [heq]; exact land_or_zero_left hspec
      · exact hspec
  · intro i j hi hj hij hcol
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hcol
        have hspec := h1 j' hj'
        rw [if_pos hcol.symm] at hspec
        simpa [List.getElem_cons_zero, List.getElem_cons_succ] using land_or_zero_right hspec
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcol
        simpa [List.getElem_cons_succ] using h2 i' j' hi' hj' (Nat.lt_of_succ_lt_succ hij) hcol

theorem checkColorGo12_spec (xs : List Nat) (code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat)
    (h : checkColorGo12 xs code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 = true) :
    (∀ (i : Nat) (hi : i < xs.length),
      (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (colorOf12 code i) &&& xs[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf12 code i = colorOf12 code j → (xs[i] &&& xs[j]) = 0) := by
  induction xs generalizing code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 with
  | nil => exact ⟨fun _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
  | cons x xs ih =>
    have hcol_eq : ∀ i, colorOf12 code i =
        if i = 0 then ⟨min 11 (code &&& 15), by omega⟩ else colorOf12 (code >>> 4) (i - 1) := by
      intro i; cases i with
      | zero => simp [colorOf12]
      | succ k => simp [colorOf12_succ]
    simp only [hcol_eq]
    simp only [checkColorGo12] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨0, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd0]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨1, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd1]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨2, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd2]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨3, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd3]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨4, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd4]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨5, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd5]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨6, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd6]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨7, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd7]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨8, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd8]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨9, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd9]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨10, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd10]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd11 : 11 ≤ code &&& 15 := by
        have haux : ∀ n : Nat, (n = 0 → False) → (n = 1 → False) → (n = 2 → False) → (n = 3 → False) →
            (n = 4 → False) → (n = 5 → False) → (n = 6 → False) → (n = 7 → False) → (n = 8 → False) →
            (n = 9 → False) → (n = 10 → False) → 11 ≤ n := by
          intro n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
          by_contra hlt; have : n < 11 := by omega
          interval_cases n <;> simp_all
        exact haux (code &&& 15) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨11, by decide⟩ := by
        apply Fin.ext; exact Nat.min_eq_left hd11
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd11]; exact h1 i hi

theorem coloring_of_checkColor12 (blocks : List Nat) (col : Nat)
    (hlt : ∀ x ∈ blocks, x < 4096)
    (hchk : checkColor12 blocks col = true) :
    ∃ c : Finset (Fin 12) → Fin 12, ∀ A B,
      eligible12 (stateOf12 blocks) A → eligible12 (stateOf12 blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let ms := blocks ++ allPairs12.filter (quickFits blocks)
  have hspec := (checkColorGo12_spec ms col 0 0 0 0 0 0 0 0 0 0 0 0 hchk).2
  have hmem : ∀ A, eligible12 (stateOf12 blocks) A → encode12 A ∈ ms := by
    intro A hA
    rcases hA with hF | ⟨hA2, hfit⟩
    · simp only [stateOf12, Finset.mem_image, List.mem_toFinset] at hF
      obtain ⟨x, hx, rfl⟩ := hF
      rw [encode12_decode12 (hlt x hx)]
      exact List.mem_append_left _ hx
    · obtain ⟨i, j, hij, heq⟩ := (pair12_mask_iff A).mp hA2
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨heq ▸ mem_allPairs12 i j hij, ?_⟩)
      rw [quickFits, List.all_eq_true]
      intro u hu
      rw [clearBit_zero_iff, ← encode12_decode12 (hlt u hu), ← encode12_inter, count12_encode12]
      rw [Finset.inter_comm]
      exact hfit (decode12 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  let c : Finset (Fin 12) → Fin 12 := fun A => colorOf12 col (ms.idxOf (encode12 A))
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet heq
  have hmA : encode12 A ∈ ms := hmem A hA
  have hmB : encode12 B ∈ ms := hmem B hB
  let i := ms.idxOf (encode12 A)
  let j := ms.idxOf (encode12 B)
  have hi : i < ms.length := List.idxOf_lt_length_iff.mpr hmA
  have hj : j < ms.length := List.idxOf_lt_length_iff.mpr hmB
  have hgi : ms[i] = encode12 A := List.getElem_idxOf hi
  have hgj : ms[j] = encode12 B := List.getElem_idxOf hj
  have hij : i ≠ j := by
    intro h; apply hne; apply encode12_injective
    have hms : ms[i] = ms[j] := by congr
    exact hgi.symm.trans (hms.trans hgj)
  have hdisj : (encode12 A &&& encode12 B) = 0 := by
    rcases lt_or_gt_of_ne hij with hltij | hgtij
    · rw [← hgi, ← hgj]; exact hspec i j hi hj hltij heq
    · rw [Nat.and_comm, ← hgi, ← hgj]; exact hspec j i hj hi hgtij heq.symm
  exact (inter12_nonzero_iff A B).mpr hmeet hdisj

structure Row where
  blocks : List Nat
  col : Nat
  exts : List Nat

def minBlockSize (blocks : List Nat) : Nat :=
  blocks.foldl (fun acc b => min acc (count12 b)) 5

theorem le_minBlockSize (blocks : List Nat) (k : Nat) (hk : k ≤ 5)
    (hall : ∀ x ∈ blocks, k ≤ count12 x) : k ≤ minBlockSize blocks := by
  have hgen : ∀ (l : List Nat) (init : Nat), k ≤ init →
      (∀ y ∈ l, k ≤ count12 y) → k ≤ l.foldl (fun acc b => min acc (count12 b)) init := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons a l ih =>
      intro init hi ha
      exact ih (min init (count12 a)) (le_min hi (ha a (List.mem_cons_self ..)))
        (fun y hy => ha y (List.mem_cons_of_mem _ hy))
  exact hgen blocks 5 hk hall

def exOfSz : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 9
  | _ => 0

def exOf (b : Nat) : Nat := exOfSz (count12 b)

def sumEx (blocks : List Nat) : Nat :=
  blocks.foldl (fun acc b => acc + exOf b) 0

def unionMask (blocks : List Nat) : Nat :=
  blocks.foldl (· ||| ·) 0

def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlySorted (b :: rest)

theorem nodup_of_isStrictlySorted (l : List Nat) (h : isStrictlySorted l = true) : l.Nodup := by
  have hlt : ∀ (l : List Nat), isStrictlySorted l = true → l.Pairwise (· < ·) := by
    intro xs
    induction xs with
    | nil => intro _; exact List.Pairwise.nil
    | cons a rest ih =>
      cases rest with
      | nil => intro _; exact List.pairwise_singleton _ _
      | cons b tl =>
        intro h1
        simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h1
        have hp := ih h1.2
        refine List.Pairwise.cons ?_ hp
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hytl
        · exact h1.1
        · exact lt_trans h1.1 ((List.pairwise_cons.mp hp).1 y hytl)
  exact (hlt l h).imp (fun hab => ne_of_lt hab)

def degIn (blocks : List Nat) (v : Nat) : Nat :=
  blocks.foldl (fun acc b => if b.testBit v then acc + 1 else acc) 0

def degFits (blocks : List Nat) (b cap : Nat) : Bool :=
  if 10 ≤ cap then true
  else
    (!b.testBit 0 || decide (degIn blocks 0 < cap)) &&
    (!b.testBit 1 || decide (degIn blocks 1 < cap)) &&
    (!b.testBit 2 || decide (degIn blocks 2 < cap)) &&
    (!b.testBit 3 || decide (degIn blocks 3 < cap)) &&
    (!b.testBit 4 || decide (degIn blocks 4 < cap)) &&
    (!b.testBit 5 || decide (degIn blocks 5 < cap)) &&
    (!b.testBit 6 || decide (degIn blocks 6 < cap)) &&
    (!b.testBit 7 || decide (degIn blocks 7 < cap)) &&
    (!b.testBit 8 || decide (degIn blocks 8 < cap)) &&
    (!b.testBit 9 || decide (degIn blocks 9 < cap))

def rowCands (allowSz : List Nat) (degCap : Nat) (blocks : List Nat) : List Nat :=
  let ms := minBlockSize blocks
  let ex := sumEx blocks
  allowSz.flatMap fun s =>
    if s ≤ ms && ex + exOfSz s ≤ 30 then
      (candOfSz s).filter (fun b => quickFits blocks b && degFits blocks b degCap)
    else []

def checkOneExt (rowsCount : Nat) (tree : BTree Row) (blocks : List Nat) (b code : Nat) : Bool :=
  let dest := code >>> 40
  if dest < rowsCount then
    match tree.get? dest with
    | none => false
    | some dst =>
        let w := code
        if ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) |||
            (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9)) == 1023 then
          let img := (b :: blocks).map (permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9))
          img.all (fun x => dst.blocks.contains x) && dst.blocks.all (fun x => img.contains x)
        else false
  else false

def checkExts (rowsCount : Nat) (tree : BTree Row) (blocks : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | b :: bs, code :: cs => checkOneExt rowsCount tree blocks b code && checkExts rowsCount tree blocks bs cs
  | _, _ => false

theorem checkExts_mem (rowsCount : Nat) (tree : BTree Row) (blocks : List Nat) (bs cs : List Nat)
    (h : checkExts rowsCount tree blocks bs cs = true) (b : Nat) (hb : b ∈ bs) :
    ∃ code, checkOneExt rowsCount tree blocks b code = true := by
  induction bs generalizing cs with
  | nil => simp at hb
  | cons x xs ih =>
    cases cs with
    | nil => simp [checkExts] at h
    | cons c cs' =>
      simp only [checkExts, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ⟨c, h.1⟩
      · exact ih cs' h.2 hmem

def checkRow (allowSz : List Nat) (degCap rowsCount : Nat) (tree : BTree Row) (r : Row) : Bool :=
  r.blocks.all (fun x => x < 1024) &&
  isStrictlySorted r.blocks &&
  (if unionMask r.blocks == 1023 && 4 ≤ r.blocks.length then checkColor12 r.blocks r.col else true) &&
  checkExts rowsCount tree r.blocks (rowCands allowSz degCap r.blocks) r.exts

def checkIdx (allowSz : List Nat) (degCap rowsCount : Nat) (tree : BTree Row) (idx : Nat) : Bool :=
  match tree.get? idx with
  | none => false
  | some r => checkRow allowSz degCap rowsCount tree r

def checkRange (allowSz : List Nat) (degCap rowsCount : Nat) (tree : BTree Row) : Nat → Nat → Bool
  | _, 0 => true
  | start, n + 1 => checkIdx allowSz degCap rowsCount tree start && checkRange allowSz degCap rowsCount tree (start + 1) n

theorem checkRange_mem {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row} {start len idx : Nat}
    (h : checkRange allowSz degCap rowsCount tree start len = true) (hlo : start ≤ idx) (hhi : idx < start + len) :
    checkIdx allowSz degCap rowsCount tree idx = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : idx = start
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

theorem checkRange_add {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row} {s s2 a b c : Nat}
    (hs : s + a = s2) (hc : a + b = c)
    (ha : checkRange allowSz degCap rowsCount tree s a = true)
    (hb : checkRange allowSz degCap rowsCount tree s2 b = true) :
    checkRange allowSz degCap rowsCount tree s c = true := by
  subst hs; subst hc
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; simpa using hb
  | succ a ih =>
    rw [Nat.succ_add]; simp only [checkRange, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2 (by rwa [show s + 1 + a = s + (a + 1) by omega])⟩

theorem sumEx_eq_sum_finset (blocks : List Nat) (hnd : blocks.Nodup)
    (hlt : ∀ x ∈ blocks, x < 4096)
    (hsz : ∀ x ∈ blocks, count12 x = 3 ∨ count12 x = 4 ∨ count12 x = 5) :
    sumEx blocks = ∑ B ∈ stateOf12 blocks, (B.card.choose 2 - 1) := by
  have hfold : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc b => acc + exOf b) init = init + (l.map exOf).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [sumEx, hfold, Nat.zero_add]
  have hcard_eq : ∀ x ∈ blocks, exOf x = (decode12 x).card.choose 2 - 1 := by
    intro x hx
    have hcx : (decode12 x).card = count12 x := by
      rw [← count12_encode12, encode12_decode12 (hlt x hx)]
    rw [hcx, exOf]
    rcases hsz x hx with h | h | h <;> rw [h] <;> decide
  have hinj : ∀ a ∈ blocks.toFinset, ∀ b ∈ blocks.toFinset, decode12 a = decode12 b → a = b := by
    intro a ha b hb heq
    have ha' := hlt a (List.mem_toFinset.mp ha)
    have hb' := hlt b (List.mem_toFinset.mp hb)
    rw [← encode12_decode12 ha', ← encode12_decode12 hb', heq]
  rw [stateOf12, Finset.sum_image hinj]
  have hsum : (blocks.map exOf).sum = ∑ x ∈ blocks.toFinset, exOf x := by
    rw [List.sum_toFinset _ hnd]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro x hx
  exact hcard_eq x (List.mem_toFinset.mp hx)

theorem degIn_eq_card_filter (blocks : List Nat) (hnd : blocks.Nodup)
    (hlt : ∀ x ∈ blocks, x < 4096) (v : Fin 12) :
    degIn blocks v.val = ((stateOf12 blocks).filter fun B => v ∈ B).card := by
  have hfold : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc b => if b.testBit v.val then acc + 1 else acc) init =
        init + (l.filter fun b => b.testBit v.val).length := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init; simp only [List.foldl_cons, List.filter_cons]
      cases h : a.testBit v.val
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [↓reduceIte, List.length_cons, ih]; omega
  rw [degIn, hfold, Nat.zero_add]
  have hfilt_nd : (blocks.filter fun b => b.testBit v.val).Nodup := hnd.filter _
  have hinj : ∀ a ∈ (blocks.filter fun b => b.testBit v.val).toFinset,
      ∀ b ∈ (blocks.filter fun b => b.testBit v.val).toFinset, decode12 a = decode12 b → a = b := by
    intro a ha b hb heq
    have ha' := hlt a (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
    have hb' := hlt b (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
    rw [← encode12_decode12 ha', ← encode12_decode12 hb', heq]
  have hset : (stateOf12 blocks).filter (fun B => v ∈ B) =
      ((blocks.filter fun b => b.testBit v.val).toFinset).image decode12 := by
    ext B
    simp only [stateOf12, Finset.mem_filter, Finset.mem_image, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hv⟩
      exact ⟨x, ⟨hx, (Finset.mem_filter.mp hv).2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hbit⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩⟩
  rw [hset, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hfilt_nd]

theorem unionMask_eq_1023_of_card_10 (blocks : List Nat)
    (hlt : ∀ x ∈ blocks, x < 1024)
    (hcard : ((stateOf12 blocks).biUnion id).card = 10) :
    unionMask blocks = 1023 := by
  have hfold : ∀ (l : List Nat) (init j : Nat),
      (l.foldl (· ||| ·) init).testBit j = true ↔ init.testBit j = true ∨ ∃ x ∈ l, x.testBit j = true := by
    intro l
    induction l with
    | nil => intro init j; simp
    | cons a tl ih =>
      intro init j
      simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨x, hx, hxbit⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, Or.inl rfl, h⟩
        · exact Or.inr ⟨x, Or.inr hx, hxbit⟩
      · rintro (h | ⟨x, rfl | hx, hxbit⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hxbit)
        · exact Or.inr ⟨x, hx, hxbit⟩
  have hsub : (stateOf12 blocks).biUnion id ⊆ Finset.univ.filter (fun i : Fin 12 => i.val < 10) := by
    intro v hv
    obtain ⟨B, hB, hvB⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decode12_dom (hlt x (List.mem_toFinset.mp hx)) v hvB⟩
  have hpref_card : (Finset.univ.filter (fun i : Fin 12 => i.val < 10)).card = 10 := by decide
  have heq_set : (stateOf12 blocks).biUnion id = Finset.univ.filter (fun i : Fin 12 => i.val < 10) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hpref_card, hcard])
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [unionMask, hfold, Nat.zero_testBit]
  simp only [Bool.false_eq_true, false_or]
  by_cases hj : j < 10
  · have h1023 : (1023 : Nat).testBit j = true := by interval_cases j <;> rfl
    rw [h1023]; simp only [iff_true]
    have hmem : (⟨j, by omega⟩ : Fin 12) ∈ (stateOf12 blocks).biUnion id := by
      rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    obtain ⟨B, hB, hvB⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨x, List.mem_toFinset.mp hx, (Finset.mem_filter.mp hvB).2⟩
  · have h1023 : (1023 : Nat).testBit j = false :=
      Nat.testBit_lt_two_pow ((by decide : 1023 < 2 ^ 10).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ j)))
    rw [h1023]; simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
    intro x hx
    have hlt_x : x < 2 ^ j := (hlt x hx).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ j))
    rw [Nat.testBit_lt_two_pow hlt_x]; decide

theorem length_eq_card_stateOf12 (blocks : List Nat) (hnd : blocks.Nodup)
    (hlt : ∀ x ∈ blocks, x < 4096) :
    blocks.length = (stateOf12 blocks).card := by
  have hinj : ∀ a ∈ blocks.toFinset, ∀ b ∈ blocks.toFinset, decode12 a = decode12 b → a = b := by
    intro a ha b hb heq
    have ha' := hlt a (List.mem_toFinset.mp ha)
    have hb' := hlt b (List.mem_toFinset.mp hb)
    rw [← encode12_decode12 ha', ← encode12_decode12 hb', heq]
  rw [stateOf12, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd]

theorem get?_some_of_lt {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) : ∃ row, tree.get? idx = some row := by
  have h := hall idx hidx; unfold checkIdx at h
  cases hget : tree.get? idx with
  | none => simp [hget] at h
  | some r => exact ⟨r, rfl⟩

theorem row_colored {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row)
    (hw10 : ((stateOf12 row.blocks).biUnion id).card = 10)
    (hm4 : 4 ≤ (stateOf12 row.blocks).card) :
    ∃ c : Finset (Fin 12) → Fin 12, ∀ A B,
      eligible12 (stateOf12 row.blocks) A → eligible12 (stateOf12 row.blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have h := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hlt1024 : ∀ x ∈ row.blocks, x < 1024 := h.1.1.1
  have hlt4096 : ∀ x ∈ row.blocks, x < 4096 := fun x hx => lt_trans (hlt1024 x hx) (by decide : 1024 < 4096)
  have hnd : row.blocks.Nodup := nodup_of_isStrictlySorted row.blocks h.1.1.2
  have hu : unionMask row.blocks = 1023 := unionMask_eq_1023_of_card_10 row.blocks hlt1024 hw10
  have hlen : 4 ≤ row.blocks.length := by rw [length_eq_card_stateOf12 row.blocks hnd hlt4096]; exact hm4
  have hcol_chk : checkColor12 row.blocks row.col = true := by
    have hcond := h.1.2
    rw [if_pos (by simp [hu, hlen])] at hcond
    exact hcond
  exact coloring_of_checkColor12 row.blocks row.col hlt4096 hcol_chk

theorem step_of_checked {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row)
    (B : Finset (Fin 12)) (hB3 : 3 ≤ B.card) (hBmax : B.card ≤ 5)
    (hBallow : B.card ∈ allowSz)
    (hBdom : ∀ x ∈ B, x.val < 10)
    (hBmin : ∀ U ∈ stateOf12 row.blocks, B.card ≤ U.card)
    (hU35 : ∀ U ∈ stateOf12 row.blocks, 3 ≤ U.card ∧ U.card ≤ 5)
    (hBfit : ∀ U ∈ stateOf12 row.blocks, (B ∩ U).card ≤ 1)
    (hBex : (∑ U ∈ stateOf12 row.blocks, (U.card.choose 2 - 1)) + (B.card.choose 2 - 1) ≤ 30)
    (hBdeg : 10 ≤ degCap ∨ ∀ v ∈ B, ((stateOf12 row.blocks).filter fun U => v ∈ U).card < degCap) :
    ∃ (dest : Nat) (_ : dest < rowsCount) (dst : Row) (_ : tree.get? dest = some dst)
      (e : Fin 12 ≃ Fin 12),
      (∀ x : Fin 12, x.val < 10 → (e x).val < 10) ∧
      stateOf12 dst.blocks = (insert B (stateOf12 row.blocks)).image (Finset.map e.toEmbedding) := by
  have hrow := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow
  have hblks_lt : ∀ x ∈ row.blocks, x < 1024 := hrow.1.1.1
  have hblks_lt4 : ∀ x ∈ row.blocks, x < 4096 := fun x hx => lt_trans (hblks_lt x hx) (by decide : 1024 < 4096)
  have hnd : row.blocks.Nodup := nodup_of_isStrictlySorted row.blocks hrow.1.1.2
  have hbm_lt : encode12 B < 1024 := encode12_lt_of_dom hBdom
  have hBsz345 : B.card = 3 ∨ B.card = 4 ∨ B.card = 5 := by omega
  have hb_in_cand : encode12 B ∈ candOfSz B.card :=
    mem_candOfSz (encode12 B) B.card hbm_lt hBsz345 (count12_encode12 B)
  have hb_le_min : B.card ≤ minBlockSize row.blocks := by
    apply le_minBlockSize row.blocks B.card hBmax
    intro u hu
    have hu_lt := hblks_lt4 u hu
    have hmemU : decode12 u ∈ stateOf12 row.blocks :=
      Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩
    have hc := hBmin (decode12 u) hmemU
    rw [← count12_encode12 (decode12 u), encode12_decode12 hu_lt] at hc
    exact hc
  have hu_sz345 : ∀ x ∈ row.blocks, count12 x = 3 ∨ count12 x = 4 ∨ count12 x = 5 := by
    intro x hx
    have hmemU : decode12 x ∈ stateOf12 row.blocks :=
      Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, rfl⟩
    have ⟨h3, h5⟩ := hU35 (decode12 x) hmemU
    have hcx : (decode12 x).card = count12 x := by rw [← count12_encode12, encode12_decode12 (hblks_lt4 x hx)]
    omega
  have hex_eq : sumEx row.blocks = ∑ U ∈ stateOf12 row.blocks, (U.card.choose 2 - 1) :=
    sumEx_eq_sum_finset row.blocks hnd hblks_lt4 hu_sz345
  have hexB_eq : exOfSz B.card = B.card.choose 2 - 1 := by
    rcases hBsz345 with h | h | h <;> rw [h] <;> decide
  have hex_le30 : sumEx row.blocks + exOfSz B.card ≤ 30 := by rw [hex_eq, hexB_eq]; exact hBex
  have hb_qfits : quickFits row.blocks (encode12 B) = true := by
    rw [quickFits, List.all_eq_true]
    intro u hu
    have hu_lt := hblks_lt4 u hu
    rw [clearBit_zero_iff, ← encode12_decode12 hu_lt, ← encode12_inter, count12_encode12, Finset.inter_comm]
    exact hBfit (decode12 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  have hb_dfits : degFits row.blocks (encode12 B) degCap = true := by
    unfold degFits
    rcases hBdeg with hcap10 | hdeg_lt
    · rw [if_pos hcap10]
    · split_ifs
      · rfl
      · have hbit_ok : ∀ (v : Nat) (hv : v < 10),
            (!(encode12 B).testBit v || decide (degIn row.blocks v < degCap)) = true := by
          intro v hv
          by_cases htv : (encode12 B).testBit v = true
          · simp only [htv, Bool.not_true, Bool.false_or, decide_eq_true_eq]
            have hvB : (⟨v, by omega⟩ : Fin 12) ∈ B := (testBit_encode12 B ⟨v, by omega⟩).mp htv
            have hdeq := degIn_eq_card_filter row.blocks hnd hblks_lt4 ⟨v, by omega⟩
            rw [hdeq]; exact hdeg_lt ⟨v, by omega⟩ hvB
          · have htf : (encode12 B).testBit v = false := Bool.eq_false_iff.mpr htv
            simp [htf]
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbit_ok 0 (by decide), hbit_ok 1 (by decide)⟩, hbit_ok 2 (by decide)⟩,
          hbit_ok 3 (by decide)⟩, hbit_ok 4 (by decide)⟩, hbit_ok 5 (by decide)⟩,
          hbit_ok 6 (by decide)⟩, hbit_ok 7 (by decide)⟩, hbit_ok 8 (by decide)⟩, hbit_ok 9 (by decide)⟩
  have hb_rc : encode12 B ∈ rowCands allowSz degCap row.blocks := by
    unfold rowCands
    rw [List.mem_flatMap]
    refine ⟨B.card, hBallow, ?_⟩
    rw [if_pos (by simp [hb_le_min, hex_le30])]
    exact List.mem_filter.mpr ⟨hb_in_cand, by simp [hb_qfits, hb_dfits]⟩
  obtain ⟨code, hcode⟩ := checkExts_mem rowsCount tree row.blocks (rowCands allowSz degCap row.blocks) row.exts hrow.2 (encode12 B) hb_rc
  unfold checkOneExt at hcode
  dsimp only at hcode
  split at hcode
  · rename_i hdest_lt
    cases hgd : tree.get? (code >>> 40) with
    | none => simp [hgd] at hcode
    | some dst =>
      simp only [hgd] at hcode
      split at hcode
      · rename_i hmask_eq
        rw [beq_iff_eq] at hmask_eq
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcode
        obtain ⟨e, he_pos, he_dom⟩ := witness_equiv12 code hmask_eq
        have hdst_row := hall (code >>> 40) hdest_lt
        simp only [checkIdx, hgd, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdst_row
        have hdst_lt : ∀ x ∈ dst.blocks, x < 1024 := hdst_row.1.1.1
        refine ⟨code >>> 40, hdest_lt, dst, hgd, e, he_dom, ?_⟩
        ext X
        simp only [stateOf12, Finset.mem_image, List.mem_toFinset, Finset.mem_insert]
        constructor
        · rintro ⟨y, hy_dst, rfl⟩
          have hy_img := hcode.2 y hy_dst
          obtain ⟨u, hu_cons, huy⟩ := List.mem_map.mp hy_img
          rcases List.mem_cons.mp hu_cons with rfl | hu_row
          · refine ⟨B, Or.inl rfl, ?_⟩
            apply encode12_injective
            rw [encode12_map_dom B e (posM code) hBdom he_pos,
              ← permuteMBits_eq code (encode12 B) hbm_lt, huy,
              encode12_decode12 (lt_trans (hdst_lt y hy_dst) (by decide : 1024 < 4096))]
          · have hu_lt := hblks_lt u hu_row
            refine ⟨decode12 u, Or.inr ⟨u, hu_row, rfl⟩, ?_⟩
            apply encode12_injective
            rw [encode12_map_dom (decode12 u) e (posM code) (decode12_dom hu_lt) he_pos,
              encode12_decode12 (lt_trans hu_lt (by decide : 1024 < 4096)),
              ← permuteMBits_eq code u hu_lt, huy,
              encode12_decode12 (lt_trans (hdst_lt y hy_dst) (by decide : 1024 < 4096))]
        · rintro ⟨A, hAB | ⟨u, hu_row, rfl⟩, rfl⟩
          · rw [hAB]
            have hm := hcode.1 _ (List.mem_map_of_mem (List.mem_cons_self ..))
            refine ⟨_, hm, ?_⟩
            apply encode12_injective
            rw [encode12_decode12 (lt_trans (hdst_lt _ hm) (by decide : 1024 < 4096)),
              permuteMBits_eq code (encode12 B) hbm_lt,
              encode12_map_dom B e (posM code) hBdom he_pos]
          · have hu_lt := hblks_lt u hu_row
            have hm := hcode.1 _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu_row))
            refine ⟨_, hm, ?_⟩
            apply encode12_injective
            rw [encode12_decode12 (lt_trans (hdst_lt _ hm) (by decide : 1024 < 4096)),
              permuteMBits_eq code u hu_lt,
              encode12_map_dom (decode12 u) e (posM code) (decode12_dom hu_lt) he_pos,
              encode12_decode12 (lt_trans hu_lt (by decide : 1024 < 4096))]
      · contradiction
  · contradiction

theorem reaches_descending_from_seed {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    {initIdx : Nat} (hinit_lt : initIdx < rowsCount)
    {seedBlocks : List Nat} (hinit_get : (tree.get? initIdx).map Row.blocks = some seedBlocks)
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    (J : Finset (Finset (Fin 12))) (J0 : Finset (Finset (Fin 12)))
    (hJ0_sub : J0 ⊆ J)
    (hseed_eq : stateOf12 seedBlocks = J0)
    (hJ0_ge : ∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card)
    (hlarge : ∀ B ∈ J, 3 ≤ B.card)
    (hmax : ∀ B ∈ J, B.card ≤ 5)
    (hallow : ∀ B ∈ J \ J0, B.card ∈ allowSz)
    (hdom : ∀ B ∈ J, ∀ x ∈ B, x.val < 10)
    (hlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1)
    (hsumEx : ∑ B ∈ J, (B.card.choose 2 - 1) ≤ 30)
    (hdeg : 10 ≤ degCap ∨ ∀ v : Fin 12, (J.filter fun U => v ∈ U).card ≤ degCap) :
    ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
      (g : Fin 12 ≃ Fin 12),
      (∀ x : Fin 12, x.val < 10 → (g x).val < 10) ∧
      stateOf12 row.blocks = J.image (Finset.map g.toEmbedding) := by
  suffices h : ∀ k (J : Finset (Finset (Fin 12))),
      (J \ J0).card = k → J0 ⊆ J →
      (∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card) →
      (∀ B ∈ J, 3 ≤ B.card) →
      (∀ B ∈ J, B.card ≤ 5) →
      (∀ B ∈ J \ J0, B.card ∈ allowSz) →
      (∀ B ∈ J, ∀ x ∈ B, x.val < 10) →
      (∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) →
      (∑ B ∈ J, (B.card.choose 2 - 1) ≤ 30) →
      (10 ≤ degCap ∨ ∀ v : Fin 12, (J.filter fun U => v ∈ U).card ≤ degCap) →
      ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
        (g : Fin 12 ≃ Fin 12),
        (∀ x : Fin 12, x.val < 10 → (g x).val < 10) ∧
        stateOf12 row.blocks = J.image (Finset.map g.toEmbedding) from
    h (J \ J0).card J rfl hJ0_sub hJ0_ge hlarge hmax hallow hdom hlin hsumEx hdeg
  intro k
  induction k with
  | zero =>
    intro J hk hsub _ _ _ _ _ _ _ _
    have hJe : J = J0 := by
      apply Finset.Subset.antisymm _ hsub
      intro x hx; by_contra hx0
      have : 0 < (J \ J0).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx0⟩⟩
      omega
    obtain ⟨r0, hr0⟩ := get?_some_of_lt hall hinit_lt
    have hr0b : r0.blocks = seedBlocks := by
      simp only [hr0, Option.map_some, Option.some.injEq] at hinit_get; exact hinit_get
    refine ⟨initIdx, hinit_lt, r0, hr0, Equiv.refl _, fun _ hx => hx, ?_⟩
    rw [hr0b, hseed_eq, hJe]; ext X; simp
  | succ k ih =>
    intro J hk hsub hge hlarge hmax hallow hdom hlin hsumEx hdeg
    have hne_sd : (J \ J0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B, hBsd, hBmin_sd⟩ := Finset.exists_min_image (J \ J0) Finset.card hne_sd
    have hBJ : B ∈ J := (Finset.mem_sdiff.mp hBsd).1
    have hBJ0 : B ∉ J0 := (Finset.mem_sdiff.mp hBsd).2
    let J' := J.erase B
    have hJ'_sub : J' ⊆ J := Finset.erase_subset B J
    have hJ0_sub' : J0 ⊆ J' := fun U hU => Finset.mem_erase.mpr ⟨fun h => hBJ0 (h ▸ hU), hsub hU⟩
    have hsd_eq : J' \ J0 = (J \ J0).erase B := by
      ext X; simp only [J', Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hk' : (J' \ J0).card = k := by
      rw [hsd_eq, Finset.card_erase_of_mem hBsd, hk]; omega
    have hsumEx' : ∑ U ∈ J', (U.card.choose 2 - 1) ≤ 30 :=
      (Finset.sum_le_sum_of_subset hJ'_sub).trans hsumEx
    have hdeg' : 10 ≤ degCap ∨ ∀ v : Fin 12, (J'.filter fun U => v ∈ U).card ≤ degCap := by
      rcases hdeg with h10 | hd
      · exact Or.inl h10
      · exact Or.inr fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hJ'_sub)).trans (hd v)
    obtain ⟨idx, hidx, row, hget, g, hg_dom, hstate⟩ := ih J' hk' hJ0_sub'
      (fun X hX U hU => hge X (Finset.mem_sdiff.mpr ⟨hJ'_sub (Finset.mem_sdiff.mp hX).1, (Finset.mem_sdiff.mp hX).2⟩) U hU)
      (fun X hX => hlarge X (hJ'_sub hX))
      (fun X hX => hmax X (hJ'_sub hX))
      (fun X hX => hallow X (Finset.mem_sdiff.mpr ⟨hJ'_sub (Finset.mem_sdiff.mp hX).1, (Finset.mem_sdiff.mp hX).2⟩))
      (fun X hX => hdom X (hJ'_sub hX))
      (fun X hX Y hY hne => hlin X (hJ'_sub hX) Y (hJ'_sub hY) hne)
      hsumEx' hdeg'
    let Bg := B.map g.toEmbedding
    have hBg_card : Bg.card = B.card := Finset.card_map _
    have hBg3 : 3 ≤ Bg.card := by rw [hBg_card]; exact hlarge B hBJ
    have hBgmax : Bg.card ≤ 5 := by rw [hBg_card]; exact hmax B hBJ
    have hBgallow : Bg.card ∈ allowSz := by rw [hBg_card]; exact hallow B hBsd
    have hBgdom : ∀ x ∈ Bg, x.val < 10 := by
      intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact hg_dom a (hdom B hBJ a ha)
    have hBgmin : ∀ U ∈ stateOf12 row.blocks, Bg.card ≤ U.card := by
      intro U hU; rw [hstate] at hU
      obtain ⟨A, hAJ', rfl⟩ := Finset.mem_image.mp hU
      rw [hBg_card, Finset.card_map]
      by_cases hAJ0 : A ∈ J0
      · exact hge B hBsd A hAJ0
      · exact hBmin_sd A (Finset.mem_sdiff.mpr ⟨hJ'_sub hAJ', hAJ0⟩)
    have hU35 : ∀ U ∈ stateOf12 row.blocks, 3 ≤ U.card ∧ U.card ≤ 5 := by
      intro U hU; rw [hstate] at hU
      obtain ⟨A, hAJ', rfl⟩ := Finset.mem_image.mp hU
      rw [Finset.card_map]; exact ⟨hlarge A (hJ'_sub hAJ'), hmax A (hJ'_sub hAJ')⟩
    have hBgfit : ∀ U ∈ stateOf12 row.blocks, (Bg ∩ U).card ≤ 1 := by
      intro U hU; rw [hstate] at hU
      obtain ⟨A, hAJ', rfl⟩ := Finset.mem_image.mp hU
      have hneBA : B ≠ A := fun heq => (Finset.mem_erase.mp hAJ').1 heq.symm
      rw [← Finset.map_inter, Finset.card_map]
      exact hlin B hBJ A (hJ'_sub hAJ') hneBA
    have hBex : (∑ U ∈ stateOf12 row.blocks, (U.card.choose 2 - 1)) + (Bg.card.choose 2 - 1) ≤ 30 := by
      rw [hstate, Finset.sum_image (fun A _ C _ h => Finset.map_injective g.toEmbedding h)]
      have hcongr : ∑ A ∈ J', ((A.map g.toEmbedding).card.choose 2 - 1) = ∑ A ∈ J', (A.card.choose 2 - 1) := by
        apply Finset.sum_congr rfl; intro A _; rw [Finset.card_map]
      rw [hcongr, hBg_card]
      have hadd := Finset.add_sum_erase J (fun A => A.card.choose 2 - 1) hBJ
      change (∑ A ∈ J.erase B, (A.card.choose 2 - 1)) + (B.card.choose 2 - 1) ≤ 30
      omega
    have hBdeg : 10 ≤ degCap ∨ ∀ v ∈ Bg, ((stateOf12 row.blocks).filter fun U => v ∈ U).card < degCap := by
      rcases hdeg with h10 | hd
      · exact Or.inl h10
      · right; intro v hv
        obtain ⟨a, haB, rfl⟩ := Finset.mem_map.mp hv
        have heq_f : (stateOf12 row.blocks).filter (fun U => g a ∈ U) =
            (J'.filter fun A => a ∈ A).image (Finset.map g.toEmbedding) := by
          ext U; rw [hstate]
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨A, hAJ', rfl⟩, hga⟩
            refine ⟨A, ⟨hAJ', ?_⟩, rfl⟩
            obtain ⟨b, hbA, hgb⟩ := Finset.mem_map.mp hga
            exact (g.injective hgb) ▸ hbA
          · rintro ⟨A, ⟨hAJ', haA⟩, rfl⟩
            exact ⟨⟨A, hAJ', rfl⟩, Finset.mem_map.mpr ⟨a, haA, rfl⟩⟩
        simp only [Equiv.coe_toEmbedding]
        rw [heq_f, Finset.card_image_of_injective _ (Finset.map_injective g.toEmbedding)]
        have hlt_card : (J'.filter fun A => a ∈ A).card < (J.filter fun A => a ∈ A).card := by
          have hmem : B ∈ J.filter (fun A => a ∈ A) := Finset.mem_filter.mpr ⟨hBJ, haB⟩
          have hsub_er : J'.filter (fun A => a ∈ A) = (J.filter fun A => a ∈ A).erase B := by
            ext A; simp only [J', Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hsub_er, Finset.card_erase_of_mem hmem]
          have hpos : 0 < (J.filter fun A => a ∈ A).card := Finset.card_pos.mpr ⟨B, hmem⟩
          omega
        exact lt_of_lt_of_le hlt_card (hd a)
    obtain ⟨dest, hdest, dst, hdst, e, he_dom, hdst_state⟩ :=
      step_of_checked hall hidx hget Bg hBg3 hBgmax hBgallow hBgdom hBgmin hU35 hBgfit hBex hBdeg
    refine ⟨dest, hdest, dst, hdst, g.trans e, fun x hx => he_dom (g x) (hg_dom x hx), ?_⟩
    rw [hdst_state, hstate]
    ext X
    simp only [Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨Y, rfl | ⟨A, hAJ', rfl⟩, rfl⟩
      · refine ⟨B, hBJ, ?_⟩
        ext z; simp only [Bg, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩, fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩⟩
      · refine ⟨A, hJ'_sub hAJ', ?_⟩
        ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩, fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩⟩
    · rintro ⟨A, hAJ, rfl⟩
      by_cases hAB : A = B
      · subst hAB; refine ⟨Bg, Or.inl rfl, ?_⟩
        ext z; simp only [Bg, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩, fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩⟩
      · refine ⟨A.map g.toEmbedding, Or.inr ⟨A, Finset.mem_erase.mpr ⟨hAB, hAJ⟩, rfl⟩, ?_⟩
        ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩, fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩⟩

theorem pullback_coloring_12 (L : Finset (Finset (Fin 12))) (e : Fin 12 ≃ Fin 12)
    (hc : ∃ c : ↑(L.image (Finset.map e.toEmbedding)) → Fin 12,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun A => c ⟨A.1.map e.toEmbedding, Finset.mem_image_of_mem _ A.2⟩, fun A B hne hmeet => ?_⟩
  refine hc ⟨A.1.map e.toEmbedding, Finset.mem_image_of_mem _ A.2⟩
    ⟨B.1.map e.toEmbedding, Finset.mem_image_of_mem _ B.2⟩
    (fun h => hne (Subtype.ext (Finset.map_injective e.toEmbedding (Subtype.mk.inj h)))) ?_
  rw [← Finset.map_inter]; exact hmeet.map


theorem map_triple_eq_decode12 (e : Fin 12 ≃ Fin 12) (a b c : Fin 12) (ia ib ic mask : Nat)
    (ha : (e a).val = ia) (hb : (e b).val = ib) (hc : (e c).val = ic)
    (hm : mask = 2 ^ ia ||| 2 ^ ib ||| 2 ^ ic)
    (_h10 : ia < 10 ∧ ib < 10 ∧ ic < 10) :
    ({a, b, c} : Finset (Fin 12)).map e.toEmbedding = decode12 mask := by
  ext x
  simp only [decode12, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  rw [hm, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Or.inl ha.symm)
    · exact Or.inl (Or.inr hb.symm)
    · exact Or.inr hc.symm
  · rintro ((h | h) | h)
    · exact ⟨a, Or.inl rfl, Fin.ext (ha.trans h)⟩
    · exact ⟨b, Or.inr (Or.inl rfl), Fin.ext (hb.trans h)⟩
    · exact ⟨c, Or.inr (Or.inr rfl), Fin.ext (hc.trans h)⟩

theorem map_quad_eq_decode12 (e : Fin 12 ≃ Fin 12) (a b c d : Fin 12) (ia ib ic id mask : Nat)
    (ha : (e a).val = ia) (hb : (e b).val = ib) (hc : (e c).val = ic) (hd : (e d).val = id)
    (hm : mask = 2 ^ ia ||| 2 ^ ib ||| 2 ^ ic ||| 2 ^ id) :
    ({a, b, c, d} : Finset (Fin 12)).map e.toEmbedding = decode12 mask := by
  ext x
  simp only [decode12, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  rw [hm, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Or.inl (Or.inl ha.symm))
    · exact Or.inl (Or.inl (Or.inr hb.symm))
    · exact Or.inl (Or.inr hc.symm)
    · exact Or.inr hd.symm
  · rintro (((h | h) | h) | h)
    · exact ⟨a, Or.inl rfl, Fin.ext (ha.trans h)⟩
    · exact ⟨b, Or.inr (Or.inl rfl), Fin.ext (hb.trans h)⟩
    · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), Fin.ext (hc.trans h)⟩
    · exact ⟨d, Or.inr (Or.inr (Or.inr rfl)), Fin.ext (hd.trans h)⟩

theorem map_pent_eq_decode12 (e : Fin 12 ≃ Fin 12) (a b c d f : Fin 12) (ia ib ic id i_f mask : Nat)
    (ha : (e a).val = ia) (hb : (e b).val = ib) (hc : (e c).val = ic) (hd : (e d).val = id) (hf : (e f).val = i_f)
    (hm : mask = 2 ^ ia ||| 2 ^ ib ||| 2 ^ ic ||| 2 ^ id ||| 2 ^ i_f) :
    ({a, b, c, d, f} : Finset (Fin 12)).map e.toEmbedding = decode12 mask := by
  ext x
  simp only [decode12, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  rw [hm, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
    Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl ha.symm)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hb.symm)))
    · exact Or.inl (Or.inl (Or.inr hc.symm))
    · exact Or.inl (Or.inr hd.symm)
    · exact Or.inr hf.symm
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨a, Or.inl rfl, Fin.ext (ha.trans h)⟩
    · exact ⟨b, Or.inr (Or.inl rfl), Fin.ext (hb.trans h)⟩
    · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), Fin.ext (hc.trans h)⟩
    · exact ⟨d, Or.inr (Or.inr (Or.inr (Or.inl rfl))), Fin.ext (hd.trans h)⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr rfl))), Fin.ext (hf.trans h)⟩


/-- Finish coloring `L` once `L'` (`L` mapped by `e`) contains seed `J0 = stateOf12 seedBlocks`
and all hypotheses of `reaches_descending_from_seed` hold. -/
theorem close_of_seed {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hLcard : 36 ≤ L.card)
    (hm4 : 4 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hw10 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10)
    (e : Fin 12 ≃ Fin 12)
    (he_dom : ∀ x ∈ (L.filter fun b => 3 ≤ b.card).biUnion id, (e x).val < 10)
    {initIdx : Nat} (hinit_lt : initIdx < rowsCount)
    {seedBlocks : List Nat} (hinit_get : (tree.get? initIdx).map Row.blocks = some seedBlocks)
    (hseed_sub : stateOf12 seedBlocks ⊆ (L.image (Finset.map e.toEmbedding)).filter fun b => 3 ≤ b.card)
    (hseed_ge : ∀ B ∈ ((L.image (Finset.map e.toEmbedding)).filter fun b => 3 ≤ b.card) \ stateOf12 seedBlocks,
      ∀ U ∈ stateOf12 seedBlocks, B.card ≤ U.card)
    (hallow : ∀ B ∈ ((L.image (Finset.map e.toEmbedding)).filter fun b => 3 ≤ b.card) \ stateOf12 seedBlocks,
      B.card ∈ allowSz)
    (hdeg : 10 ≤ degCap ∨ ∀ v : Fin 12, ((L.filter fun b => 3 ≤ b.card).filter fun U => v ∈ U).card ≤ degCap) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine pullback_coloring_12 L e ?_
  let L' := L.image (Finset.map e.toEmbedding)
  let J := L'.filter fun b => 3 ≤ b.card
  have hL'_lin : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    have hne₀ : a₀ ≠ b₀ := fun h => hne (by subst h; rfl)
    rw [← Finset.map_inter, Finset.card_map]; exact hlin a₀ ha₀ b₀ hb₀ hne₀
  have hL'_size : ∀ a ∈ L', 2 ≤ a.card := by
    intro a ha; obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha; simpa using hsize a₀ ha₀
  have hL'_le5 : ∀ a ∈ L', a.card ≤ 5 := by
    intro a ha; obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha; simpa using hle5 a₀ ha₀
  have hJ_eq : J = (L.filter fun b => 3 ≤ b.card).image (Finset.map e.toEmbedding) := by
    ext B; simp only [J, L', Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, haL, rfl⟩, h3⟩; exact ⟨a, ⟨haL, by simpa using h3⟩, rfl⟩
    · rintro ⟨a, ⟨haL, h3⟩, rfl⟩; exact ⟨⟨a, haL, rfl⟩, by simpa using h3⟩
  have hJ_large : ∀ b ∈ J, 3 ≤ b.card := fun b hb => (Finset.mem_filter.mp hb).2
  have hJ_max : ∀ b ∈ J, b.card ≤ 5 := fun b hb => hL'_le5 b (Finset.mem_filter.mp hb).1
  have hJ_dom : ∀ b ∈ J, ∀ x ∈ b, x.val < 10 := by
    intro b hb x hx; rw [hJ_eq] at hb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    exact he_dom x₀ (Finset.mem_biUnion.mpr ⟨b₀, hb₀, hx₀⟩)
  have hJ_lin : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL'_lin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hJ_ex : ∑ b ∈ J, (b.card.choose 2 - 1) ≤ 30 := by
    rw [hJ_eq, Finset.sum_image (fun a _ b _ h => Finset.map_injective e.toEmbedding h)]
    have hcongr : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), ((a.map e.toEmbedding).card.choose 2 - 1) =
        ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) :=
      Finset.sum_congr rfl (fun a _ => by rw [Finset.card_map])
    rw [hcongr]; exact sum_ex_le_30 L hsize hlin hcov hLcard
  have hJ_deg : 10 ≤ degCap ∨ ∀ v : Fin 12, (J.filter fun U => v ∈ U).card ≤ degCap := by
    rcases hdeg with h10 | hd
    · exact Or.inl h10
    · right; intro v
      have heq_f : J.filter (fun U => v ∈ U) =
          ((L.filter fun b => 3 ≤ b.card).filter fun a => e.symm v ∈ a).image (Finset.map e.toEmbedding) := by
        ext U; rw [hJ_eq]; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hv⟩
          obtain ⟨x, hxa, hxe⟩ := Finset.mem_map.mp hv
          have hx : x = e.symm v := by rw [← hxe]; simp
          exact ⟨a, ⟨ha, hx ▸ hxa⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hxa⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, Finset.mem_map.mpr ⟨e.symm v, hxa, by simp⟩⟩
      rw [heq_f, Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
      exact hd (e.symm v)
  obtain ⟨idx, hidx, row, hget, g, _, hstate⟩ :=
    reaches_descending_from_seed hinit_lt hinit_get hall J (stateOf12 seedBlocks)
      hseed_sub rfl hseed_ge hJ_large hJ_max hallow hJ_dom hJ_lin hJ_ex hJ_deg
  have hrow_card : 4 ≤ (stateOf12 row.blocks).card := by
    rw [hstate, Finset.card_image_of_injective _ (Finset.map_injective g.toEmbedding),
      hJ_eq, Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
    exact hm4
  have hrow_w10 : ((stateOf12 row.blocks).biUnion id).card = 10 := by
    have hbi_map : ∀ (S : Finset (Finset (Fin 12))) (φ : Fin 12 ≃ Fin 12),
        (S.image (Finset.map φ.toEmbedding)).biUnion id = (S.biUnion id).map φ.toEmbedding := by
      intro S φ; ext y; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_map, id_eq]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, hy⟩
        obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hy
        exact ⟨x, ⟨A, hA, hxA⟩, rfl⟩
      · rintro ⟨x, ⟨A, hA, hxA⟩, rfl⟩
        exact ⟨A.map φ.toEmbedding, ⟨A, hA, rfl⟩, Finset.mem_map.mpr ⟨x, hxA, rfl⟩⟩
    rw [hstate, hbi_map, Finset.card_map, hJ_eq, hbi_map, Finset.card_map]
    exact hw10
  obtain ⟨c, hc⟩ := row_colored hall hidx hget hrow_w10 hrow_card
  refine ⟨fun A => c (A.val.map g.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hA_elig : eligible12 (stateOf12 row.blocks) (A.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hA3 : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨A.val, Finset.mem_filter.mpr ⟨A.property, hA3⟩, rfl⟩)
    · have hA2 : A.val.card = 2 := by have := hL'_size A.val A.property; omega
      refine Or.inr ⟨by simpa using hA2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hAV : A.val ≠ V := fun h => by rw [h] at hA2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin A.val A.property V hVL' hAV
  have hB_elig : eligible12 (stateOf12 row.blocks) (B.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hB3 : 3 ≤ B.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨B.val, Finset.mem_filter.mpr ⟨B.property, hB3⟩, rfl⟩)
    · have hB2 : B.val.card = 2 := by have := hL'_size B.val B.property; omega
      refine Or.inr ⟨by simpa using hB2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hBV : B.val ≠ V := fun h => by rw [h] at hB2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin B.val B.property V hVL' hBV
  have hne_map : A.val.map g.toEmbedding ≠ B.val.map g.toEmbedding := fun h =>
    hne (Subtype.ext (Finset.map_injective g.toEmbedding h))
  have hmeet_map : (A.val.map g.toEmbedding ∩ B.val.map g.toEmbedding).Nonempty := by
    rw [← Finset.map_inter]; exact hmeet.map
  exact hc _ _ hA_elig hB_elig hne_map hmeet_map



private def rowsCount : Nat := 1165

private def subTree_0 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,56,200,776],0xa3928176496434570810456375382075a916185a239702a95681024,[0x35479683102,0x35497683102,0x37954683102,0x39754683102,0x35479863102,0x35497863102,0x37954863102,0x39754863102,0x37968543102,0x39768543102,0x37986543102,0x39786543102,0x35479683120,0x35497683120,0x37954683120,0x39754683120,0x35479863120,0x35497863120,0x37954863120,0x39754863120,0x37968543120,0x39768543120,0x37986543120,0x39786543120,0x35479683210,0x35497683210,0x37954683210,0x39754683210,0x35479863210,0x35497863210,0x37954863210,0x39754863210,0x37968543210,0x39768543210,0x37986543210,0x39786543210,0x46958473210,0x49658473210,0x46985473210,0x49685473210,0x46958743210,0x49658743210,0x46985743210,0x49685743210]⟩) (.leaf ⟨[15,49,152,194,296,324,546,584,644,769],0xa093847926751464125135260916780295372100834,[0x4728967542130]⟩)) (.leaf ⟨[15,81,162,324,392,560,584,644,770],0xa09682746975383426539092658139106952532110074,[0x3ae9865743210]⟩)) (.node (.leaf ⟨[15,82,168,292,529,580,642,776],0xa6908174463525483456783197298517690627323011024,[0x2a19648750213,0x2b19587461023,0x2b29758460213,0x2b39874652103,0x2b49685471320,0x2b59785462130,0x2b69876543210]⟩) (.leaf ⟨[15,98,164,328,400,529,580,648,770],0xa4908675642564742893768260b185305279203131104,[0x3658976543120,0x37a8697453102,0x4179876543210]⟩))) (.node (.node (.node (.leaf ⟨[15,52,324,392,529,584,672,770],0xa8948671632574542877390926501258630598630211034,[0x1ab9658742103,0x1a99865742103,0x1a49687543102,0x1d99758462130,0x1da9784562130,0x1db9658742130,0x1dc9786543120,0x1dd9687453210]⟩) (.leaf ⟨[15,84,152,193,292,328,386,552,578,644,769],0xa39182786458754762b3927168603956013201034,[0x4899876543201,0x48b9876543210]⟩)) (.leaf ⟨[15,152,194,296,324,532,546,584,896],0xa09285736152484376b39267715960173582423510014,[0x38c9876543210,0x39c9678453210,0x3c29876453210,0x39c9768543120,0x3c29786543120,0x3f18975463120,0x3f18795643210,0x3f48579463210]⟩)) (.node (.leaf ⟨[15,88,164,296,386,532,648,832],0xa2968471698543345670392785137607063152805121024,[0x3399874653210,0x30d8795463210,0x1e08965473201,0x3249867543210,0x2339765843201,0x3018796543210,0x3548974653210,0x34e5978643120,0x2689865743120]⟩) (.leaf ⟨[15,161,208,290,328,388,548,578,648,784],0xa294807169543477369625851608069751530302214,[0x4568974653210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,200,276,548,577,642,776],0xa49083751642574864a821936752678165307021951230304,[0x1009746851302,0xfa9687453102,0x1039587642103,0x1239856742103,0x1149876542103,0x1009764851320,0xfa9678453120,0x1039578642130,0x1239865742130,0x1149867542130,0x12c9754863210,0x12d9548763201,0x12d9584763210,0x12e9857643201,0x12e9875643210]⟩) (.leaf ⟨[15,49,82,104,152,292,386,580,641,776],0xa29583706414578148763926a710380371532002564,[0x4747958643102,0x4749756843120]⟩)) (.leaf ⟨[15,164,200,296,336,532,545,578,896],0xa09782746658148353679213319576805672321502104,[0x3e28694571302,0x3cd9754861320,0x3b48596471230]⟩)) (.node (.leaf ⟨[15,164,336,392,552,580,641,770],0xa4938270691564547689370827371853960587103121204,[0x3099685743201,0x31c9568741203,0x1e28965743102,0x2f69865743210,0x2e39785462130,0x3199758642130,0x31a9687542130]⟩) (.leaf ⟨[15,56,97,162,324,392,584,644,770],0xa0918477692574345628639237815a506239312506104,[0x40e8695743120,0x4078967543210,0x3f79876543210,0x40f7869542130,0x3a57698543210]⟩))) (.node (.node (.leaf ⟨[15,168,336,386,529,584,644,800],0xa09488776125414939356527968316587609a3713252004,[0x2169658743102,0x2319687543102,0x2409854762031,0x25a9857643120,0x25f9654872301,0x2629658742310]⟩) (.leaf ⟨[15,162,273,328,388,548,577,648,770],0xa09984756175242465831387627031298096523130104,[0x4289876542130,0x41b9867452301,0x3f69875643210,0x4299857643210,0x3cb8796453120]⟩)) (.node (.leaf ⟨[15,196,290,321,392,560,584,642,772],0xa4908271635945468993676271815a701582532013204,[0x3619876543210,0x37b9785642130,0x3969867542130]⟩) (.leaf ⟨[15,49,194,276,328,416,552,592,644,770],0xa490857367541439386627381672057693120215084,[0x4678957642310,0x4679875463210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,321,392,536,608,642,772],0xa694817263759404258353969285173157868056293201014,[0xa19847653102,0x829876453102,0xa29876542103,0x9a9874653120,0xa39758462130,0xa49875463120,0xa59865742130,0xa69854763210,0xa79758462301,0xa89785463210,0xa99785642310,0xaa9687542310,0xab9784653120,0x928945763201,0xac9687453120]⟩) (.leaf ⟨[15,81,200,280,290,388,552,580,642,769],0xa093857264459884637b39260719560825231102014,[0x47c8795643012,0x47e9875643210,0x4537894653120]⟩)) (.leaf ⟨[15,162,200,276,322,536,577,644,800],0xa49582740635414672732892576178807563132530104,[0x3d09845761302,0x3c99586472103,0x3778976540213,0x3d18759641320,0x36d8549763210]⟩)) (.node (.leaf ⟨[15,84,328,416,529,546,648,772],0xa6918572684457046389365720981563730785131022014,[0x2a99857643102,0x2fc9786453102,0x2bd9784562130,0x1c68954672130,0x2ab9786543120,0x2fb9854763210]⟩) (.leaf ⟨[15,88,193,274,296,388,548,578,648],0xa59487372630564146876382799158708523203012154,[0x4408697543210,0x3f79568473012,0x3fa9876543102,0x4016895742130,0x36c5694873210]⟩))) (.node (.node (.leaf ⟨[15,145,296,448,530,584,672,772],0xa7948670625334678935212096551938780275934102014,[0x1fa9568743102,0x20a9658743120,0x2169864752310,0x2109768452310,0x2159857643210,0x2189658743210]⟩) (.leaf ⟨[15,98,196,328,416,530,545,648,772],0xa190847863755479a1938662903165201853506232104,[0x40d9768543210,0x3668795642301,0x3668975643201,0x3c88675942310,0x3c88765943210]⟩)) (.node (.leaf ⟨[15,146,290,328,388,548,592,648,769],0xa59481786525640478937572063169608731203131024,[0x35f9864750312,0x3609857643201,0x3619875641302,0x3629786452103,0x3639854763210,0x3648796543210]⟩) (.leaf ⟨[15,104,152,273,292,448,530,580,672,776],0xa190837466584527392062165735026175430213104,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,104,196,280,546,648,772],0xa394817996478524247536536279b13658705682311200014,[0x15e9765843210,0x1549678543210,0x1649687543210,0x11d9876453201,0x16d8596743201,0x15f9865743210,0x1657968543201,0x12f9768543201,0x1667986543201,0x1759568743210,0x1889586743210,0x1857968543210,0x1897986543210,0x1869754863210,0x18a7495863210,0xe79658473210,0x18b6985743210]⟩) (.leaf ⟨[15,52,146,200,296,324,385,536,608,644,770],0xa2948375605414589382719360728305161320274,[0x4828579462310]⟩)) (.leaf ⟨[15,200,273,352,388,548,578,656,776],0xa69481776254048193878296310675507816132053204,[0x3c47895642301,0x3b69876542310,0x3be8795643210,0x3e89768452310,0x3eb9875643210]⟩)) (.node (.leaf ⟨[15,200,273,296,324,536,546,644],0xa2958487646735421438793026561725970351810631204,[0x3436849753102,0x3466895743102,0x2a89768453201,0x3468659473120,0x3438694573120,0x2a87986543210,0x3237654982310,0x3475649783201,0x3476594873210]⟩) (.leaf ⟨[15,49,194,292,321,392,552,580,656,770],0xa4908675625843468b3758250916770635210123014,[0x4539768453120]⟩))) (.node (.node (.leaf ⟨[15,152,292,328,530,552,580,896],0xa0958174682547346219382597136096019358723651004,[0x1d19854763210,0x1b59857463210,0x2529865473210,0x1e69857643201,0x25b9875643201,0x2439876543201,0x2689857643210,0x2769875643210,0x2739687453120,0x2799648753210,0x27a9587643210]⟩) (.leaf ⟨[15,162,273,324,392,548,584,641,770],0xa09482716475a98465739360526a31896058532110204,[0x4059867542103,0x4319876542130,0x4329785642310,0x4029875643120,0x4339857642310,0x37a7896453012]⟩)) (.node (.leaf ⟨[15,84,168,328,388,536,577,642,800],0xa09786746585a14682933267510763205397321512004,[0x3a39746853102,0x3a69785463102,0x3a58956473102,0x36c9764853120,0x37f8975463120,0x35d9658743120]⟩) (.leaf ⟨[15,82,164,276,352,392,546,584,656,769],0xa693847168758499386521301962037615203127054,[0x4636754980213,0x46c8796542103,0x46d6754983210]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,152,296,584,642,772],0xa394827686751578404a5395372903661392890523167102014,[0x539874653210,0x559786453120,0x569875463210,0x439685473021,0x559876543210,0x569785643120,0x439865743201,0x579687453021,0x579867543201,0x5e9876543210,0x599584673120,0x5a9587463120,0x5f9875463120,0x609587643120,0x619867543120,0x599854763210,0x609857463210,0x5a9857643210,0x5f9785643210,0x619687453210,0x629548763210,0x349654873210,0x638957463210,0x638597643120,0x647986543210]⟩) (.leaf ⟨[15,50,100,152,296,448,529,584,642,772],0xa295847166548340703921581737065833051216024,[0x4697596843021]⟩)) (.leaf ⟨[15,97,148,296,448,546,592,648,772],0xa79186736458247993580276516083805936310220514,[0x3858967453201,0x3bb8965473120]⟩)) (.node (.leaf ⟨[15,196,296,322,530,545,648,772],0xa4918274367956404681373525219819760538731252004,[0x28b9867541230,0x2b79784653201,0x2ca9854672013,0x2e58975643102,0x2ea9875642130,0x2eb9854762310,0x2ec9857463120,0x2ed9847652130,0x2ee9784653210,0x1c88975463120]⟩) (.leaf ⟨[15,104,148,304,448,545,578,648,772],0xa49582716754046793283289819063607852012331504,[0x3cd8759643102,0x39f7695843120]⟩))) (.node (.node (.leaf ⟨[15,194,324,392,529,584,644,800],0xa7968473625948435911370026791853650917803522104,[0x1ca9768542301,0x1ca9786543201,0x1dc9876543210,0x1e38967453210,0x1e69867542310,0x1e69876543210,0x1f18769542310,0x1f18796543210]⟩) (.leaf ⟨[15,84,146,296,448,546,577,648,772],0xa09386746754124613937582365179106587513220804,[0x3fd9876543210,0x3668967451203,0x3af9785642013,0x3d38795642310]⟩)) (.node (.leaf ⟨[15,152,194,296,324,584,672,784],0xa4998274366540472835208967185391062357831210054,[0x33a9654873102,0x3168569473012,0x3168659743102,0x1d77986543102,0x3569564783120,0x3569654873210,0x2898549763210]⟩) (.leaf ⟨[15,84,168,289,328,388,536,548,704,770],0xa294857063541468293827163896072530165321074,[0x4508796543201,0x4609865743210,0x45f9786453210,0x4619658743210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,304,448,529,546,580,648],0xa795846746354814570315769238602179388061292103024,[0x14b9647850123,0x14b9674851023,0x14b9647580132,0x14b9674581032,0x14b9685472301,0x14b9685742310,0x14b9658473201,0x14b9658743210]⟩) (.leaf ⟨[15,84,162,200,280,292,385,530,552,644,832],0xa1938472665404838352917370658103252161074,[0x4828964753210,0x4835968743201]⟩)) (.leaf ⟨[15,97,164,336,392,532,584,642,800],0xa8978479632504565387b267310578607583320112014,[0x36a9784562301,0x3e29654871230,0x3e78745963201]⟩)) (.node (.leaf ⟨[15,145,168,280,322,548,584,896],0xa6918472657594347860352783991568280267331005214,[0x3248795643102,0x2437984653102,0x3247984563021,0x2439875463021,0x3249876453210,0x2438796543210,0x3259658743210]⟩) (.leaf ⟨[15,50,152,194,292,328,552,580,896],0xa09482786758464753533259915610276538316200124,[0x4108679543210,0x36f8975643210,0x36c9876543210,0x4227659843210,0x3c86795843210]⟩))) (.node (.node (.leaf ⟨[15,50,324,392,532,552,704,770],0xa492807163568454a389376829771656089531732011024,[0x20b9857461320,0x2239875463210,0x1c69856472310,0x2239857642310,0x20b9875643120,0x1c69865743210,0x26a9785642310,0x26a9758463210]⟩) (.leaf ⟨[15,56,162,328,388,529,580,648,770],0xa097847865254313429713527091a8609328523110064,[0x4079867543210,0x41c8975643120,0x42a8697543210,0x42f9768452130,0x3d98697453210]⟩)) (.node (.leaf ⟨[15,200,276,321,416,560,578,644,776],0xab9084786154248173696279316587508176132023504,[0x3807895462301,0x3829785462310,0x3999857642310]⟩) (.leaf ⟨[15,50,145,196,289,328,536,548,578,896],0xa6948277605435478b3679253310580753210120164,[0x45d9864572301,0x45d9684753201]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,328,388,532,578,648,800],0xa796847163250484952193873276017896501268733250104,[0x989876543210,0x749867453210,0x889876452310,0xb19876452310,0x9d9867543210,0xbd9876543210,0x7b9876543210,0xde9876543210,0xd29876452310,0xe49867453210,0xe59875643120,0xe69857642310,0xe79854763210,0xe89847653210,0xe99784652310,0xea9786453210,0xeb9786543210]⟩) (.leaf ⟨[15,82,104,164,280,448,529,546,648,772],0xa695847064254341783925671651028761235300124,[0x4537965843201]⟩)) (.leaf ⟨[15,196,289,322,392,530,584,672,772],0xa19784706654546839237192078163306572325002114,[0x3629867543210,0x3689786543210,0x3d99876542310,0x3d39876543210,0x3d88769542310]⟩)) (.node (.leaf ⟨[15,100,336,392,529,552,644,770],0xa0948172645756434289376825751683060783223150104,[0x3099684753102,0x1a08954762103,0x2ed9687452103,0x2f49845762130,0x2ce9875462130,0x30c9875643120,0x2ff9876542130,0x3139584763201]⟩) (.leaf ⟨[15,88,168,193,274,292,580,642,776],0xa495887436725646412313b2579127705398230101054,[0x4449687543210,0x41d9567483012,0x41d9576843102,0x43a8659743120,0x43a8695473210,0x38c9654873210]⟩))) (.node (.node (.leaf ⟨[15,161,324,392,548,584,656,770],0xa4928378647542041536398125991a08650369752100314,[0x21d9687453201,0x21b9875463201,0x2469874653120,0x2029867453210,0x2249867543210,0x1e39786543120,0x2479874653210,0x2489758642310,0x2499864753210]⟩) (.leaf ⟨[15,164,200,352,400,532,545,578,776],0xa791847686250456538792a7316579605398021323104,[0x36a8749562103,0x3cd8745961230,0x3d68754963201]⟩)) (.node (.leaf ⟨[15,196,273,328,416,532,608,648,770],0xa59481726650467893058257715823306851024131204,[0x37e9865743120,0x3808769453120,0x3829786453120,0x3709865743210]⟩) (.leaf ⟨[15,100,168,273,322,388,530,584,641,800],0xa3958071649524573b3066218816770364250321104,[0x4647698543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,152,296,448,584,672,784],0xa894807367542481931207856961235087506917235312064,[0x19d7984653102,0x19d9786453102,0x19d9876543102,0x19d7984653120,0x19d9786453120,0x19d9876543120,0x19d7984653210,0x19d9786453210,0x19d9876543210,0x19e9758643210]⟩) (.leaf ⟨[15,84,152,224,292,328,386,552,578,644,784],0xa897857264564193b231671065879231022103054,[0x4869876543210,0x4889876543210]⟩)) (.leaf ⟨[15,100,152,296,448,546,584,644,784],0xa39580716458743983926861739520635871015221604,[0x3d69756843210,0x3a98769453201,0x3999685743210,0x3ed8759463210]⟩)) (.node (.leaf ⟨[15,104,193,280,388,578,648,800],0xa09389756445a1476298362573871652020678312305104,[0x3248756943012,0x2359768543012,0x32c9756843120,0x30d8796543120,0x2dd7695843120,0x33e7965843210,0x2fa7869543210,0x1d19876543210,0x1ee6795843201]⟩) (.leaf ⟨[15,100,152,273,296,448,532,584,672,770],0xa69482716855487b392657165233051760421312004,[0x4569754863120,0x45c9758463120]⟩))) (.node (.node (.leaf ⟨[15,164,336,392,530,552,704,772],0xa0978472685641493538792183125796013857253261004,[0x1d29874653210,0x2539785463210,0x2629876543201,0x1f18975643201,0x2779768543210,0x26c8975643210]⟩) (.leaf ⟨[15,194,304,328,388,530,548,577,648],0xa09584674625473412736892568163102587231531004,[0x4388695471032,0x4338695741302,0x4368659471320]⟩)) (.node (.leaf ⟨[15,200,273,324,416,548,578,656,776],0xa49085716754248193676289317680806173132023504,[0x3648967543201,0x3a49875642310,0x3a98974653201,0x3aa8769543210]⟩) (.leaf ⟨[15,56,200,274,324,416,546,592,644,776],0xa490817366545469382707185201658375320213014,[0x46d8975463210,0x46d9857643210]⟩)))))))

private def subTree_1 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,530,548,584,896],0xa495817063975a34641058930a2732658a2198768057621921034,[0x59654870321,0x59658473021,0x69685471032,0x69865471032,0x59658743201,0x69685741302,0x69865741302,0x69687543102,0x69867543102,0x79658742130,0x89684751230,0x89864751230,0x89687452130,0x89867452130,0x79658472310,0x89684571320,0x89864571320,0x89687542310,0x89867542310,0x79654873210,0x89685473120,0x89865473120,0x89685743210,0x89865743210,0x99548763210,0xa9584761320,0xa9854761320,0xa9587463120,0xa9857463120,0xa9587643210,0xa9857643210]⟩) (.leaf ⟨[15,52,104,194,280,388,545,580,648,770],0xa096847862754834125235291371035785632100164,[0x4719578643210,0x4749687542310,0x4737968543210]⟩)) (.leaf ⟨[15,81,162,328,388,548,578,648,784],0xa19482736465987462031892058153506237052317014,[0x3739875642310,0x3b89864753210]⟩)) (.node (.leaf ⟨[15,100,296,386,530,584,644,769],0xa8908471643654824765373083259918750972131202104,[0x28b9854763012,0x2b79857462013,0x2b19875461032,0x2b89875642103,0x2b99687541203,0x2ba9865471320,0x2bb9785463120,0x2bc9684752130,0x2bd9687451230,0x1a98957463120]⟩) (.leaf ⟨[15,88,168,276,448,548,577,642,776],0xa09488726356414627639237719083507628253110054,[0x43b9748653201,0x35d8697453102,0x3db8957643102,0x4179784653210,0x36e8579643120,0x3d98975643120]⟩))) (.node (.node (.node (.leaf ⟨[15,52,324,392,529,552,704,770],0xa6958471625934742039375825901658930658732011064,[0x1de9658742103,0x1da9685743102,0x1df9865743102,0x1a89758461230,0x19f9785462130,0x1ac9758642130,0x1a59785643120,0x1e09758463210]⟩) (.leaf ⟨[15,50,84,152,292,328,386,552,578,644,769],0xa29384786175241476b3926150638213065200534,[0x48b9857641320,0x48b8975643120,0x48b9876543210,0x4846598743210]⟩)) (.leaf ⟨[15,98,200,292,400,530,552,644,832],0xa79084726853647953709258316810659873302521104,[0x39d9756841320,0x3c39678543120,0x3649685742310,0x3f29758462310]⟩)) (.node (.leaf ⟨[15,104,146,292,392,536,644,832],0xa4908671658524246977392755167893075126830121304,[0x34c9874653210,0x32c9867453201,0x1ce8975463201,0x30e8795643201,0x1e89865743201,0x3028796543201,0x26a9865743210,0x3559758463210]⟩) (.leaf ⟨[15,168,196,290,336,385,548,578,656,776],0xa095847267546419387826931681067851253302104,[0x4527984653012,0x45e8976541230]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,164,328,529,578,648,772],0xa091847256325841647983936282713156707068a93125004,[0xf89768543201,0x1109875643201,0x1139687453102,0x1249876453102,0xf79867543210,0x1129687452130,0x1049867453120,0x11c9867543120,0x1269876542130,0x12f9678452310,0x11d9875643210,0x1309758643210,0x1319864753201,0x1329687453210,0x1339875463201]⟩) (.leaf ⟨[15,49,82,104,152,292,385,580,642,776],0xa394857063475461472938236617820675211002534,[]⟩)) (.leaf ⟨[15,196,296,321,400,532,608,648,770],0xa09485736854148673a99261619570206837312521004,[0x3e08975643201,0x3b57895643102,0x3b69854763120,0x3b59758461230,0x3e38795642130,0x3e49758463210]⟩)) (.node (.leaf ⟨[15,164,336,392,545,584,642,772],0xa4908371642547648539367829171658050763932011204,[0x2e38796453201,0x31a8697543201,0x2db9875642310,0x3199867543120,0x1c08975641230,0x2f99875643210]⟩) (.leaf ⟨[15,56,100,194,289,392,584,644,784],0xa69284736405421498539257815672701695032130164,[0x4147649583102,0x4107694583102,0x3d59567843210]⟩))) (.node (.node (.leaf ⟨[15,145,352,392,546,584,644,784],0xa4918570682543457738662591091627880572623100314,[0x2569857463120,0x2329786543120,0x25c9854762310,0x2619857462301,0x2579854763120]⟩) (.leaf ⟨[15,56,200,274,388,546,580,641,776],0xa19084726435987746956392a05138807163523012014,[0x3f79687453201,0x4239578643102,0x4289875643102,0x4259876543201,0x39a8957643210]⟩)) (.node (.leaf ⟨[15,200,290,321,388,548,578,656,776],0xa69485716854224081739632790127901675235013604,[0x3609876541320,0x37c8795643210,0x3979768452310,0x3949875643210,0x37d9758643120]⟩) (.leaf ⟨[15,49,200,280,324,416,552,592,644,770],0xa493817568540467392076153782056870321215034,[0x4679785463120,0x4677958643120]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,321,392,536,578,644,800],0xa493817268059454623793768275107156896075382301014,[0xad9854763102,0x839875463102,0xae9875642103,0xaf9854763120,0xb09785463120,0xb19865472130,0xb29785642130,0x9b9874653210,0xa39867453210,0xb39875463210,0xb49857642310,0xb59857643021,0xb69847653021,0xb79784653210,0xb89786453210,0xb99786543210]⟩) (.leaf ⟨[15,52,200,280,322,388,552,580,642,769],0xa490827166574854083933281077065321372526014,[0x47c7968453210,0x4739876453210,0x4738967543210,0x47c9786543210]⟩)) (.leaf ⟨[15,196,274,328,416,548,578,648,769],0xa09281756458346592930772688196608271523131004,[0x3b19876543210,0x3cb7968543021,0x3777896543102,0x3d29758643102,0x3d19865743210,0x3938759643210]⟩)) (.node (.leaf ⟨[15,200,324,416,532,545,642,776],0xa49681786a0545472367381326791072820a85925103104,[0x2aa9867543201,0x1a98794653102,0x22c8974651203,0x2b59784652130,0x2fc9876453210,0x22e8975461230,0x2ac9786543120,0x3019864753201,0x3039857643201]⟩) (.leaf ⟨[15,56,193,274,324,392,548,584,642],0xa29184473685764046529372895179607528053203114,[0x4039586473012,0x4035968743102,0x3fe9876543102,0x43c7859642130,0x43c8795462310]⟩))) (.node (.node (.leaf ⟨[15,100,280,388,529,552,704,770],0xa7958371644539046789305825961832520758602131204,[0x2199685742103,0x21a9864752103,0x21b9867452103,0x21c9854763120,0x21d9758462130,0x1f49785462130,0x21e9785642130,0x21f9584763201]⟩) (.leaf ⟨[15,145,196,290,392,530,552,577,772],0xa09483742658564146375370921871986073312510024,[0x4079654871320,0x4119568473102,0x4129546870132,0x3cc8957460312]⟩)) (.node (.leaf ⟨[15,146,290,324,392,532,552,704,769],0xa29481756654304628938732678167705921301521034,[0x3659874653012,0x3669867451302,0x3678957643102,0x3688795642013,0x3698795642310,0x35d9867453210,0x36a9857643210]⟩) (.leaf ⟨[15,176,200,276,352,385,548,592,642,776],0xa590847167584936232676178302065871230325014,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,88,296,388,580,648,770],0xa1948077654654383452679382a9518920206753183201014,[0x1558976543210,0x1668976453210,0xfc8976453210,0x1279867453210,0x15b9867543210,0x1638976543210,0x12f9867543210,0x16e9786543210,0x1158967543210,0x1728976543210,0x1898976453210,0x1769867543210,0x17c7985643120,0x18c9786543210,0x1779876543210,0x18d7894653210,0xd39845763210,0x18e7698543210]⟩) (.leaf ⟨[15,100,168,193,276,328,386,536,578,644,800],0xa192847368554673b392716860537243200511204,[0x4839876543210,0x4849865743210]⟩)) (.leaf ⟨[15,98,200,292,400,529,552,644,832],0xa799847268560453b3065278618537306587302121104,[0x3958695742301,0x3e79768452301]⟩)) (.node (.leaf ⟨[15,56,200,273,324,546,644,776],0xa3908475564154282453783927061792870689321031064,[0x3426849753102,0x32e7895643201,0x2d09768453201,0x32e8759463210,0x3428694573120,0x2d07986543210,0x25b9658473201,0x25b6985743210]⟩) (.leaf ⟨[15,145,196,290,321,392,560,584,642,772],0xa099847362584546783907268618910673251120034,[0x4549768451230]⟩))) (.node (.node (.leaf ⟨[15,168,276,448,560,580,642,776],0xa4908175665247462937a32818169702067519812033504,[0x1fe9876452310,0x2419784563210,0x2449876543210,0x25d9875643210,0x2749758461320,0x2749587642130,0x2789875642130,0x2799758463210]⟩) (.leaf ⟨[15,196,273,322,392,546,584,641,772],0xa69384706259145439789362127081567053521002134,[0x4347869541203,0x4348796451230,0x42a9876542310,0x3fe9876543210,0x3618769542310,0x3617896452301]⟩)) (.node (.leaf ⟨[15,100,194,290,392,545,584,644,784],0xa09681746725484531537672599150301857231603204,[0x35f9578642310,0x3659786543210,0x37c8957643102,0x3a69756843210,0x3818695741320]⟩) (.leaf ⟨[15,168,196,274,289,328,536,548,578,896],0xa590837164572458693826171606018374230523014,[0x44c9867453120,0x4629786543201,0x4659658743210]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,56,194,328,648,772],0xa493897426585371414765a53b2376861829370156329021004,[0x555689473021,0x556598473021,0x558956473201,0x559865473201,0x555689743021,0x556598743021,0x558956743201,0x559865743201,0x659768543102,0x657986543102,0x605967483120,0x609576483120,0x605967843120,0x609576843120,0x606759483210,0x607695483210,0x606759843210,0x607695843210,0x669658473210,0x666985473210,0x669658743210,0x666985743210]⟩) (.leaf ⟨[15,49,104,196,322,392,536,546,641,772],0xa794817364650424638839285016950391230520174,[0x4729786452130]⟩)) (.leaf ⟨[15,168,193,276,328,536,548,578,896],0xa29186746754384296b39257516823306587301520104,[0x3a39874653201,0x3b38965743102,0x3b89854763210,0x3c29785463120,0x3bc9865743120,0x3c59548763210]⟩)) (.node (.leaf ⟨[15,200,322,388,530,548,641,776],0xa69085746835417245816932a8259716910638712033204,[0x2b39876542310,0x2b89876453021,0x2e08975461023,0x2939786543201,0x2e58975641203,0x2e28795641230,0x2a79867452310,0x2ef9874653210,0x2f09768453120,0x1df8794652310,0x1c68974651320]⟩) (.leaf ⟨[15,56,200,324,416,532,577,642,776],0xa79185786456234687b39267615982207915203130104,[0x36b8695473102,0x3d78957463102,0x43e9678453210,0x3948975463120,0x40a8679543120]⟩))) (.node (.node (.leaf ⟨[15,168,336,386,529,608,644,776],0xa0978871644532496937852689131658760913713252004,[0x1d08965743012,0x1cc9687543102,0x1e49854763021,0x1ec9654872301,0x1f18965742310]⟩) (.leaf ⟨[15,82,148,296,448,546,577,648,772],0xa09488716653424637537832819176706581513220054,[0x3f99876543210,0x3758976451203,0x3679785642103,0x3d19678542310]⟩)) (.node (.leaf ⟨[15,56,193,324,392,584,644,770],0xa0948275635496874168213921581037960572323750104,[0x2cd6978453201,0x2cd9687453201,0x2cd6978543201,0x2cd9687543201,0x2cd7869453210,0x2cd8796453210,0x2cd7869543210,0x2cd8796543210]⟩) (.leaf ⟨[15,104,176,273,324,392,536,548,704,770],0xa193847568540489372092137656058370236512104,[0x4568659473120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,304,448,545,578,644,776],0xa49582706853464a8213976032a5919106257065832031174,[0x13a9847652013,0x13a9874652103,0x1399876452130,0x14c9875642130,0x1399867452310,0x14c9857642310,0x13b9857463120,0x13b9875463210,0x14d9857643021,0x14d9875643201]⟩) (.leaf ⟨[15,56,145,196,289,328,386,530,608,648,772],0xa0948175635424789362157138801735262160304,[]⟩)) (.leaf ⟨[15,193,276,328,416,552,592,644,770],0xa49185736754043893866279816507205639302120514,[0x3de9876543201,0x3c08945673210,0x3e38975461320,0x3e39857643120,0x3e88957642310,0x3e89875463210]⟩)) (.node (.leaf ⟨[15,56,100,273,392,584,644,770],0xa697857164345829240879382530165a930528731201064,[0x3267695843201,0x2d19765843102,0x3277698543201,0x3289758463120,0x3298795463120,0x32a8695743120,0x32b8697543120,0x32c6598473201]⟩) (.leaf ⟨[15,84,104,152,292,386,578,644,776],0xa1968372648754904673b392816250736128203511054,[0x4459876543210,0x4097986452310,0x43c9678453210,0x4097896543210,0x43c9768542310,0x4087698453210,0x4087968542310,0x44a9876543210,0x3ec9456783210]⟩))) (.node (.node (.leaf ⟨[15,162,324,392,552,592,644,770],0xa0938472698564647235370921571891062537853121004,[0x2009785643120,0x2279785643120,0x22d9876542310,0x2249876542310,0x1c09875643120,0x2289786542310,0x26b9865742310,0x26c9864753120]⟩) (.leaf ⟨[15,148,200,280,290,552,578,641,772],0xa49182749633564046577382796153506128532102014,[0x41e9874653201,0x4119587463102,0x41a9758643021,0x4209867543012,0x42f9658743210,0x4309548763120]⟩)) (.node (.leaf ⟨[15,104,193,280,388,532,578,648,800],0xa09284786435914372639257517680705368123605104,[0x36c9854763201,0x3849745863120,0x3929785463210,0x39a9685743120,0x3a09584763210]⟩) (.leaf ⟨[15,100,152,274,296,448,546,584,644,769],0xa094857163542463893726981376089713152215004,[0x46a8956743021,0x45d7968543102,0x45a8695743102]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,324,392,532,552,704,770],0xa495807167563424983193768269619580301a58273205104,[0x869876543210,0x999867452310,0xb29876452310,0x769867452310,0xb29867543210,0x999876543210,0x769876543210,0xd09876543210,0xdf9768451320,0xe59786451230,0xe59768542130,0xdf9786543120,0xe69786542310,0xe69768453210,0xec9748562310,0xec9784653210,0xed8976543210]⟩) (.leaf ⟨[15,88,168,273,322,388,546,580,641,776],0xa690827468754154318938267316010731502356024,[0x4778759642013,0x4777895462031,0x4789876542310]⟩)) (.leaf ⟨[15,208,296,321,388,532,608,648,770],0xa09485736654246793818273716528106983321512004,[0x3cd9867543201,0x3937896543102,0x3dc9874653210,0x3d88795642130]⟩)) (.node (.leaf ⟨[15,196,280,416,529,546,584,772],0xab978475569254346879328126561532980697331021004,[0x2f39857641203,0x2278957463102,0x2f69847563120,0x2989874562130,0x1bf8957642130,0x3119854762310,0x3149847653210]⟩) (.leaf ⟨[15,81,104,162,280,388,580,648,770],0xa194867365485427453953b2369172206957320100184,[0x3f87985643120,0x4009765843120,0x4458795643210,0x3b89764853120]⟩))) (.node (.node (.leaf ⟨[15,289,324,392,552,578,644,784],0xa5948071683564249786351927681659070639531202014,[0x1f78967542301,0x20c8974653201,0x1ae8976542301,0x1f79865743210,0x20c9876452310,0x1ae9875643210,0x24a8954762301,0x24a9857463210,0x24b9847652310,0x24c8974653201,0x24c9876452310,0x24d9876543210]⟩) (.leaf ⟨[15,49,196,274,392,546,584,641,772],0xa19482776365794046589387823931655069532012014,[0x4199867542103,0x3769867543210]⟩)) (.node (.leaf ⟨[15,82,193,292,392,560,584,644,770],0xa19784706435972465536162589128806327532001134,[0x3729865473021,0x3839685742130]⟩) (.leaf ⟨[15,49,196,274,328,416,548,578,648,769],0xa092817466587469593088263518730675231310024,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,100,276,392,529,552,704,770],0xa09481786575646437893a2326551692020781332150104,[0x19f9685743102,0x1a09864753102,0x1a19867452103,0x1a29854762130,0x1a39758461230,0x1a49785462130,0x1a59685742130,0x1a69658473201,0x1a79584763201]⟩) (.leaf ⟨[15,56,84,164,273,328,386,546,577,648,772],0xa0948379641567546883b27150605851232010324,[]⟩)) (.leaf ⟨[15,200,274,324,416,548,578,656,776],0xa49085726854347293167269618910692578213031504,[0x3b99876541320,0x3958967453120,0x3959867543210,0x3ed8974563210,0x3ee8769543210]⟩)) (.node (.leaf ⟨[15,50,200,280,324,552,644,770],0xa4938174265859640468753920571286087532103112034,[0x3268957463210,0x3429875463210,0x2b49864573120,0x3428957643210,0x3269875643210,0x2b48946753120,0x2c29867543210,0x2c28976453210,0x2739758463210,0x2737985643210]⟩) (.leaf ⟨[15,49,146,193,292,328,532,552,578,896],0xa192887460548546763913259917670653520011234,[]⟩))) (.node (.node (.leaf ⟨[15,196,328,416,546,592,648,772],0xa4908379685114786639052792165737061983531202504,[0x2149876543210,0x2639786542310,0x2639876543210,0x2559768543210,0x2789786542310,0x2789876543210,0x2799786542310,0x2799876543210]⟩) (.leaf ⟨[15,162,200,280,324,552,577,644,770],0xa0918273467549341a286382369157502619653205104,[0x41d9687543210,0x4029687543210,0x4059857643102,0x4349876543102,0x4358769453120,0x43c9875643210,0x36b8759643210]⟩)) (.node (.leaf ⟨[15,196,273,328,416,560,578,648,772],0xa49088736754649793021268516380206183352121504,[0x39f8957643201,0x3a79786452310]⟩) (.leaf ⟨[15,164,200,276,296,322,536,546,580,896],0xa1978672645734581b3928127507183624530026104,[0x45f9865742310,0x45f8967543210,0x4669876543210,0x4619857643210,0x46f9876543210,0x4707659843210]⟩)))))))

private def subTree_2 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,545,578,644,776],0,[0xb9548761023,0xb9584761203,0xb9854762103,0xc9587640213,0xc9857642013,0xc9875642103,0xb9547861032,0xb9587461230,0xb9857462130,0xc9586740231,0xc9856742031,0xc9876542130,0xb9574861302,0xb9578461320,0xb9875462310,0xc9568740321,0xc9865742301,0xc9867542310,0xb9754863102,0xb9758463120,0xb9785463210,0xc9658743021,0xc9685743201,0xc9687543210,0xd9548761032,0xd9584761302,0xd9854763102,0xd9587461320,0xd9857463120,0xd9875463210,0xe9587640321,0xe9857643021,0xe9875643201,0xe9876543210]⟩) (.leaf ⟨[15,88,196,273,290,392,552,578,641,772],0xa594817367758404762938263615820811320235014,[0x4769768543102,0x4779786452130,0x4789875643210,0x44d8794653102]⟩)) (.leaf ⟨[15,81,162,328,388,532,608,648,770],0xa594887964352245671368b2597129607958321010034,[0x3af8965743120,0x3b89765843120,0x3b98965743210]⟩)) (.node (.leaf ⟨[15,196,290,328,530,545,648,772],0xa8908174564453824653773089261618730562932101204,[0x28a9867543210,0x2be9874653210,0x2bf9854761032,0x2c08975642103,0x2c19854761320,0x2c29854763120,0x2c39847652130,0x2c49784651230,0x1c78975463120]⟩) (.leaf ⟨[15,104,164,280,448,529,578,648,772],0xa7968174635492469883b27591256750a827120330014,[0x3d48975643201,0x40b9768543210,0x39c8796453120,0x38b8967543120,0x3908769453210]⟩))) (.node (.node (.node (.leaf ⟨[15,164,324,392,552,592,641,770],0xa4938170692564547689370825371853960587103212104,[0x1d99684753102,0x1df9875462103,0x1e19568742103,0x1e29875643102,0x1a29764853120,0x1a09784562130,0x1ad9758642130,0x1aa9687542130,0x1d68964753210]⟩) (.leaf ⟨[15,52,88,161,194,290,324,392,552,577,644,784],0xa69584716254048938271523067132027301564,[]⟩)) (.leaf ⟨[15,200,274,324,416,548,592,642,776],0xa4958172675464828317b265917630672581253031004,[0x3c09876541320,0x3c48976453120,0x3c49867543210,0x3f37968542130,0x3f39786452310,0x3f49876543210]⟩)) (.node (.leaf ⟨[15,82,168,328,388,536,704,800],0xa1948977605924967635271633126588067352134502104,[0x33a9876543210,0x2578796453201,0x1ee8976453201,0x2668659743102,0x3569785643210,0x27a8659743210]⟩) (.leaf ⟨[15,161,200,292,322,400,546,592,644,776],0xa091847863545476328927621507026535316230014,[0x45c9874653210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,196,328,529,546,648,772],0xa490817486535264645327738092185178392065793201104,[0xf99768543201,0x1029786542301,0x1029876543201,0x1259876453201,0xf99768453210,0x1029786452310,0x1029876453210,0x1259876543210,0x12c9786542310,0x12c9876543210,0x1349768543210,0x1359786542310,0x1359876543210,0x1369876453201,0x1369876543210]⟩) (.leaf ⟨[15,49,84,152,194,292,328,552,644,770],0xa594837526495478470730261831037892101302564,[0x47e8679453210,0x47e7986543210]⟩)) (.leaf ⟨[15,82,193,292,392,536,546,644,832],0xa495827963547047868352b2057165605382230101134,[0x35a9867543210,0x3ac8975463102,0x3e19758643210,0x3b69784653210]⟩)) (.node (.leaf ⟨[15,200,324,416,532,577,642,776],0xa4978179605145492868397326721078360582125303104,[0x2ce9867543201,0x1aa8796453102,0x2288967453102,0x2c89876543210,0x31a9678453210,0x1c18976453120,0x2e48679543120,0x3119876543210,0x1c48769543201]⟩) (.leaf ⟨[15,82,168,193,292,328,536,644,770],0xa2938475064657374629b352709168805723031211054,[0x4477985643201,0x4077956483021,0x3f89675843201,0x3b37985463120,0x3e19658743210]⟩))) (.node (.node (.leaf ⟨[15,273,328,416,546,592,648,772],0xa4918075647536481936782619031657920639831202054,[0x2418957643102,0x2178967453102,0x2419875463120,0x2179876543120,0x25d9854762310,0x2608975462301,0x2609857642310,0x2639876543210,0x2589854763210]⟩) (.leaf ⟨[15,50,200,280,388,552,580,641,770],0xa49283756405347147686392608159706183023115024,[0x3f89687453201,0x4239687543201,0x41b8975643102,0x4269876543201,0x3868957643210]⟩)) (.node (.leaf ⟨[15,196,289,322,392,546,584,656,772],0xa19584706753464798239192608153306875325002114,[0x3629768452310,0x3929876542310,0x3839876543120,0x3988769542310]⟩) (.leaf ⟨[15,168,194,280,289,324,530,548,584,896],0xa19482756653748a9b3926381673065713205120014,[0x45d8967453210,0x4628975643210,0x4668795463210,0x4688659743210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,322,392,529,552,704,772],0xa594837167528464908323570297159175628056393201104,[0xb49768543102,0x9d9785643102,0xa59875643102,0x819876543120,0xae9786452130,0xba9786543120,0xbb9874653201,0xbc9768452310,0xbd9785462301,0xbe9768542310,0xbf9785643210,0xb59768453210,0xc09758643210,0xc19784653201,0xc28975643210]⟩) (.leaf ⟨[15,56,224,274,324,392,546,584,644,769],0xa491807268546478193726331975068123152205304,[0x4557869543201,0x4518796543201]⟩)) (.leaf ⟨[15,82,193,292,392,536,608,644,770],0xa495827764354046528329b2579186605378230101134,[0x3c69647851230,0x35f9865473021,0x3d39685741230,0x3a49584763210]⟩)) (.node (.leaf ⟨[15,168,292,448,529,580,642,776],0xa3968174625478402569317726301a83950782925013104,[0x2ac9857642301,0x2ab9875643210,0x2b69876543210,0x1c88976541230,0x2fd9786543210,0x1bb8796542310,0x3029768543210,0x3049758642310]⟩) (.leaf ⟨[15,88,168,193,274,324,548,642,776],0xa39182748644567047826392367128506739251031054,[0x4407496853102,0x4039675483021,0x4036957843201,0x4166859743120,0x4168695473210]⟩))) (.node (.node (.leaf ⟨[15,168,328,388,532,608,641,770],0xa3978479688540426312367120761253950976801253104,[0x1f69685741302,0x2209678541302,0x21a9876451302,0x2218965742103,0x2209765841320,0x1f69867541320,0x21a9784651320,0x2218697542130,0x1d48964752310,0x1d48697452301]⟩) (.leaf ⟨[15,145,164,274,328,545,578,648,772],0xa49682741657513046989367827131695078310225034,[0x40e9678452310,0x40e9764853201,0x4139548763210]⟩)) (.node (.leaf ⟨[15,146,200,292,322,560,577,644,776],0xa49681745635640478238582719107705216153220034,[0x3659856472013,0x35b9586742103,0x3619876542103,0x36b9758462310]⟩) (.leaf ⟨[15,152,224,296,336,385,560,584,642,772],0xa795897164524036238753167808032670251132064,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,88,168,448,530,548,776],0xa894837476125340412663527938916587105962872030154,[0x1849654873210,0x16b7596483012,0x16f7956483012,0x16b7569843102,0x16f7965843102,0x1379768453012,0x1379786543102,0x1877569843120,0x18d7965843120,0x1877596483210,0x18d7956483210,0x18f6954873210]⟩) (.leaf ⟨[15,145,162,200,274,296,324,536,548,577,896],0xa291847367546473b352689162807635100251024,[0x4857659843210]⟩)) (.leaf ⟨[15,98,164,336,392,529,552,704,772],0xa09182746654546393183270816357706859532102104,[0x3d88965743201,0x3e28796542310]⟩)) (.node (.leaf ⟨[15,49,200,280,324,552,644,770],0xa4938174265856240468753920561537970256803112034,[0x2bb9768543201,0x2bb7986453201,0x32a7958463120,0x3459785463120,0x3457958643120,0x32a9785643120,0x2089758463210,0x2087985643210]⟩) (.leaf ⟨[15,145,196,289,328,386,530,608,648,772],0xa194807863545467863717209913620653520201134,[0x4559786542310,0x4519876543210]⟩))) (.node (.node (.leaf ⟨[15,168,276,448,536,580,642,800],0xa4908375665474692932712898163702067581332011504,[0x25c9874653210,0x1e79876452310,0x1d49784563210,0x2459876543210,0x2779874653120,0x2699857461320,0x2759587642130,0x27b9748652310]⟩) (.leaf ⟨[15,168,280,324,386,546,584,644,769],0xa09184726835746431589372698170502317651230204,[0x4209875643120,0x41b8976543210,0x4329876543120,0x4059876543210,0x4347896543102,0x4359876543120,0x4089875643210,0x4369857643210,0x3977896453210]⟩)) (.node (.leaf ⟨[15,194,290,324,392,560,584,644,769],0xa19089746354824537736962185136802571652013204,[0x3619768452301,0x3619786453201,0x37b9857641203,0x37b9875642103]⟩) (.leaf ⟨[15,98,208,273,292,392,530,552,644,832],0xa093847267586439357527081621075364325012104,[0x45b7895642301]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,56,392,584,642,772],0xa6958374601153642248957930283768179a370236891105204,[0x549876453210,0x578795463120,0x578975463210,0x439875463210,0x549876543210,0x578795643120,0x578975643210,0x439875643210,0x659786543120,0x659876543210,0x5b9587463120,0x618975463120,0x5b9587643120,0x618975643120,0x679876543120,0x5b9857463210,0x618795463210,0x5b9857643210,0x618795643210,0x679786543210,0x688597463120,0x688957463210,0x688597643120,0x688957643210]⟩) (.leaf ⟨[15,49,82,148,296,448,546,580,648,769],0xa491807563548248793757261615880513102209364,[]⟩)) (.leaf ⟨[15,97,148,328,416,546,592,648,772],0xa4918075643564799378728681563a205683312020514,[0x3b68975463201,0x3c08965473120,0x3c49687543120,0x3c59764853210]⟩)) (.node (.leaf ⟨[15,196,274,296,545,578,648,772],0xa09382791644567746851b38962939138501a9251232004,[0x2b79867541320,0x2929875643210,0x2e09857642103,0x2e59875642103,0x2f19875642130,0x2ef9865742310,0x2f29768453210,0x2f39748653120,0x2f49784653210]⟩) (.leaf ⟨[15,104,164,280,448,545,578,648,772],0xa490817562543478a973927681a962607521120335014,[0x3d19768543201,0x3db8795643201,0x40a9576843210,0x39c8697543210,0x39e7965843210,0x3908679542310]⟩))) (.node (.node (.leaf ⟨[15,273,328,416,536,546,704,772],0xa6948072675454813136832956091358780517913022064,[0x1e58957643102,0x1d69857463120,0x1d49875463120,0x1ef9854762310,0x1f18957463201,0x1f08975462301,0x1ed9857642310,0x1f29847653210]⟩) (.leaf ⟨[15,145,164,274,328,546,577,648,772],0xa09683742654519146879385821951677096513203024,[0x4029865741203,0x4029687542130,0x4039678452301,0x4039764853210,0x4049548763210]⟩)) (.node (.leaf ⟨[15,56,193,322,392,584,644,800],0xa496857263594142387b392537681632970396510520104,[0x2337968543012,0x2339786543102,0x3117896543120,0x1ce9867543120,0x3126795843120,0x3118769543210,0x1ce8976543210,0x3127659843210]⟩) (.leaf ⟨[15,56,200,289,322,388,546,580,656,776],0xa194867263524045793827171585069822350031164,[0x4519768453210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,88,168,322,644,776],0xa59384759623856472476103127a986138a97082611002534,[0x14e5498763102,0x14f8549673012,0x14f5894763102,0x14f4687593021,0x14e9756483120,0x14f9756843120,0x14f7965483210,0x14f6478953201,0x14e7965843210,0x1506985473120,0x1509658743210]⟩) (.leaf ⟨[15,100,146,193,273,328,416,560,578,648,772],0xa6908174675347836292865163207835212153004,[]⟩)) (.leaf ⟨[15,200,276,296,385,536,548,642,832],0xa4958971605342467863325871a569806273321512004,[0x3a58954673201,0x3e18957463102,0x3df8957643102,0x3a59854763210,0x3df9857463120,0x3e19857643120,0x3e99847653210,0x3e49874653210]⟩)) (.node (.leaf ⟨[15,100,152,296,385,584,642,772],0xa5948371654854924708603721991672360837130221504,[0x32d7965843201,0x32e7968543201,0x2c29875463102,0x2d49865743102,0x32e9765843210,0x32d9768543210,0x2c28974563120,0x2d48967543120,0x1b59764853210,0x1b57968453201]⟩) (.leaf ⟨[15,50,152,196,296,322,548,584,896],0xa0968473675142459793125851788027a591316200634,[0x40b6879543210,0x3ce7986543120,0x35e9785643210,0x40a7659843210,0x35d7695843210,0x3ec7986453210]⟩))) (.node (.node (.leaf ⟨[15,162,324,392,552,578,644,784],0xa7968870644531143295386326891252019658705321704,[0x2059785643120,0x2019876542310,0x22e9785643120,0x1b99876543210,0x1ae9875643210,0x1c19786542310,0x26d9864752310,0x26a9867453210,0x26e9658741320,0x26f9687452310]⟩) (.leaf ⟨[15,82,148,352,392,552,577,642,772],0xa09581736445624673937862107168809371325102504,[0x4129856743012,0x3748967450213,0x42b9685743102]⟩)) (.node (.leaf ⟨[15,97,196,304,392,546,584,656,772],0xa19089776445654883706231316259206357532012014,[0x39b9568471320,0x3988967543210]⟩) (.leaf ⟨[15,145,224,290,324,392,552,578,644,769],0xa5948170625346ba963509278816770863021210354,[0x45a7865942310,0x45a8769543210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,164,328,530,552,580,896],0xa49581726475488476136359b215916352305987622310004,[0x779675842310,0x779768543210,0x9b9685742310,0x9b9867543210,0x8f9658743201,0xbe9865743201,0xbe9687542301,0xd89658743210,0xe59865743210,0xe59687542310,0xe79875642310,0xe79786543210,0xee9658743210,0xef9865743210,0xef9687542310]⟩) (.leaf ⟨[15,145,168,280,322,388,548,584,642,769],0xa39480756915942468763923a713980762510105234,[0x4778795643102,0x4777984563021,0x4779876453210,0x47f9876543210]⟩)) (.leaf ⟨[15,224,273,324,392,548,584,656,770],0xa49582706154347693757298615820807659312001234,[0x3da9876543210,0x3958769453120,0x3d69876543210]⟩)) (.node (.leaf ⟨[15,200,276,416,545,580,642,776],0xa0968374697521462789365528081739020568925131304,[0x2ee9867543201,0x1a18795643102,0x22f8967543102,0x2909785643120,0x3009786453210,0x2cf9687543120,0x2308976542130,0x3019875643210,0x3149758643201]⟩) (.leaf ⟨[15,84,104,152,292,386,577,644,776],0xa4958973642256464078b302715832806573231011054,[0x4456549873201,0x43a7956482301,0x43a7596843201,0x4425984763210,0x42f9675482310,0x42f9765843210,0x3a89456783201]⟩))) (.node (.node (.leaf ⟨[15,161,328,388,532,552,704,770],0xa79683746852704785323695289b1506290853632010114,[0x2389678453201,0x1a19876452301,0x2239875642310,0x2079867452310,0x23a9785461320,0x24e9768543120,0x24f9768542310,0x24a9786453210,0x2509758643210,0x2518975643210]⟩) (.leaf ⟨[15,49,148,322,392,546,584,641,772],0xa09284776315468341755306921761288039652310024,[0x41a9678542310,0x3b19687543120]⟩)) (.node (.leaf ⟨[15,98,193,276,392,530,584,644,800],0xa09784786415824193b36752799136306178231506204,[0x3719854762310,0x3849854763210,0x3859684753210]⟩) (.leaf ⟨[15,98,148,273,296,448,560,584,642,772],0xa196887462540479306528671283062170523315104,[0x4648675942130]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,164,324,392,545,584,642,784],0xa2908175644573748269381326981692060937535012104,[0x1a89867453201,0x1a99784563102,0x1aa9786543102,0x1ab9784653120,0x1ac9867453120,0x1ad9867543120,0x1ae8975642130,0x1a69874653210,0x1af9758643201,0x1b08796453210]⟩) (.leaf ⟨[15,49,84,200,296,322,388,536,548,642,769],0xa1938874682547540673620167901563025210134,[]⟩)) (.leaf ⟨[15,224,292,328,400,552,592,644,770],0xa59480726158467359927361897530796581310221034,[0x3aa8956743210,0x3ee8956743210]⟩)) (.node (.leaf ⟨[15,50,88,324,392,552,644,770],0xa2948577648157430456393629881053061928731020124,[0x3439875463210,0x2d18956473120,0x2a39864573120,0x33b8957643210,0x3279875643210,0x28f8956743120,0x3298976543210,0x2bb9867543210,0x34d7896543120,0x34e7698543210]⟩) (.leaf ⟨[15,98,164,273,328,386,552,577,656,772],0xa193867469754245893870273516980595032216104,[0x4559758461302]⟩))) (.node (.node (.leaf ⟨[15,196,328,416,530,608,648,772],0xa3908479665146852530782732176387062581952403104,[0x2159876543210,0x2549768543210,0x1d39786542310,0x1d39876543210,0x27a9675842310,0x27a9765843210]⟩) (.leaf ⟨[15,152,162,296,324,529,584,644,770],0xa09483725647548247166392388139106872512301054,[0x4039876543210,0x3fa9687453201,0x4327985643210,0x43c9687452130,0x4169874653210,0x43d9658743210]⟩)) (.node (.leaf ⟨[15,224,289,336,392,552,578,656,772],0xa59482716950476358826705715863307586310202134,[0x3a19765843120,0x3aa7964853201]⟩) (.leaf ⟨[15,152,224,274,292,328,532,552,578,896],0xa89782746156478b392183156503682714025102304,[0x4568954763210,0x4569857463120]⟩)))))))

private def subTree_3 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,56,328,648,772],0xa49280747639658314145a6253928573816530293016589702104,[0xf7958463201,0xf9785463201,0x108956473201,0x109865473201,0xf7958643201,0xf9785643201,0x108956743201,0x109865743201,0x119876543201,0x129867543201,0x128976543201,0xf7958463210,0xf9785463210,0x108956473210,0x109865473210,0xf7958643210,0xf9785643210,0x108956743210,0x109865743210,0x119876543210,0x129867543210,0x128976543210,0x137958463210,0x139785463210,0x137958643210,0x139785643210,0x149876543210,0x156598473210,0x169658473210,0x166985473210,0x156598743210,0x169658743210,0x166985743210]⟩) (.leaf ⟨[15,97,152,162,296,324,529,584,644,770],0xa091827446335464578938273512970653152026014,[0x4779876543102,0x4789658472130,0x4799564873210]⟩)) (.leaf ⟨[15,49,194,324,392,530,584,644,800],0xa19684726358404593931882967196506318035221074,[]⟩)) (.node (.leaf ⟨[15,50,328,388,548,578,648,769],0xa49280716485437641358736a9257516830621952301024,[0x2b29867543102,0x28d9876542301,0x2c59758642103,0x2c69785641302,0x2c79876543102,0x2c29768542310,0x2c89687453210,0x2c99587643210]⟩) (.leaf ⟨[15,168,208,352,388,532,545,578,776],0xa69584757625140693180287317685806357201313204,[0x3dc8954671203,0x3788547962130,0x3da8957461230]⟩))) (.node (.node (.node (.leaf ⟨[15,196,292,392,545,584,642,784],0xa4938172640543546989367825371659260587103122104,[0x1a39867453201,0x1a19785463102,0x1ae8967543102,0x1de9874653120,0x1db9786453120,0x1e19876543120,0x1e38967543120,0x1e09864753201,0x1e49758643201,0x1e58794653210]⟩) (.leaf ⟨[15,49,100,168,193,276,328,386,536,578,644,800],0xa19284736855467b39271686057432005112034,[]⟩)) (.leaf ⟨[15,148,200,296,324,536,548,578,896],0xa39684756256474183b39281759610653782201530104,[0x3a89876543210,0x3909678452310,0x3e69875462310,0x3909768543210,0x3e69785643210,0x3ec9876543210,0x3f18976453210,0x3f19785643210,0x3f58759643210]⟩)) (.node (.leaf ⟨[15,88,168,322,400,608,644,776],0xa0968477613541478938259605169732057831613220054,[0x3259876543210,0x2659675483102,0x2656957843012,0x2587698543102,0x34f5749683120,0x2799756483120,0x34f7594863210,0x2797965843210]⟩) (.leaf ⟨[15,56,194,289,324,392,548,584,656,770],0xa294867761543540803925381263078923150216074,[0x4559867453120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,88,392,552,577,642,772],0xa094837162965748246180938217a35130977065295231054,[0x12c9548763102,0x1169587463012,0x1169857463102,0x12f9587643012,0x12f9857643102,0x11d9584763120,0xfc9875463120,0x1279578643021,0x1099875643120,0x1159867543120,0x11d9854763210,0xfc9785463210,0x1279758643201,0x1099785643210,0x1159687543210,0x1379584763120,0x1379854763210,0x1389587643021,0x1389857643201]⟩) (.leaf ⟨[15,49,82,100,152,296,385,584,642,772],0xa490857864215342475633268716890211053210364,[]⟩)) (.leaf ⟨[15,152,194,292,328,529,552,580,896],0xa09488776153434927239216615798503682236110054,[0x3d39758643201,0x3df9785643201,0x36c9876543210,0x3df8976453120,0x3e58759643210]⟩)) (.node (.leaf ⟨[15,200,324,416,548,577,642,776],0,[0x2cf9857642301,0x2219786543201,0x22f8967543201,0x2c99875643210,0x2e49768543210,0x1c98976543210,0x31b9678543210,0x1cb8796542310,0x3129765843210,0x1c58659742301]⟩) (.leaf ⟨[15,82,104,193,292,392,536,644,770],0xa4998378654752404683536235b156206587301211024,[0x4467985643201,0x3fb7965483021,0x3fc9675843201,0x4018795643120,0x3a36594873210]⟩))) (.node (.node (.leaf ⟨[15,168,328,400,529,608,642,772],0xa7948673641595408935682157301586720657303212104,[0x2418964752103,0x2418697452013,0x1f99584762031,0x23c9578462031,0x2178965742130,0x23c9754862301,0x1f99857462301,0x2178697542310]⟩) (.leaf ⟨[15,146,224,328,388,532,552,577,770],0xa69483745605374618236992878179107562231510204,[0x4249568743102,0x4298967450213,0x4278956743102,0x39b8954762310]⟩)) (.node (.leaf ⟨[15,168,276,328,385,536,608,644,770],0xa49583706415424698936287815367706531012521304,[0x3639874653201,0x36b9876453201,0x38d9854763210,0x3839857463210,0x3969875463210,0x3979786543120,0x3999786453210]⟩) (.leaf ⟨[15,98,208,273,292,392,532,552,642,832],0xa092857163549478371b26371566071584325013204,[0x4528795643021]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,168,328,529,546,580,896],0xab96857468154224037673593291850179588056372031104,[0xa29658743102,0xae9865743012,0xae9687543102,0xa19768542130,0x959684752031,0xad9874652031,0xba9687542130,0xa19675842310,0xad9786452301,0x959867452301,0xba9865742310,0xc39658743210,0xc49864753021,0xc49687453201]⟩) (.leaf ⟨[15,49,88,162,324,392,552,577,644,770],0xa094827768359414536536219913880652316100274,[]⟩)) (.leaf ⟨[15,82,193,292,392,536,580,672,770],0xa5948673659540468723768239b150706235320101124,[0x3d09685743210,0x3659875463021,0x37f9785462310,0x3d49658743210]⟩)) (.node (.leaf ⟨[15,100,274,392,545,584,642,772],0xa4918978643659404612373895267219730657830122504,[0x2a29867543210,0x2b39785463021,0x2c59687543102,0x2c09867543102,0x3059786452310,0x2a39865743210,0x3069784653120,0x3079687453120]⟩) (.leaf ⟨[15,52,88,168,321,388,580,642,776],0xa09389746825479541236312816507706538523011064,[0x4165796483201,0x4019657482301,0x43c9756842301,0x43c7965482310,0x4167569843210,0x4016975842310]⟩))) (.node (.node (.leaf ⟨[15,164,328,385,552,580,642,784],0xa4958371656534246780385927181607970582302311204,[0x2209864752301,0x2199867453201,0x1e19857643201,0x2229674851320,0x2239768453120,0x2249658743120,0x1ae9865742130,0x2259784563210,0x2269658743210,0x1e59687452310]⟩) (.leaf ⟨[15,152,164,274,328,552,578,641,772],0xa09483712686574146989352a78163705193325102054,[0x40e9784653201,0x4119758463021,0x4009578643102,0x3f69865743102,0x40f9758463210,0x4149548763120]⟩)) (.node (.leaf ⟨[15,162,196,276,328,530,577,648,800],0xa09283745645814692936782676172706598123503104,[0x35a9754861023,0x35f9587462103,0x3688976543102,0x36c9754863120,0x36d9648753210]⟩) (.leaf ⟨[15,98,146,200,280,292,529,552,580,896],0xa4928675643540487b3925681567038260321151204,[0x45d8695743102,0x44f8957643201]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,104,290,392,536,704,772],0xa794857367853404312693628579216398102568971052014,[0x16b9865743210,0x1579768453201,0x1679786453201,0x1378976453201,0x1708795643201,0x7c9865743201,0x1387968543102,0x1788769453120,0x18a8796453120,0x1879865743210,0x17a9768453210,0x17d9786453210,0x18e8795643210,0x1908694753210,0xf47968453210]⟩) (.leaf ⟨[15,81,161,200,274,352,388,548,578,656,776],0xa594867b635148837992167156207612303200154,[0x4858695743210]⟩)) (.leaf ⟨[15,196,273,328,416,546,592,648,772],0xa59084716754643823909217316875807536312025104,[0x3e37869542301,0x3e38796452310,0x3ea9876542310,0x3e59876543210]⟩)) (.node (.leaf ⟨[15,88,161,324,392,552,644,770],0xa791807864245932453679352696187a030675823050114,[0x2ef7986453201,0x28f9784563201,0x2f19678543201,0x3279875643210,0x2fe8795463120,0x3488967543210,0x30b8697543120,0x3239785642310,0x2338964753210]⟩) (.leaf ⟨[15,98,200,280,292,386,552,592,644,769],0xa490837264154846793725161595087621032235104,[0x4559845763102,0x4539785463102,0x4549785643102,0x4567694853210]⟩))) (.node (.node (.leaf ⟨[15,164,280,448,530,580,648,800],0xa7928470695234976539882956175831036857242103104,[0x2569874653210,0x1b69876453210,0x1d59785463210,0x1ff9786542301,0x2759578641320,0x27a9867543210,0x27b9658742310]⟩) (.leaf ⟨[15,224,274,328,388,532,546,648,769],0xa69285746185474021937802763185106829320510634,[0x4299874650321,0x4338976453201,0x3617895461203,0x4369874653210]⟩)) (.node (.leaf ⟨[15,194,289,324,392,546,584,644,784],0xa49580726758464182936012398165302657351020134,[0x3689867452310,0x3689876453210,0x3a59867542310,0x3a59876543210,0x3a78769542310,0x3a78796543210]⟩) (.leaf ⟨[15,161,196,274,352,392,546,584,656,772],0xa091897462554288306627171583026575316230014,[0x46c9786543210,0x46d9875642310,0x4659864753120]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,88,168,324,644,776],0xa091847326486584984375253327991a5673070592316210014,[0x589876543201,0x598796453201,0x5b7968453201,0x609786453201,0x597869543201,0x607968543201,0x5b9786543201,0x5f7698543201,0x619768453201,0x617986543201,0x589876543210,0x598796453210,0x5b7968453210,0x609786453210,0x597869543210,0x607968543210,0x5b9786543210,0x5f7698543210,0x619768453210,0x617986543210,0x699876543210,0x6a5946783210,0x6a9564873210,0x6b6985473210,0x6b9658743210]⟩) (.leaf ⟨[15,81,98,148,296,448,536,548,641,770],0xa590847764258146783256271916330562130315024,[]⟩)) (.leaf ⟨[15,97,148,328,416,536,546,704,772],0xa496817b6357495853868279915623207356130220014,[0x3a48976453201,0x3c39768453120,0x3b98975463120]⟩)) (.node (.leaf ⟨[15,200,274,388,548,578,641,776],0xa196837469753482468515397b273912680712925301004,[0x28c9876542310,0x2b99687453012,0x2cb9687543201,0x2e59875641302,0x2e19867542103,0x2f58796542130,0x2ea9768452310,0x2eb9876543210,0x2f69768543210,0x1a08795642310,0x1c98967543210]⟩) (.leaf ⟨[15,112,148,296,448,545,578,648,772],0xa4918075635424a693787286819673605837310220514,[0x3dc8964753102,0x39d8967452130,0x3647596842130]⟩))) (.node (.node (.leaf ⟨[15,194,328,416,545,580,648,784],0xa4958172665434872730902658191627580795602313104,[0x1cd9768453102,0x1d59786543102,0x1dd9876543120,0x1e79865743201,0x1f08796453210,0x1ee9865743102,0x1f29758643201]⟩) (.leaf ⟨[15,98,193,328,388,529,548,648,770],0xa59086746735641478522379928081567058201331204,[0x4058975641203,0x4028796452031,0x4068679542310,0x4039865743210,0x3658695742310,0x35b8965742310]⟩)) (.node (.leaf ⟨[15,56,194,328,400,608,648,772],0xa1978479685462475b36258713159265062971802331004,[0x2655689473021,0x2659865473201,0x2656598743021,0x2658956743201,0x2869576483120,0x2865967843120,0x2866759483210,0x2867695843210]⟩) (.leaf ⟨[15,146,224,296,324,385,548,592,648,770],0xa594807361524699387726861978075612103310254,[0x4529675843210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,97,168,328,536,642,772],0xa391887406454563245937539217866178907056380212014,[0x1518495673012,0x1518946573102,0x1527986543102,0x1539574863120,0x1549568473120,0x1558965473120,0x1568965743120,0x1549654873210,0x1539758463210,0x1558694573210,0x1568697543210,0x1577945863201,0x1577498563021,0x1587985463210]⟩) (.leaf ⟨[15,49,146,200,296,324,385,536,608,644,770],0xa2948077665454189312833150801265303021274,[]⟩)) (.leaf ⟨[15,224,276,321,392,536,578,644,800],0xa69284756150497693a88230316578705693310201524,[0x3e28974652301,0x3a77895462301,0x3e29874653210,0x3a78795463210]⟩)) (.node (.leaf ⟨[15,56,273,324,392,546,584,644],0xa8948527064352817435813927061795250637912003164,[0x3266849753102,0x32d7895643201,0x32b6789453201,0x32d8759463210,0x3268694573120,0x32b7698543210,0x32f5689473201,0x32f6598743210]⟩) (.leaf ⟨[15,84,152,194,292,328,552,644,770],0xa59083747644582143769362817920756318210130254,[0x4429876543210,0x4168967452310,0x4169876453210,0x4166789542310,0x4167698543210,0x4358679453210,0x4357986543210,0x44a8754963210]⟩))) (.node (.node (.leaf ⟨[15,104,276,392,536,548,704,770],0xa3948875677564240196302699153861065382702151304,[0x1e99854763210,0x2359857463210,0x2339875463210,0x2479875643210,0x1c39865743210,0x2259867453210,0x26b9854763210,0x26d9758463120,0x2689785463120,0x26a9685743120,0x2709584763210]⟩) (.leaf ⟨[15,82,200,352,388,529,548,642,776],0xa49082786715434697936562585178705692230113024,[0x42b8795642301,0x4309756843210,0x3da8695742310]⟩)) (.node (.leaf ⟨[15,196,273,328,416,530,608,648,772],0xa69084786157495693083291216537503178524031204,[0x3a09865742310,0x3889865743210]⟩) (.leaf ⟨[15,56,196,289,322,392,530,584,672,772],0xa094857867511453993629831982018373256126004,[0x4519867543210,0x4589785643210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,324,392,530,584,644,800],0xa499807163654954728173093286216857801567233520104,[0x9c9876543210,0x799867452310,0x799876453210,0xb39876453210,0xbf9867542301,0xbf9876543201,0x909876543201,0xdf9857642310,0xdf9875643210,0xd99876543210,0xe09856742310,0xe09865743210,0xf09758642310,0xf09785643210,0xf19687453210,0xf29687543210]⟩) (.leaf ⟨[15,98,208,273,292,392,545,584,644,770],0xa094817567354746993658290216860585312013204,[0x47f9756843210]⟩)) (.leaf ⟨[15,56,193,324,392,532,584,672,770],0xa49188776357424538039268615290508627305120164,[0x36b9865473201,0x3d18965743102,0x3d79758463210,0x37f9685473120,0x3db9658743120]⟩)) (.node (.leaf ⟨[15,148,296,448,545,578,648,772],0xa491807563548248731937572a981936a60581931022064,[0x2919876543201,0x22e8974653102,0x2999875643210,0x1c88976453120,0x1c98795643120,0x3129786542310,0x3029876453210,0x3139876543210]⟩) (.leaf ⟨[15,52,152,194,289,328,552,580,896],0xa690847b6758424865835276912567305279310210134,[0x43b8749563102,0x3b89854673102,0x36f7985463120,0x3ba9587463120]⟩))) (.node (.node (.leaf ⟨[15,289,324,392,546,584,644,784],0xa7968174632547048299306823151908730269535162014,[0x23a8967453201,0x23a8976452301,0x1e38967543201,0x23a9867452310,0x23a9876453210,0x1e39876543210,0x2529845762310,0x2529854763210,0x2539847652310,0x2539874653210,0x2549876453210,0x2559876543210]⟩) (.leaf ⟨[15,49,196,322,392,530,552,641,772],0xa19584736425487046389352826771636079320512014,[0x41b9785642130,0x4119876453210]⟩)) (.node (.leaf ⟨[15,50,193,328,388,532,578,648,800],0xa89489756350474658136962970156205783123030124,[0x3738976453201,0x3869758642310]⟩) (.leaf ⟨[15,100,200,280,289,386,530,552,644,832],0xa1908279645a6483773527131528059722360615104,[0x4629867453021,0x4598975463021,0x4658794653120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,100,273,392,532,552,704,770],0xa0928471658543648377382926151976030659232150104,[0x1a89685743102,0x1b19645871230,0x1b29658471230,0x1b39785462130,0x1b49685742130,0x1b59658473210,0x1b69584763210]⟩) (.leaf ⟨[15,52,161,200,296,322,388,536,580,642,769],0xa0918374665392495773529170802352166320184,[0x4897986543102]⟩)) (.leaf ⟨[15,82,200,296,388,536,548,642,832],0xa49382706954164582835270716810593867203110534,[0x3849867543210,0x3899786453120,0x3b39876453120,0x3e19768543210,0x3869786543210,0x3ef8795643210]⟩)) (.node (.leaf ⟨[15,146,168,280,324,548,584,896],0xa0968471652574546739382693175867052139832101024,[0x33e9874653210,0x32c8976453210,0x2119874563201,0x3379856743201,0x2088965743201,0x23b7896543201,0x34e9856743210,0x2738965743210,0x34f9658743210]⟩) (.leaf ⟨[15,49,194,292,321,392,546,584,644,784],0xa192837460548542793768213615870680523136014,[0x4599867452310]⟩))) (.node (.node (.leaf ⟨[15,152,296,448,560,584,642,772],0xa4928570615846498739265708167253085216710233014,[0x2659786453120,0x2589875463210,0x2659876543210,0x2589785643120,0x2799587463120,0x2859875463120,0x2869587643120,0x2869857463210,0x2799857643210,0x2859785643210]⟩) (.leaf ⟨[15,164,200,274,352,536,577,642,772],0xa69084735675434981237692768103106582123025104,[0x4049758643120,0x4389687453012,0x37a7986540213,0x36b8679452310]⟩)) (.node (.leaf ⟨[15,146,196,290,328,532,552,577,896],0xa09385726158494673b36082567165602175432110024,[0x3ab9876543201,0x3ac9857461203,0x3ac9587642103,0x3ad8759643210]⟩) (.leaf ⟨[15,162,200,296,324,400,536,608,644,770],0xa1948277665542883b2169157302568716530302104,[0x4679785643120,0x4679876543210,0x4707986543120,0x4707895643210]⟩)))))))

private def subTree_4 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,152,296,584,896],0xa59489786947541304312623327a6089610537981063852721054,[0x157984653102,0x159786453102,0x167984563102,0x169785463102,0x159876543102,0x167894653102,0x169875643102,0x168796453102,0x168976543102,0x157984653120,0x159786453120,0x167984563120,0x169785463120,0x159876543120,0x167894653120,0x169875643120,0x168796453120,0x168976543120,0x157984653210,0x159786453210,0x167984563210,0x169785463210,0x159876543210,0x167894653210,0x169875643210,0x168796453210,0x168976543210,0x179758643210,0x189864753210,0x188967453210,0x188697543210]⟩) (.leaf ⟨[15,81,98,148,296,448,536,548,642,769],0xa192807468654347253829207816970685230315014,[0x44d8695740123,0x44d8965471032]⟩)) (.leaf ⟨[15,49,196,328,416,548,578,648,784],0xa4958172685464979305326a012568708965023131024,[0x3b99786541320]⟩)) (.node (.leaf ⟨[15,82,292,392,545,584,644,770],0xa4938071645254754769893628291716960528a23011034,[0x28c9785643201,0x2ca9865742301,0x2cb9786543102,0x2cc8957643102,0x2cd9785641230,0x2bb9865743210,0x2ce9784652310,0x2cf9786543210]⟩) (.leaf ⟨[15,100,200,336,416,529,546,644,776],0xa59480776435645193788217215890107658036223104,[0x39d8795643120,0x3918765943210]⟩))) (.node (.node (.node (.leaf ⟨[15,152,296,448,529,608,642,772],0xa7958470615824687632732596091752380361910352014,[0x1e58695742013,0x1e49684752130,0x1dd9578462031,0x1d68975462130,0x1af9864752310,0x1a79768452310,0x1b08695742310]⟩) (.leaf ⟨[15,97,146,164,200,276,296,322,536,546,580,896],0xa69285736451472b39281702538153006320614,[]⟩)) (.leaf ⟨[15,100,200,296,400,536,546,644,832],0xa09285796456841763726331587610673582312501204,[0x3919756843210,0x3e78769453201,0x3998695743201,0x3f28759463210]⟩)) (.node (.leaf ⟨[15,112,152,296,385,584,642,772],0xa4998372674157664830352839181653770398202112504,[0x2f99675483012,0x2f99765843102,0x2f96974583021,0x2f97968543120,0x2f96794853201,0x2f97698453210]⟩) (.leaf ⟨[15,49,146,200,296,324,536,548,578,896],0xa491807367584649793529881602057683210021534,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,296,448,536,545,578,644],0xa795844706652424763893853298158163701025790231104,[0x1309648572013,0x1309684572103,0x1349854763102,0x1289647853021,0x10a9587462130,0x11f9857462130,0x1199586742130,0x1289674853201,0x10a9578462310,0x11f9875462310,0x1199568742310,0x1399548763021,0x1399584763201]⟩) (.leaf ⟨[15,49,82,100,152,296,385,584,644,770],0xa394827765465481457b39268516780610123100324,[0x47d5794863021,0x47d5974683201]⟩)) (.leaf ⟨[15,97,168,276,448,560,580,642,776],0xa49081756354649393877268819760206358130225014,[0x3e08794653201,0x3b69658471230,0x3e39865742130,0x3e59758463210]⟩)) (.node (.leaf ⟨[15,164,328,400,552,580,641,770],0xa4918570616594245789360826971852630587102313204,[0x3069684751302,0x2f39687453102,0x31c9586741302,0x1aa8975642103,0x2f39864751320,0x3069867453120,0x31c9857643120,0x1aa8796541230,0x31d9658743210]⟩) (.leaf ⟨[15,88,168,193,274,388,546,580,776],0xa3908475269154364829935261816a706283102351074,[0x4478697543210,0x3fb9658473102,0x3fb6985743102,0x4486854973210,0x3c29685473210,0x3c26958743210]⟩))) (.node (.node (.leaf ⟨[15,200,280,416,529,546,644,832],0xa8948971635404678235772056961752350638131022104,[0x23d9758642013,0x2409867453120,0x1d48794562130,0x21f9874652310,0x25a9876452301,0x1fa9687542310,0x2649758643120]⟩) (.leaf ⟨[15,146,200,276,352,552,577,644,770],0xa49582761605434682632972599178809167032131054,[0x3f99658743102,0x4279587643012,0x3cb7986540213]⟩)) (.node (.leaf ⟨[15,224,276,321,392,560,584,644,770],0xa69285746754149783169206012598305682312001534,[0x37d8795463201,0x37d9768452130,0x3988795461230]⟩) (.leaf ⟨[15,161,200,274,352,388,548,578,656,776],0xa590847167534799386628181962067581230325014,[0x4639876543210,0x4679768452310,0x4689875643210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,97,392,552,592,642,772],0xa794857369025341408693576297830168758057691320214,[0xa19486573012,0xa19846573102,0xbb9564872130,0x979865472130,0xa89865742130,0xb09867542130,0xbb9654872310,0x979685472310,0xa89685742310,0xb09687542310,0xc59584763120,0xc59854763210]⟩) (.leaf ⟨[15,81,98,148,296,448,530,545,648,772],0xa194857364654240393570287816370583025216014,[]⟩)) (.leaf ⟨[15,97,162,328,388,548,592,648,770],0xa49280776465454163938712598130307658512030214,[0x3c99785641320,0x3c79867543210,0x3d59675843120,0x3a79865741320]⟩)) (.node (.leaf ⟨[15,146,328,388,548,577,648,770],0xa492807364154976487239381825a718650632932101054,[0x28d9876542310,0x2e08976453012,0x2e09785641302,0x2cc8975643201,0x3089786542130,0x2959876452310,0x2fe9874653210,0x3099876543210,0x1bf8974652310,0x22f8796543210]⟩) (.leaf ⟨[15,100,152,161,296,322,532,584,896],0xa29183756445604798937296815276608572013321504,[0x43d8479563201,0x36c7984563102,0x43d7846953120,0x3d39756843120]⟩))) (.node (.node (.leaf ⟨[15,289,324,392,560,584,644,770],0xa493817864750304752539892a121678960285353162014,[0x21a9857642301,0x21a9875643201,0x1e29876543201,0x2279867452310,0x2279876453210,0x2289857641230,0x2289875642130,0x2299876543210,0x22a9876453210,0x22b9876543210]⟩) (.leaf ⟨[15,146,200,324,416,532,546,577,776],0xa69584712615434078936102678175706529230531024,[0x4139865741302,0x3c98957461203,0x4149764853120,0x3cd8649752310]⟩)) (.node (.leaf ⟨[15,50,194,328,388,532,577,648,800],0xa7998872645185426703696257b165106528023131034,[0x3609786451302,0x35c9867453201,0x3678796542103,0x36e9768542310]⟩) (.leaf ⟨[15,82,164,273,296,448,546,584,656,772],0xa490867563542489386721981651063873102215034,[0x4529857643210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,200,280,386,552,644,832],0xa499867061573454697283325860217598702651833100124,[0x1589876543210,0x1688976453120,0x1387896453120,0xb59876453210,0x1689876543210,0x1388796543210,0xb58976543120,0x1798976453120,0x17e7968453120,0xe69876453120,0x18b7968543120,0x1799876543210,0x18b9768453210,0x17e9768543210,0xe68976543210,0x18f8769543210,0xf38796543210]⟩) (.leaf ⟨[15,81,146,224,292,322,392,552,580,641,784],0xa0948972685546730912686127306235712503014,[]⟩)) (.leaf ⟨[15,152,224,296,336,529,546,580,896],0xa69180746958432317729681516830305286302720154,[0x3a17546982310]⟩)) (.node (.leaf ⟨[15,88,168,273,388,546,580,776],0xa39b8274964545371478253628571568380532921006104,[0x3467849653201,0x3456798453201,0x2fe9786453201,0x3468794563210,0x3457689543210,0x2fe7968543210,0x3496854973210,0x25e9685473201,0x25e6958743210]⟩) (.leaf ⟨[15,162,200,292,336,385,530,608,644,776],0xa194867069584967382528021673065710325231104,[0x4528965742301,0x4568765943210]⟩))) (.node (.node (.leaf ⟨[15,290,324,392,548,584,642,784],0xa29681746335420465193877208817950178a9235062104,[0x2068965741320,0x2068957643210,0x2069875643120,0x1ba8956742310,0x1ba9865742130,0x1ba9876543210,0x27c8957462130,0x27c9875462310,0x27c8945763210,0x27d8946752310,0x27d9864752130,0x27d9876453210,0x27e9876543210]⟩) (.leaf ⟨[15,224,274,328,388,548,578,648,769],0xa79984726654046917531882733108106825325010234,[0x42b9876543210,0x3cb7869543012,0x37a8796543201,0x3978769542310,0x40a9876543210]⟩)) (.node (.leaf ⟨[15,168,196,292,336,545,578,656,776],0xa09183744665254873819267812576207653523103104,[0x3a77985643102,0x36a9654873120,0x3827986542130]⟩) (.leaf ⟨[15,152,224,292,328,385,552,580,642,784],0xa795897461524788362590168753085263216120304,[0x4656974853102,0x46d7968543201,0x46d9765843210,0x4659678453120]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,56,196,328,648,772],0xa0978473163654a183465279382792170659850268931152004,[0x5a6789453201,0x5a7698453201,0x5a8967453201,0x5a9876453201,0x5a6789543201,0x5a7698543201,0x5a8967543201,0x5a9876543201,0x679768543201,0x677986543201,0x5a6789453210,0x5a7698453210,0x5a8967453210,0x5a9876453210,0x5a6789543210,0x5a7698543210,0x5a8967543210,0x5a9876543210,0x679768543210,0x677986543210,0x6c9658473210,0x6c6985473210,0x6c9658743210,0x6c6985743210]⟩) (.leaf ⟨[15,88,100,146,296,448,529,546,648,772],0xa495817361654049773926181072075833026213054,[0x46a7695843021]⟩)) (.leaf ⟨[15,49,196,328,416,546,592,648,772],0xa19084756854247693606278316825706258523031014,[0x3b79786541320,0x3b79876543120]⟩)) (.node (.leaf ⟨[15,196,274,392,546,584,641,772],0xa1948277636594104658393878279316550692153201204,[0x2b19876543210,0x2949687452301,0x2c69687542301,0x2c09875642103,0x2e69876543102,0x2c19876542310,0x2b49875643210,0x2f79768542310,0x21a8795642310,0x1ca8967543210]⟩) (.leaf ⟨[15,148,224,296,336,545,578,648,772],0xa49580742615348973926287917286809657310210354,[0x3d87985643102,0x36a8657943120,0x3957986542130]⟩))) (.node (.node (.leaf ⟨[15,193,336,416,560,578,644,776],0xa4968573605414893657272581681736520538710232014,[0x1f29685471230,0x1f29658741320,0x1d89785463210,0x1d89758643120]⟩) (.leaf ⟨[15,97,162,324,392,529,584,644,770],0xa09485736425461428536380827991877032532610014,[0x3f69768451230,0x4079867542310,0x3f79876543210,0x3c98976542310,0x3687698453210]⟩)) (.node (.leaf ⟨[15,98,168,328,388,536,704,800],0xa29384716b5746952536258319167588015276343002104,[0x2668567943120,0x2668659743120,0x2668795643210,0x2668976543210,0x2878596743120,0x2878957643120,0x2878675943210,0x2878769543210]⟩) (.leaf ⟨[15,88,168,289,322,388,546,580,656,776],0xa094867162254346893526081577058322173301054,[0x4577698543210,0x4609764852310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,56,97,392,584,642,772],0xa490857267465743146503839265873168097052983201124,[0x1598496573012,0x1598946573102,0x12c9547683102,0x15a9578463120,0x1559875463120,0x15b8965743120,0x15c8967543120,0x15a9758463210,0x1559785463210,0x15b8695743210,0x15c8697543210,0x15d7598463120,0x15d7958463210]⟩) (.leaf ⟨[15,97,152,194,296,324,385,560,584,644,770],0xa0948675625414688372809162306751232300514,[]⟩)) (.leaf ⟨[15,224,273,324,392,530,584,644,800],0xa39580746651468283059217216857706218452010334,[0x3e99856742310,0x3e99865743210]⟩)) (.node (.leaf ⟨[15,88,273,296,388,546,580,648],0xa3908487269445631475853927661597370615921031204,[0x32e6849753102,0x3276894753102,0x32a6798453201,0x3308695473210,0x3317698543210,0x2ec7968543210,0x3326854973201,0x3335694873201,0x3346598743210]⟩) (.leaf ⟨[15,56,98,196,292,392,584,642,784],0xa09584776415423459839260617220596378132031064,[0x43d8769543120,0x4178796543210,0x4366795843210,0x3a69756843120,0x36b6958743210]⟩))) (.node (.node (.leaf ⟨[15,152,292,448,532,608,642,776],0xa29483756654043179308821a7169281065879210352064,[0x2369874652310,0x2349876453210,0x1ef9875463210,0x1e59785643210,0x26e9874652310,0x2699578462130,0x26c9875462130]⟩) (.leaf ⟨[15,88,162,324,392,552,577,644,770],0xa094857364859714a3267392176129207638531210054,[0x4239876543210,0x41c9786543210,0x41b9867453201,0x42c9867543201,0x42f9875642310,0x3838965743210]⟩)) (.node (.leaf ⟨[15,196,296,321,400,532,584,672,770],0xa09485736654248393867261816570106387321512004,[0x36d9874653102,0x3859874653120,0x3939768451230,0x39f9867543120,0x3a19748653210]⟩) (.leaf ⟨[15,104,196,274,289,392,536,578,672,772],0xa594817265056437293326581677025811438230014,[0x44e9867543210,0x45d9784653201,0x4509764853210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,168,328,536,546,580,896],0xa490857364154224617893623879817650701598632035104,[0x899675843120,0x899768543210,0xc69785643120,0xc69876543210,0x7c9658743210,0xb59865743021,0xb59687543201,0xd39768543120,0xe09784653120,0xe79874653120,0xe69687543120,0xd39675843210,0xe79786453210,0xe09876453210,0xe69865743210,0xf39548763210,0xf49854763120,0xf49587463210]⟩) (.leaf ⟨[15,161,200,280,322,388,552,580,642,769],0xa493807566543245698b37290912780732310501214,[0x4809786543102,0x4738976543120,0x47c9786543210,0x4548769543120]⟩)) (.leaf ⟨[15,97,168,276,448,548,592,642,776],0xa49081726654349253878267916578708256120335014,[0x36d8697453201,0x3dc9574862130,0x3d89865742130]⟩)) (.node (.leaf ⟨[15,304,324,392,529,546,584,644],0xa4928707164752884655390621791653230587632011034,[0x2c39748651203,0x2c39784652103,0x30a9876453201,0x2c39748561230,0x2c39784562130,0x30a9876543210,0x3159687453201,0x3159687543210]⟩) (.leaf ⟨[15,49,168,194,280,324,548,584,896],0xa19482776957434658b38269615237507683320100124,[0x38c9876453210,0x38b7965843210,0x3a87896453210]⟩))) (.node (.node (.leaf ⟨[15,200,292,385,532,552,642,832],0xa0948378625471462587359926161739050693725131004,[0x1de9865742301,0x2399768453102,0x23e9758643102,0x2469765842310,0x2429678453120,0x1f79874561230,0x24e9658742130,0x2529876453210,0x2569658743210,0x2419685743210]⟩) (.leaf ⟨[15,88,164,274,392,552,578,641,772],0xa19284736787541046286382979156506291530213054,[0x4079784653201,0x41a9587643102,0x4199875643102,0x41b9867453012,0x3898957643210]⟩)) (.node (.leaf ⟨[15,81,162,324,392,530,584,644,800],0xa09784736265414358237082199158501683235610074,[0x3879865742310,0x3849764853120]⟩) (.leaf ⟨[15,50,224,273,328,388,532,578,648,800],0xa195847260584919375327661307035814250106324,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,161,324,392,548,584,642,784],0xa1948378646527046585391728991603220653735200114,[0x19f9867453201,0x1b79874653120,0x1b89867453210,0x1b99867542310,0x1ba9865742130,0x1bb9785462310,0x1bc9864753210,0x1bd9758642310,0x1b09687453210]⟩) (.leaf ⟨[15,56,84,164,273,328,386,545,578,648,772],0xa0918375644578247593627190806751322030164,[0x4898697541302]⟩)) (.leaf ⟨[15,50,200,324,416,548,592,642,776],0xa49581726654047893163265810770862591253031024,[0x3b29685743120,0x3b69867542310,0x3b59658742310,0x3ef9786542310]⟩)) (.node (.leaf ⟨[15,56,274,324,392,546,584,644],0xa3968407463251481426983926551827069513815020374,[0x32e8957463210,0x3208975463210,0x29d9854673120,0x3209857643210,0x32e9875643210,0x29d8945763120,0x33d9876543210,0x2ba9876543210,0x34d7698542130,0x3505689473210,0x3506598743210]⟩) (.leaf ⟨[15,100,162,273,322,392,552,577,656,772],0xa092847168354645853729217716080565321031204,[0x4539857463102]⟩))) (.node (.node (.leaf ⟨[15,168,280,448,530,584,644,800],0xa5978470685124973933209656195821032857641203104,[0x2579874653210,0x1ee9876453210,0x1d79785463210,0x2669876543201,0x2879857643120,0x2849874653210,0x2709876453210,0x27a9876543210,0x2899658743210]⟩) (.leaf ⟨[15,162,200,276,352,530,577,644,776],0xa19582744665474802937602583127806513032531104,[0x41f9847653201,0x4339687453102,0x3627986543102,0x43d9854763210]⟩)) (.node (.leaf ⟨[15,50,196,328,386,532,577,648,800],0xa19486726859434718036992635167702516023531024,[0x3ae9786451302,0x3739867453102,0x3af8796542103]⟩) (.leaf ⟨[15,56,200,274,324,416,548,592,642,776],0xa4958172675464883b2659172301625872530310014,[0x4688975463120,0x4689857643210,0x4708659743120,0x4706895473210]⟩)))))))

private def subTree_5 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,386,529,608,644,776],0xa69184726433598547281035176b239607185a9805672210304,[0x199685741203,0x199865742103,0x199687541203,0x199867542103,0x1a9654871032,0x1a9658471032,0x1b9564871302,0x1b9568471302,0x1c9865472301,0x1d9865742310,0x1d9867542310,0x1b9654873102,0x1b9658473102,0x1c9685473201,0x1d9685743210,0x1d9687543210,0x1e9584761302,0x1e9854763102,0x1e9587461302,0x1e9857463102]⟩) (.leaf ⟨[15,97,168,280,324,386,546,584,644,769],0xa0938574639542478568362797180b0635123201014,[0x4778795643012,0x4778967542130,0x4769865743210,0x4576897543201]⟩)) (.leaf ⟨[15,81,162,324,392,548,584,656,770],0xa39085746925486473736892608129106237520113054,[0x3609875643210,0x3ba9684753120,0x3bb9864753210]⟩)) (.node (.leaf ⟨[15,100,328,386,530,545,648,772],0xa0948172645356464237853709281819270563932150104,[0x2a19857643210,0x2b29784562031,0x2ca8965472031,0x2b89786543102,0x2d09785461320,0x2d19854763210,0x2d29784652130,0x22c8954762130,0x2d39786453120]⟩) (.leaf ⟨[15,88,162,296,388,529,580,648,770],0xa39482716546543740680392758193506872250131024,[0x40e9867543210,0x4288796543210,0x41b8967453201,0x40f9874652310]⟩))) (.node (.node (.node (.leaf ⟨[15,100,273,392,536,546,704,772],0xa0958674697549348262371125791638080625331250104,[0x1de9785643201,0x1b79658472130,0x1b39685473120,0x1c79867542130,0x1e69685472301,0x1e79584763210]⟩) (.leaf ⟨[15,49,82,152,224,290,328,388,552,580,641,784],0xa596847b6759483328721761057320112030564,[]⟩)) (.leaf ⟨[15,200,280,324,416,552,592,644,770],0xa49381756654046893820771589320568731032121504,[0x3c19876543210,0x3e89876453210,0x3e88967543210,0x3ef9876543210,0x3f39876453210,0x3f38967543210,0x3f59876543210]⟩)) (.node (.leaf ⟨[15,162,200,296,324,536,644,770],0xa49182745623564649871b3927581937016538253002104,[0x3459785643120,0x3459876543210,0x2ec8795643120,0x2ec8976543210,0x3387986543210,0x2ea9785643120,0x2ea9876543210,0x2f57986543210,0x3577986543120,0x3577895643210,0x3585678943210,0x27c7985463210,0x27f9658743210]⟩) (.leaf ⟨[15,100,146,273,328,416,536,546,704,772],0xa194807763524815367825691026021383460215304,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,56,448,545,578,644,776],0xa493867062569414758293a78275397105865092832031104,[0x11e9748652013,0x11e9784652103,0x1359854762103,0xfd9687452130,0x1209857462130,0x11a9586742130,0x12a9856742031,0xfd9678452310,0x1209875462310,0x11a9568742310,0x12a9865742301]⟩) (.leaf ⟨[15,49,84,104,152,292,386,578,644,776],0xa094867367415487485b39281735032181520320164,[0x4727689453210,0x4727869542310]⟩)) (.leaf ⟨[15,97,168,276,448,536,580,642,800],0xa59081746257469393173286816570607358430225014,[0x36d9785643102,0x3e29674853120,0x3a49768451230]⟩)) (.node (.leaf ⟨[15,200,292,400,545,580,642,776],0xa0968475631584346729378723921986080762525131004,[0x2f49867453201,0x2288967543201,0x2d59874651320,0x3079786453120,0x3199786543210,0x1c28976542130,0x30d9874653210,0x31e9768543210]⟩) (.leaf ⟨[15,81,162,200,296,324,536,644,770],0xa4928374b657564146585362378172907562310012034,[0x3fc9785643120,0x3ff7986543210,0x4487895643210,0x3bc7985463210,0x3bf9758643210]⟩))) (.node (.node (.leaf ⟨[15,145,296,448,546,592,648,772],0xa4918075635842467937572681961753880751631022034,[0x21f9678543102,0x2498965473120,0x2489864753210,0x2049758642310,0x1f19785642310]⟩) (.leaf ⟨[15,81,162,328,388,548,578,648,769],0xa09483716465787415629318527081392089652310034,[0x41b8976542130,0x4009865743210,0x3798965742310]⟩)) (.node (.leaf ⟨[15,224,289,324,392,548,584,656,770],0xa49688776051475253869213215879305628301620134,[0x3648769543201,0x3939865742310,0x3959768543210,0x3999765843210]⟩) (.leaf ⟨[15,100,152,273,296,448,560,584,644,770],0xa495807162546497392688125673056780123312504,[0x4657695843201,0x4689658473120,0x4678695743120]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,98,392,529,552,644,832],0xa094867561253414983693727268903165278019a72315004,[0xa99685743102,0xbd9865743102,0xb29687543102,0x719786543120,0xad9857643120,0xa69764852301,0xaf9768452301,0x989875462301,0xbf9865742310,0xc69758463102,0xc79684753201,0xc89854763102,0xc99687453201]⟩) (.leaf ⟨[15,56,200,273,322,388,545,580,642,776],0xa390827466548714532938237512870952601536104,[]⟩)) (.leaf ⟨[15,152,292,328,385,532,552,704,770],0xa79483726158404683936297816572508367302121054,[0x3a69874653201,0x3c89876453102,0x3d18976543102,0x3d59854763210,0x3d49857463120,0x3d39857643120,0x3699785643120,0x3d69847653210]⟩)) (.node (.leaf ⟨[15,196,328,386,529,546,648,772],0xa792847564354188406720369627191a510652952033104,[0x29b9876543210,0x2c08795641230,0x2c08975642130,0x29c9876452130,0x3059785641320,0x3059875643120,0x30a9768543210,0x22d8795641230,0x22d8975642130]⟩) (.leaf ⟨[15,49,88,168,322,400,608,644,776],0xa09784796165314723825a10516873305967132200584,[0x3e55498763102,0x3e59756483120,0x3e57965843210]⟩))) (.node (.node (.leaf ⟨[15,289,324,392,532,584,672,770],0xa2948175683540469328367926761579870632a30152014,[0x1df9867543201,0x21b9875643201,0x2218976543102,0x22c9865743210,0x22d9867453210,0x22e9876453210,0x22f9857642130,0x2309876543120,0x2259865743210,0x2319857643210,0x2329876453210]⟩) (.leaf ⟨[15,84,146,328,416,546,577,648,772],0xa49180756435724869938772968173605813312020514,[0x4129875643021,0x3c78976453102,0x4109764853120]⟩)) (.node (.leaf ⟨[15,82,162,324,392,529,584,644,800],0xa09384716275464958236092175167805673235110034,[0x3669758642301,0x3629687543201,0x36f9856742310,0x36c9865743210]⟩) (.leaf ⟨[15,56,194,289,324,392,546,584,644,784],0xa194857360548648293826771532061750352213014,[0x44c8957463201,0x4589875463210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,56,321,392,584,642,772],0xa894817260751348342967935283610169256075980352104,[0x16d7986453102,0x12f9856473102,0x16d7986543102,0x12f9856743102,0x16d9768453120,0x12f8965473120,0x16d9768543120,0x12f8965743120,0x1637958463201,0x1639785463210,0x1637958643201,0x1639785643210,0x1919786543210,0x1927698453021,0x1927698543021]⟩) (.leaf ⟨[15,82,168,193,292,328,400,536,608,644,770],0xa7938470685647b35270915620673503212511034,[0x4857985643201]⟩)) (.leaf ⟨[15,97,152,296,448,560,584,642,772],0xa49581706254647973926570819762305628102330514,[0x3c58945673102,0x3ea9578463120,0x3c19875463120,0x3eb9658473210,0x3e88695743210]⟩)) (.node (.leaf ⟨[15,161,200,296,324,536,644,770],0xa29489768650543345a76b3528061597270632803112014,[0x3446798543201,0x2977986453201,0x2959678543201,0x3429875643210,0x3458967453210,0x2a88795463120,0x3487958643120,0x3499674853210,0x34a5679843201,0x24a7985463210,0x24f9758643210]⟩) (.leaf ⟨[15,100,162,273,322,392,545,584,656,772],0xa09584776835414578319b296615090511326032204,[0x4579876542013,0x44e9754863102]⟩))) (.node (.node (.leaf ⟨[15,196,296,386,530,548,648,832],0xa2948671635947495285386b21391578056372131602004,[0x1b89875643120,0x2079786541320,0x1c89786541230,0x20c9875643120,0x20d9876542310,0x1c99785643210,0x27f9857642130,0x27c8976542310,0x2809768453210,0x2819658743210,0x2828795643210]⟩) (.leaf ⟨[15,162,273,324,392,545,584,644,770],0xa09982756445671465837380829761393069532110204,[0x4349876542103,0x4379876542130,0x3fa9875641320,0x41c9875643120,0x4389857642310,0x3627896452310]⟩)) (.node (.leaf ⟨[15,196,280,321,416,532,608,648,770],0xa69485726850437193801239718562302678013521604,[0x36d8965743201,0x3818796453102,0x3a49864753120,0x3819867451230,0x3a79785462130]⟩) (.leaf ⟨[15,56,196,273,328,416,546,592,648,772],0xa690847567521489332892165878076915230312064,[0x46d7859643201,0x46d8795463210]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,100,152,296,584,896],0xa79486756943542243618038217399165837010529867021504,[0x627865943201,0x628769543201,0x5c7984563102,0x5c9785463102,0x636795843102,0x689765843102,0x637698543102,0x687968543102,0x627865943210,0x628769543210,0x5c7984563120,0x5c9785463120,0x636795843120,0x689765843120,0x637698543120,0x687968543120,0x6a7984563210,0x6a9785463210,0x6d9754863210,0x6d7958463210]⟩) (.leaf ⟨[15,224,273,290,324,392,530,552,577,644],0xa799845746250417863098276316810860215210334,[0x44e8765942310,0x44e7869543201]⟩)) (.leaf ⟨[15,49,196,328,416,530,608,648,772],0xa390817866574652b3089273217859507263524031014,[]⟩)) (.node (.leaf ⟨[15,152,328,388,552,580,641,770],0xa4938971640543224098763529681076370658152311054,[0x2c29786543201,0x2ea9687453201,0x2e28976453201,0x2f19687543201,0x2f59876543201,0x2bb9876543210,0x2959867453210,0x2d49867543210,0x2e29785643120,0x2e79786543210,0x2f89876543210,0x2f99768543210,0x1c38974653210,0x1cb8697543201]⟩) (.leaf ⟨[15,112,196,328,416,529,546,648,772],0xa49288776815640503879263517638306957520131024,[0x39b8695741320,0x39b8965743120]⟩))) (.node (.node (.leaf ⟨[15,84,296,388,529,546,648,832],0xa09683726515488436253177256b1207590583742311004,[0x1f39857643102,0x1f49875643102,0x1f59786452103,0x1f69785462130,0x1f78954672130,0x1f89786542130,0x1f99784653210,0x1fa9786543210]⟩) (.leaf ⟨[15,104,162,324,392,536,577,644,770],0xa4978573642564841673b362899152106375312020014,[0x3f89876543210,0x4029786453201,0x3ff9867453201,0x4058967543201,0x4089768453120,0x4099875643210,0x38d8965743210,0x3697698453210]⟩)) (.node (.leaf ⟨[15,56,194,324,392,584,644,770],0xa19084756356428740693239205819a6053127823751014,[0x2d76789453210,0x2d77698453210,0x2d78967453210,0x2d79876453210,0x2d76789543210,0x2d77698543210,0x2d78967543210,0x2d79876543210]⟩) (.leaf ⟨[15,161,200,274,352,388,548,592,642,776],0xa590847168524977368628191733087561230325014,[0x45c9865743210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,97,152,296,584,642,772],0xa39784760645854224839653628730b123759065371020114,[0x15e8945673102,0x11d9457683012,0x15f7985643102,0x1609574863120,0x1619578463120,0x1629875463120,0x1638967543120,0x1548745963201,0x1649658473210,0x1658695743210,0x1668697543210,0xc69654873210,0x1677948563201,0x1687986543210]⟩) (.leaf ⟨[15,56,161,196,273,328,386,530,608,648,772],0xa1948978625054870332716128706552303120164,[]⟩)) (.leaf ⟨[15,224,289,324,392,546,584,644,784],0xa49981756250487983066271715092302685351620134,[0x3e37968543201,0x3e37986542301,0x3e39768542310,0x3e39786543210,0x3e49856742310,0x3e49865743210]⟩)) (.node (.leaf ⟨[15,49,88,324,392,552,644,770],0xa2918973654456370479653728381029560875931020124,[0x3296798453201,0x2c29768543201,0x3318795463120,0x3357958643120,0x32b9785643120,0x3367986543210,0x3377698543210]⟩) (.leaf ⟨[15,98,148,168,280,324,548,584,896],0xa49583776425404137839261578210732568023161504,[0x4188675942310,0x4188769543210,0x3a89784563201,0x3907965843201,0x3907698542301,0x3ec9784563210]⟩))) (.node (.node (.leaf ⟨[15,148,296,448,530,608,648,772],0xa0918475665334719937582977156082076531831422004,[0x2269874653210,0x2109786452310,0x1d09875462310,0x1ed8795643201,0x26f8695743210,0x2709768453210]⟩) (.leaf ⟨[15,100,146,328,416,536,577,644,770],0xa49783726415704978530692638193605891013221504,[0x41f9875642130,0x3ae8975463012,0x3838975462310]⟩)) (.node (.leaf ⟨[15,200,276,321,416,548,578,656,776],0xa49089776154249853678261316570605891132023504,[0x37e8974562301,0x37e9874652310,0x3a09874653210,0x3a19867543210]⟩) (.leaf ⟨[15,104,194,280,289,388,560,580,648,770],0xa490837264954145753627871328016535230126014,[0x4699847653210,0x46a9874563210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,88,416,530,548,648,832],0xa49783706515454098839692a816615093205168733102274,[0x7d9654873210,0x919685473021,0xc09865473021,0xb69658743201,0xca9687543102,0xe89658742130,0xf09687452130,0xda9684572310,0xec9854672310,0xe99687542310]⟩) (.leaf ⟨[15,84,168,280,322,388,548,584,642,769],0xa092847168354274368936251698013725271301054,[0x47e9876543210,0x4779876453210,0x4778967542310,0x4808796543201,0x47a9876543210]⟩)) (.leaf ⟨[15,152,193,296,324,532,584,672,770],0xa49582743665404683b38237916527705982302101154,[0x3ce9475863201,0x3639865473201,0x3ba9654873120,0x3d79658473120,0x3d99658743120,0x3a98459763201]⟩)) (.node (.leaf ⟨[15,196,304,328,529,546,648,772],0xa4908174265758434585390621791537680793632011204,[0x29e9847652103,0x2c49874652103,0x22d8975462103,0x29e9847562130,0x2c49874562130,0x22d8975642130]⟩) (.leaf ⟨[15,81,162,200,280,324,552,644,770],0xa09389745644567146527362988197205718231102034,[0x4118965743120,0x41b7986543210,0x4459674853210]⟩))) (.node (.node (.leaf ⟨[15,200,296,386,536,545,644,832],0xa2918475605847469239382706131687560527835100214,[0x2119768543102,0x2259786453102,0x2529876543102,0x1e09875643120,0x23b9867453120,0x23f9867543120,0x2479765843201,0x2439768453210,0x24a8976453210,0x24f9658743201,0x2579658743102,0x2588795643210]⟩) (.leaf ⟨[15,104,146,276,448,546,577,644,776],0xa49085716354824891936772866175809176103225304,[0x4129768543210,0x3b19587642013,0x3769857642103]⟩)) (.node (.leaf ⟨[15,104,193,276,392,536,578,644,800],0xa79684736485904672931257510369206538102523104,[0x36f9864753201,0x3879854763210,0x3839785463120,0x3869685743120,0x3889584763210]⟩) (.leaf ⟨[15,146,224,292,328,385,546,580,648,784],0xa593847761504589376826121706018372036510234,[0x4648975643210,0x4637968543201,0x4658765943210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,289,324,392,548,584,656,770],0xa7968374650542143965387921521637880697250132014,[0x1a09867543201,0x1aa9876543201,0x1be9865742310,0x1bf9867453210,0x1c09857641320,0x1c19875642130,0x1c29876543120,0x1c39864753210,0x1c49847652310,0x1c59876543210]⟩) (.leaf ⟨[15,49,84,152,292,328,386,552,578,644,769],0xa4928379646587043683b25197706351200132514,[0x4899876543201,0x4837698543210]⟩)) (.leaf ⟨[15,50,200,324,416,532,608,642,776],0xa19482756057461393683267810760378215254031024,[0x3b49768543210,0x37e9685743120,0x3859856742310]⟩)) (.node (.leaf ⟨[15,56,274,324,392,548,584,642],0xa0948687164759286475353329891562085673132110204,[0x3468957463210,0x33c8975463120,0x2979864573120,0x33c9857643210,0x3469875643120,0x2978946753210,0x3219876543210,0x2969876543210,0x3518659743120,0x3516895473210,0x3525698473120,0x3526589743210]⟩) (.leaf ⟨[15,97,164,273,328,386,530,552,704,772],0xa49681756354746288391b285917620651320203014,[0x45d8769452310,0x44f9785463120]⟩))) (.node (.node (.leaf ⟨[15,224,328,400,536,578,644,800],0xa6918477605549823879275633156908079532630212014,[0x2679876543210,0x1f29768453120,0x2889846753120,0x27b9684752310,0x2729678453210]⟩) (.leaf ⟨[15,152,290,328,388,552,580,642,769],0xa3928175644568648523b3921771a9802371650231004,[0x3ff8975643120,0x3ff9876543210,0x42c9876543210,0x4347985643021,0x4349786543201,0x4399876543120,0x4398975643210,0x43e8956743210,0x39e8796543210]⟩)) (.node (.leaf ⟨[15,98,148,328,386,529,552,704,772],0xa69480726157434678935082535179703689032521104,[0x3b08695742130,0x3b18957643021,0x3b28976543210]⟩) (.leaf ⟨[15,52,200,280,324,416,552,592,644,770],0xa493817568540467392615893205687310321215074,[0x46e9674583210,0x46e6947853210,0x4707895463210,0x4708759643210]⟩)))))))

private def subTree_6 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,388,529,546,648,832],0xab97847169356840415722350768265a951a638609281210304,[0x1f9658741023,0x209685742013,0x219865741023,0x229687452103,0x1f9658471032,0x209685472031,0x219865471032,0x229687542130,0x1a9874652310,0x239867452301,0x239867542310,0x249654873021,0x259658473102,0x269865473102,0x259658743120,0x269865743120,0x279548761032,0x289584763021,0x299854761032,0x2a9587463102,0x2a9587643120]⟩) (.leaf ⟨[15,200,273,296,322,388,536,546,580,641],0xa390842746654814673938270518970321502321504,[0x4767869542103,0x4768796452130,0x4799876543210,0x44e7849653120,0x44e8794563102]⟩)) (.leaf ⟨[15,145,290,324,392,552,578,644,784],0xa59483706575846482b37092658167206593302121014,[0x35c8957642130,0x3bc8954762310,0x3bc9857463210,0x3bd8947652130,0x3be9876543210]⟩)) (.node (.leaf ⟨[15,100,274,392,546,584,644,769],0xa0978173648456a246571937a5219816560923853120304,[0x2be9865741032,0x2b79768543102,0x2b39875463012,0x2cb9685742103,0x2c69687542103,0x2d49687542130,0x2d19765843120,0x2d59684753120,0x2d69687453210]⟩) (.leaf ⟨[15,82,164,352,392,536,577,642,772],0xa69083746815424658935772915176805637321012034,[0x4139857643120,0x4299786453012,0x3798957462013]⟩))) (.node (.node (.node (.leaf ⟨[15,49,324,392,532,552,704,770],0xa6948071635784749532376923681659050769832011024,[0x1b49758461320,0x1b89785462130,0x1b89758641230,0x1b49785643120,0x1e89785642310,0x1e89758463210]⟩) (.leaf ⟨[15,49,84,152,224,292,328,386,552,578,644,784],0xa69485796250483b23176705268312001632514,[]⟩)) (.leaf ⟨[15,104,196,280,416,546,592,648,772],0xa49081756425648973926781657230526871123035014,[0x3c59765843210,0x3eb9687543210,0x3e87968543201,0x3f49586743210,0x3f37968543210,0x3f59754863210]⟩)) (.node (.leaf ⟨[15,52,200,280,324,552,644,770],0xa793847596485423146976352b182652086157303112004,[0x3326947583201,0x3499674583210,0x2f89754682301,0x3496947853210,0x3329674853201,0x2f87945862301,0x2f89768543201,0x2f87986453201,0x3516947583210,0x3577895463210,0x3578759643210,0x3519674853210,0x2839658473210,0x2836985743210]⟩) (.leaf ⟨[15,82,168,289,328,388,536,548,704,770],0xa294857063541462893827071626038570165321034,[0x4598795643201]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,280,448,552,577,642,772],0xa491837266579484753153679215800168397058263210024,[0x11e9847653102,0xff9786452013,0x10c9786542013,0xa58957642103,0x11e9874653120,0xff9768452031,0x10c9768542031,0xa58975642130,0x1359854763210,0x1219857462301,0x1219875462310,0x1329857642301,0x1329875642310,0x13a9748653102,0x13a9784653120]⟩) (.leaf ⟨[15,49,82,104,152,290,388,580,641,776],0xa19482786347546345753b236916560572301001284,[0x4717958643102]⟩)) (.leaf ⟨[15,100,193,274,392,536,578,672,772],0xa49089736715424657539882597106607528132023104,[0x3c69685742310,0x3cc9865741302,0x3a59685472310]⟩)) (.node (.leaf ⟨[15,164,328,400,545,578,648,772],0xa4918572646543340719385821901637870598631522004,[0x2d69876453201,0x1c18796543201,0x2d69784652310,0x1c18975642310,0x30e9786452310,0x30e9874653201,0x31d9876543210]⟩) (.leaf ⟨[15,88,193,276,290,392,552,578,644],0xa691843746775428425653b2589167207539031203104,[0x4497698453210,0x3fc9586473102,0x4029876543012,0x43c8695473120,0x4098659743210,0x35e6594783210]⟩))) (.node (.node (.leaf ⟨[15,168,273,328,536,546,580,896],0xa3998574631548742168362793801567920685710252304,[0x1a69857643102,0x23b9786453102,0x2339758463120,0x25b9784563021,0x2089687543120,0x2359754863210,0x25e9785463201,0x24a9865743210,0x2659548763210,0x2669587463201]⟩) (.leaf ⟨[15,81,162,324,392,545,584,644,770],0xa09982786445791463525380726861393026532110074,[0x41a9865741320,0x4239785643120,0x3ae8965742310]⟩)) (.node (.leaf ⟨[15,146,292,328,385,532,608,648,770],0xa59488706465134687938272632179106539302121054,[0x3749864750321,0x3659867453021,0x3979876542310,0x38e9854763210]⟩) (.leaf ⟨[15,82,145,168,289,324,532,546,584,896],0xa092867465358146753789216815970693125010234,[0x4589865473210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,322,392,529,584,644,800],0xa692857463154704698293058251977156833072563021104,[0xbc9857643012,0x999785643102,0xaa9786543102,0x959857643120,0x729876453120,0xba9875643120,0x969874653201,0xa79867453210,0xb18976452310,0xbe9857643210,0xc69864753201,0xca9748653021,0xcb9784653201,0xcc9687453210,0xcd9687543210]⟩) (.leaf ⟨[15,49,200,280,322,388,552,580,642,769],0xa290847863579414763637208916050816351125024,[]⟩)) (.leaf ⟨[15,97,164,328,400,546,592,648,772],0xa09482786475914693256238516870306257512330014,[0x3828697543120,0x3d69564873210]⟩)) (.node (.leaf ⟨[15,162,324,392,529,584,644,770],0xa0948278691573434265853909267713960957253211004,[0x2949876543210,0x2e58976542310,0x2e18697543210,0x30b9678451230,0x2d09876542310,0x28e9876543210,0x30c9768542310,0x2278976542310,0x2308697453210]⟩) (.leaf ⟨[15,82,168,193,280,292,584,644,770],0xa59384720642547147869382506158706932032151034,[0x4419678453120,0x41a9576483012,0x4239675843201,0x3849654873210]⟩))) (.node (.node (.leaf ⟨[15,196,273,296,546,584,656,772],0xa4908375264154374869360827561785350697832102104,[0x1a29758643201,0x2209784653201,0x2239658471230,0x2279857642130,0x22e9875642130,0x2339654872310,0x2349548763210]⟩) (.leaf ⟨[15,273,290,324,392,530,548,584,641],0xa29486073651542749865381628091378097103521034,[0x4068956741203,0x4069876542130,0x4069865471302,0x4068945673120,0x4158945761320,0x4159854671023,0x4159875463102,0x4159867542310]⟩)) (.node (.leaf ⟨[15,104,196,276,392,536,577,642,800],0xa39786746525414378b35269816932903576102520104,[0x36f9746853102,0x36b9687453102,0x36e9586743102,0x35e9764853120,0x3639678453120,0x3698967543120,0x3708694753210]⟩) (.leaf ⟨[15,98,168,280,324,386,548,584,656,769],0xa190847362654548223926781697059812053316104,[0x44e9854763102,0x4519857463102,0x4577896543102]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,152,290,328,552,580,896],0xa1948577626584346289b3926175815937207569313021004,[0x1678965743120,0x1679867543210,0xc68974653021,0xc69876453201,0x1929857643210,0x1686985743021,0x1689687543201,0x18a8967543120,0xe79874563120,0x18b7896543120,0x18a9865743210,0xe78975463210,0x18b8795643210,0x1939658743210,0x1947698543210]⟩) (.leaf ⟨[15,145,164,200,276,296,322,536,546,580,896],0xa09684736854247353b2915870528631260152014,[0x4839857643210,0x4867659843210]⟩)) (.leaf ⟨[15,98,168,280,448,529,584,644,800],0xa39284716b56458253921763816527706853402130104,[0x3708795643120,0x3e78765943210,0x3a98769543210]⟩)) (.node (.leaf ⟨[15,104,161,324,392,536,644,770],0xa493807b674956424965353627081532770562803121104,[0x33c6798543201,0x2eb7985463201,0x2ea9678543201,0x3439875643210,0x32a8967453210,0x2d08795463120,0x30b7698543210,0x3327895643210,0x2358964753210,0x1eb7698453210]⟩) (.leaf ⟨[15,97,164,273,322,392,530,552,704,772],0xa097847268541485753806273912330755326102014,[0x4588769450321,0x4598759463021]⟩))) (.node (.node (.leaf ⟨[15,200,296,388,536,548,642,832],0xa1948277665945401838392570163293075618225063104,[0x1e89875643210,0x2089876543210,0x1bb9786543210,0x24a9876543210,0x24f9876543210,0x1cb9785643210,0x26a9875643210,0x2739876543210,0x27c9876543210,0x27f9867543210,0x2839867543210,0x2849658743210,0x2858795643210]⟩) (.leaf ⟨[15,194,273,324,392,545,584,644,770],0xa29380746650495461381329927081377058530161224,[0x4259876542130,0x4199867542310,0x4199876543210,0x3ca7869452130,0x3ca8796542130]⟩)) (.node (.leaf ⟨[15,56,194,324,392,529,584,644,800],0xa19485796254334687630269816975703189035221014,[0x39a9758643201,0x3899685743201,0x3a58967453210]⟩) (.leaf ⟨[15,164,200,276,296,321,536,546,580,896],0xa194827769543498753b28165326028353506120014,[0x4508964752301,0x4667985463201,0x4509867453210,0x4668794653210,0x46e9847653210]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,152,328,552,580,896],0xa19084736565489546271937261a82157980380756239302104,[0x5c9876543201,0x639768453201,0x5d8976453201,0x349876453201,0x689768543201,0x5d9785643102,0x669876543201,0x649687543201,0x5c9876543210,0x639768453210,0x5d8976453210,0x349876453210,0x689768543210,0x5d9785643120,0x669876543210,0x649687543210,0x6a9876543210,0x6b8976453210,0x6b9785643210,0x6c9876543210,0x6e9658743210,0x6d8964753210,0x6f7698543210]⟩) (.leaf ⟨[15,100,168,194,276,328,536,545,644,770],0xa190837426445774138938261955016722530560214,[0x4799568743210,0x4749584673201,0x4777986543210,0x47a9564871320]⟩)) (.leaf ⟨[15,97,168,336,388,532,546,704,776],0xa196837062549457b3818276710256506782243013014,[0x3b48795462301,0x3bd8695472310]⟩)) (.node (.leaf ⟨[15,200,296,324,536,545,644,770],0xa2948175364054774392693829051683a60725803151204,[0x2979768543201,0x2d19784653201,0x2ba9854763102,0x2e28975643102,0x2b49864753120,0x2ec9867453210,0x2f29785463120,0x2a79857643120,0x2ea9785643120,0x2f89754862301,0x2fa9648753201,0x2fb9684753201,0x1bb8975463210]⟩) (.leaf ⟨[15,56,200,336,416,545,578,644,776],0xa49786726054145293321578519827806573203130164,[0x3918794653102,0x3d68796453120,0x3997659843210]⟩))) (.node (.node (.leaf ⟨[15,100,273,392,536,546,644,832],0xa4908175643548645279371826171503820568913202304,[0x1ab9785643201,0x1f59687453201,0x1fb9658472130,0x1fc9785463120,0x1fd9687542130,0x1fe9584763210,0x1ff9587463201]⟩) (.leaf ⟨[15,56,274,324,392,548,584,642,769],0xa4928675643542714638b392578139708162302110504,[0x4028957463012,0x3f68975463021,0x3f69857643201,0x4029875643102,0x3fe9876543102,0x4089857642130,0x4088975462310,0x40a8976453120,0x40a9867543210]⟩)) (.node (.leaf ⟨[15,56,194,324,392,584,644,800],0xa1958472665940463579382797129383076198203521014,[0x2dc7869543210,0x2dc8796543210,0x1e68967543210,0x1e69876543210,0x2dd7859643201,0x2dd8795643201,0x2688967543210,0x2689876543210]⟩) (.leaf ⟨[15,152,194,296,324,385,560,584,644,770],0xa096847368564249873527091231065375321210054,[0x4549786453120,0x4549876543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,200,280,321,552,642,772],0xa49381752688594704a356537269319163086038270211204,[0x15e8947563102,0x1697986453102,0xfc9856473102,0x16a7895643012,0x15e9874653120,0x16a8759463021,0x1699768543120,0xfc8965743120,0x14e9854763210,0x15b7958463201,0x1659785463210,0x1657958643201,0x15b9785643210,0x16b7849563102,0x16b8794653120,0xb59758463201,0xb57985643210]⟩) (.leaf ⟨[15,104,176,193,274,324,392,536,578,644,800],0xa6958374685147b39278715320769310252301604,[]⟩)) (.leaf ⟨[15,97,196,296,400,532,546,648,832],0xa79184726659047853869273316859806953312520014,[0x3b49568471320,0x3e99758463210]⟩)) (.node (.leaf ⟨[15,161,200,280,324,552,644,770],0xa1938574465856904628373920721637a60872903215014,[0x3287698543201,0x2d19784563201,0x2d49678543201,0x3269875643210,0x3358967453210,0x2ec8795463120,0x3389768543210,0x3329674853201,0x3396579843201,0x1e89768453210]⟩) (.leaf ⟨[15,50,84,168,328,388,536,704,800],0xa19682746750547893825301736530215786430021124,[0x3917596483201,0x3d67956483201,0x3707659843201]⟩))) (.node (.node (.leaf ⟨[15,194,324,392,560,584,644,770],0xa49081786754933458263a1526991272013578663502104,[0x2299768451320,0x2299786453120,0x2299876453210,0x2299768541320,0x2299786543120,0x2299876543210]⟩) (.leaf ⟨[15,98,148,328,416,530,577,648,772],0xa19485736465424073937602588163705618302521104,[0x4249875643210,0x3608975463102,0x4309874653210]⟩)) (.node (.leaf ⟨[15,196,304,321,392,532,584,672,770],0xa59482716054349573809251815967607891032613204,[0x3817895463201,0x37d9857463120,0x3809785462130,0x3649857642130]⟩) (.leaf ⟨[15,56,224,273,324,392,548,584,656,770],0xa495897160543487382672187956085973021102364,[0x45c8659473120]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,328,416,546,592,648,772],0xa491807563354645899387726910816573205798613120204,[0x9e9865743210,0xc79876543210,0xc29876543210,0xb89857643210,0xcc9876543201,0xe19785643120,0xed9875643120,0xea9687543120,0xe19864752310,0xee9876453210,0xea9857642310,0xf19876543210,0xf39865743210]⟩) (.leaf ⟨[15,104,208,280,290,388,548,578,648,769],0xa491867264854340753927501587038625231026104,[0x47f9865743120,0x4546795843201]⟩)) (.leaf ⟨[15,97,164,328,400,552,592,642,772],0xa09481756485364773619275317260206538153220014,[0x3da9564871230,0x3989865741230]⟩)) (.node (.leaf ⟨[15,196,328,416,529,546,648,772],0xa4908179688543476527360621921657850283752013104,[0x2a09876543201,0x29f9876543210,0x1c78795641320,0x1c78975643120,0x30f9785642310,0x30f9875643210,0x3159876543210]⟩) (.leaf ⟨[15,49,88,168,322,388,580,642,776],0xa49382796485143046755372636178107568235100124,[0x4267698543210]⟩))) (.node (.node (.leaf ⟨[15,224,280,386,529,552,644,832],0xa4978970615464583836732596021658750631731020124,[0x2539865742103,0x1e49764853120,0x2409768452130,0x2489564872301,0x2509568472301,0x24c8965742310]⟩) (.leaf ⟨[15,82,168,292,448,529,580,642,776],0xa49082756358464517731992688176106872250331024,[0x3cc8769542310,0x3898796451320]⟩)) (.node (.leaf ⟨[15,97,148,296,448,546,580,648,784],0xa69183746854047623589273516039708562310220514,[0x3859758461230,0x3889768453210]⟩) (.leaf ⟨[15,50,196,273,352,392,552,578,656,772],0xa496857367540412376921781061063893250125034,[0x4637895643201,0x4659758463210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,289,324,392,532,552,704,770],0xa2948675635940468329371123781026770658931052014,[0x1a99867542301,0x1a19876543201,0x1c69865743210,0x1c79867452310,0x1c89876453210,0x1c99857642130,0x1ca9875643120,0x1cb9875642310,0x1bb9867453210,0x1cc9857643210,0x1cd9875643210]⟩) (.leaf ⟨[15,148,161,200,280,292,322,552,580,642,769],0xa49082745675464830b3829167307253122310154,[0x48a9768543102,0x48a9675841320,0x4827568942310]⟩)) (.leaf ⟨[15,152,194,296,324,530,548,584,896],0xa09382796456774238635280816910873526423510014,[0x3879876543210,0x39a9678453120,0x3df9876453120,0x39a9768543210,0x3df9786543210,0x3f08759643210]⟩)) (.node (.leaf ⟨[15,152,162,296,324,584,644,770],0xa6908374465754214568393826051792035618721031024,[0x3359785643120,0x32a9876543210,0x2a88976543210,0x2f29876543210,0x3489876543210,0x2f19785643120,0x2a78796543210,0x2e27985643120,0x3519768453120,0x3539875643210,0x3546759843120,0x26a9674853120]⟩) (.leaf ⟨[15,49,196,274,328,416,546,577,648,772],0xa190847566523465793707298816920685230312014,[]⟩))) (.node (.node (.leaf ⟨[15,200,352,400,530,580,672,776],0xa5908674685742693153275082163571065872324101304,[0x2189876543210,0x1d89768453210,0x27b9875643210,0x2899875643210]⟩) (.leaf ⟨[15,146,196,304,328,548,577,648,770],0xa49381762605485487936082767159605871023112034,[0x4389685741203,0x3617986453012,0x43e9658742130]⟩)) (.node (.leaf ⟨[15,98,148,328,386,536,577,672,772],0xa89083746865424638539212799157705631312021504,[0x3ab9584761302,0x3ae9875462103,0x3b18956741023,0x3858954763210]⟩) (.leaf ⟨[15,88,194,273,296,388,545,580,648,770],0xa093857264453814687739260612380675231102054,[0x4719875643120,0x4729854762301,0x46a7894653120]⟩)))))))

private def subTree_7 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,392,536,608,642,772],0xa4918375648257404652873a992a1678159a360521739320104,[0x249874653210,0x249876453210,0x1c9785463120,0x1c9875463210,0x209785643120,0x209875643210,0x209786543120,0x209876543210,0x2b9564872130,0x2b9568472130,0x2c9875463120,0x2d9865742130,0x2d9867542130,0x2b9654872310,0x2b9658472310,0x2c9785463210,0x2d9685742310,0x2d9687542310,0x2e9584763120,0x2e9854763210,0x2e9587463120,0x2e9857463210]⟩) (.leaf ⟨[15,56,98,161,324,392,529,584,644,770],0xa092817364457374958536280916280655321012064,[0x4729584673021,0x44c7598463201]⟩)) (.leaf ⟨[15,81,162,328,388,532,552,704,770],0xa4968375695488475223897293b176105267321010034,[0x3678975643120,0x3bf9768542310,0x3bc9786453210,0x3c08975643210]⟩)) (.node (.leaf ⟨[15,50,324,392,545,584,644,770],0xa4978071642548384632563975261916730258953211004,[0x2b19768542301,0x2b19786543201,0x2bf9876543201,0x2c79687543201,0x2d79687542130,0x2d89687453210,0x2d99687543210]⟩) (.leaf ⟨[15,100,146,328,416,529,578,648,772],0xa49081796435a24658639772595176805637302121304,[0x3cb8697543021,0x4149875643210]⟩))) (.node (.node (.node (.leaf ⟨[15,161,324,392,552,592,644,770],0xa1978472630564649835371928781657230628535020114,[0x1df9876452301,0x1b19875643210,0x1bf9785462130,0x1b99758641320,0x1c29687541230,0x1e99865742310,0x1ea9864753210]⟩) (.leaf ⟨[15,49,82,152,224,292,328,386,552,580,641,784],0xa49580726958473126931686098315221035074,[]⟩)) (.leaf ⟨[15,104,196,280,416,532,546,648,832],0xa39581776450485293827661253720516873420136014,[0x3709765843210,0x3e79768543210,0x3a99786543210,0x3f29758643210,0x3ed9785643210]⟩)) (.node (.leaf ⟨[15,148,168,328,386,536,608,772],0xa4938576164254046879382967135826025873110502134,[0x3399564873201,0x34a9658473201,0x2f98965473201,0x2fb8965743201,0x2fa8697543201,0x1c39785643201,0x3548564973210,0x3588659473210,0x2847954863210]⟩) (.leaf ⟨[15,49,152,194,296,324,530,548,584,896],0xa096847561584247993325081277015283265100134,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,168,448,529,546,580,776],0xa497837a168594045671235a9235686108395061871023204,[0x1189658743102,0x1299865743012,0x12d9768542130,0x11f9785643120,0x1319875642130,0x1179756843210,0xfe9786543210,0x10b9867452301,0x12b9856742310,0x1379768453201,0x13a9658743210,0x13b9864753021]⟩) (.leaf ⟨[15,49,82,152,290,328,388,552,580,641],0xa293846746575481465b39237815250613011200324,[0x4629865473210,0x4626598743210]⟩)) (.leaf ⟨[15,104,193,276,392,536,580,672,770],0xa49185726475604678938201618325306592035123104,[0x3ce9486753201,0x3c89865743102,0x3b89754863120,0x3d59658473120,0x3a59785463120]⟩)) (.node (.leaf ⟨[15,194,324,392,545,584,644,770],0,[0x2e69768541320,0x2e69786543120,0x2e69876543210,0x2d79687542130,0x2d79867542310,0x2d79876543210,0x2298679541320,0x2298697543120,0x2298967543210]⟩) (.leaf ⟨[15,52,161,200,296,322,536,580,896],0xa29085796458734162138253710269603758415320104,[0x4178479563102,0x3a37984563102,0x35e7895463120,0x3d49756843120]⟩))) (.node (.node (.leaf ⟨[15,145,328,416,546,592,648,772],0xa4928075691546492738592576081562730568712303014,[0x23c9678543102,0x2518965473120,0x2609687543120,0x2449864752310,0x2099857642310,0x2639786542310,0x2659764853120]⟩) (.leaf ⟨[15,49,196,328,386,546,577,648,772],0xa19084726654983462579370823971585068523031014,[0x4269768542130]⟩)) (.node (.leaf ⟨[15,162,273,324,392,532,552,704,770],0xa0968175645922457893a032877183802693531620104,[0x3669876543120,0x39a9867451230,0x3869867453210,0x39b9867543210]⟩) (.leaf ⟨[15,98,161,273,324,392,548,584,656,770],0xa092867364456548793168250713210655123013204,[0x4699854763210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,448,530,580,648,800],0xa49085716756434507639528921a868179302056383102214,[0xcb9658741230,0xcb9685742130,0xab9685472310,0xc19856471320,0xb79685742310,0xab9658473210,0xc19865473120,0xb79658743210]⟩) (.leaf ⟨[15,49,224,274,324,392,546,584,644,769],0xa196827467543460803859267816550873520102314,[]⟩)) (.leaf ⟨[15,162,273,324,392,560,584,644,770],0xa09982756445783467839072656138106593532110204,[0x3c99876543210,0x3619786543210,0x3d79867451230,0x3d89786453210]⟩)) (.node (.leaf ⟨[15,168,280,324,545,584,644,770],0xa4978276064654134685793829051382910957201233104,[0x2ef9768543201,0x2a39785643201,0x2da9687543201,0x2e29876543201,0x2d19865743120,0x3059867453210,0x2f29876453210,0x3089857643120,0x30b9786543120,0x2ad9856743210,0x30d9648753201,0x30e9687453210]⟩) (.leaf ⟨[15,56,82,193,292,392,584,644,770],0xa29084736465438541681392738157706529305211204,[0x41e8965473021,0x4009586473012,0x41d9785643201,0x42f8795643120]⟩))) (.node (.node (.leaf ⟨[15,164,328,386,545,580,648,784],0xa0948371646598245719376726981693050163831522004,[0x20b9768453201,0x22c9784561203,0x2289687543102,0x1f69784652310,0x21e9876453210,0x1ad9876543210,0x2359764853201,0x2369658743201,0x1ed8697453210]⟩) (.leaf ⟨[15,168,196,328,386,536,546,577,772],0xa79184750635742469589382635170605217032132104,[0x4119867543210,0x4069687543210,0x3fa8967453201,0x4058956743012,0x4088769452130,0x4169765843210,0x3a68659743210,0x38e8965743120]⟩)) (.node (.leaf ⟨[15,100,148,296,448,545,578,648,784],0xa4958071665424539378726381a976307689053221104,[0x36d9758461203,0x36a9746852130,0x3648695743120,0x3708759463210]⟩) (.leaf ⟨[15,161,196,290,328,400,560,578,648,772],0xa190857463576428397926171682076855230312014,[0x45b9876453210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,56,324,392,584,644,770],0xa496807163250748342569738297518260906157383152014,[0x15c8967453210,0x15c9876453210,0x1098967453210,0x1099876453210,0x15c8967543210,0x15c9876543210,0x1098967543210,0x1099876543210,0x1919876543210,0x17c8967453210,0x17c9876453210,0x17c8967543210,0x17c9876543210,0x1959876543210,0x1967698453210,0x1967698543210]⟩) (.leaf ⟨[15,81,162,200,296,324,400,536,608,644,770],0xa0958471675249639268815630865221353012074,[0x4867895643210]⟩)) (.leaf ⟨[15,49,224,328,400,536,578,644,800],0xa89483796250475368621578716503105783302120164,[0x3aa8659473210]⟩)) (.node (.leaf ⟨[15,88,145,290,392,552,644,832],0xa49183726875646479853b2613591857280675230120104,[0x3477859643012,0x1bc9865473120,0x3026798543120,0x34a9864753210,0x1eb8965473201,0x3349758643210,0x2667698543210]⟩) (.leaf ⟨[15,49,196,274,328,416,552,577,642,772],0xa4958173665424835b3678276917370683520210014,[0x45a8957642130,0x44f7896543210]⟩))) (.node (.node (.leaf ⟨[15,200,280,292,530,552,580,896],0xa495817867359474298b362539126572059831631200104,[0x1ce9854763210,0x1bc9857463210,0x2119875463210,0x1eb9857643201,0x25e9875643201,0x24a8967543201,0x26d9857643210,0x2809874653210,0x27c8967543210,0x2839785463210,0x2869648753210,0x2879684753210]⟩) (.leaf ⟨[15,200,280,322,388,552,580,642,769],0xa69382746154977428038392610189503826153002514,[0x4269876543210,0x4348967453210,0x4348976453120,0x4349867543120,0x4349876543210,0x4219867543120,0x4219876543210,0x3967869453210,0x3968796543210]⟩)) (.node (.leaf ⟨[15,97,148,296,448,548,584,642,784],0xa49281786754047853869260317562607523102330514,[0x39b9754862130,0x37e9768452130]⟩) (.leaf ⟨[15,152,224,273,296,324,532,546,584,896],0xa89782716456482b392563126575061784201013304,[0x45c8759463210]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,56,200,336,672,776],0xa8978475964053a145323623081795109638730769518122064,[0x6e5497683102,0x6e9754683102,0x6e5468973102,0x6e6854973102,0x6e9768543102,0x6e6897543102,0x6e5497683120,0x6e9754683120,0x6e5468973120,0x6e6854973120,0x6e9768543120,0x6e6897543120,0x6e5497683210,0x6e9754683210,0x6e5468973210,0x6e6854973210,0x6e9768543210,0x6e6897543210]⟩) (.leaf ⟨[15,56,98,164,328,400,529,580,648,770],0xa4908672649574745835260b1563052762031311024,[0x44e7954863012,0x44d7698453102]⟩)) (.leaf ⟨[15,196,273,328,416,548,592,648,770],0xa49581726854045693073269716528605987023131204,[0x3b58769543201,0x3b29865743120,0x3c48796453120,0x3be9758643120,0x3c59865743210]⟩)) (.node (.leaf ⟨[15,224,276,296,529,580,648,770],0xa4968375164957048762359829371038550768121030124,[0x2e88957641302,0x2e39875643102,0x2f09754862130,0x2f79758461230,0x2f69785461230,0x2f99658473201]⟩) (.leaf ⟨[15,97,162,324,392,548,584,641,770],0,[0x4059867542103,0x4059658740231,0x4059785641320,0x4059576843012,0x37c7856941230,0x37c7598643102]⟩))) (.node (.node (.leaf ⟨[15,49,324,392,532,584,672,770],0xa49285716375640498793a5329881659260572830211034,[0x1f49687543201,0x2009758461320,0x2019785462130,0x2029758641230,0x2039786543120,0x2049687453210]⟩) (.leaf ⟨[15,168,274,328,388,536,546,580,641],0xa392845776445631492863b2169168809573102531004,[0x4079574863012,0x4039578463102,0x3fc9578643102,0x4069865743102,0x4088697543120,0x4099654872310,0x40b9548763120,0x35d8597463210]⟩)) (.node (.leaf ⟨[15,56,194,324,392,584,656,800],0xa29983746154854a7730265388176236035897201521064,[0x3168679453120,0x1ee8965473102,0x3168769543210,0x1ee8695743012,0x2708965473120,0x2708695743210]⟩) (.leaf ⟨[15,146,200,296,324,385,536,608,644,770],0xa594817062543469863926781797065122031310254,[0x4539876543210,0x4579867453201,0x4609876543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,88,296,386,577,648,772],0xa097847364925437146280935210976152898095633210154,[0x1599847653102,0x16c9786453102,0x1168956473102,0x16d8795643012,0x1518974653120,0x1279865473120,0x16a7968543120,0x1099865743120,0x14f8954763210,0x1667985463210,0x1569758643201,0x15c7985643210,0x16e8796543210,0x16f7894653120,0x899845763201,0x1707698543012]⟩) (.leaf ⟨[15,97,162,200,280,322,388,552,580,656,769],0xa6918074625434787352708152905621306052314,[0x4829687543210]⟩)) (.leaf ⟨[15,97,200,296,400,536,546,644,832],0xa29683746854045793120763715928507962350612014,[0x3e79758463120,0x3d69754863210,0x3e99768453210]⟩)) (.node (.leaf ⟨[15,145,200,280,290,552,644,832],0xa0938574164527746839382196061583220765823105014,[0x3338759643012,0x32c7859463120,0x1b59865473120,0x3399854763210,0x3378569473201,0x32f8759643210,0x33a6749853120]⟩) (.leaf ⟨[15,84,152,292,328,386,552,578,644],0xa49385072699547846717352618910768532102210534,[0x4489876543210,0x43a6987452310,0x43a9678453210,0x43a8769542310,0x43a7896543210,0x4397698453210,0x4399876543210,0x44b9876543210,0x3f19865473210,0x3f16598743210]⟩))) (.node (.node (.leaf ⟨[15,196,328,416,560,578,648,772],0xa7908479685434612637912a82178655012689752303104,[0x22a9768543210,0x1f19786542310,0x1f19876543210,0x22b9768543210,0x26c9786542310,0x26c9876543210]⟩) (.leaf ⟨[15,56,194,324,392,545,584,644,770],0xa79284706659243487151392368179503872502161304,[0x4259768543210,0x4199786543120,0x4199876543210]⟩)) (.node (.leaf ⟨[15,200,280,321,416,552,578,656,772],0xa29384756154048793825736716802605983013621504,[0x3708974563102,0x3709874653120,0x3889874653210,0x3998967453201,0x3999867543210,0x3a29847653210]⟩) (.leaf ⟨[15,88,168,289,322,388,560,580,642,776],0xa099817364452542683726061792065985213301074,[0x46a9784653210,0x4549687543210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,296,448,546,580,648,784],0xa491807563564248199376726985615380806953173102204,[0xc19865743120,0x9f9867543210,0xc89876543210,0x7f9857643210,0x939875643021,0xe29867452130,0xef9874563120,0xec9865743210,0xe39876453210,0xdc9875643210,0xf49867453210,0xf59847653210,0xf69784653120]⟩) (.leaf ⟨[15,88,168,273,322,388,545,580,642,776],0xa096847762354824657b39260512880692351103014,[0x4808697543102,0x4749876542130,0x47d9876542310]⟩)) (.leaf ⟨[15,193,276,328,416,552,580,656,770],0xa49185726054347263289286816579705986203130514,[0x3cf8974563201,0x3bb8954673210,0x3d88957461320,0x3d89857643120,0x3aa9847653210]⟩)) (.node (.leaf ⟨[15,88,296,448,529,546,648,772],0xa592867364458704639931258678179a2705a2332010154,[0x2fa9758643102,0x3119785643102,0x30d9785463120,0x1c38965473120,0x2f99854763210,0x30e9875463201,0x2af9857643210,0x2dc9875643210,0x3169684753120]⟩) (.leaf ⟨[15,49,168,194,280,324,584,644,800],0xa89784793695424167035260615328106258032150134,[0x3867985643201,0x3b89876543210]⟩))) (.node (.node (.leaf ⟨[15,145,352,392,530,552,704,772],0xa7948275605334687937212609561759880253634100214,[0x24c9685743120,0x2269864753210,0x2569768452310,0x2549785643210,0x2579768453210]⟩) (.leaf ⟨[15,145,200,276,290,545,578,644,776],0xa09483721676584246575329829191687058152303014,[0x41c9867542013,0x41d9658741320,0x41e9674853102,0x41f9458762031]⟩)) (.node (.leaf ⟨[15,100,193,274,392,536,578,644,800],0xa49580736425414678935782657156605732132023104,[0x35a9854762130,0x3899785641230,0x37e9584763210]⟩) (.leaf ⟨[15,49,194,276,328,416,548,592,648,770],0xa094887562546417305926731621062585231310074,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,100,273,392,530,552,704,772],0xa4958671647594048732359921681293630658232150104,[0x1ac9685743201,0x1b89685743120,0x1bf9865743120,0x1c89867542130,0x1ce9785462310,0x1bc9758463210,0x1cf9684753210]⟩) (.leaf ⟨[15,100,152,161,296,322,388,532,584,642,769],0xa2948173647540497393625186801530515216204,[0x48a8976543201,0x48a7894653120]⟩)) (.leaf ⟨[15,100,200,290,400,530,552,644,832],0xa096827b6154942783565218716830728561432503104,[0x39b9756841320,0x3e29678543210,0x39f9685743210]⟩)) (.node (.leaf ⟨[15,52,88,296,388,580,648,770],0xa4928073648857491437663529157627056123802131504,[0x3328795463210,0x2ad8964572310,0x2ad9865473210,0x33f9857643210,0x3237985642310,0x2f89865742310,0x3239786543210,0x2f88967543210,0x3518795463210,0x3539857643210,0x34d7985642310,0x34d9786543210,0x3556598743210]⟩) (.leaf ⟨[15,162,193,273,328,388,532,578,648,800],0xa59284716654348528376b271916770683120501304,[0x45a9678542310,0x45d8975643210,0x4528769543021]⟩))) (.node (.node (.leaf ⟨[15,50,100,392,529,584,642,772],0xa09185746297584324713932882693157609a8132150064,[0x28a9584761023,0x28b9856741203,0x28c9678452103,0x28d9867452103,0x28e9867542130,0x28f9586471320,0x2909587463120,0x2919857463210]⟩) (.leaf ⟨[15,146,196,304,328,546,577,648,772],0xa19084738665143467937072382179506981523012054,[0x4299685741203,0x3ca7986453201]⟩)) (.node (.leaf ⟨[15,146,292,328,385,546,580,648,784],0xa49381726585647401637292860168501738503221034,[0x3b08964751023,0x3ac8967453102,0x3738957642301,0x3b39854763120,0x3b49847652310,0x3b59876543210]⟩) (.leaf ⟨[15,56,97,162,324,392,529,584,644,770],0xa092847369754914357839268618950785326102104,[0x4719758462130,0x4587598463210]⟩)))))))

private def subTree_8 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,392,530,552,644,832],0xa79485706165394241678935a126905317a8280652379231004,[0x1b9874653210,0x1f9876453210,0x199785463210,0x219875463210,0x259876543201,0x1d9785643201,0x269875643201,0x229786543201,0x2f9857643120,0x2d9785643120,0x309865743120,0x319786543120,0x2b9874653210,0x2f9768452310,0x309875462310,0x329867543210,0x339875643210,0x349867453210,0x359648753120,0x369684753210,0x379854763120,0x389687453210,0x399587643210]⟩) (.leaf ⟨[15,84,200,280,292,386,552,578,644,769],0xa493887264154704763937251686035821532205014,[0x4728976543210,0x4777985463201,0x4769867543210,0x4737985643201,0x47a9875643120,0x4607894653210]⟩)) (.leaf ⟨[15,81,200,296,388,536,548,642,832],0xa79684716258404967938205315762506721203110534,[0x36e9785643201,0x3ba9875643210,0x3bc8976453120,0x3bf9658743120,0x3c18795643210]⟩)) (.node (.leaf ⟨[15,146,324,392,548,584,641,770],0xa0968473688579414625353077259917220916853211004,[0x2b29876543120,0x2b99876453021,0x2c08976453012,0x2c59867543201,0x2cc9875643102,0x2da9768542130,0x28f9875643120,0x2db9768543210,0x1be8975643210,0x2219687543210]⟩) (.leaf ⟨[15,104,196,280,386,546,577,648,772],0xa19280736445765468729362898120706913025351104,[0x4009768543210,0x4319687543210,0x42d9586743102,0x4059865743021,0x4089678542130,0x43c9675842310,0x3948695743120]⟩))) (.node (.node (.node (.leaf ⟨[15,161,324,392,552,578,644,784],0xa4938271648543045275378920671286960578313020514,[0x1da9876452301,0x1b29874653210,0x1c89785463120,0x1ba8965743210,0x1eb9864752301,0x1e89867453210,0x1ec9857642310,0x1ed9786452310]⟩) (.leaf ⟨[15,50,84,152,224,292,328,386,552,578,644,784],0xa79685726451483b29130658712310221030564,[]⟩)) (.leaf ⟨[15,164,208,304,328,530,552,580,896],0xa4918375625464b357926571582680596a72231003104,[0x3aa7659843201,0x3ee7659843210]⟩)) (.node (.leaf ⟨[15,56,200,274,324,548,642,776],0xa19486755647534234628b3928581762056138723010014,[0x3308946573210,0x3448975463120,0x2eb9854673120,0x3449857643210,0x3309875643210,0x2eb8945763210,0x2eb9867543210,0x2eb8976453120,0x3578659743120,0x3576895473210,0x2809658473210,0x2806974853210]⟩) (.leaf ⟨[15,100,152,273,296,448,530,584,672,772],0xa390817469574166382932168535016875420312504,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,296,448,529,578,648,772],0xa691857462574904638193757205898156373078163102204,[0xff9867543102,0x1219785643102,0xfd9876543120,0x10d9786452130,0x768967452130,0x1229786543120,0x1209875643210,0x12e9867452310,0x1339786452310,0x1229867542310,0x1369875643210,0x1389768453120,0x1399768543120,0x13b9785643210]⟩) (.leaf ⟨[15,49,84,152,292,328,386,552,578,644],0xa39284479636524048673b281735079681200135714,[0x4757698453210,0x4759876543210,0x4669865473210,0x4666598743210]⟩)) (.leaf ⟨[15,97,164,336,392,560,584,642,772],0xa49081726435464593718259715860508697130223014,[0x3cd9684572301,0x3a78965741230]⟩)) (.node (.leaf ⟨[15,196,304,392,545,584,642,772],0xa0938477646583146985390927321790580625753211204,[0x2f79867543201,0x2e89784653201,0x1c08967543201,0x30c9876453210,0x31c9876543210,0x2298967543120]⟩) (.leaf ⟨[15,97,152,162,296,324,584,644,770],0xa091827446335474652893827a5179602753315026014,[0x3fb8957643210,0x4039876543210,0x4057985643120,0x4097869542130,0x4166785942310,0x37f9675843120]⟩))) (.node (.node (.leaf ⟨[15,145,296,448,546,580,648,784],0xa4958071665842471935632769871638080613731022054,[0x1a79876543102,0x2459867452130,0x2509864753210,0x1f09785643210,0x2669867453201,0x2679847653210]⟩) (.leaf ⟨[15,50,200,324,416,532,577,642,776],0xab9782746054964518136932678107506817253031024,[0x3798796453102,0x3ae8976451203]⟩)) (.node (.leaf ⟨[15,162,273,324,392,536,548,704,770],0xa495867163594749389372b2858152205387321010604,[0x3759876541320,0x39c9867452130,0x38f9785462310,0x38b9867543210,0x39d9867542310]⟩) (.leaf ⟨[15,100,168,274,328,388,536,546,704,769],0xa699807164573458623725181675083271230352104,[0x4699865743021,0x4589768453012,0x4599785463012]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,289,448,560,578,644,776],0xa493857160548649309365717269388150672068750132214,[0xc39847652013,0xc39874652103,0x9e9786451230,0xc29857462130,0xb89685741230,0x9e9768451320,0xc29875462310,0xb89658741320,0xc79758463120,0xc79785463210,0xcc9758643021,0xcc9785643201]⟩) (.leaf ⟨[15,88,168,273,324,386,546,577,644,776],0xa092887469154834657735238615090265132301024,[0x4719876542310]⟩)) (.leaf ⟨[15,200,290,321,388,548,592,642,776],0xa09584726659434682831972509187106275251313004,[0x3ae9867541320,0x3cb9876453210,0x37b9876543210,0x3d79875643210,0x3989785641320]⟩)) (.node (.leaf ⟨[15,208,292,328,529,552,644,770],0xa0948375264854314765398728361857290267131251004,[0x2f09648753102,0x2db9684751302,0x2e38975461203,0x3099754861230,0x30a9758643120,0x30c9685741230]⟩) (.leaf ⟨[15,88,168,193,274,324,546,644,776],0xa09684722643548146878372195167905762132031054,[0x4417496853102,0x41e9675483102,0x41e6957843102,0x4428654973210]⟩))) (.node (.node (.leaf ⟨[15,161,324,392,560,584,644,770],0xa1938470687543642955381926781672320679853200114,[0x21c9687543201,0x21a9875463201,0x2009867452310,0x22d9785462130,0x2249758641230,0x2299786543120,0x1f19687453210]⟩) (.leaf ⟨[15,152,162,328,388,529,552,580,770],0xa09583744656542146789382907183203617231510024,[0x3fb9857643210,0x4028965743120,0x4068697543210,0x4099768453120,0x4169864752310,0x4179658743120,0x3d48964753120]⟩)) (.node (.leaf ⟨[15,84,162,328,388,530,577,648,800],0xa49583776465204261139892078179206587321510034,[0x3719764851032,0x3729785462103,0x3738957462103,0x36f9754863120]⟩) (.leaf ⟨[15,49,148,200,296,324,536,548,578,896],0xa3968475625848417b3927153621067522015301034,[0x45f8965472310,0x45f8695743210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,88,290,392,552,704,772],0xa496857369251404238793826735713956107532891062014,[0x16f9865743210,0x15d9786543210,0x1378976543210,0x899876453201,0x1709658743102,0x1929785643201,0x1388967543201,0x1808796543120,0xd39876453120,0x18d9865743210,0x1819786453210,0x18e9658743210,0x1969785643210,0x1978695743210]⟩) (.leaf ⟨[15,88,168,193,274,352,388,546,580,656,776],0xa7968573645146b38217916720657312033201054,[0x4858697543210,0x4866854973210]⟩)) (.leaf ⟨[15,56,194,324,392,530,584,644,800],0xa19584726658404367938279716330671825035221014,[0x3929768453210,0x3839786453120,0x3a59876453210,0x3d99768543210,0x3d39786543210]⟩)) (.node (.leaf ⟨[15,97,200,280,386,552,644,832],0xa596897064573246578b332586071852980726331001214,[0x3016798453012,0x2119768453102,0x3478967543120,0x25b7869453120,0x2089876453120,0x3339768543210,0x25e8769453210,0x24f8976543210,0x2658796543210]⟩) (.leaf ⟨[15,161,194,273,324,392,530,584,644,800],0xa194887063545497673816208915720682350013214,[0x44c8975642301,0x4589875643210,0x45b8769542310]⟩))) (.node (.node (.leaf ⟨[15,224,276,392,536,548,642,832],0xa4928578665404378132972659150363016897232050114,[0x1ec9874653210,0x25f9876453210,0x1d69785463210,0x24b9875643210,0x26e9684753120,0x2819678453120,0x27d9865742130]⟩) (.leaf ⟨[15,224,276,290,392,536,578,644,769],0xa6998074672543485783a672035136106982352020114,[0x4388974652301,0x4389876453201,0x3ca8795462103,0x3968795462130]⟩)) (.node (.leaf ⟨[15,81,168,328,388,536,580,642,800],0xa89784736915464052935278015863205638320112074,[0x3849865743210,0x38a9876453210,0x38b9658743120,0x3a89865743210]⟩) (.leaf ⟨[15,161,200,296,324,400,536,608,644,770],0xa4968275685048773b2069187623067250531312014,[0x4686798543201,0x4659875643210,0x4678967453210,0x46e9674853210]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,104,392,536,672,832],0xa095837964854742916b3127685a02160a79360175238325104,[0x6d9567843102,0x6d9658743102,0x6d9785643102,0x6d9876543102,0x6f9865743102,0x6f9687543102,0x6d9567843120,0x6d9658743120,0x6d9785643120,0x6d9876543120,0x6f9865743120,0x6f9687543120,0x6d9567843210,0x6d9658743210,0x6d9785643210,0x6d9876543210,0x6f9865743210,0x6f9687543210,0x707965843210,0x707698543210]⟩) (.leaf ⟨[15,84,104,152,292,448,529,546,644,776],0xa594827964654041873823158721065272103036154,[0x4607695843201,0x4607965482310]⟩)) (.leaf ⟨[15,49,200,352,400,530,580,672,776],0xa59086746857489315327506216857106537241013024,[]⟩)) (.node (.leaf ⟨[15,168,352,388,532,584,641,770],0xa6938470681542465a99358729881653750736102131204,[0x2ed9685743201,0x2f39678542301,0x21a8976451203,0x2989865743210,0x2d59867542310,0x2e89786541320,0x2e48697542130,0x1c38976543210,0x1cc8697452301]⟩) (.leaf ⟨[15,196,289,322,392,546,584,641,772],0,[0x4347968542103,0x4349786542130,0x42d9876542310,0x42c8956743021,0x37b7859641230,0x37b8795641203]⟩))) (.node (.node (.leaf ⟨[15,49,328,388,532,578,648,800],0xa5938071648567749826395b25321750690623842301014,[0x1a49876543201,0x2059785461320,0x2068956471320,0x2079785641230,0x2089857642310,0x2099786453210,0x20a9786543210]⟩) (.leaf ⟨[15,146,200,324,416,532,552,577,770],0xa49381765675424680835702839176607581021521034,[0x4049865741302,0x3c98956470312,0x40a8659742130,0x38d8975463210,0x36a8649752310]⟩)) (.node (.leaf ⟨[15,148,168,280,324,548,584,896],0xa4958271687564640399382017265383059178232101054,[0x3558794653201,0x3557985463201,0x2839784563201,0x3559876543201,0x2838975643201,0x2837896453201,0x3558794653210,0x3557985463210,0x2839784563210,0x3559876543210,0x2838975643210,0x2837896453210,0x3599658743210]⟩) (.leaf ⟨[15,161,196,290,336,392,560,584,642,772],0xa091847763522459380827161585026875316230014,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,88,168,324,644,776],0xa09184762653754388469553326791378a608527132100124,[0x1597596483201,0x1516957483201,0x15e9675483201,0x1595769843201,0x15e6957843201,0x1519675843201,0x1627698543201,0x1558769453201,0x1557896543201,0x1717698543210,0x1728769453210,0x1727896543210,0x1736985473210,0x1739658743210]⟩) (.leaf ⟨[15,88,162,193,273,292,392,530,552,644,832],0xa4928175635404686392877163801603255132014,[]⟩)) (.leaf ⟨[15,200,280,321,416,552,592,642,772],0xa59381746758048693629731816507206593032121504,[0x3c58947563102,0x3e47986453102,0x3c59874653120,0x3e49768543120,0x3e59854763210,0x3e89785463210,0x3e87958643201]⟩)) (.node (.leaf ⟨[15,49,200,280,386,552,644,832],0xa4928870615734548679332586061258370569131001224,[0x32f7968453120,0x1e89875463120,0x3347869543120,0x3348769453210,0x32f9768543210,0x1e88975643210]⟩) (.leaf ⟨[15,56,98,164,324,392,584,642,784],0xa49283716475640457639206815350376298125031024,[0x43b7859643120,0x43b8795643210,0x3636957843210,0x3639675843120,0x43e7698543210,0x3f26598473210]⟩))) (.node (.node (.leaf ⟨[15,164,328,386,530,608,648,772],0xa495837164754647598b362928181532051679331202004,[0x2029785641320,0x2029876543120,0x1bf9785641320,0x1bf9876543120,0x22f9875642310,0x22f9786543210,0x26d9678542310,0x26d9765843210,0x2718965742310,0x2718697543210]⟩) (.leaf ⟨[15,50,196,328,416,529,578,648,772],0xa09288746154864057730892635176306927523131024,[0x4278679543201]⟩)) (.node (.leaf ⟨[15,224,289,328,400,546,592,648,772],0xa49581796657402389028576816073307625351220134,[0x3a19854762310,0x3a29865743210]⟩) (.leaf ⟨[15,161,196,274,352,392,560,584,642,772],0xa091847762534529308827161585026875316230014,[0x45b9867543210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,328,416,536,546,704,772],0xa694807761545498139367329560816527205318961302204,[0x8a9865743210,0xcb9867543210,0xc99876543210,0x929876543210,0xb99857643210,0xe89768543120,0xe29785643120,0xdb9875643120,0xd49865742310,0xf09867453210,0xef9786452310,0xeb9857642310,0xf59658743120]⟩) (.leaf ⟨[15,98,208,273,292,392,552,577,644,770],0xa094817967354546883517280216760575312013204,[0x4548795642103]⟩)) (.leaf ⟨[15,146,196,290,328,536,548,577,896],0xa79285786458714736b36232659165605138321010024,[0x3d09876543201,0x3dd9857463102,0x3dd9587641302,0x3c28975462310,0x3c28795643210,0x3de8579463210]⟩)) (.node (.leaf ⟨[15,152,296,448,545,584,642,772],0xa49586706754314627893829560217a9330628930211054,[0x3019768543102,0x2258976543102,0x2fb9785643120,0x30f9687453120,0x1bb8976453120,0x3129687543120,0x2ae9875643210,0x3029867453210,0x2dd9867543210,0x1cb8795643210,0x3169758643201]⟩) (.leaf ⟨[15,97,152,290,328,388,552,580,642],0xa1938467463b5424598353827a7156903657206120014,[0x41e5976843120,0x41e9578643210,0x42c9876543210,0x43a8769542130,0x43a7865942310,0x38a9876543210]⟩))) (.node (.node (.leaf ⟨[15,193,352,392,552,578,656,772],0xa49185736754647a0935802678181936520653932010214,[0x23c9685743102,0x2418976543102,0x2449756843120,0x2519867543120,0x24d9685742130,0x2129865743210,0x2419768452310,0x2559785643210,0x2589768543120]⟩) (.leaf ⟨[15,98,200,324,385,529,548,642,776],0xa2918975644568047623732a820961583079031523104,[0x41c8976452031,0x4208796452301,0x41e9685743120,0x3728695743120,0x3748965742310]⟩)) (.node (.leaf ⟨[15,81,162,328,388,532,578,648,800],0xa194837869654745625318b2379123206758325010014,[0x38a8976452130,0x38b9758642310,0x38c9865743210]⟩) (.leaf ⟨[15,49,168,194,280,324,530,584,644,800],0xa193857446659042793827971922057680326150134,[0x4599876543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,168,324,385,548,592,642,776],0xa7908674693547145829316825921658750826323011304,[0x1a29865743201,0x1ad9658742301,0x1b19674853120,0x1c69875461230,0x1b99658741230,0x1c09865742130,0x1c39785462310,0x1d09864753210]⟩) (.leaf ⟨[15,56,84,164,273,322,392,546,584,641,772],0xa4908571643547247883926190702813022360514,[0x48a8649751302,0x48a6894571320]⟩)) (.leaf ⟨[15,196,274,328,416,546,592,648,772],0xa49081776652548183909276316520165987523031204,[0x3b79876543120,0x3e38976453210,0x3e39867543210,0x3f09876542310,0x3ef9854763120]⟩)) (.node (.leaf ⟨[15,148,200,296,386,536,548,832],0xa496827506354774126938295516a981027698531002134,[0x3419854763201,0x3249758463201,0x1a68965473201,0x3479758643201,0x2fa8795643210,0x2259786453201,0x3549854763120,0x34e5869473120,0x3507859643120,0x3568549763210]⟩) (.leaf ⟨[15,50,208,292,322,392,532,584,672,769],0xa694807561547458372926731582051893201120364,[0x4528659742013]⟩))) (.node (.node (.leaf ⟨[15,100,290,392,530,584,644,769],0xa297847364285411439565378b217615890673253100204,[0x28a9854761032,0x2929758462103,0x28c9875463012,0x2939785642103,0x2949687542103,0x2959687542130,0x2969865472310,0x2979754863120,0x2989684752130,0x2999687453210,0x1a18957463120]⟩) (.leaf ⟨[15,52,152,328,388,552,580,641,770],0xa09485786425389146736372310768906175235110204,[0x43a9587463201,0x4088975463201,0x43c9587643201,0x4398975643201,0x4099857463210,0x42f9857642310,0x4359785643210,0x4219786543210,0x3908597643201]⟩)) (.node (.leaf ⟨[15,82,164,328,386,529,552,704,772],0xa69583786456904167135972589108209871312520034,[0x3ac9658743201,0x3af8975643201,0x3b38796453120,0x3b68965743210]⟩) (.leaf ⟨[15,49,104,162,324,392,536,577,644,770],0xa491857364256474685b36279917280563120200134,[0x4728769453120,0x4597698453210]⟩)))))))

private def subTree_9 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,448,560,578,644,776],0xa49082786754016415253976a92658031589710576928210334,[0x289768452130,0x289786452310,0x289876453210,0x289768542130,0x289786542310,0x289876543210,0x369587461230,0x369857462130,0x369587641230,0x369857642130,0x369578461320,0x369875462310,0x369578641320,0x369875642310,0x369758463120,0x369785463210,0x369758643120,0x369785643210]⟩) (.leaf ⟨[15,84,104,194,292,392,536,545,644,770],0xa496857265435474198b39281621053763120200134,[0x4788695473210,0x4758954763201,0x4767968542310,0x47a9754863210,0x4507594863210]⟩)) (.leaf ⟨[15,49,200,352,388,548,578,656,776],0xa49085716254745293816278819670301728235013064,[0x3c09867541320,0x3be8596741320,0x3c19768542310]⟩)) (.node (.leaf ⟨[15,56,324,392,545,584,644,770],0xa0978471626538424650393829131580950967823511074,[0x2c19768543201,0x2b49785643201,0x2ba9876543201,0x2cd9687543201,0x2d09867453210,0x28e9876453210,0x2da9857643120,0x2d49785643120,0x2d79876543210,0x2dc9687453210,0x2dd9587643201]⟩) (.leaf ⟨[15,112,146,328,388,548,577,648,770],0xa49280736415436487936182597198506873321010524,[0x4338957462013,0x4339586741203,0x42e9856742103]⟩))) (.node (.node (.node (.leaf ⟨[15,104,273,392,536,546,704,772],0xa3968574631594048269382693771508320635701252104,[0x1e09685743012,0x1d19658473120,0x1ce9685473120,0x1bb9867543120,0x1e99745863210,0x1eb9758463201,0x1e69785463201,0x1e89685743210,0x1ee9584763120]⟩) (.leaf ⟨[15,50,84,152,194,292,328,385,552,577,644,770],0xa093827466548548783b2719072653112006134,[]⟩)) (.leaf ⟨[15,88,168,352,400,530,548,704,776],0xa19983706452496382561751627870519826240303154,[0x3a29654873210]⟩)) (.node (.leaf ⟨[15,104,162,324,392,536,644,770],0xa4908572614758464985393826131701032689750213204,[0x3318795643120,0x3318976543210,0x2fe8795643120,0x2fe8976543210,0x3088975643120,0x2959785643120,0x3088796543210,0x2959876543210,0x3517986543120,0x3517895643210,0x26d7964853120,0x26d7698453210]⟩) (.leaf ⟨[15,100,152,289,328,386,530,552,704,772],0xa490817867542467863326991565068215320213504,[0x44c9768543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,328,388,548,577,648,770],0,[0x1039876543201,0x1139786543201,0x10e9867543201,0x13c9786542301,0x13d9867543201,0x1049875642310,0x1089867543210,0x1249876543210,0x13c9857643120,0x13e9785641320,0x13f9876543120,0x1159867542310,0x12f9865743210,0x1409758643201,0x1419785642310,0x758965742310,0x1429687453201,0x1439687543201]⟩) (.leaf ⟨[15,49,82,100,152,296,386,584,644,769],0xa094837165485492457537263617390573122100864,[0x4786489573102,0x4789756843120,0x4784865793210]⟩)) (.leaf ⟨[15,193,276,328,416,536,608,644,770],0xa19683746852458093817259016273502367503620114,[0x3cf9865743201,0x3b98945763210,0x3a78957463120,0x3a79875461320]⟩)) (.node (.leaf ⟨[15,196,328,416,529,578,648,772],0xa4908178625847465299308621351786030265752313104,[0x2e98679543201,0x2d89876543210,0x1c28796452310,0x1c28976453210,0x2dc9786542310,0x2dc9876543210,0x22a8679543210]⟩) (.leaf ⟨[15,84,152,292,328,385,552,578,644],0xa8948527164956334297b362713586506728301120054,[0x4485784963201,0x4099675483201,0x4095769842301,0x4486549873210,0x4096957482310,0x4097596843210,0x3e69865473210,0x3e65689742310]⟩))) (.node (.node (.leaf ⟨[15,145,328,416,536,546,704,772],0xa4958671635404976935182059371682520538713022014,[0x23d9678543102,0x25f9768453120,0x2378975463120,0x2349864752310,0x2629867453201,0x20a9857642310,0x2679658743120]⟩) (.leaf ⟨[15,82,168,292,448,545,580,642,776],0xa49082756754346718931a8269619a106875250331024,[0x3b19785643201,0x3af9875642301,0x3868796542310]⟩)) (.node (.leaf ⟨[15,200,292,321,386,530,580,672,776],0xa29584716854746981b32562133176906572135023004,[0x3678976542310,0x3779786543120,0x39e9768542130,0x38f8796542310,0x39c9875643210,0x3649758642310]⟩) (.leaf ⟨[15,97,162,273,324,392,560,584,644,770],0xa19b807764453546393678271619830655320102214,[0x46a9748561230,0x45b9687453210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,289,448,546,580,648,784],0xa493857162548048739372658256717162a960735a2130014,[0xc49857461203,0xc49875462103,0xc99758461230,0xc99785462130,0xc09846750321,0xa09786452310,0xac9785642310,0xc09864753021,0xa09768453210,0xac9758643210,0xce9748650321,0xce9784653021]⟩) (.leaf ⟨[15,98,208,273,292,392,552,580,641,770],0xa492887164354047863517265913650765132013204,[]⟩)) (.leaf ⟨[15,194,289,324,392,560,584,644,770],0xa394807866549549179386123a2178708523561020134,[0x3ca9867542310,0x3ca9876543210]⟩)) (.node (.leaf ⟨[15,200,352,388,532,545,642,776],0xa89085776445634621713a9925821780560592823101304,[0x2a49867543201,0x2e39786543201,0x1be8974651302,0x3069875642310,0x2ff9876453210,0x2278975461230,0x30d9865743201,0x2318794652310]⟩) (.leaf ⟨[15,50,88,193,296,388,580,648,770],0xa09784786435462641532312989185506382253011074,[0x4117986453201,0x41a9768453201,0x4009867543201]⟩))) (.node (.node (.leaf ⟨[15,161,328,388,532,608,648,770],0xa794837264859542637b360928301572860875932010114,[0x21d9678543201,0x1a09876453201,0x2229875642310,0x2059867453210,0x2279785461320,0x2309687542130,0x2359865743210,0x2378965743210,0x1f09687453210]⟩) (.leaf ⟨[15,146,196,352,392,532,552,577,770],0xa29486745685314037738692610179305869310512024,[0x3fd9647852103,0x3658957460123,0x4159685742103,0x3a68759463210]⟩)) (.node (.leaf ⟨[15,146,290,324,392,536,548,704,769],0xa49381796654804652837952687162208317503121034,[0x3749874653012,0x3759867453102,0x3768957641302,0x3779785642103,0x36e9857643210,0x3789857642310]⟩) (.leaf ⟨[15,104,152,273,324,416,532,546,704,776],0xa194807562574289382163158766052372403301514,[0x4568759463210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,88,168,324,644,776],0xa097867446352541754768938231659280105328692100134,[0x1776495783201,0x1775847693201,0x1869574683201,0x1774659873201,0x1865947863201,0x1778574963201,0x1867698543201,0x1779768453201,0x1777986543201,0x1776495783210,0x1775847693210,0x1869574683210,0x1774659873210,0x1865947863210,0x1778574963210,0x1867698543210,0x1779768453210,0x1777986543210,0x1986985473210,0x1989658743210]⟩) (.leaf ⟨[15,146,161,200,276,296,321,536,608,644,770],0xa1948273560534877362989172806505322610164,[]⟩)) (.leaf ⟨[15,50,196,328,416,548,578,648,784],0xa49581726054746593683269817560529871023131024,[0x3da9768543210,0x3a49785642310,0x3939658742310]⟩)) (.node (.leaf ⟨[15,152,292,328,385,552,580,642],0xa0948357368859414567293723961507320753821612004,[0x3426974853102,0x31f7968543201,0x29d9875463102,0x3406758943201,0x31f9765843210,0x3429678453120,0x29d8974563120,0x3407659843210,0x34b7659843210,0x2529875463210,0x23f6598743210]⟩) (.leaf ⟨[15,168,194,280,324,385,530,584,644,800],0xa6938475615324687b3829171689057632310105204,[0x4599876543210,0x4577986453210,0x45a6987543201,0x4509875643210,0x45c8769543210]⟩))) (.node (.node (.leaf ⟨[15,148,352,392,530,552,704,772],0xa6948279605334607835a52897195381085a76934120214,[0x1bd9874653210,0x2169876452310,0x1d08975462301,0x24c8795643201,0x27d8695743210,0x2849768453210]⟩) (.leaf ⟨[15,224,274,324,392,546,584,644,769],0xa594807763571468599360821a2168601387231050324,[0x4279876543210,0x3628769542301,0x3628796543201,0x4229867542310,0x4229876543210]⟩)) (.node (.leaf ⟨[15,152,193,296,324,560,584,644,770],0xa19688794675423459935281015367206738235001124,[0x3a69856473201,0x3949658473120,0x3929658743120,0x38e9685743120]⟩) (.leaf ⟨[15,152,224,273,292,328,530,552,580,896],0xa491807762564979382535162383026813160205414,[]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,321,392,536,578,672,772],0xa095827469354884963713727250919178606073a23125014,[0x719874653102,0x729785463102,0x739874653120,0x749785463120,0x759875463120,0x769865742130,0x779874653210,0x789867452310,0x799785463210,0x7a9857642310,0x7b9786542310,0x7c9867543210,0x7d9748653120,0x7e9854763210,0x7f9687453120]⟩) (.leaf ⟨[15,56,194,273,324,392,545,584,644,770],0xa290817463546854082639206812970596351213074,[]⟩)) (.leaf ⟨[15,84,162,322,392,536,577,644,800],0xa29083786445714726735892615168609825351012034,[0x3c69754863102,0x3c79785463102,0x3739856472103,0x3c89758643120]⟩)) (.node (.leaf ⟨[15,164,352,392,532,584,641,770],0xa897867468351140938237692a1015762506a9732051204,[0x2c39685743201,0x2f49678543102,0x1a08976453102,0x2bc9865743210,0x2d69867543120,0x2e38796543120,0x2e98697543120,0x2fa9765843210,0x1cd8697453201]⟩) (.leaf ⟨[15,98,164,328,400,545,580,648,770],0xa49085726465434159938782607138103876503221104,[0x4339768543120,0x37b8697543201,0x4369675843210]⟩))) (.node (.node (.leaf ⟨[15,161,324,392,532,552,704,770],0xa1938470675646492585371925381620720678353200114,[0x1f39687543201,0x1a99876453201,0x20b9875643120,0x1fd9867452310,0x20c9785462130,0x20d9768543120,0x2089768453210,0x20e9758643210,0x20f8975643210]⟩) (.leaf ⟨[15,82,148,328,416,546,577,648,772],0xa49180756835424861936772188176605379312020534,[0x3f99875643201,0x35b8976453102,0x40a9758642310,0x40b9764853210]⟩)) (.node (.leaf ⟨[15,84,168,328,388,536,704,800],0xa2908677645154786938259310695821065287334112004,[0x3569876543201,0x2848796453201,0x2708976453201,0x2878769543201,0x3569876543210,0x2848796453210,0x2708976453210,0x2878769543210]⟩) (.leaf ⟨[15,164,200,280,352,385,552,592,642,772],0xa390857461564899372838165372057811206325104,[0x4567965843201,0x45c9765843210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,104,196,392,536,546,772],0xa3908175468785942439565362789163a7706582311202014,[0x1599756843210,0x1609768543210,0x1548796453201,0x14f8976453201,0x16a8596743201,0x15f8965743201,0x15b7968543201,0x1169768543201,0xfc9786543201,0x1749548763120,0x1758695473210,0x1728954673120,0x1767968543210,0x1779645873210,0x1787495863210,0x1797954863210,0x17a7958463210]⟩) (.leaf ⟨[15,49,168,194,280,324,385,530,584,644,800],0xa6958473625414870392707136801503252160134,[]⟩)) (.leaf ⟨[15,162,196,296,322,529,548,584,896],0xa49086726854346897b35252709165705382203131104,[0x3d27568943210,0x3bf8967542310,0x3bf8695743210,0x3be7568943210]⟩)) (.node (.leaf ⟨[15,100,168,273,328,536,644,770],0xa7948075361485472467993126851286360285303521104,[0x2a39764853102,0x33b7698543201,0x2b49768453102,0x33c9654873120,0x33d9758463120,0x3299684573120,0x3358697543120,0x33e6598473201]⟩) (.leaf ⟨[15,52,88,168,324,400,608,644,776],0xa49186776425454083920165987230568217213300164,[0x3f59574683201,0x3f55947863201,0x3f57698543201,0x3f59574683210,0x3f55947863210,0x3f57698543210]⟩))) (.node (.node (.leaf ⟨[15,194,324,392,530,584,644,800],0xa49581726659404763193a8827971383016872503522104,[0x2039876543210,0x1c29768452310,0x1c29786453210,0x1e39876453210,0x2309768542310,0x2309786543210,0x2689867542310,0x2689876543210,0x26c8769542310,0x26c8796543210]⟩) (.leaf ⟨[15,50,196,328,416,545,578,648,772],0xa09286746758146059930882635178306927523131024,[0x4279768543201,0x3769786542301,0x3769876543201]⟩)) (.node (.leaf ⟨[15,82,164,328,386,560,577,648,772],0xa09683716445177458938652898176207631315220034,[0x3749685472013,0x3799856472013,0x3609865742103]⟩) (.leaf ⟨[15,56,200,289,322,388,530,580,672,776],0xa194857067543452883928161922068972350031164,[0x4559768543210,0x44c8795643201]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,296,448,530,584,672,772],0xa594887062533419789356120965615387708615923410204,[0xb79865743210,0x8b9867543210,0xa09876543210,0x7e9876543210,0xcd9857643201,0xeb9658743120,0xe99865743210,0xd59867543210,0xe39786542310,0xf29857643210,0xf49786543210,0xf69658743210]⟩) (.leaf ⟨[15,84,152,292,328,386,552,578,644,769],0xa594837268654714658b39281377065123102210034,[0x4759876543210,0x47c9857642301,0x47c8975643201,0x4809876543210,0x4819876543210,0x4617698543210]⟩)) (.leaf ⟨[15,146,196,292,328,536,546,577,896],0xa19582706358464187b35692658175706912432020134,[0x3c69785463021,0x3dd8957462103,0x3ac8596740213,0x3df8795643210,0x3e09748563210]⟩)) (.node (.leaf ⟨[15,168,304,448,529,584,642,772],0xa6938477625430485936752189381507610759603122104,[0x3039658743102,0x3139678452130,0x3159587643120,0x2de9857462301,0x1cd8795462310,0x3049857642310]⟩) (.leaf ⟨[15,56,97,196,328,386,548,648,784],0xa69184736405422487539251812975705963013320164,[0x43b7496583201,0x4306759483120,0x3839768543210]⟩))) (.node (.node (.leaf ⟨[15,193,352,392,536,578,672,772],0xa597827461504a938635992580731587680736513020214,[0x23d9685743102,0x1e58976543102,0x2459756843120,0x24b9786543120,0x2499867543120,0x2139865743210,0x1e59768542310,0x2539786543210]⟩) (.leaf ⟨[15,98,164,321,392,529,584,642,772],0xa79683746595640416322379527881571083321502104,[0x3ff8967452031,0x3fa9768452301,0x3fb9786543210,0x35f8976543210,0x3777689453021]⟩)) (.node (.leaf ⟨[15,97,162,324,392,552,578,644,784],0xa19680746835454638832972619170206357235010214,[0x35b9785643120,0x38d9765841320,0x38e9768543210,0x3829687541320]⟩) (.leaf ⟨[15,49,194,276,328,416,552,580,656,770],0xa490857268543476329926171681067852130315024,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,161,324,392,546,584,644,784],0xa19485786a6534046382391927571682930659723500114,[0x1a59867452301,0x1b49867452310,0x1c79785463120,0x1c29786543210,0x1d19874652310,0x1b59874653210,0x1d29768542310,0x1d39687453210]⟩) (.leaf ⟨[15,52,200,273,296,322,388,536,546,580,641],0xa8908427466547146353729157308215323215004,[0x48a7659843201,0x48a6795483210]⟩)) (.leaf ⟨[15,56,196,328,416,546,592,648,772],0xa19486786354540803927171695320651387352021064,[0x3ea9786543210,0x3e59876543210,0x3e49658743210,0x3f09786543210,0x3ef9854763120]⟩)) (.node (.leaf ⟨[15,52,200,280,386,552,644,832],0xa5918478675324047632392603167986017958223005114,[0x3479867453210,0x2fb8795463210,0x2479765483201,0x3339768543210,0x2ae8795643210,0x1e08975643210,0x3507968453120,0x26a9875463120,0x3528769543120]⟩) (.leaf ⟨[15,49,194,290,324,392,548,584,656,769],0xa190857463547246593608267716860285320132014,[]⟩))) (.node (.node (.leaf ⟨[15,290,324,392,530,545,584,644],0xa1938407564451824783663a99270716280657130252104,[0x28a9768452301,0x28a9786453201,0x29a9876543210,0x29b9687543201,0x29c9687542130,0x29d9845761320,0x29d9854763120,0x29e9748651230,0x29e9784652130,0x29f9687453210,0x2a09687543210]⟩) (.leaf ⟨[15,88,196,304,392,552,577,642,772],0xa49085786435471463936218716380205867321012054,[0x4368795463201,0x43e8695743201,0x4369658743120,0x3967968453210]⟩)) (.node (.leaf ⟨[15,52,200,352,388,545,578,656,776],0xa49586716854047293713207719208206985235113064,[0x3ad9768543102,0x3b28974562103,0x3b68967452130,0x3b58596742130]⟩) (.leaf ⟨[15,49,82,148,296,448,546,577,648,772],0xa091837467548246393788213617950685132200514,[0x46a8659740321]⟩)))))))

private def subTree_10 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,448,530,580,648,800],0xa795847160594349a7893652082a61561053720573861310224,[0x279876543210,0x1e9768452310,0x1e9786453210,0x299876453210,0x2a9768542301,0x2a9786543201,0x389758641230,0x389785642130,0x359857642310,0x2e9786452310,0x379867452310,0x399786542310,0x359875643210,0x2e9768453210,0x379876453210,0x399768543210,0x3a9758642310,0x3a9785643210]⟩) (.leaf ⟨[15,56,224,274,328,388,548,578,648,769],0xa495817260543485973928781676085213201012364,[0x46a8769543012,0x44d7896543201,0x4608769542310]⟩)) (.leaf ⟨[15,49,200,352,388,532,578,672,776],0xa19485726057456893713276610283806731245013024,[0x3bd9687543210,0x3bb9867541320]⟩)) (.node (.leaf ⟨[15,52,328,416,529,580,648,770],0xa09584726535a4147839386726961087280237632151004,[0x2c39658743102,0x2ce9687543102,0x2db9857462130,0x2d69784562130,0x2d39857642130,0x2d89876543120,0x2de9687453210]⟩) (.leaf ⟨[15,194,304,324,392,529,546,584,644],0xa09384972645175463139882677159607583352121004,[0x4298659741230,0x4298695742130]⟩))) (.node (.node (.node (.leaf ⟨[15,145,296,448,536,608,642,772],0xa6948170625454781836732596091357670561810322034,[0x1ec9764853120,0x1e79768452130,0x1ea9875462130,0x1d29854763210,0x1cf9758462310,0x1b09785642310]⟩) (.leaf ⟨[15,82,100,152,162,276,328,385,552,577,644,770],0xa4998371648542476b372615078053112320054,[0x48c6458973210]⟩)) (.leaf ⟨[15,145,196,290,392,530,545,584,772],0xa49083751642543742586309527191288057321016064,[0x3f68967542103,0x3f79654870321,0x3f89654873021,0x3f99546870132,0x3668957463210]⟩)) (.node (.leaf ⟨[15,88,148,296,386,548,648,832],0xa194837265856464752b372689157385062817332001104,[0x34a9874653210,0x1a68975463210,0x2359765483201,0x3339857643201,0x3118795643210,0x3018697453201,0x3588974653210,0x26d9865473120,0x3528957643120,0x2877598643210]⟩) (.leaf ⟨[15,97,152,290,328,388,552,580,642,784],0xa394817765b54248753628581369075631206320014,[0x45f9857462130,0x45f8954762310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,164,328,545,578,648,772],0,[0x1069768543201,0x1239685742301,0x1129875643201,0x13c9687542103,0x13e9785641203,0x1069675842310,0x1129786542310,0x1239867543210,0x13c9865741230,0x13e9876542130,0x1279678542310,0x1279765843201,0x1449658743210,0x1459865742301,0x1459687543210,0x1469876543210]⟩) (.leaf ⟨[15,50,84,104,152,292,386,578,644,776],0xa196837264875490467b39281507321682035110524,[0x47a4865793210,0x47a8467593120,0x47a5794863210,0x47a8647951320,0x47a7598463120,0x47a7958641320]⟩)) (.leaf ⟨[15,200,273,296,388,536,548,642,832],0xa59984736158404123736278810567203687120632504,[0x3c28957643201,0x3698975643201,0x37f9874653210,0x3b39876453120,0x3bf9876543210,0x3e69857462310,0x3e78947653201,0x3e88794653210]⟩)) (.node (.leaf ⟨[15,196,328,416,545,578,648,772],0,[0x2e99768543201,0x1ca8796542301,0x1ca8976543201,0x2d99876543210,0x2308796542310,0x2308976543210,0x2dd9785642301,0x2dd9875643201,0x22b8679543210]⟩) (.leaf ⟨[15,56,97,164,328,386,580,648,784],0xa09981726445763467635278816530702385153200124,[0x4177495683201,0x40b8659473120,0x38d9765843210,0x3e76598473210]⟩))) (.node (.node (.leaf ⟨[15,152,352,388,529,546,704,776],0xa2938470675964981539612678391685780761313050224,[0x24b8795643102,0x20e9658473021,0x1ef8975463120,0x1af9874653210,0x25a9768453201]⟩) (.leaf ⟨[15,49,274,324,392,548,584,642,769],0xa49285716475463046399308329781796085302110524,[0x42a9876542103,0x4209857641230,0x4208975461320,0x42b8976453120,0x42b9867543210]⟩)) (.node (.leaf ⟨[15,196,290,321,392,530,584,672,772],0xa19082756457346981930582677169607582532013204,[0x3768976543210,0x3688796542301,0x39a9875642310,0x3899865743210,0x39f9758642310]⟩) (.leaf ⟨[15,145,194,289,324,392,560,584,644,770],0xa394807566542149793788293218670285610201354,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,290,448,529,580,672,776],0xa693807164575498312395609256877185968061a91302204,[0xb99658741203,0x849867542130,0xc49785642130,0xb69765842310,0x9f9786452301,0x928976542310,0xca9865743120,0xc59768453201,0xc89786453201,0xcd9758643210,0xce9658742310]⟩) (.leaf ⟨[15,56,200,273,322,388,546,580,641,776],0xa490857368549124317931270716860831250325064,[0x47c8769542103,0x47c7896452130]⟩)) (.leaf ⟨[15,224,273,324,392,560,584,644,770],0xa694807167523469538a9218218597801276352010534,[0x3989768452310,0x3989786453210]⟩)) (.node (.leaf ⟨[15,148,352,392,545,584,642,772],0xa49085716435824a5399378728661a90780735632011204,[0x2a59867543201,0x1c68976543102,0x2e49687543102,0x2d29875643210,0x3009867453120,0x22d8976453120,0x2ae9865743201]⟩) (.leaf ⟨[15,81,152,162,296,324,584,644,770],0xa49083749682564147635372806178803769210310254,[0x41d9865743120,0x4207986543210,0x4429875643210,0x3ba9674853120]⟩))) (.node (.node (.leaf ⟨[15,193,324,392,532,584,672,770],0xa4918572665430453899317726881972630267a30512014,[0x1f49687543201,0x1aa9876453201,0x2218976543102,0x1fc9876543210,0x2289768453210,0x1ae9786453120,0x22f9768543120,0x2339876543210,0x1ef8679543201,0x1ea8976543210]⟩) (.leaf ⟨[15,146,200,352,388,532,546,577,776],0xa69088747645914758531992863169205376210313024,[0x4129647852103,0x35b8957461203,0x4159587643102,0x4179754863210]⟩)) (.node (.leaf ⟨[15,194,290,324,392,548,584,656,769],0xa19085746654824651937082693167702138532013204,[0x3799876543210,0x37a9768453102,0x37b9768543201,0x37c8796542103,0x36b9865743210,0x37d8769542310]⟩) (.leaf ⟨[15,145,224,292,336,392,560,584,644,770],0xa594807167524938782916185303016792306130254,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,152,328,552,580,896],0xa094857762156046475893827931628570205163893120134,[0x1879658473201,0x1789865473201,0xd39675483201,0x18d9658743201,0x1809684753201,0x18a9865743201,0x1799687543201,0x1879658473210,0x1789865473210,0xd39675483210,0x18d9658743210,0x1809684753210,0x18a9865743210,0x1799687543210,0x1998597643210]⟩) (.leaf ⟨[15,56,146,193,289,328,388,532,608,648,770],0xa0918572645834686372509176806552313021074,[]⟩)) (.leaf ⟨[15,82,168,328,388,536,580,642,800],0xa49088776a15424697935283317660753128320112054,[0x3ba9876543210,0x38e9786453210,0x37f9876453210,0x3d49768543210,0x3979687543210,0x3ec9865743210]⟩)) (.node (.leaf ⟨[15,200,280,292,385,552,580,642],0xa6918447563351424058793826301526970598131220604,[0x33b6974853102,0x3206879453102,0x2979875463102,0x3486758943201,0x3229675843210,0x3439678453120,0x3408569743120,0x2a77968543120,0x2ad8796453210,0x34c7659843210,0x1e06794853201]⟩) (.leaf ⟨[15,50,208,296,322,388,532,584,672,769],0xa094837761548469352623851682065713215120034,[0x45b7659843012,0x45c7659842310]⟩))) (.node (.node (.leaf ⟨[15,200,352,388,548,578,656,776],0xa4908571625474629938162788196703017286523501304,[0x2099876543210,0x2179768543210,0x2609876543210,0x24d9786542310,0x2749867543210,0x2829867543210,0x27e9687543210,0x2859768542310,0x2869765843210]⟩) (.leaf ⟨[15,162,200,296,324,536,577,644,770],0xa49681743695742458735382617159b03526231001204,[0x3fc9876543210,0x41c9687453201,0x4209867453201,0x4348976543201,0x4399768453120,0x43a9875643210,0x3638759643210,0x38f7986453210]⟩)) (.node (.leaf ⟨[15,193,276,328,416,560,580,648,770],0xa19480756254648993178256716283306275523030114,[0x3988957461320,0x3829875462130,0x3959857642130]⟩) (.leaf ⟨[15,56,200,273,324,416,546,592,644,776],0xa490827961548495332707168256085722130351064,[0x4656849753102,0x4658694573120]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,104,392,545,578,644,784],0xa495807164935946483223599265718135677026850321104,[0x809548672013,0x819684572103,0x829687542103,0x839857642013,0x809546872031,0x819685472130,0x829685742130,0x839856742031,0x719654872301,0x719658472310,0x729865742301,0x729867542310,0x849584763201,0x849587463210]⟩) (.leaf ⟨[15,49,152,196,296,322,546,584,641,772],0xa094817336854724678937263516060955213200514,[]⟩)) (.leaf ⟨[15,146,292,322,392,552,592,644,769],0xa19680756445682431937682173167702938530212054,[0x3c99864752301,0x3ae9857642301,0x3ca9875643201,0x3cb9876452103,0x39f8796543210]⟩)) (.node (.leaf ⟨[15,148,352,392,548,584,641,770],0xa4918570683542469719368725981657060738532100234,[0x2c49675843102,0x2ee9678543102,0x1df8976543102,0x2bd9865743120,0x2999867543120,0x2e49785642130,0x2e99786543120,0x2fb9765843210]⟩) (.leaf ⟨[15,208,290,324,392,548,584,642,769],0xa59480716258434697936862508175706531230113024,[0x42e9876543210,0x37b8769543102,0x37b7896543012,0x43e9876543210]⟩))) (.node (.node (.leaf ⟨[15,100,273,392,552,592,644,770],0xa4918073641259464585370725191856380569303212704,[0x1d99685743201,0x1f69687453201,0x20b9645872130,0x1fc9685472130,0x2009685742130,0x2059687542130,0x2109584763210]⟩) (.leaf ⟨[15,273,290,324,392,530,545,584,644],0xa19584073644519248769381827071626058302521034,[0x40c8967542103,0x40c9876542130,0x40c8954670321,0x40c9854763021,0x40d8945671032,0x40d9854761032,0x40d8967453210,0x40d9876543210]⟩)) (.node (.leaf ⟨[15,88,168,324,400,608,644,776],0xa0918674652545478938269316528707059821621330014,[0x34f9876543201,0x2869786453201,0x2867968543201,0x2857698543201,0x34f9876543210,0x2869786453210,0x2867968543210,0x2857698543210,0x3599876543210]⟩) (.leaf ⟨[15,88,168,289,322,388,530,548,704,776],0xa094857968531462763728021893056282163301054,[0x4588796543201]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,56,196,328,546,648,772],0xa495817626575489041237938219619538306798253201064,[0x1539768543210,0x1619786543210,0x14e9876543210,0x12c9876543210,0x1699658743210,0x16c9685743210,0x1529865743210,0x1099768543201,0x15c7986543201,0x1749768543210,0x17b9786543210,0x1719854763120,0x17c7986543210,0xe09658473210,0x17d7985463210,0x17e6985743210]⟩) (.leaf ⟨[15,81,162,200,296,324,385,536,608,644,770],0xa095847167534a926392688156206821353012074,[0x4839675843210]⟩)) (.leaf ⟨[15,104,196,292,400,529,546,648,832],0xa0968275615474388312b265915376302687452103104,[0x3937695843201,0x3c38679543120]⟩)) (.node (.leaf ⟨[15,88,168,273,324,546,644,776],0xa4968074167825343456793726881759250623823051104,[0x33b6849753102,0x3356789453201,0x3059768453201,0x33b8694573120,0x3357698543210,0x3057986543210,0x33f8654973210]⟩) (.leaf ⟨[15,49,146,193,292,328,536,546,580,896],0xa4938072675846457b3565260916580572301011324,[0x44c9684753120]⟩))) (.node (.node (.leaf ⟨[15,148,352,392,552,592,642,772],0xa4918573640596498738292768165732087613532010214,[0x2489874653210,0x1ef8965472301,0x1c49785643210,0x2319786452310,0x26e9754862130,0x26c8965471230]⟩) (.leaf ⟨[15,88,196,296,386,546,577,648,772],0xa09483716385642469879372135170607591512320054,[0x41a9867543210,0x4289786543210,0x3fa9876543210,0x42d8695743120,0x4019765842310,0x3928695743120]⟩)) (.node (.leaf ⟨[15,98,146,328,388,532,577,648,800],0xa49089726515454783638972963156805176203131204,[0x3719856743201,0x35c8965472301,0x3759785642103,0x3a39854763210]⟩) (.leaf ⟨[15,50,224,273,324,392,548,584,656,770],0xa495827160543459387726881576058973021102364,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,336,416,530,548,704,776],0xa896847761543468039265529817917053206358711302204,[0x949854763210,0xce9875463021,0xce9857643201,0xf59758642130,0xf59785462310,0xdd9854763210,0xf69875463120,0xf69857643210]⟩) (.leaf ⟨[15,84,168,194,292,328,536,545,644,770],0xa4918274561b5464587938271623076813520200134,[0x47d9584763201,0x47e9854763201,0x47c7985643201,0x4818754963210,0x45f7985463210]⟩)) (.leaf ⟨[15,162,273,324,392,530,584,644,800],0xa09382746875114638539092676179801573432510204,[0x3dd9876543210,0x3688976542301,0x3df9864751320,0x3e19864753120,0x3e29857642310,0x3e39786453210]⟩)) (.node (.leaf ⟨[15,168,352,400,529,584,642,772],0xa6938578644587406235992631801793510685702131204,[0x2318697452013,0x3039684752130,0x3149678452130,0x2b09854762301,0x2df9857462301,0x2328796542310]⟩) (.leaf ⟨[15,49,82,168,328,388,536,704,800],0xa69584716850749293321876012386205167430021534,[0x3887659843210]⟩))) (.node (.node (.leaf ⟨[15,196,292,392,529,552,642,832],0xa2908175645687458239316326981679060739235012104,[0x23e9857643201,0x2218795643201,0x21e9865743120,0x1f59687543120,0x20c8975643120,0x2599857643120,0x23b9768543210,0x25a9658743210,0x2178795643210]⟩) (.leaf ⟨[15,56,274,324,392,546,584,644,769],0xa69184726335784742080352639167805126315020514,[0x41c8957463102,0x3fa8975463102,0x3fa9857643102,0x41c9875643102,0x4199876543201,0x4219876542130,0x4228967453210,0x4229876543210]⟩)) (.node (.leaf ⟨[15,193,290,324,392,548,584,642,784],0xa29583746154704682930782537129603785105620314,[0x35c9876543210,0x38f8967452130,0x38f9876452310,0x38a8956743210,0x3808957642310,0x3809875642130]⟩) (.leaf ⟨[15,49,82,168,328,388,536,580,642,800],0xa496837569054145893829671962051683210021374,[0x4539687543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,200,292,385,532,608,642,776],0xa0968475621583491727396926881596020617812353004,[0x1ab9865742301,0x1a39768543102,0x1b79765842310,0x1b29678543120,0x1be9874651230,0x1ca9867542130,0x1d19765843210,0x1d49685743210,0x1d59867453210]⟩) (.leaf ⟨[15,50,84,168,280,322,388,548,584,642,769],0xa0948275641569346893827160387125131350024,[0x48a7894563120,0x48a8749651320,0x4898796543210]⟩)) (.leaf ⟨[15,100,168,280,448,530,584,644,800],0xa09384716855467393726161508720715368435220104,[0x3e99765843210,0x3a09768543210,0x3889786543210]⟩)) (.node (.leaf ⟨[15,146,200,280,292,552,644,832],0xa094817636254a746189382595173866051897323105024,[0x34c8964753201,0x33e9867453201,0x1bc9875463201,0x3349857643201,0x2af8795643201,0x1bb7986543201,0x3529758643210,0x3558769453210,0x3566749853210]⟩) (.leaf ⟨[15,145,200,292,321,386,530,608,644,776],0xa0948571635424a7893766259718680691325230014,[0x4577869452310,0x44d9786543210]⟩))) (.node (.node (.leaf ⟨[15,98,292,392,530,584,644,769],0xa0948572659657414368293a78270316270138923150104,[0x2a19854761302,0x2a29867453102,0x28d9785463102,0x29b9875641302,0x2949786543102,0x2a39758462310,0x29d9764853210,0x2a49684752310,0x2a59687453210,0x21b8957463210]⟩) (.leaf ⟨[15,200,280,324,416,532,552,577,642],0xa493816776154049a3938259216578507861320620514,[0x43d9745863102,0x3638695473102,0x4309684753120,0x4368679453120,0x4228569743120,0x3918549763201]⟩)) (.node (.leaf ⟨[15,84,168,352,388,529,546,704,776],0xa09486726157463893155237310852809572246113004,[0x3b48695743120,0x3858957642130]⟩) (.leaf ⟨[15,88,196,273,296,386,546,577,648,772],0xa094837163856424687937213517060595123201054,[0x4738975642013,0x4749875643210,0x4517894653120]⟩)))))))

private def subTree_11 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,328,529,546,648,772],0xa49588762654154270419387395920167312596607a83310204,[0x3b9758643102,0x3c9684752013,0x3d9854762103,0x3e9687453102,0x3f9875462103,0x3b9758463120,0x3c9684572031,0x3d9854672130,0x3e9687543120,0x3f9875642130,0x409854762310,0x3e9857462301,0x419785462301,0x3e9857642310,0x419785642310,0x429876543210,0x439654873021,0x449548763021,0x459584763021,0x469854763210,0x479587463102,0x489875463201,0x479587643120,0x489875643210]⟩) (.leaf ⟨[15,50,100,152,296,448,529,584,644,770],0xa594807163574649873926781652058760123315024,[0x44e8596743201,0x4608965473210]⟩)) (.leaf ⟨[15,84,193,290,392,530,584,672,772],0xa49685776405834921139692878163205367132002154,[0x3ab9685743120,0x3749875463201,0x3ba9754863120]⟩)) (.node (.leaf ⟨[15,84,296,448,529,546,648,772],0xa0968478641563347097352528791a50620137831252014,[0x2bc9857643102,0x2c89785643102,0x2d59785461230,0x1be8964572130,0x2dc9785642310,0x2df9784653210]⟩) (.leaf ⟨[15,152,194,296,324,545,584,644,770],0xa0958479866534246738b332709125702659352110014,[0x4379768543210,0x3f69867543210,0x4347986543210,0x4019687543120,0x42f9867543210,0x3d78769543120]⟩))) (.node (.node (.node (.leaf ⟨[15,145,296,448,530,608,648,772],0xa5948077665114283935732807621569880361212403054,[0x1ed9685743120,0x1bd9864753210,0x1b69768452310,0x1d39785642310,0x1ee9768453210]⟩) (.leaf ⟨[15,50,84,152,193,292,328,386,552,578,644,769],0xa49183726659404679382715073203150312584,[]⟩)) (.leaf ⟨[15,145,196,290,392,536,545,578,772],0xa09283741644583849769382729161535069321510024,[0x3fa8967540213,0x3fb9654781302,0x3fc9857643120,0x3fd9547860132,0x3758957463210]⟩)) (.node (.leaf ⟨[15,168,194,292,328,536,580,896],0xa491887966584346257b372592165385027639131020014,[0x3348976543210,0x3028769543210,0x23b8796543210,0x25e8976543210,0x3128769543210,0x24f9865743201,0x3527986543210,0x2808976453210,0x27f9875643210,0x2838796453210,0x2868759643210]⟩) (.leaf ⟨[15,98,168,273,328,388,536,548,704,770],0xa1928b7364575468273921781536053786230051104,[0x45f8796543120,0x45f9768542310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,324,392,545,584,644,770],0,[0x1149768542301,0x1149786543201,0x10f9876543201,0x13f9687543201,0x1079876543210,0x1269867452310,0x1269876453210,0x13e9867542310,0x13e9876543210,0x1479876543210,0x1099867542310,0x1099876543210,0x1489768542310,0x1489786543210,0xa48967543210,0x1499687453210,0x14a9687543210]⟩) (.leaf ⟨[15,50,84,152,292,328,386,552,578,644],0xa694855736475182416b38291108392673022100534,[0x4814965783210,0x4818457693210,0x4816549873210,0x4815784963210,0x4817698453210,0x4819876543210,0x46f9865473210,0x46f6598743210]⟩)) (.leaf ⟨[15,224,276,321,392,536,580,642,800],0xa69281746350468773585281816705907562430101324,[0x3c38947652301,0x3817986453201,0x3c39874653210,0x3819768452310]⟩)) (.node (.leaf ⟨[15,208,352,392,529,552,642,772],0xa0948673647542468538712859091506380197332150214,[0x1c48695743012,0x31e9684753120,0x1c48975462130,0x31d9864753210,0x22a8695743210]⟩) (.leaf ⟨[15,56,97,162,324,392,584,644,784],0xa19480756485467469933271610735206538352102104,[0x4108695473201,0x4106859473210,0x3e96598473210]⟩))) (.node (.node (.leaf ⟨[15,145,352,392,536,546,704,772],0xa8958270645114683937632697061985770631813020254,[0x25c9768453120,0x1ea8975463120,0x2369864753210,0x2619768453201,0x24c9785642310]⟩) (.leaf ⟨[15,81,162,324,392,548,584,641,770],0xa09482776485291467535360326991326097532110084,[0x42c8967542103,0x4209786542310,0x41d9875643120,0x3608965742310]⟩)) (.node (.leaf ⟨[15,200,296,321,388,536,580,672,770],0xa29485736054145283938260716289603897015631204,[0x36e9876543201,0x3698796543201,0x3869875643210,0x3979867543210,0x38f9786543210,0x39e9867543210,0x3909875643210,0x3998759643201]⟩) (.leaf ⟨[15,161,200,274,321,388,532,608,642,776],0xa590847162543498673826257917080671230325014,[0x46a9786543210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,100,392,546,584,644,784],0xa496807265435417453893768291513879105768920312204,[0x9a9657842310,0xa69768542310,0xbb9786543210,0x789685742310,0xa39865743210,0x8c9687543201,0xa79867543201,0xcf9548671230,0xd09785463120,0xd19687542130,0xd29867542130,0xd39654873210,0xd49584762310,0xd59587463210]⟩) (.leaf ⟨[15,49,224,274,328,388,548,578,648,769],0xa495807267543478163199275816910583250102364,[0x4538769542310]⟩)) (.leaf ⟨[15,224,289,324,392,560,584,644,770],0xa495817768524a8503969261610279302687351020134,[0x39f8759642301,0x39f8795643201,0x3d89768542310,0x3d89786543210]⟩)) (.node (.leaf ⟨[15,164,352,392,529,584,642,772],0xa7908674631545468938372921731756020597832011204,[0x2e48796543201,0x2d39875642310,0x3079867543210,0x1bf8976543120,0x30e9768542310,0x2af9865743210,0x2328697543210]⟩) (.leaf ⟨[15,56,81,162,324,392,584,644,770],0xa09188746a35472246536392687189502698315200714,[0x41a8965743120,0x4239785643120]⟩))) (.node (.node (.leaf ⟨[15,145,352,392,552,592,642,772],0xa4918573640592468738992617581756360857332010214,[0x2369754862130,0x1ea8965472130,0x2269754862310,0x22a9785643210,0x2329687542310]⟩) (.leaf ⟨[15,82,200,324,416,529,548,642,776],0xa39481776485204527631952689106206859250131034,[0x4158759643210,0x38e8796452310,0x40b9685743210]⟩)) (.node (.leaf ⟨[15,100,146,322,392,536,577,672,772],0xa49682716435404758938782615106701526513202304,[0x3719475861203,0x3799875463012,0x3768956741203,0x37e8964753210]⟩) (.leaf ⟨[15,50,145,196,289,328,532,552,578,896],0xa194827567584640793623261017580633205120134,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,168,280,324,548,584,896],0xa095817764457934625893625981796320205681373210104,[0x17a9865743201,0x1818967543201,0x1739876543201,0xe79875643201,0x18e9857643201,0xe68965743201,0x18b8976543201,0x17a9865743210,0x1818967543210,0x1739876543210,0xe79875643210,0x18e9857643210,0xe68965743210,0x18b8976543210,0x1989876543210,0x19a9658743210,0x1996798453210]⟩) (.leaf ⟨[15,145,162,200,276,296,322,536,548,577,896],0xa2908977645814375382603168601335102651024,[0x4875674893210]⟩)) (.leaf ⟨[15,152,194,296,324,560,584,644,770],0xa09486752675483467935260813910678325235110024,[0x3d79678453120,0x3d59867453210,0x3d79768543210,0x3d59687543120,0x3969876543210]⟩)) (.node (.leaf ⟨[15,145,168,328,386,536,608,772],0xa7958974468354143760382359021637860371810502124,[0x2ae7965843102,0x3418564973021,0x34a8759463120,0x34c8654973201,0x34b9758463210,0x2af7698543210,0x2577954863210]⟩) (.leaf ⟨[15,98,152,292,328,386,552,592,644,769],0xa194827368754047393827661295061283056521104,[0x44d9846753102,0x4549875643201,0x4579687543012]⟩))) (.node (.node (.leaf ⟨[15,200,352,388,532,578,672,776],0xa1948572605746981937532766103828075612324501304,[0x20a9876543210,0x1b09768543210,0x24c9786543210,0x1ed9876543210,0x2759867543210,0x27d9687543210,0x26f9867543210,0x2879765843210]⟩) (.leaf ⟨[15,56,200,274,388,548,578,641,776],0xa196837465753482468953b2759126807123253010014,[0x3fb9678453012,0x41d9587643102,0x4379875643201,0x42a9867543102,0x4398695743120,0x43a9758462310,0x39c8957643210]⟩)) (.node (.leaf ⟨[15,168,194,280,324,529,584,644,800],0xa49285743665404283b39276815627703658032115014,[0x39c9658743201,0x38f8976543201,0x3a39865743210,0x3a89754863201,0x3a99648753201]⟩) (.leaf ⟨[15,88,168,273,352,388,546,580,656,776],0xa491857064256497392678176523068272310035184,[0x4676798453201,0x4677689543210,0x46e6854973210]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,97,392,546,584,644,784],0xa1948675634250804583937682a7917150293056272306114,[0x819785463102,0x859658472130,0x869785463120,0x879687542130,0x889867542130,0x739654872310,0x779658472310,0x749865742310,0x799867542310,0x899654873120,0x8a9584763210,0x8b9587463210]⟩) (.leaf ⟨[15,81,168,290,328,388,536,580,642,769],0xa290847169354874386639275517080516301152024,[0x4729875643210]⟩)) (.leaf ⟨[15,146,292,322,392,532,552,704,769],0xa19482756654304618938732678167705912302512034,[0x3c79874653201,0x3cc9867451023,0x3af8957643102,0x3689785643102,0x3c89867453120,0x3cd9857643210]⟩)) (.node (.leaf ⟨[15,290,324,392,529,548,584,642],0xa1938407564451264538793618260217970693850322104,[0x2b89657841320,0x2b89685742130,0x2b89678543210,0x2ec9758641230,0x2ec9786542310,0x2ec9765843120,0x2fc9657841320,0x2fc9685742130,0x2fc9678543210,0x2fd9587643210]⟩) (.leaf ⟨[15,224,290,324,392,548,584,642,769],0,[0x3d28965741320,0x3d28957643210,0x3d29875643120,0x39e7869542130,0x39e8796542310,0x39e7856943210]⟩))) (.node (.node (.leaf ⟨[15,100,273,392,530,552,644,832],0xa8978473619546145722356b21861589350628723100304,[0x1db9785643201,0x1f89687543201,0x2029685743120,0x20c9865743120,0x2079687543120,0x2119758463210,0x2129684753210,0x2139687453210]⟩) (.leaf ⟨[15,97,196,328,386,529,546,648,772],0xa09182746375045476839380629181593065516232014,[0x40c8679542130,0x40e9685741320,0x40e9865743120,0x3c78695741230,0x3c78965742130]⟩)) (.node (.leaf ⟨[15,56,196,328,400,608,648,772],0xa79081746654824879352a93106287580a5912615332004,[0x2796789453201,0x2799876453201,0x2797698543201,0x2798967543201,0x2796789453210,0x2799876453210,0x2797698543210,0x2798967543210]⟩) (.leaf ⟨[15,98,176,273,328,388,532,552,704,770],0xa094827766593459350129781975016835326012104,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,88,196,296,546,648,772],0xa0948173564265483465879382a9216570705963121230014,[0x1519765843210,0x15a9786543210,0x14f9876543210,0x11d9876543210,0x16a9658743210,0x16d9685743210,0x1567968543201,0x1279768543201,0x1637986543201,0x17f9785643210,0x1729854763120,0x1768957643120,0x17c8975643120,0x1778754963210,0x1807594863210,0x1817985463210]⟩) (.leaf ⟨[15,97,145,196,274,328,416,560,578,648,772],0xa0918479675248830762815162302651363200514,[]⟩)) (.leaf ⟨[15,152,194,296,324,529,548,584,896],0xa09285736159484672b39260716583603287423510014,[0x3d99758643201,0x3b39685743201,0x36f9875643210,0x3e18976453120,0x3ea8759643210]⟩)) (.node (.leaf ⟨[15,152,161,296,324,584,644,770],0xa4918376864253704895653628171509390652720130124,[0x33c7689453201,0x29d7986453201,0x2a39785463201,0x33b9875643210,0x3319867453210,0x3407958643120,0x29c7698543210,0x33f9875643210,0x3416759843210,0x2479864753210]⟩) (.leaf ⟨[15,97,162,273,324,392,548,584,656,770],0xa1948675630597486b3758251917330685023102214,[0x44d9758462130,0x44e9864753120]⟩))) (.node (.node (.leaf ⟨[15,276,296,448,536,580,672,770],0xa59486726154049589327825731086770a5832623011034,[0x1ea8954763210,0x1ea9857462310,0x2378974563210,0x2499857643210,0x26c8954763120,0x26c9857461320,0x2718974562130,0x26f9857642130,0x2729847653210]⟩) (.leaf ⟨[15,82,200,304,388,548,577,642,776],0xa49082736415476485936182577158507629231013024,[0x4298795463012,0x42e8695742301]⟩)) (.node (.leaf ⟨[15,100,146,322,392,529,584,672,772],0xa49685736415404176938272688107207183321502304,[0x3678956743201,0x3779687543102,0x3a39675843210,0x3a48965743210]⟩) (.leaf ⟨[15,104,152,289,322,388,530,580,672,776],0xa09481756225349a873926761878065722315031604,[0x44d9758643210,0x45a6798543201,0x4509765842310]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,324,392,532,552,577,642],0xa492855736465489146027937582910175387036292103104,[0xf79546781203,0xf89586471203,0xf99857461302,0xfa9586742103,0xfb9856742103,0xf79564872130,0xfa9568471230,0xfb9865471230,0xf89568742130,0xf99875643120,0xfc9685742310,0xfc9658473201,0xfd9548672301,0xfd9584763210,0xfe9854763210,0xff9578462301,0xff9587643210]⟩) (.leaf ⟨[15,88,98,164,296,400,529,580,648,770],0xa690847264875414893526081263015765032321054,[0x4557598463102,0x4538957463012]⟩)) (.leaf ⟨[15,164,200,280,324,529,552,578,896],0xa69281746754334698b39275816527509876301210204,[0x3d18769543201,0x3e18975643201,0x3ce9876543120,0x3c28796453120,0x3bf8967543120,0x3c58769543210]⟩)) (.node (.leaf ⟨[15,200,336,416,529,546,644,776],0xa6908473671548452538792756071982620568721033104,[0x2b09867543102,0x1cc8794562130,0x3109874652310,0x3049876543210,0x3169854763021]⟩) (.leaf ⟨[15,82,152,193,292,328,552,644,770],0xa59483727646543041671392588160206583302011524,[0x4469764853201,0x40e7956483021,0x4119576483012,0x40f8695743120]⟩))) (.node (.node (.leaf ⟨[15,100,273,392,546,584,656,772],0xa49081726433564547993a8825671568360895730122104,[0x2199784653201,0x21e9687453201,0x2469658472130,0x2019687543120,0x22d9867543120,0x2479654873210]⟩) (.leaf ⟨[15,50,152,328,388,552,580,641,770],0xa49280756435487140786392067139809163523110524,[0x3fc9687453201,0x4208975463102,0x41d9768543201,0x3ff8975643102,0x4219687543120,0x36e8697543210]⟩)) (.node (.leaf ⟨[15,168,273,328,388,536,548,704,770],0xa3948178625640493763920851a786706853021531204,[0x35d9876543201,0x38e9874653210,0x3899876453120,0x38f8795463120,0x38b9876543210,0x3909867452310,0x3919867543210]⟩) (.leaf ⟨[15,49,194,276,328,416,536,608,644,770],0xa094837766514695380925881932063585132210074,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,193,328,388,532,578,648,800],0xa89489726350464a598136b528701682770659212303014,[0x1a49876543201,0x1ae8976453201,0x1b39876543210,0x1c19786453210,0x1ba9867453210,0x1c99786543120,0x1cb9768542310,0x1ce9876543210,0x1d69768543210,0x1d08796543201]⟩) (.leaf ⟨[15,52,200,273,296,322,388,536,545,580,642],0xa0998447367564241783625186108531255213004,[]⟩)) (.leaf ⟨[15,84,168,352,400,530,548,704,776],0xa59083776456429315827621658710659287241313004,[0x3a19546872310]⟩)) (.node (.leaf ⟨[15,56,200,274,324,546,644,776],0xa1908475364654825462893827071652056193723013014,[0x32d8957463210,0x31f8975463210,0x2c19854673120,0x31f9857643210,0x32d9875643210,0x2c18945763120,0x2c19867543210,0x2c18976453210,0x2769658473210,0x2766985743210]⟩) (.leaf ⟨[15,161,200,290,321,388,548,592,642,776],0xa099847762541459753828210615830561236320014,[0x4549685743210]⟩))) (.node (.node (.leaf ⟨[15,292,322,392,530,545,584,644],0xa6938447865258414607393625219016770523830151204,[0x2a19768452031,0x28b9784653201,0x2a69865742310,0x2939687543102,0x2a79785641230,0x2a89758461320,0x2979864753210,0x2a99748651230,0x2aa9784652310,0x2ab9678453120,0x2ac9687543210]⟩) (.leaf ⟨[15,84,200,280,416,552,577,642,772],0xa4968572698540462773128691250a307698031215034,[0x43b9846753102,0x3a68796453102,0x40b9874653120,0x4229578643120,0x3978967543120]⟩)) (.node (.leaf ⟨[15,100,193,274,392,536,546,644,832],0xa09385746657424138937182977185106539132506204,[0x3719867453120,0x3b09865741302,0x3b29584763210]⟩) (.leaf ⟨[15,56,98,193,292,392,529,584,644,770],0xa094817863756434697635290b15890732315012024,[0x4758596473021,0x4749578462301,0x45d7958463021]⟩)))))))

private def subTree_12 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,392,545,584,642,772],0,[0x409768543102,0x3d9786543012,0x3d9876543102,0x499687543012,0x499867543102,0x3c9785643120,0x419687453120,0x3f9876453120,0x4a9687543120,0x499875642130,0x4b9876543120,0x3c9875643210,0x419867453210,0x3f9786453210,0x4a9867543210,0x499785642310,0x4b9786543210,0x439875643210,0x4c9658743102,0x4d9684753021,0x4d9864753201,0x4e9687453120,0x4e9867453210,0x4f9587643021,0x4f9857643201]⟩) (.leaf ⟨[15,200,273,296,322,388,536,545,580,642],0xa391842756458704683938261619770935012320514,[0x47b9867543120,0x47b9876543210,0x4697849563210,0x4698794653210]⟩)) (.leaf ⟨[15,162,273,328,388,532,578,648,800],0xa492837964157642388325b2165167708659312050104,[0x3ac9876543120,0x3779876543210,0x3bf9857642310,0x3c29864753210,0x3c39857643210,0x3c49786453210]⟩)) (.node (.leaf ⟨[15,148,296,448,548,584,641,770],0xa0938674675491462539358527381902720678953211004,[0x2c49685743201,0x2b59678543102,0x1a98976542103,0x2cf9568742103,0x2d29865743120,0x2919867543120,0x2d99857643120,0x2219785642130,0x2df9658743210]⟩) (.leaf ⟨[15,98,196,304,392,529,584,642,772],0xa09182746365745489931732808176706953532102104,[0x4388795642310,0x3618967453201]⟩))) (.node (.node (.node (.leaf ⟨[15,164,328,386,545,592,648,772],0xa0948871652514749636385927831587050793131262004,[0x1be9784561302,0x1c69876453102,0x1c19687543102,0x1d99785642310,0x1e19768543210,0x1e99764853201,0x1ef9864752301]⟩) (.leaf ⟨[15,49,82,100,148,168,280,321,386,546,584,641,772],0xa495807164954247837261b01523230130564,[]⟩)) (.leaf ⟨[15,49,196,274,392,552,578,641,772],0xa1948673657524824681b375521791368069352010034,[0x3fe9867541203,0x3ff9785642130,0x3fc9768453210,0x3679867543210]⟩)) (.node (.leaf ⟨[15,88,168,322,388,580,642,776],0xa1948672647543954068293028381693065281723510014,[0x3369876543210,0x29c8796453210,0x30b6978453210,0x30b9678453120,0x29c7869543210,0x30b6987543120,0x30b9687543210,0x2e77698543210,0x34d8976543120,0x34d9876543210,0x26b6978453210,0x26b9687543210]⟩) (.leaf ⟨[15,49,152,194,296,324,532,546,584,896],0xa194897368549742553b25721586059273260100134,[0x45f9865473120,0x45f9685743210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,104,400,545,578,644,776],0xa4908273694154874812536a6238799173608021561023504,[0x1289748562013,0x1409687542103,0x1489857642013,0x1289745862031,0x1409685742130,0x1489856742031,0x1179674852301,0x1179678452310,0x1419865742301,0x1419867542310]⟩) (.leaf ⟨[15,88,161,194,273,292,392,530,552,644,832],0xa49380756654146383b2877168906313255022104,[]⟩)) (.leaf ⟨[15,224,273,328,388,532,578,648,800],0xa39581746850465293077286612578205871420101334,[0x3b49876543210,0x3828796453210,0x3e79865743210]⟩)) (.node (.leaf ⟨[15,200,336,416,552,577,642,772],0xa49581736054246a7936872583981756060398503212104,[0x3149658743102,0x2318697543012,0x3139685743120,0x22b8569743021,0x3109865743210,0x1cc8796543210,0x1c58759642301]⟩) (.leaf ⟨[15,88,97,162,324,392,552,644,784],0xa19289756434590467638231316578702685350102124,[0x40b7695483201,0x38e9768543210,0x4188654973210]⟩))) (.node (.node (.leaf ⟨[15,194,328,416,545,592,648,772],0xa4958172665404958730692657181562730798202313104,[0x25d9786543102,0x20f9876543102,0x1f99687543120,0x2178967453120,0x1fe9865743201,0x2608796453210,0x24d8769542310,0x2659865743201]⟩) (.leaf ⟨[15,145,290,324,392,552,578,644,769],0xa5948370656594246598b370923781637082302121014,[0x42d8957641023,0x3ff8965742310,0x3ff9867543210,0x42e8957642130,0x3d29876543210]⟩)) (.node (.leaf ⟨[15,208,296,321,388,532,584,672,770],0xa09485736654246193878273716598106973321512004,[0x36a9876543201,0x39d9874652310,0x39f9768542130,0x3998769542301]⟩) (.leaf ⟨[15,100,168,273,322,388,530,545,704,776],0xa594807362577491863759216816910580263352104,[0x44c8769453120]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,324,392,560,584,644,770],0xa4938071642548774965936a821b612398501698325320104,[0xa89867452310,0xa89876453210,0xa49876453210,0xa89867542310,0xa89876543210,0xa49876543210,0x8d9876543210,0xd19758461320,0xd19785463120,0xd19758641320,0xd19785643120,0xd69876543210,0xd79687453210,0xd79687543210]⟩) (.leaf ⟨[15,97,152,290,328,388,552,580,642,769],0xa19486736995424a9875382357153b0563206120014,[0x47c9857642031,0x47c8956742301]⟩)) (.leaf ⟨[15,146,292,328,385,532,552,704,770],0xa59481726653404638936772858197306719302121054,[0x3729874650321,0x3cc9876451032,0x3b18957643102,0x3d99857642130,0x3da9847653210]⟩)) (.node (.leaf ⟨[15,56,196,328,529,546,648,772],0xa6908476865352147453993127851987220753832011064,[0x29d9548763102,0x2c19584763102,0x2c29854763102,0x3059875463102,0x29d9548673120,0x2c19584673120,0x2c29854673120,0x3059875643120,0x30f9875463201,0x30f9875643210]⟩) (.leaf ⟨[15,97,152,162,276,328,552,580,896],0xa49385796405424783136287813059702936106252014,[0x3ba9856473201,0x4308769453210,0x3849875463210]⟩))) (.node (.node (.leaf ⟨[15,193,328,416,552,578,656,772],0xa4918573665484973238602658171630590657230212014,[0x21f9685743102,0x1d48976543102,0x2349765843120,0x2379876543120,0x2109865743210,0x2319768452310,0x22b9758643210,0x1f28569743021]⟩) (.leaf ⟨[15,100,194,328,416,530,545,648,772],0xa29084736465547182938a12698167702856501331204,[0x4159758643210,0x3cc8795643201,0x3758965743201,0x3d48796542310,0x35d8765943210]⟩)) (.node (.leaf ⟨[15,82,164,328,386,529,580,648,800],0xa09586716445284756238a72199167306871315220034,[0x3759658743201,0x37a9687543201,0x37f8976452310,0x35e9756843210]⟩) (.leaf ⟨[15,97,164,273,328,386,530,580,648,800],0xa4918572647564873b3829261815630622130305014,[0x4628756943210,0x4638697543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,152,292,328,552,580,896],0xa09486756485173451829372a921758036102653973162004,[0x17d8965743201,0x17d9867543201,0xe08975643201,0xe09876543201,0x1969857643201,0x17e8975643201,0x17e9876543201,0x17d8965743210,0x17d9867543210,0xe08975643210,0xe09876543210,0x1969857643210,0x17e8975643210,0x17e9876543210,0x19b9658743210,0x19c7698543210]⟩) (.leaf ⟨[15,81,146,224,289,324,392,546,584,644,784],0xa0998174625648830732715172702635162013054,[0x4878965742310,0x4857594863021]⟩)) (.leaf ⟨[15,196,274,328,416,560,578,648,772],0xa09486756254348283079286715610629875523131004,[0x3989867453210,0x3a79876453210,0x3d89867543210]⟩)) (.node (.leaf ⟨[15,104,152,292,385,580,642,776],0xa1948875674354604568293725961527320618720331104,[0x3266974853102,0x3207968543201,0x2c19875463102,0x2da9765843102,0x3209765843210,0x3269678453120,0x2c18974563120,0x2da7968543120,0x1d19764853210,0x1d17968453201]⟩) (.leaf ⟨[15,50,152,194,292,328,529,552,580,896],0xa094887761534347823921661595036272361100524,[0x4519658743201,0x4588694753012]⟩))) (.node (.node (.leaf ⟨[15,148,352,392,548,584,642,784],0xa4918570683548476937272596195802087631532100214,[0x20e9874652310,0x2509876453210,0x1cc9784652310,0x1cd9786453210,0x2779854761230,0x2819857462130,0x2849854763210]⟩) (.leaf ⟨[15,162,200,280,388,529,552,580,770],0xa3918274b644573546289382176173702856502130104,[0x41e9758643210,0x41c8964753021,0x4208967453201,0x43a9768453120,0x43a9864752310,0x43b9658743120,0x38b8957643210]⟩)) (.node (.leaf ⟨[15,97,208,292,392,552,580,642,784],0xa19289706445664753708231716835306758305210214,[0x39d9654871230,0x3808967541230]⟩) (.leaf ⟨[15,50,148,200,296,324,536,548,578,896],0xa190897264568345753728163603751982506310124,[0x4609568472310,0x4509864572310,0x4609658743210,0x4509684753210]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,321,392,560,584,642,772],0xa1948270657539464a1853899263178197623068255320014,[0x829785463012,0x829785643012,0x789758463120,0x759865472130,0x789758643120,0x759865742130,0x8c9758462301,0x879785463210,0x8c9758642301,0x879785643210,0x8d9786543210,0x8e9687453120,0x8e9687543120]⟩) (.leaf ⟨[15,88,196,273,290,392,552,577,642,772],0xa7908472641568346896392715170803a5210132054,[0x47c9785642013,0x47d9875643210,0x4558794653120]⟩)) (.leaf ⟨[15,146,196,290,328,560,577,648,772],0xa09281749645873475632052688163705936352110024,[0x3c79856472103,0x3c79586741203,0x3ca9876542103]⟩)) (.node (.leaf ⟨[15,98,292,392,529,584,644,770],0xa0948572654354214398693728270618770613823150104,[0x2939875642310,0x2b99786543210,0x2e08967543210,0x2fe9786542130,0x2f29867542310,0x2a89865743210,0x2ff9785642310,0x3009687543120,0x22e8967543210]⟩) (.leaf ⟨[15,98,196,304,392,545,584,642,772],0xa09384756465814659937872308167207683532102104,[0x4299658741230,0x4389785643210,0x37b7958642103]⟩))) (.node (.node (.leaf ⟨[15,49,324,392,530,584,644,800],0xa6978074631549546219308826331985220156835201074,[0x1dc9876543201,0x1fd9758641320,0x1fd9785643120,0x2039876543210,0x2149687453210,0x2159687543210]⟩) (.leaf ⟨[15,104,194,324,392,536,545,644,770],0xa39084716425465469739382716180702358501213204,[0x40c9768543210,0x3f68796453120,0x3f68976453210,0x40f9786543120,0x40f9876543210,0x3d58796543120,0x3d58976543210]⟩)) (.node (.leaf ⟨[15,100,168,328,388,536,704,800],0xa796807461524369893526a315082678029573143015204,[0x27a8567943201,0x27a8659743201,0x27a8795643201,0x27a8976543201,0x27a8567943210,0x27a8659743210,0x27a8795643210,0x27a8976543210]⟩) (.leaf ⟨[15,88,168,289,324,386,530,548,704,776],0xa594827b67541468993629781263065722130301054,[0x45d8796543120,0x4618659743120,0x45f8796452310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,152,328,552,580,896],0xa490827964754633416a83125987615782506217983021504,[0x16b9658473201,0x1578965473102,0x899675483102,0x16f9658743201,0x15d8694753012,0x1678965743102,0x1589687543201,0x1798697453120,0x17a8965473210,0x1818695743210,0x17d8965743210,0x1828597643210]⟩) (.leaf ⟨[15,104,152,193,274,324,416,560,578,644,776],0xa695837469514783b216718620567810232301504,[]⟩)) (.leaf ⟨[15,97,200,292,400,532,552,642,832],0xa0958179685434567318b253619270205367432120014,[0x3da9754861320,0x3b49578462130]⟩)) (.node (.leaf ⟨[15,56,161,324,392,584,644,770],0xa195847063857492480a77362a391620530268930521164,[0x33d7698543201,0x2c17986453201,0x2b49785463201,0x32b8967453210,0x3058795463120,0x3408967543210,0x2d77698543210,0x1e67698453210]⟩) (.leaf ⟨[15,49,193,290,324,392,548,584,642,784],0xa894837260547645393101298518770351056203124,[0x44f8967452130,0x44f9876452310]⟩))) (.node (.node (.leaf ⟨[15,196,328,416,548,578,648,784],0xa49581726054648a99387326b8176257082956102313104,[0x2049876543210,0x2329768543210,0x1f09786543210,0x1c59768543210,0x2699876543210,0x2719786543210,0x2709865743210,0x2729658743210]⟩) (.leaf ⟨[15,56,196,328,416,529,578,648,772],0xa09481736654824735937218510876805673352121004,[0x4228679543201,0x3928796453210,0x3838976453120]⟩)) (.node (.leaf ⟨[15,50,194,324,392,529,584,644,800],0xa29688746354854713137002689175703521035621024,[0x3768769542301,0x3768796543201]⟩) (.leaf ⟨[15,98,176,273,328,388,548,592,648,770],0xa190867764457349325528081272075385026316104,[0x4527698453102]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,84,392,552,577,642,772],0xa09681756484572324613893758269312907705a693521004,[0x1009648751203,0x1019786451203,0x1029857461203,0x1039685743102,0x1049856742103,0xf79784653120,0x1059875461230,0x1069568742130,0x1079875643120,0x1089867542130,0x1099685742310,0x10a9684753210,0x10b9854763210,0x10c9587643210,0x10d9857643201]⟩) (.leaf ⟨[15,84,168,194,280,292,545,584,644,770],0xa091837996445724158537281296028175623060134,[0x4789586743210,0x4778957642301,0x4738975643201,0x47a8764953120]⟩)) (.leaf ⟨[15,148,224,292,328,545,578,648,784],0xa49581740635648793857259817560203659203110234,[0x3de9658743102,0x3c47985642103,0x3e08547962130,0x3e37986543120,0x3c58754963201]⟩)) (.node (.leaf ⟨[15,196,290,392,552,578,641,772],0,[0x2cb9875643120,0x2c59786542310,0x2e09875643120,0x3179875643120,0x3189867541203,0x2e29786541230,0x3089765842310,0x2f19768543210,0x3199657841230,0x1aa8695743210,0x1c18967541320]⟩) (.leaf ⟨[15,88,193,274,296,388,546,580,648],0xa19284379674562046878352817158605932230013154,[0x4468697543210,0x4079568473102,0x3f69876543201,0x4456854973210,0x3ce5694783210]⟩))) (.node (.node (.leaf ⟨[15,196,296,386,532,545,648,832],0xa0968475615642413877329927881673030951631252004,[0x1fb9678542301,0x22c9786451302,0x1f79874653102,0x1a89875643120,0x1f59786452310,0x23e9867543120,0x25b9768453210,0x25c9658743201,0x25d8795643210]⟩) (.leaf ⟨[15,146,196,328,416,532,552,577,770],0xa49083715665424791936872538179106873320621054,[0x41f9764853012,0x35f8956470123,0x4228759642130,0x3788649753210]⟩)) (.node (.leaf ⟨[15,168,193,276,328,536,578,644,800],0xa29485767665414832b39257817236306587130520104,[0x35e9864753201,0x38c9845763210,0x38d9785463120,0x38f9876543120,0x3909658743210,0x3709548763210]⟩) (.leaf ⟨[15,97,200,274,296,388,536,548,642,832],0xa1948577665434928b3928681532065373205120014,[0x44f8975463120,0x4668967453210,0x4678794653210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,168,328,385,536,608,642,772],0xa3998874696540463821372659151703920638702151204,[0x1a69675843012,0x1a69768543102,0x1b59675843120,0x1bc9678543120,0x1c39876543120,0x1cb9865743120,0x1bc9765843210,0x1b59768543210,0x1c39785643210,0x1cb9687543210,0x1d79864753210,0x1d79687453120]⟩) (.leaf ⟨[15,52,152,194,289,328,388,552,580,641,770],0xa4908372685941457873925173605921305130264,[0x48b9876543102]⟩)) (.leaf ⟨[15,200,274,296,388,536,548,642,832],0xa1948277685643419753b285913260758132250631004,[0x38a9874653210,0x3bc8976453120,0x38f8975463120,0x3bc9876543210,0x38f9875643210,0x3f19867543120,0x3f18967453210,0x3f28947563210,0x3f38794653210]⟩)) (.node (.leaf ⟨[15,56,162,324,392,584,644,770],0xa4908371648534224765963527091787021856351023014,[0x32b9876543210,0x3058795643120,0x2d08976543210,0x28e9876543210,0x3409876543210,0x2da8975643120,0x2d49785643120,0x2cd8796543210,0x34d9876542130,0x2687698453210]⟩) (.leaf ⟨[15,161,194,290,324,392,552,577,644,784],0xa790847168542483653796270916530671320253014,[0x4577965842301,0x4579768543210,0x45e7859642130]⟩))) (.node (.node (.leaf ⟨[15,104,324,392,536,545,644,770],0xa49081726537594345896539237619a8080657a30212104,[0x29d9768543201,0x28f9784653201,0x2968965473201,0x2a79687543201,0x2a39864753120,0x2a89867453210,0x28e9785463120,0x2959785643120,0x29c9876543210,0x2ad9864752310,0x2ae9684753201,0x2258954763210,0x2af9687453210]⟩) (.leaf ⟨[15,98,200,324,400,529,548,642,776],0xa09784726485461473639852869152301287231503104,[0x3748795643120,0x3728975642310,0x43b9785643210]⟩)) (.node (.leaf ⟨[15,50,193,324,392,532,584,672,770],0xa29185746654904693931872838167306587305120124,[0x3799876453201,0x3b18976543102]⟩) (.leaf ⟨[15,49,162,200,296,324,536,577,644,770],0xa491827456357464358b39267813270685320021014,[0x4739876543102,0x4759768453120,0x44f7986453210]⟩)))))))

private def subTree_13 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,448,529,546,644,776],0xa491837265853945472810351767269a061a839905672210304,[0x449768542103,0x4d9785641203,0x4d9875642103,0x449768452130,0x4d9785461230,0x4d9875462130,0x4c9784652310,0x479687452301,0x4e9875462301,0x479687542310,0x4e9875642310,0x4c9874653210,0x479867453201,0x4e9785463201,0x479867543210,0x4e9785643210,0x509768543210,0x519584760321,0x519854763021]⟩) (.leaf ⟨[15,224,273,290,324,392,530,545,584,644],0xa495870776256485113873270916880125062210334,[0x4698756940321,0x4698765943021]⟩)) (.leaf ⟨[15,97,200,292,386,530,552,644,832],0xa594867768543418261369b2859153206537312020014,[0x3759786543210,0x3ac9875642310,0x3c29768542310,0x3bc8976543210,0x3c48695742310]⟩)) (.node (.leaf ⟨[15,148,296,448,545,584,642,772],0xa49185706359424a6879365729881576360735930122014,[0x2909867543201,0x22c8976543102,0x2bd9875643210,0x2b69687451230,0x1c78976452130,0x2c99768543120,0x2dd9768542310,0x2de9758643201]⟩) (.leaf ⟨[15,104,152,324,416,532,577,642,776],0xa69582776445134098830267917562106527203531104,[0x43d9846753201,0x3d78956473201,0x4149784653120,0x4369768453210,0x3928975463120]⟩))) (.node (.node (.leaf ⟨[15,193,324,392,560,584,644,770],0xa19480726351496475393a1827951978270256836502014,[0x1e29876453201,0x1e29876543201,0x1c09768452310,0x1c09786453210,0x1c09768542310,0x1c09786543210]⟩) (.leaf ⟨[15,49,146,324,392,552,577,644,770],0xa49380726415427648799352826171385068231010534,[0x4009678541230,0x3f89876453210,0x3af9687543210]⟩)) (.node (.leaf ⟨[15,56,148,328,386,608,648,772],0xa4958377641548045238392576179282016583732001164,[0x3419768453210,0x2f98975463210,0x1e99764583201,0x30d8695743201,0x2ae8965743201,0x3118697543201,0x3549768453120,0x26b9764583210]⟩) (.leaf ⟨[15,168,194,280,289,324,548,584,656,770],0xa1948276966538457b3528671823065715320120014,[0x44d9857463120,0x4609754863120,0x45c9648753210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,328,416,536,577,642,772],0xa4938172690564547318935a8265707198366058191032204,[0x1309847653102,0x1449876453102,0xa48956473102,0x12d9874653120,0x1409867453120,0x758975462130,0x1189867542130,0x1319854763210,0x1489857463201,0x1459875462310,0x1299857642301,0x1429876542310,0x14b9748653102,0x14c9687453021]⟩) (.leaf ⟨[15,56,164,193,273,328,386,530,608,648,772],0xa897847561543457b392186183205731202013064,[0x4828769452310]⟩)) (.leaf ⟨[15,224,289,324,392,552,578,644,784],0xa59480716752468963719285817560306857312020134,[0x3b58967542301,0x3c47985643201,0x3b59865743210,0x3c49786542310,0x3e87865942301,0x3e88769543210]⟩)) (.node (.leaf ⟨[15,200,336,416,545,578,644,776],0xa4918572605434a62938772586181627560795820313014,[0x1cd8796543102,0x2df9867543120,0x2328796453120,0x2de9876543210,0x1c58769543210,0x3169876543210]⟩) (.leaf ⟨[15,52,88,168,322,388,580,642,776],0xa09784716865423346519382518920365718125300274,[0x40f8796453210,0x42f7968453210,0x4019786453210,0x40f7869543210,0x4017968543210,0x42f9786543210,0x4217698543210]⟩))) (.node (.node (.leaf ⟨[15,194,328,416,529,608,648,772],0xa3948172605647598537092651381756270683202413104,[0x1fa9587643120,0x1b08967543120,0x1ff9865743210,0x24c8769543210,0x1ed8796543210,0x2669765843210]⟩) (.leaf ⟨[15,56,196,328,386,546,577,648,772],0xa1948377665943046519b392878153507618352021024,[0x42a9687543210,0x3fe9867543210,0x42d9687543210,0x42c8965743021,0x4219768542130]⟩)) (.node (.leaf ⟨[15,208,292,321,392,532,584,672,770],0xa59480716654247993867258816570306815320112034,[0x3789876543201,0x39b9874652310,0x3649768543120,0x3919874653210]⟩) (.leaf ⟨[15,50,208,296,324,386,532,584,672,769],0xa094867362548469351723851671085623125210034,[0x45b8659742103]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,324,392,532,584,672,770],0xa794867163856404257353b9928a219578305728163021104,[0x979876543210,0x879867452310,0xb09876453210,0x759876453210,0xa99867543210,0xa59876543210,0xaa9876543210,0xcf9876543210,0xd19867452310,0xd29785463120,0xd89867543120,0xd99786543120,0xd39874653210,0xda9748652310,0xdb9854763210,0xdc9687453210]⟩) (.leaf ⟨[15,56,200,289,322,388,546,580,641,776],0xa490837566514145687b37280916380191230523024,[0x4737869542103,0x4738796542130]⟩)) (.leaf ⟨[15,162,273,328,388,548,592,648,770],0xa49081786425433457638952789126703856520131204,[0x3c79867543210,0x3cb9786453210,0x3d59874653210]⟩)) (.node (.leaf ⟨[15,100,280,448,529,552,644,770],0xa2938475647549046389307625181526710628303151204,[0x3069685741203,0x21a8964753102,0x2f79854763120,0x2a49857462130,0x2c89875462130,0x3079785641230,0x3109584763201]⟩) (.leaf ⟨[15,88,168,193,274,292,578,644,776],0xa794897526335640412713527881a2605783230161054,[0x4439687543210,0x4239568473012,0x4239586743102,0x3879654873210]⟩))) (.node (.node (.leaf ⟨[15,196,276,296,529,546,584,896],0xa0968574651548246737328326791783080912631250104,[0x21d9857643102,0x2389874653102,0x20c8957462103,0x2209857462130,0x2399785461230,0x23a8957643120,0x23b9875463201,0x23c9847653210,0x23d9874653210]⟩) (.leaf ⟨[15,148,168,280,324,548,584,641,770],0xa49382741687524048365382916732609587532101054,[0x40f9584763201,0x4169587462301,0x4019586742301,0x4089865743201,0x4169854763210,0x40f9857462310,0x4019857643210,0x4089687542310,0x4189548763210]⟩)) (.node (.leaf ⟨[15,98,164,328,386,545,580,648,784],0xa69485716475904253936882072159305876103232104,[0x3749758643210,0x3729785642310,0x37b9687543102,0x3639657843210,0x3807698543210]⟩) (.leaf ⟨[15,50,194,276,328,416,548,592,648,769],0xa094867562541489305825731627018625231310074,[0x4638975462103,0x4639857642103]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,104,276,392,536,672,832],0xa495807164854643279332187621076538706258913251004,[0x1909854763201,0x18f9857463201,0x1979875463201,0xf48965743102,0x1829687543102,0x1909854763210,0x18f9857463210,0x1979875463210,0xf48965743120,0x1829687543120,0x1999687543210,0x19d8697453210]⟩) (.leaf ⟨[15,88,168,193,274,352,388,548,578,656,776],0xa0918574675348639206819620763552313201074,[0x4878697543210]⟩)) (.leaf ⟨[15,168,194,280,324,530,584,644,800],0xa49185743665494873b38291716820531876231005204,[0x3b89876543210,0x3949768453210,0x38d9786453120,0x3db9768543210,0x3699876543210,0x3ec9754863210,0x3ed9548763210]⟩)) (.node (.leaf ⟨[15,56,200,292,385,580,642,776],0xa09684756325468345927b3925681597070623823110014,[0x3216978543201,0x2eb9876453102,0x3386859743201,0x3089765843102,0x3279678453120,0x2ef8974563120,0x3488569743120,0x2cd7968543120,0x2f88796452310,0x1ce7968453201]⟩) (.leaf ⟨[15,100,146,276,328,416,536,546,704,769],0xa190887764564912367527991783012875360213504,[0x4529754861023,0x45b7958462103]⟩))) (.node (.node (.leaf ⟨[15,276,296,448,560,580,648,770],0xa4918075665433481937672688159702056381731022054,[0x20f9857462310,0x2518964573210,0x2519857643210,0x20f9875643210,0x2789857461320,0x2828964572130,0x2829857642130,0x2789875643120,0x2859875642310,0x2859857463210]⟩) (.leaf ⟨[15,146,224,324,392,532,552,577,770],0xa79684763615424579b35882965183903576210310204,[0x41f9568741203,0x4388967450213,0x42b8956742103,0x3638769453210,0x39d8954763210]⟩)) (.node (.leaf ⟨[15,200,273,352,388,532,578,672,776],0xa39082746751489693258271516307607158142053204,[0x3859865742310,0x3809786453210,0x3a99865743210]⟩) (.leaf ⟨[15,104,152,274,292,448,532,578,672,776],0xa094827168564827352079163301782652453310104,[0x45c8954763210,0x45c9857463120]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,322,392,529,584,672,772],0xa897827463954104567363891259685169723068523021104,[0x7a9768543102,0x769875643102,0x7b9687543102,0x809876543120,0x839786453120,0x859874653201,0x8c9867453210,0x889785463201,0x8f9867543210,0x909786543210,0x899874653201,0x919758643210,0x929864753201,0x939687453210]⟩) (.leaf ⟨[15,49,88,196,290,392,552,578,641,772],0xa095847164752334728236289913680673526100514,[0x47c9867543102,0x47e8697453120]⟩)) (.leaf ⟨[15,162,196,274,328,532,577,648,800],0xa69283744675954682b36192538152106587123003104,[0x3c69846752103,0x3c99587461302,0x3689876542103,0x3ce9854763210,0x3cf9548763210]⟩)) (.node (.leaf ⟨[15,88,196,296,529,546,648,772],0xa0948675564315482463793326881792070a19212350014,[0x2979548763102,0x2eb9684753102,0x2ec9857463102,0x2fe9875463102,0x2ef9584673120,0x2bb9854673120,0x2a89857643120,0x2d09875643120,0x2f89654873210,0x3019584763210,0x3029875463201]⟩) (.leaf ⟨[15,112,164,328,400,545,578,648,772],0xa79184726835454093868297016378609573315220014,[0x37d7598643102,0x37d7956841320]⟩))) (.node (.node (.leaf ⟨[15,161,324,392,532,584,642,800],0xa1948378640576498525391726891206320653735200114,[0x1da9867543201,0x1f78976453201,0x1fb9874653120,0x2019867453210,0x2069875463120,0x20d9857642130,0x2119864753210,0x2169758643210,0x2179687453210]⟩) (.leaf ⟨[15,200,274,296,388,536,546,580,641],0xa69584478623564041722392787153107583210531604,[0x40e9574863012,0x3f79578463102,0x3f89578643102,0x40c9876543201,0x40f9654872310,0x4109547863120,0x3c88594763120]⟩)) (.node (.leaf ⟨[15,100,152,296,448,584,672,784],0xa5948071685248763927613713a25963065872104231504,[0x2897865943201,0x2898769543201,0x2897865943210,0x2898769543210]⟩) (.leaf ⟨[15,98,176,273,324,392,532,552,704,770],0xa795867364521458372b28691572051873210016304,[0x4569658473210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,168,280,324,546,584,896],0xa491837864254764083173925687016529507319622130504,[0x1579865743120,0x15d8967453201,0x1509876543120,0xc69874563012,0x1709857643210,0xb58965743012,0x1686897543102,0x1809867453120,0x1738794653120,0x17e8796543120,0x1788965743210,0x1737985463210,0xe09875463210,0x1838749653210,0x1826798453210]⟩) (.leaf ⟨[15,88,161,194,276,290,392,529,552,644,832],0xa2958479675434826312768157b07213062300154,[0x4835869743210]⟩)) (.leaf ⟨[15,200,276,321,416,548,592,642,776],0xa79085716458248193266297316570805167123032504,[0x3b28947562301,0x3b57986453102,0x3b29874652310,0x3b59768543120,0x3ea9854763210]⟩)) (.node (.leaf ⟨[15,88,162,273,392,552,644,832],0xa4918972643547548360362358081563770368101252014,[0x33e7859643102,0x30f6798453102,0x2479785463120,0x3419874653210,0x3379578643210,0x1e68965743210]⟩) (.leaf ⟨[15,98,168,274,328,388,536,548,704,769],0xa4938571625464837b3927181567038651230052104,[0x44e9765843201,0x44c9768453102,0x44f8795463102,0x4508769452310]⟩))) (.node (.node (.leaf ⟨[15,200,336,416,560,578,644,776],0xa4908571685424873966279159156373056987113202304,[0x1f28795463201,0x1f28759643021,0x2728695473120,0x2728659743210]⟩) (.leaf ⟨[15,88,164,296,448,545,578,648,772],0xa49086716354241a98839256716395507183350221074,[0x3d98795643201,0x3d38975643201,0x4229765843210,0x39a8796543210,0x3898967543210]⟩)) (.node (.leaf ⟨[15,52,196,328,416,545,578,648,784],0xa49285776854341893051235019627607832025131064,[0x3789768453102,0x37e8794562103,0x3a48795462130]⟩) (.leaf ⟨[15,97,162,273,324,392,530,584,644,800],0xa19285736405942578396b281715860584320103614,[0x46b8954762310,0x4629764853021,0x46c7698543210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,276,392,548,584,641,770],0xa495817867425463045321638972899150783015973210064,[0x1019874651302,0xf89876453102,0x1069876543102,0x10e9865742103,0x10f9876543102,0x1029854761320,0x1109857463120,0x1119875462130,0x1129857643120,0x1139875642130,0x1149876543120,0x1159786542301,0x1169854763210,0x1179846752310,0x1189784652301,0x1199786453201,0x11a9786543201,0x768957643210]⟩) (.leaf ⟨[15,56,162,200,324,400,529,548,578,776],0xa695837446254704873825791651076580213231064,[0x47f7569843210,0x4517954863102]⟩)) (.leaf ⟨[15,148,224,292,328,536,545,578,896],0xa4928077635649585386b258915673806537301210214,[0x3cf9578643102,0x3c38964752103,0x36d8576942130,0x3e28967452130]⟩)) (.node (.leaf ⟨[15,290,324,392,548,584,642,769],0,[0x2cc8965741320,0x2cc8957643210,0x2cc9875643120,0x3188956741302,0x3189865741032,0x3189876543102,0x2f58967542130,0x2f59876542310,0x2f58956743210,0x31a8956742310,0x31a9865742130,0x31a9876543210,0x31b9876543210]⟩) (.leaf ⟨[15,56,193,274,324,392,546,584,644],0xa19584079645763246877362898152302695350203114,[0x40e9586473102,0x40e5968743102,0x4199876543201]⟩))) (.node (.node (.leaf ⟨[15,161,328,388,532,578,648,800],0xa596847263954042957b308327681752670658332010114,[0x19f9876543201,0x20c8974562301,0x2429875642310,0x22e9785461320,0x2068975463210,0x24f9857642310,0x25e9864753201,0x25f9857643210,0x2609786453210]⟩) (.leaf ⟨[15,82,148,328,416,552,577,642,772],0xa49185736805424863936772988176605379302120154,[0x3fd9865743201,0x3728976450213,0x4229658742310]⟩)) (.node (.leaf ⟨[15,97,164,336,392,546,584,656,772],0xa19084726975484363275271912530305786320615014,[0x3809687543120,0x3919564873210]⟩) (.leaf ⟨[15,49,224,274,324,392,532,584,642,800],0xa599847166504688305729831572063574023102314,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,152,352,385,552,592,642,772],0xa4938571640592468935772386161907580653702311204,[0x1af9654873102,0x1d29564872130,0x1d69865472130,0x1bd9654872310,0x1c49685742310,0x1cd9687452310]⟩) (.leaf ⟨[15,56,84,164,273,322,392,545,584,642,772],0xa69783746525488439b3920175506752011320164,[0x48b8697541302]⟩)) (.leaf ⟨[15,224,274,324,392,532,584,642,800],0xa39584716650468793058259715820568713402110234,[0x3bd9876543210,0x3809867453210,0x3808976453120,0x3f29865743210]⟩)) (.node (.leaf ⟨[15,88,146,292,392,552,644,832],0xa4918078642563745396352919106783089157623150204,[0x34b9874653210,0x1d18975463201,0x1b59875463201,0x32f8957643201,0x2dc8795643201,0x30f8796543201,0x3508957643210,0x27a7698543210]⟩) (.leaf ⟨[15,162,196,296,336,385,560,578,648,772],0xa196847068547485380927531762087610253321104,[0x45e8659742310]⟩))) (.node (.node (.leaf ⟨[15,52,296,448,529,580,648,770],0xa4968071625634745935376927881659030158731022014,[0x29e9658743102,0x2aa9685743102,0x2a59758461230,0x2999785462130,0x2ab9857642130,0x29f9875643120,0x2ae9758463210]⟩) (.leaf ⟨[15,98,164,296,448,529,580,648,770],0xa29185746653045278931682037189307629605132104,[0x38b8697541230,0x38b8976542310,0x38b8769543120]⟩)) (.node (.leaf ⟨[15,81,162,324,392,532,552,704,770],0xa09284716653474968537092578123306721532110054,[0x3768975643120,0x3b78975643210]⟩) (.leaf ⟨[15,49,84,146,296,448,546,577,648,772],0xa091867463548246393588236517970655132200714,[0x4518695742310]⟩)))))))

private def subTree_14 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,448,545,578,644,776],0,[0x469768541023,0x469786541203,0x469876542103,0x459768542130,0x489687451230,0x489867452130,0x4f9687541230,0x4f9867542130,0x459786542310,0x489678451320,0x489876452310,0x4f9678541320,0x4f9876542310,0x459876543210,0x489768453120,0x489786453210,0x4f9768543120,0x4f9786543210,0x519768542130,0x519786542310,0x519876543210]⟩) (.leaf ⟨[15,98,152,161,296,324,529,584,644,770],0xa490857626485164739933268712510573052123104,[0x47b8657942310]⟩)) (.leaf ⟨[15,97,168,336,388,532,584,642,800],0xa196827064359457b3518276710582507286432013014,[0x3789784562301,0x3c39654872130]⟩)) (.node (.leaf ⟨[15,274,324,392,548,584,642,769],0xa4938270647549314a65893176259518680172353200124,[0x2ca9876543210,0x2e08967453021,0x2c08976453021,0x2c09867543201,0x2e09876543201,0x2e19876543102,0x2e29867542130,0x2e28976452310,0x2969876543210,0x2e38947652310,0x2e39874562130,0x2e48976453120,0x2e49867543210]⟩) (.leaf ⟨[15,104,196,280,416,529,578,648,772],0xa69180746275424678839263516890307582023135104,[0x3977968543201,0x4309875643210,0x3948796453210,0x4189785643210]⟩))) (.node (.node (.leaf ⟨[15,193,328,416,560,578,648,772],0xa4978072685414658631932856751967290652312303014,[0x1d68976543102,0x1ef9786543120,0x1ea9876543120,0x1c49768543210,0x1d09786543210,0x1c59658742310]⟩) (.leaf ⟨[15,56,162,324,392,529,584,644,770],0xa093847865154272479353928561a8706293532110064,[0x3f79876543210,0x3fa8975643120,0x3fe8697543210,0x4019786452130,0x3d38697453210]⟩)) (.node (.leaf ⟨[15,104,194,280,388,580,648,800],0xa4928375647540419239382676157981083572602315014,[0x3379867543210,0x2af8769543210,0x30e7896543210,0x1eb9867543210,0x3127895643201,0x1cb7968543201,0x34e9867543210,0x26d9867543210,0x3559865743210,0x2706795843210]⟩) (.leaf ⟨[15,98,200,280,289,388,552,580,656,770],0xa091847264753345153928681696015785236027104,[0x44e9768453210,0x4609854762310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,328,416,529,578,648,772],0xa094857164854734198073626285979150362063913125204,[0x1199867543102,0x1429786543102,0x10a9876543120,0x1459786453120,0x758976453120,0x10b9875643210,0x1419867453210,0x1469876453210,0x12b9867543210,0x1499876543210,0x1379875643210,0x14b9857643210,0x14d9687453120]⟩) (.leaf ⟨[15,145,168,196,274,289,328,536,608,642,772],0xa7908874462514789332766180508112302650134,[0x4828654973210]⟩)) (.leaf ⟨[15,97,194,292,392,530,552,644,832],0xa19280746654549683930732718167706532352010214,[0x3669786543210,0x3dd9875643210,0x3df9768542310,0x3b39678543210,0x3e38695743210]⟩)) (.node (.leaf ⟨[15,56,196,273,328,546,648,772],0xa69084757641548234a1853927521639780165332012064,[0x31f7859643201,0x3207895643201,0x28e9768453201,0x3208759463210,0x31f8795463210,0x28e7986543210,0x2439658473201,0x2436985743210]⟩) (.leaf ⟨[15,50,168,194,280,324,584,644,800],0xa79684793685424167035260915210632578032150134,[0x4307859643210,0x4148695743210,0x3a39865743210,0x3d16759843210,0x36e7986543210]⟩))) (.node (.node (.leaf ⟨[15,194,352,400,529,580,672,776],0xa8968477615948023659702387551796330759803121204,[0x2649685742130,0x2679754862301,0x2189854763102,0x1f28769453210]⟩) (.leaf ⟨[15,50,200,352,388,532,577,642,776],0xa49085726157434628738192766175805627231513004,[0x42e9687453201,0x3608967451203,0x42b8697543102]⟩)) (.node (.leaf ⟨[15,56,193,328,388,532,578,648,800],0xa29684756053414928938279713685306527150302164,[0x37f8965473201,0x3949785463210,0x38a8965473210,0x39c9785643120,0x3909758642310]⟩) (.leaf ⟨[15,52,162,200,280,322,529,552,580,896],0xa491827566594048773927581653056873021261034,[0x46a9568743102,0x44c8964753012]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,296,448,546,584,656,772],0xa49185706354824a7993687285166193a5805719633012204,[0xab9865743210,0xc59867543210,0x928976453201,0x8e9857643210,0xac9875643210,0xd49768453120,0xdb8975463120,0xda9865743210,0xd59768452310,0xd79857643210,0xdc9785642310,0xdd9758643210]⟩) (.leaf ⟨[15,49,208,290,324,392,548,584,642,769],0xa293807461547641593678260712850186503210324,[]⟩)) (.leaf ⟨[15,162,273,324,392,548,584,656,770],0xa49083726465481453937852608179703512520113604,[0x35b9876543210,0x3778796453021,0x3db9876452130,0x3d49874653120,0x3dc9867543210]⟩)) (.node (.leaf ⟨[15,168,276,448,545,580,642,776],0xa490857266541746182935a328981697010267912033504,[0x2b59867543201,0x21b8796543102,0x2a59785643120,0x2b69768451320,0x2c99687542130,0x1ca8975642130,0x30f9768453210,0x3109768543210]⟩) (.leaf ⟨[15,88,193,274,292,392,552,578,644],0xa49785370642548143569382595167607a92021230174,[0x4447589463021,0x3f89568473012,0x41c9876543102,0x42f8695742130,0x36f6594873210]⟩))) (.node (.node (.leaf ⟨[15,200,296,388,532,545,642,832],0xa1908274685473456125368728691630760715925303104,[0x2399867542301,0x21b9786451302,0x1f78974561302,0x2199875641320,0x1f89687451320,0x23a8975461230,0x23e9768542130,0x23f9768542310,0x2409758643201,0x2418794652310]⟩) (.leaf ⟨[15,84,152,328,416,552,577,642,772],0xa49582736465904728931280819273706539301210654,[0x4179846753102,0x3d58957463102,0x4109784653120,0x38e8975463120,0x40a9658743120]⟩)) (.node (.leaf ⟨[15,194,292,321,392,546,584,644,784],0xa594817260594346879365825a7159607581031223104,[0x3739876543210,0x3778976453201,0x37c8976542310,0x3699867452310,0x37f9865743210,0x3819758643210,0x3828795642310]⟩) (.leaf ⟨[15,49,194,292,328,385,552,580,656,770],0xa093847561584246793508265617870685132210034,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,56,328,400,608,648,772],0xa196847065754924789382691531570286506987210233104,[0x1837958463201,0xf39865473201,0x1839785643201,0xf38956743201,0x1939876543201,0x1837958463210,0xf39865473210,0x1839785643210,0xf38956743210,0x1939876543210,0x19a7958463210,0x19a9785643210,0x19b9876543210]⟩) (.leaf ⟨[15,84,152,224,292,328,385,552,578,644,784],0xa196827468574953b291762530257635061203014,[0x4865784963201,0x4866549873210]⟩)) (.leaf ⟨[15,98,164,328,400,552,592,642,772],0xa49380726475464853609257816910793865053221104,[0x3dc9576841230,0x37d9865743210,0x3819687542130]⟩)) (.node (.leaf ⟨[15,88,168,321,388,580,642,776],0xa490857364856412437199372a661587010563812032054,[0x3297968453201,0x2a76897453201,0x2da9768453201,0x3089768543201,0x3299786543210,0x3087986453210,0x2a78679543210,0x2da7986543210,0x3239876543210,0x1e96978453201,0x1e99687543210]⟩) (.leaf ⟨[15,50,200,296,322,388,536,580,672,769],0xa094817563542408393820561357098615216321074,[0x4539867543201,0x44f9786543201,0x45a9758643102]⟩))) (.node (.node (.leaf ⟨[15,164,328,400,530,608,648,772],0xa4958371647546491b36892858165732051638731202004,[0x2129784652310,0x2129876453210,0x2608975642301,0x2608796543201,0x2828965742310,0x2828697543210,0x2869786452310,0x2869874653210]⟩) (.leaf ⟨[15,146,200,276,352,546,577,644,776],0xa49085792635414a82937672966175806297213015034,[0x3fd9758643102,0x42b9587642013,0x3628976542103,0x43b9764853210]⟩)) (.node (.leaf ⟨[15,97,152,296,448,546,584,644,784],0xa49581706254348673926587612870805762102330514,[0x3a99758463120,0x3919754863210,0x3a09768453210]⟩) (.leaf ⟨[15,146,224,292,336,392,560,584,644,770],0xa5948071685247369625791733065a9782301130254,[]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,289,448,546,580,656,776],0xa493857160584249739368757259606170988073560132214,[0x849768451203,0x8a9768451230,0x929875462130,0x7d9865742310,0x7e9876452310,0x7f9785642310,0x919864753021,0x8b9768453210,0x8e9758643210,0x939785643021,0x949758642310]⟩) (.leaf ⟨[15,98,152,164,296,321,529,584,642,772],0xa891857426845734576b36259716890680312321004,[0x47e9856473021,0x47d9658472301]⟩)) (.leaf ⟨[15,98,148,328,386,529,580,648,800],0xa7908874693512467853791276915a605289203131504,[0x3cc9785643021,0x3cb9687543102,0x3ce9756843210]⟩)) (.node (.leaf ⟨[15,100,296,400,529,584,644,770],0xa5978473648254304169308823561598710965701232104,[0x2a99684752103,0x2d29687451203,0x1df8957462103,0x2aa9854762130,0x2ee9857462130,0x2fc9875642130,0x3009786542130]⟩) (.leaf ⟨[15,164,208,304,328,545,578,648,772],0xa49082741635474893608295617582509876310221304,[0x3987895641302,0x3987986543120]⟩))) (.node (.node (.leaf ⟨[15,145,296,448,560,584,642,772],0xa4918570635476478936572851081596320563830122014,[0x1f99658743102,0x1fe9768452130,0x20f9875462130,0x2099658743120,0x2129758462310,0x2149857643210,0x2179785642310]⟩) (.leaf ⟨[15,146,200,352,388,532,552,577,770],0xa29583744685674310937602796153106578031512024,[0x3f99647852103,0x3c78957460213,0x40d9587643102,0x3d58965473210]⟩)) (.node (.leaf ⟨[15,56,200,336,416,608,656,776],0xa6908477625149352379810317625088025617315432064,[]⟩) (.leaf ⟨[15,162,200,296,324,385,536,608,644,770],0xa194827766534965883b27191275078126530302104,[0x45a9785643120,0x45a9876543210,0x4619768543120,0x4619675843210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,152,296,385,584,642,772],0xa492897564815243046578736250918169733052693011024,[0x1527984653102,0x15f7895463012,0x1159785463012,0x15f7985643102,0x1159875643102,0x15f8794563021,0x1529786453120,0x1157984563021,0x15f9786543120,0x1158976543120,0x15f8974653201,0x15f9876453210,0x1529876543210,0x1157894653201,0x1158796453210,0x1849876543210,0x7c9874653210,0x7c8976453201,0x7c8796543021]⟩) (.leaf ⟨[15,97,162,196,292,328,400,552,592,641,770],0xa1948378675640038952789175206705361230214,[]⟩)) (.leaf ⟨[15,168,194,280,324,529,548,584,896],0xa49085736254884276b39263615279706853320115014,[0x3db9758643201,0x3bc8965743201,0x35e9875643210,0x3bf8965743210,0x3e68795463210,0x3eb8659743210]⟩)) (.node (.leaf ⟨[15,100,152,273,296,584,644,770],0xa8908479164565322479853325691837570568961213004,[0x3427695843201,0x28f9765843102,0x3437698543201,0x33c8745963120,0x3449658473120,0x3458695743120,0x3319687543120,0x2119654873210,0x23b6987543210]⟩) (.leaf ⟨[15,82,162,200,280,292,529,552,580,896],0xa7958278644590487b3625991523076283021161034,[0x44d9568743201,0x44f9857463102,0x4508695473210]⟩))) (.node (.node (.leaf ⟨[15,50,328,388,532,578,648,800],0xa8998472637504647511398327601685062981332501024,[0x1b79847563120,0x1b29874562310,0x1f79865472310,0x1fb9847653120,0x2429875642310,0x1b39876543210,0x2739857642310,0x2749687453210,0x2759687543210]⟩) (.leaf ⟨[15,52,200,336,416,545,578,644,776],0xa09683746751246193858297510867107658152323004,[0x39b8794652103,0x3da8796453120]⟩)) (.node (.leaf ⟨[15,100,146,322,392,536,577,644,800],0xa49386776825404516935712788109506187153202304,[0x35a9746851302,0x3738965473012,0x3669685741203,0x3a58975462310]⟩) (.leaf ⟨[15,50,194,276,328,416,552,592,644,769],0xa490857367541439368627381572085173120215064,[0x46c7985461302,0x46c9758643102,0x4687659842310,0x4686795483210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,200,388,529,548,578,776],0xa590837416445387645982931782932175607062592301104,[0x1019658743201,0xfb9785642301,0x1059865742301,0x1119867453102,0x1009857643210,0xfb9687453120,0x1109867452130,0x11b9687543210,0x11c9856741230,0x1169768452310,0x11d9764853201,0x11e9658743210,0x11f9684752301,0x1209864752301,0x1219867453210,0x1229857643210]⟩) (.leaf ⟨[15,56,208,290,324,392,548,584,642,769],0xa493807761542541283625091582018965203610374,[0x4546859743102,0x4548695743012]⟩)) (.leaf ⟨[15,164,194,296,324,530,545,584,896],0xa5908371625474a958b35692618176605182407331204,[0x3cc9768543210,0x3b09586743210,0x3ac8956743201,0x3e18796543210,0x3b57659843210]⟩)) (.node (.leaf ⟨[15,162,324,392,545,584,644,770],0,[0x2c69876543210,0x2c09785642130,0x2e59876543210,0x3188697543210,0x30b9687542130,0x2da9875641320,0x2d49785643120,0x31c9768542310,0x2288975641230,0x1c28697543210]⟩) (.leaf ⟨[15,97,162,200,276,296,536,580,896],0xa49288736465704679931258712958503692105032314,[0x3ce7895463102,0x4148679453210,0x3897968543120]⟩))) (.node (.node (.leaf ⟨[15,196,296,386,529,548,648,832],0xa0948871625346495819327725331578050169731622004,[0x20d9658743201,0x22f9685743201,0x1ac9875643210,0x1f89786542310,0x2599867543210,0x24a8976542310,0x25e9768543210,0x2619658743210,0x2608695743210]⟩) (.leaf ⟨[15,148,161,280,322,546,577,648,772],0xa49382741656524046877398927081625069102305134,[0x4239567840312,0x4239658743021,0x4249548761032]⟩)) (.node (.leaf ⟨[15,146,296,324,385,548,592,648,770],0xa59482736465921468837902679187706512210331054,[0x35f9874653021,0x3799857642301,0x3929857641230,0x3939876543210]⟩) (.leaf ⟨[15,145,224,290,324,392,552,578,644,784],0xa594817067524786350926581593075823021210364,[0x4677865942310,0x4678769543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,273,296,448,530,584,672,772],0xa7948570625334678938212096561538980295734102014,[0x1b08956743102,0x1b09857643120,0x1d08954762301,0x1d09857462310,0x1d59875462310,0x1d39857643210,0x1d79875463210,0x1d89847653210]⟩) (.leaf ⟨[15,49,84,168,280,322,388,548,584,642,769],0xa0938472697594147893625183803752131020564,[0x48b8796543201]⟩)) (.leaf ⟨[15,224,290,324,392,548,584,642,784],0xa29681756450462893718207718930198725350621034,[0x3be8965741320,0x3be8957643210,0x3be9875643120,0x3f37869542130,0x3f38796542310,0x3f37856943210]⟩)) (.node (.leaf ⟨[15,152,194,292,328,552,580,896],0xa4918875625476405390392677156323027591831620014,[0x32f9876543210,0x30f8769543210,0x25b8976543210,0x2439876543210,0x2dd8769543210,0x23f8796543210,0x3509876543210,0x2768976543210,0x2739687453120,0x2798759643210]⟩) (.leaf ⟨[15,98,148,273,296,448,530,584,672,772],0xa694827167504589306527381563015860423312104,[]⟩))) (.node (.node (.leaf ⟨[15,276,296,448,529,546,580,648],0xa8948537166584049712358925371903550168710232064,[0x2989758643102,0x2a49785643102,0x2a49758461320,0x2989785461320,0x2af9785642310,0x2af9758463201,0x2b09748562301,0x2b09784653210]⟩) (.leaf ⟨[15,104,162,280,388,529,580,648,770],0xa49386726947581145899382670173507813513206204,[0x4028974653021,0x4318697543210,0x3ff8967453201,0x43c9768453120,0x4099874652310,0x3db8697453210]⟩)) (.node (.leaf ⟨[15,97,148,296,448,560,584,642,772],0xa49581706254649873819276816572305267102330514,[0x3b28945673201,0x3b29768452130,0x3b79875462130]⟩) (.leaf ⟨[15,56,196,273,322,392,546,584,641,772],0xa1908478635684246316352a9715890313250125074,[0x4737968542103,0x4739786452130]⟩)))))))

private def subTree_15 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,88,168,322,644,776],0xa59384751623856746482100392673a71a89320396817100254,[0x529876543210,0x538695473201,0x546958473021,0x559675483102,0x536859743021,0x556957843012,0x549685743201,0x567698543102,0x579768453012,0x577986543102,0x585749683120,0x595697483120,0x5a9756483120,0x5b9756843120,0x587594863210,0x5b7965483210,0x596579843210,0x5a7965843210,0x5c5946783120,0x5c9564873210,0x5d6985473210,0x5d9658743120]⟩) (.leaf ⟨[15,52,104,194,324,392,536,545,644,770],0xa490837968857424195635271381065735120230164,[0x47b9768543210,0x4718795463210,0x4728954672301]⟩)) (.leaf ⟨[15,193,276,328,416,548,592,648,770],0xa19480756254649893178257718260306275523030114,[0x3ad9876543201,0x3b79854762310,0x3c48975462130,0x3c49857642130,0x3c19854763210]⟩)) (.node (.leaf ⟨[15,274,324,392,546,584,644,769],0xa4998078642541314652773805269618530679853102034,[0x2bf9876543210,0x2e58967453201,0x2e58976452301,0x2e59867542301,0x2e59876543201,0x2e69876543201,0x2e79876542130,0x2ba9867542310,0x2ba9876543210,0x2e88947563210,0x2e89874653210,0x2e98967453210,0x2e99876543210]⟩) (.leaf ⟨[15,88,164,296,448,529,578,648,772],0xa29581746654934068039215817329706853350121074,[0x3c88769543201,0x4109867543210,0x39a8697453120,0x3868967453120]⟩))) (.node (.node (.leaf ⟨[15,164,328,386,529,608,648,772],0xa0958471656542463819387827931697070163931252004,[0x1c99865742301,0x1c99687543201,0x1db9685742310,0x1db9867543210,0x1eb9678542310,0x1eb9765843210,0x1f08965742310,0x1f08697543210]⟩) (.leaf ⟨[15,88,148,290,392,552,578,641,772],0xa09381786944563246176372189153506728532120054,[0x3fb9784653201,0x3f68974563102,0x4009857643021,0x3ff9867543012,0x4019658743210,0x3d19587643120]⟩)) (.node (.leaf ⟨[15,152,194,296,324,560,584,896],0xa8948179625480473637206395169723056279832110054,[0x3168579463021,0x2578965473102,0x3168759643201,0x2578695743012,0x2848965473120,0x2848695743210]⟩) (.leaf ⟨[15,168,193,274,328,388,536,580,642,800],0xa6958473625414683b3926771588036721205320104,[0x44f9876543210,0x4619876543120,0x45f9874653210,0x4569867543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,296,448,545,578,648,772],0,[0x10c9867543102,0x1329785643102,0xa58975643102,0x11a9865743120,0x12e9786543120,0x768976543120,0x1439785643120,0x12a9865743201,0x10d9867543210,0x1339876543210,0x1439857642310,0x14a9875643201,0x1389867543210,0x14c9758643120,0x14d9785643201]⟩) (.leaf ⟨[15,49,168,193,274,328,388,536,580,642,800],0xa695847362541468b392677158807612053201034,[0x4839876543120]⟩)) (.leaf ⟨[15,97,200,296,388,536,548,642,832],0xa5948677695434092683b285016538206537320112014,[0x35d9786543201,0x3c28957643201,0x3d49765843210,0x3e19768543210,0x3bc9876543210,0x3e69758643210,0x3e89685743210]⟩)) (.node (.leaf ⟨[15,88,196,273,296,546,648,772],0xa4908275762415393468763528991768280593631021054,[0x3206948753102,0x3216895743201,0x2f29768453201,0x3228695473210,0x2f28957643120,0x28e8975643120,0x3237854963210,0x3246594873210]⟩) (.leaf ⟨[15,50,88,168,324,400,608,644,776],0xa09486726475154793826931675810562798213300124,[0x3c59675483201,0x3c56957843201,0x3c17698543201,0x3ef7698543210]⟩))) (.node (.node (.leaf ⟨[15,50,324,392,532,584,672,770],0xa7948271633564047588396926761855062971330211024,[0x1b19857462310,0x2469874563120,0x1be9865472310,0x2229857642310,0x22c9865743210,0x1fc9876543210,0x2689687542130,0x2699687453210]⟩) (.leaf ⟨[15,82,164,352,392,545,584,642,772],0xa4908571643524a769936872516157806375320112034,[0x42b9785642301,0x3679865743201,0x3d28597643102,0x36e8765943210]⟩)) (.node (.leaf ⟨[15,97,148,328,416,546,580,648,784],0xa495817264356478b3629267817653702385153020014,[0x39d9758463120,0x3959687543120,0x3709764853210]⟩) (.leaf ⟨[15,98,146,276,296,448,536,580,672,769],0xa693807468514767385526991762013785312210504,[0x45b8954763102,0x45b9857461302]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,196,296,532,546,584,896],0xa0978473698514643829536a9216216570106538272135004,[0x739765843210,0x859678542310,0x969687542310,0xaf9876543210,0x7a9658743210,0xb49685743210,0xbc9867543201,0xcf9578461320,0xde9586471320,0xde9854762130,0xdf9867542130,0xe09785463210,0xe19548763210,0xe29584763210,0xe39857463210]⟩) (.leaf ⟨[15,52,88,194,296,388,545,580,648,770],0xa495837764254814078930281356092532531100264,[0x47d9786542310,0x4729854762301,0x47c8967543210]⟩)) (.leaf ⟨[15,200,292,321,386,530,608,644,776],0xa0948571635424b9819376625a7196806197132523004,[0x3af8967542310,0x37a9876543210,0x3d27895643201,0x3699768542310,0x3db9865743210,0x3958795642310]⟩)) (.node (.leaf ⟨[15,152,296,324,545,584,644,770],0xa0978476163652424695793829331a70850298151230104,[0x2eb9758643201,0x2969856743201,0x3089687543201,0x2f58976543201,0x28f9865743120,0x2fe9867453210,0x2cd9857643120,0x2f19785643120,0x30b9876543210,0x2f89856742310,0x3119648753201,0x3129587643201]⟩) (.leaf ⟨[15,49,152,194,292,328,552,580,896],0xa29186746854754069039253317598705983316200124,[0x3878976543210,0x3849786453120]⟩))) (.node (.node (.leaf ⟨[15,196,273,296,532,546,584,896],0xa0928874671549642377358926831568050692331250104,[0x1a39857643102,0x2399874653102,0x2229658471230,0x2429685471230,0x23a9857642130,0x2439785463201,0x2449548763210,0x2459584763210]⟩) (.leaf ⟨[15,152,196,328,416,529,552,578,772],0xa59081743645824673936218715860809357320121054,[0x40a8759643201,0x4149865743210,0x38d8976453120,0x4189865742310,0x3d68659743210]⟩)) (.node (.leaf ⟨[15,100,168,336,388,545,578,656,776],0xa19482736475654293788276017683605827205331104,[0x3817698542103,0x3789456872130,0x37d8965742130]⟩) (.leaf ⟨[15,49,196,274,328,416,552,578,641,772],0xa490857361542469893677261613780653120215034,[0x4597986543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,168,328,388,536,704,800],0xa795847168502469739332196501276598605328714300214,[0x1829785643201,0x1829876543201,0xf48795643201,0xf48976543201,0x1949876543201,0x1829785643210,0x1829876543210,0xf48795643210,0xf48976543210,0x1949876543210,0x1999785643210,0x1999876543210,0x19c9876543210,0x19d7659843210]⟩) (.leaf ⟨[15,146,164,200,276,296,322,536,546,580,896],0xa197867264573481b392815021836745300261024,[0x4848794653210,0x4847985463210,0x4849876543210,0x4887659843210]⟩)) (.leaf ⟨[15,200,274,324,416,532,608,642,776],0xa09481786752489163875260913230192765254331004,[0x3bb9876541320,0x3828967453210,0x3829876453120,0x3ed9865743210]⟩)) (.node (.leaf ⟨[15,56,145,328,386,608,648,772],0xa2938475611546643a98302378591732870658315002274,[0x2fb7965843102,0x3398769453120,0x1e99865473120,0x34c9758463210,0x30e7695843210,0x2dc7698543210]⟩) (.leaf ⟨[15,82,152,162,292,328,529,552,580,896],0xa094817869754247663326091625062733521010534,[0x4559658743201,0x4598597463012]⟩))) (.node (.node (.leaf ⟨[15,196,296,400,530,548,648,832],0xa4958372675846452b31892638195761052683732101004,[0x1cf9874653210,0x2139786452310,0x2619876542301,0x1f08795643201,0x2819876542310,0x2718795643210,0x2879876453210,0x2889857643210]⟩) (.leaf ⟨[15,104,152,274,388,546,580,641,776],0xa09283786414579146587362a95167906217153203204,[0x41e9684753012,0x4039687453201,0x4319865743102,0x4379867543102,0x4359687543120,0x4169754862310]⟩)) (.node (.leaf ⟨[15,200,276,321,416,560,580,642,776],0xa79085746158246163279286316578805193123032504,[0x3818975463102,0x37d9867452310,0x3939758643120]⟩) (.leaf ⟨[15,50,200,280,324,416,552,592,644,770],0xa493817566540469382077158205683710321215034,[0x4659875463210,0x4658957643210]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,97,392,536,546,644,832],0xa493887064254974653893571257605196826057292301014,[0x809785463102,0x959856473102,0x969658472130,0x979785463120,0x989865473120,0x999687542130,0x9a9654872310,0x9b9658472310,0x9c9875463210,0x9d9865742310,0x9e9584763210,0x9f9854763120,0xa09587463210]⟩) (.leaf ⟨[15,81,98,152,292,448,532,545,642,776],0xa693857164458046793568207217870560325211034,[0x4558965472130]⟩)) (.leaf ⟨[15,104,148,292,448,545,578,648,784],0xa49580716354249893677265817965603571013221304,[0x3cf8759463102,0x3cd9746852130,0x39f8695742130]⟩)) (.node (.leaf ⟨[15,276,328,416,529,546,580,648],0xa8978437264457046821367920351683960259821031054,[0x2ed9758643102,0x2ff9687453102,0x2f09857462310,0x2bc9784561230,0x2d39687543120,0x2fa9854763210,0x3039748652310,0x3049687453201]⟩) (.leaf ⟨[15,88,168,193,274,388,548,578,776],0xa09185749644562346277362098169205738231301054,[0x43f8697543210,0x3f79657483021,0x3f76975843201,0x3df9685473120,0x3df6958743210]⟩))) (.node (.node (.leaf ⟨[15,145,296,448,546,584,644,784],0xa4918570635842487936572651961537080573630122014,[0x1dd9857643012,0x2139758462130,0x20e9864752310,0x1ff9768452301,0x2049857643210,0x2189748653120]⟩) (.leaf ⟨[15,82,196,328,416,529,546,648,772],0xa49081786325454768736092133165602857520131024,[0x40d8679543210,0x4109685742310,0x4109865743210]⟩)) (.node (.leaf ⟨[15,82,162,328,388,532,577,648,800],0xa59684726595414287b31532768167705326321010034,[0x35a9865742301,0x35b9785461302,0x35c9856472103,0x35d9758642310,0x35e9854763210]⟩) (.leaf ⟨[15,164,194,296,336,385,530,608,648,772],0xa291897764534518357621801785078625136302204,[0x45b7965842301]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,200,280,324,552,644,770],0xa49986752677542804513683520931a598102689370311204,[0x1629876543210,0x1568967453210,0x1659876453210,0x1169876453210,0x1658967543210,0x1569876543210,0x1168967543210,0x1159768543201,0x1157986453201,0x1719876543210,0x1767958463120,0x1859876453210,0x1858967543210,0x1769785643120,0x1869876543210,0x1877849563210,0x1878794653210,0xe69758463210,0xe67985643210]⟩) (.leaf ⟨[15,100,145,200,280,290,388,532,552,642,832],0xa29584716356748983b2917660895730151202304,[0x4849758463210]⟩)) (.leaf ⟨[15,97,208,292,392,532,552,642,832],0xa492867967530458b3078257317596507683302110214,[0x3c38946572301,0x3dc9654871320,0x3bd9865472130]⟩)) (.node (.leaf ⟨[15,100,168,280,385,584,642,772],0xa79483716949546243857538259b1532660573110220104,[0x32e6974853102,0x3467968453201,0x2bb9875463102,0x2f19865743102,0x3469675843120,0x3309678543210,0x2ea8965743120,0x2958967543120,0x2f87894563201,0x1bc9764853210,0x1a67698453210]⟩) (.leaf ⟨[15,98,164,273,328,386,560,577,648,772],0xa697847268854045393675279317810373052216104,[0x4519748561302,0x4529678453102]⟩))) (.node (.node (.leaf ⟨[15,194,292,392,530,552,644,832],0xa0968475635211436972380927881797019538223651004,[0x1b49875643210,0x1fd9786543120,0x1c79786543120,0x23a9875643210,0x24e9876543210,0x1ca9785643210,0x2769867542310,0x2739678453120,0x2779658742310,0x2788795643210]⟩) (.leaf ⟨[15,52,200,352,400,545,578,644,776],0xa49685716054740893258275310876205173132623014,[0x3788769543102,0x3938695742130]⟩)) (.node (.leaf ⟨[15,146,290,328,388,532,608,648,769],0xa19485726475804681632782099167301569203531024,[0x3729864750312,0x35b9867453201,0x37a9875642103,0x3629876543102,0x3a69864753210]⟩) (.leaf ⟨[15,168,196,280,289,322,530,548,584,896],0xa6958971605424357837218b1263056714230326014,[0x4588967453021,0x46b8795463210,0x46d8659743210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,292,392,529,584,644,770],0xa4938072675156246459839372821751839070a6982301104,[0xfa9876543201,0x1119785642301,0x1089786453102,0x10e8967543201,0x1059874651320,0x1239876453120,0x1249785462130,0x11c9876543210,0x1259875641320,0x1269786543120,0x1279867452310,0xfc9874653210,0x1289857642310,0x1299784652310,0x12a9786453210,0xa58967453210,0x12b9786543210]⟩) (.leaf ⟨[15,49,82,152,292,328,386,552,580,641],0xa496850756815342473938261316770921322105064,[0x46b9865473210,0x46b4578963210]⟩)) (.leaf ⟨[15,164,200,296,324,536,545,578,896],0xa6908174625854983773927a817632302576351016204,[0x3c89768543201,0x3b38695743201,0x3df8975643201,0x3c89675843210,0x3df8796543210,0x3b38967543210,0x3e47659843210]⟩)) (.node (.leaf ⟨[15,196,328,386,546,577,648,772],0,[0x2c79876543210,0x2e19687542310,0x2e19867543210,0x3189687542310,0x3189867543210,0x2e79768542130,0x2cd9786542310,0x2cd9876543210,0x1e28679543210,0x1c08796542310,0x1c08976543210]⟩) (.leaf ⟨[15,84,152,193,292,328,552,644,770],0xa59483752688564046177312918703603728201031254,[0x4455487693201,0x40f5967482301,0x40f9576483201,0x4458754963210,0x40f6759842310,0x40f7695843210]⟩))) (.node (.node (.leaf ⟨[15,162,324,392,529,584,644,800],0xa0948571646597469832380921531657280362723511004,[0x24e9857642301,0x2309786543201,0x1a59876543210,0x23a8976542310,0x25b9865742310,0x2439865743210,0x2629758642310,0x2638796543210]⟩) (.leaf ⟨[15,49,274,324,392,546,584,644,769],0xa49780716435427846595360628721859063532010314,[0x4259876542103,0x4269876542130,0x4278967453210,0x4279876543210]⟩)) (.node (.leaf ⟨[15,162,273,328,388,532,608,648,770],0xa89584776925404637136892836129306a58321510204,[0x37a9786543120,0x3949867452130,0x38d9864753210,0x3959786453210]⟩) (.leaf ⟨[15,98,200,273,296,388,536,548,642,832],0xa0948672685434a5753b27991587053863216021104,[0x45a9685743210,0x4669758643210,0x4679685743210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,193,328,416,552,578,644,784],0xa6918374605724659935872538151786080563730212014,[0x1a79865743102,0x1cf9856743120,0x1d49786452130,0x1b69865743210,0x1cc9768452310,0x1c59758643210,0x1d79786543210,0x1d89658743120]⟩) (.leaf ⟨[15,112,145,168,280,322,388,548,584,642,769],0xa5978472681540478332786182905723101052634,[]⟩)) (.leaf ⟨[15,162,200,296,324,536,548,578,896],0xa49182756354649587b3926a815370569381321002104,[0x38b9675843120,0x38b9768543210,0x3bf9685743120,0x3bf9867543210,0x39e9658743210,0x3f19876543120,0x3f19785643210,0x3f39658743210]⟩)) (.node (.leaf ⟨[15,56,200,274,292,578,644,776],0xa0948275769654131468593528981973052618713203024,[0x3289857463120,0x3228964573210,0x2ef9856473120,0x3229857643210,0x3289875643210,0x2ef9865743210,0x2ef8947563120,0x2ef8974653210,0x3538695743120,0x3538659473210]⟩) (.leaf ⟨[15,98,152,289,328,388,552,580,642,784],0xa394807765b54248353628781569076350216321104,[0x45d9847563201,0x4579786543201,0x4509845762310]⟩))) (.node (.node (.leaf ⟨[15,164,296,448,532,584,641,770],0xa2948578635641408377369926101952660578231052104,[0x29e9685743201,0x2909678452103,0x1a18976452103,0x2ac9578642103,0x2a99865743210,0x2919768452130,0x21b8796451230,0x2a09857643120,0x2258796453201,0x2b09658743210]⟩) (.leaf ⟨[15,98,200,336,388,529,548,642,776],0xa49180736725646497739582509158507698021332104,[0x4338796543210,0x35f8975642310,0x43d9867543210,0x3dc8795642310]⟩)) (.node (.leaf ⟨[15,98,148,296,448,529,584,672,772],0xa59480716856475293603276716528206587042331104,[0x37e8975643210]⟩) (.leaf ⟨[15,81,152,290,328,388,552,580,642,769],0xa594837168756424659b39238815360523201120074,[0x4737895643012,0x4758975643210,0x45a8796543210]⟩)))))))

private def rowsTree : BTree Row :=
  (.node (.node (.node (.node subTree_0 subTree_8) (.node subTree_4 subTree_12)) (.node (.node subTree_2 subTree_10) (.node subTree_6 subTree_14))) (.node (.node (.node subTree_1 subTree_9) (.node subTree_5 subTree_13)) (.node (.node subTree_3 subTree_11) (.node subTree_7 subTree_15))))

set_option maxHeartbeats 256000000 in
private def all_rows_checked_wrap : PLift (∀ idx < rowsCount, checkIdx [3] 4 rowsCount rowsTree idx = true) := PLift.up (by
  have c0 : checkRange [3] 4 1165 rowsTree 0 16 = true := by decide +kernel
  have c1 : checkRange [3] 4 1165 rowsTree 16 16 = true := by decide +kernel
  have c2 : checkRange [3] 4 1165 rowsTree 32 16 = true := by decide +kernel
  have c3 : checkRange [3] 4 1165 rowsTree 48 16 = true := by decide +kernel
  have c4 : checkRange [3] 4 1165 rowsTree 64 16 = true := by decide +kernel
  have c5 : checkRange [3] 4 1165 rowsTree 80 16 = true := by decide +kernel
  have c6 : checkRange [3] 4 1165 rowsTree 96 16 = true := by decide +kernel
  have c7 : checkRange [3] 4 1165 rowsTree 112 16 = true := by decide +kernel
  have c8 : checkRange [3] 4 1165 rowsTree 128 16 = true := by decide +kernel
  have c9 : checkRange [3] 4 1165 rowsTree 144 16 = true := by decide +kernel
  have c10 : checkRange [3] 4 1165 rowsTree 160 16 = true := by decide +kernel
  have c11 : checkRange [3] 4 1165 rowsTree 176 16 = true := by decide +kernel
  have c12 : checkRange [3] 4 1165 rowsTree 192 16 = true := by decide +kernel
  have c13 : checkRange [3] 4 1165 rowsTree 208 16 = true := by decide +kernel
  have c14 : checkRange [3] 4 1165 rowsTree 224 16 = true := by decide +kernel
  have c15 : checkRange [3] 4 1165 rowsTree 240 16 = true := by decide +kernel
  have c16 : checkRange [3] 4 1165 rowsTree 256 16 = true := by decide +kernel
  have c17 : checkRange [3] 4 1165 rowsTree 272 16 = true := by decide +kernel
  have c18 : checkRange [3] 4 1165 rowsTree 288 16 = true := by decide +kernel
  have c19 : checkRange [3] 4 1165 rowsTree 304 16 = true := by decide +kernel
  have c20 : checkRange [3] 4 1165 rowsTree 320 16 = true := by decide +kernel
  have c21 : checkRange [3] 4 1165 rowsTree 336 16 = true := by decide +kernel
  have c22 : checkRange [3] 4 1165 rowsTree 352 16 = true := by decide +kernel
  have c23 : checkRange [3] 4 1165 rowsTree 368 16 = true := by decide +kernel
  have c24 : checkRange [3] 4 1165 rowsTree 384 16 = true := by decide +kernel
  have c25 : checkRange [3] 4 1165 rowsTree 400 16 = true := by decide +kernel
  have c26 : checkRange [3] 4 1165 rowsTree 416 16 = true := by decide +kernel
  have c27 : checkRange [3] 4 1165 rowsTree 432 16 = true := by decide +kernel
  have c28 : checkRange [3] 4 1165 rowsTree 448 16 = true := by decide +kernel
  have c29 : checkRange [3] 4 1165 rowsTree 464 16 = true := by decide +kernel
  have c30 : checkRange [3] 4 1165 rowsTree 480 16 = true := by decide +kernel
  have c31 : checkRange [3] 4 1165 rowsTree 496 16 = true := by decide +kernel
  have c32 : checkRange [3] 4 1165 rowsTree 512 16 = true := by decide +kernel
  have c33 : checkRange [3] 4 1165 rowsTree 528 16 = true := by decide +kernel
  have c34 : checkRange [3] 4 1165 rowsTree 544 16 = true := by decide +kernel
  have c35 : checkRange [3] 4 1165 rowsTree 560 16 = true := by decide +kernel
  have c36 : checkRange [3] 4 1165 rowsTree 576 16 = true := by decide +kernel
  have c37 : checkRange [3] 4 1165 rowsTree 592 16 = true := by decide +kernel
  have c38 : checkRange [3] 4 1165 rowsTree 608 16 = true := by decide +kernel
  have c39 : checkRange [3] 4 1165 rowsTree 624 16 = true := by decide +kernel
  have c40 : checkRange [3] 4 1165 rowsTree 640 16 = true := by decide +kernel
  have c41 : checkRange [3] 4 1165 rowsTree 656 16 = true := by decide +kernel
  have c42 : checkRange [3] 4 1165 rowsTree 672 16 = true := by decide +kernel
  have c43 : checkRange [3] 4 1165 rowsTree 688 16 = true := by decide +kernel
  have c44 : checkRange [3] 4 1165 rowsTree 704 16 = true := by decide +kernel
  have c45 : checkRange [3] 4 1165 rowsTree 720 16 = true := by decide +kernel
  have c46 : checkRange [3] 4 1165 rowsTree 736 16 = true := by decide +kernel
  have c47 : checkRange [3] 4 1165 rowsTree 752 16 = true := by decide +kernel
  have c48 : checkRange [3] 4 1165 rowsTree 768 16 = true := by decide +kernel
  have c49 : checkRange [3] 4 1165 rowsTree 784 16 = true := by decide +kernel
  have c50 : checkRange [3] 4 1165 rowsTree 800 16 = true := by decide +kernel
  have c51 : checkRange [3] 4 1165 rowsTree 816 16 = true := by decide +kernel
  have c52 : checkRange [3] 4 1165 rowsTree 832 16 = true := by decide +kernel
  have c53 : checkRange [3] 4 1165 rowsTree 848 16 = true := by decide +kernel
  have c54 : checkRange [3] 4 1165 rowsTree 864 16 = true := by decide +kernel
  have c55 : checkRange [3] 4 1165 rowsTree 880 16 = true := by decide +kernel
  have c56 : checkRange [3] 4 1165 rowsTree 896 16 = true := by decide +kernel
  have c57 : checkRange [3] 4 1165 rowsTree 912 16 = true := by decide +kernel
  have c58 : checkRange [3] 4 1165 rowsTree 928 16 = true := by decide +kernel
  have c59 : checkRange [3] 4 1165 rowsTree 944 16 = true := by decide +kernel
  have c60 : checkRange [3] 4 1165 rowsTree 960 16 = true := by decide +kernel
  have c61 : checkRange [3] 4 1165 rowsTree 976 16 = true := by decide +kernel
  have c62 : checkRange [3] 4 1165 rowsTree 992 16 = true := by decide +kernel
  have c63 : checkRange [3] 4 1165 rowsTree 1008 16 = true := by decide +kernel
  have c64 : checkRange [3] 4 1165 rowsTree 1024 16 = true := by decide +kernel
  have c65 : checkRange [3] 4 1165 rowsTree 1040 16 = true := by decide +kernel
  have c66 : checkRange [3] 4 1165 rowsTree 1056 16 = true := by decide +kernel
  have c67 : checkRange [3] 4 1165 rowsTree 1072 16 = true := by decide +kernel
  have c68 : checkRange [3] 4 1165 rowsTree 1088 16 = true := by decide +kernel
  have c69 : checkRange [3] 4 1165 rowsTree 1104 16 = true := by decide +kernel
  have c70 : checkRange [3] 4 1165 rowsTree 1120 16 = true := by decide +kernel
  have c71 : checkRange [3] 4 1165 rowsTree 1136 16 = true := by decide +kernel
  have c72 : checkRange [3] 4 1165 rowsTree 1152 13 = true := by decide +kernel
  have m0_0 := checkRange_add rfl rfl c0 c1
  have m0_1 := checkRange_add rfl rfl c2 c3
  have m0_2 := checkRange_add rfl rfl c4 c5
  have m0_3 := checkRange_add rfl rfl c6 c7
  have m0_4 := checkRange_add rfl rfl c8 c9
  have m0_5 := checkRange_add rfl rfl c10 c11
  have m0_6 := checkRange_add rfl rfl c12 c13
  have m0_7 := checkRange_add rfl rfl c14 c15
  have m0_8 := checkRange_add rfl rfl c16 c17
  have m0_9 := checkRange_add rfl rfl c18 c19
  have m0_10 := checkRange_add rfl rfl c20 c21
  have m0_11 := checkRange_add rfl rfl c22 c23
  have m0_12 := checkRange_add rfl rfl c24 c25
  have m0_13 := checkRange_add rfl rfl c26 c27
  have m0_14 := checkRange_add rfl rfl c28 c29
  have m0_15 := checkRange_add rfl rfl c30 c31
  have m0_16 := checkRange_add rfl rfl c32 c33
  have m0_17 := checkRange_add rfl rfl c34 c35
  have m0_18 := checkRange_add rfl rfl c36 c37
  have m0_19 := checkRange_add rfl rfl c38 c39
  have m0_20 := checkRange_add rfl rfl c40 c41
  have m0_21 := checkRange_add rfl rfl c42 c43
  have m0_22 := checkRange_add rfl rfl c44 c45
  have m0_23 := checkRange_add rfl rfl c46 c47
  have m0_24 := checkRange_add rfl rfl c48 c49
  have m0_25 := checkRange_add rfl rfl c50 c51
  have m0_26 := checkRange_add rfl rfl c52 c53
  have m0_27 := checkRange_add rfl rfl c54 c55
  have m0_28 := checkRange_add rfl rfl c56 c57
  have m0_29 := checkRange_add rfl rfl c58 c59
  have m0_30 := checkRange_add rfl rfl c60 c61
  have m0_31 := checkRange_add rfl rfl c62 c63
  have m0_32 := checkRange_add rfl rfl c64 c65
  have m0_33 := checkRange_add rfl rfl c66 c67
  have m0_34 := checkRange_add rfl rfl c68 c69
  have m0_35 := checkRange_add rfl rfl c70 c71
  have m1_0 := checkRange_add rfl rfl m0_0 m0_1
  have m1_1 := checkRange_add rfl rfl m0_2 m0_3
  have m1_2 := checkRange_add rfl rfl m0_4 m0_5
  have m1_3 := checkRange_add rfl rfl m0_6 m0_7
  have m1_4 := checkRange_add rfl rfl m0_8 m0_9
  have m1_5 := checkRange_add rfl rfl m0_10 m0_11
  have m1_6 := checkRange_add rfl rfl m0_12 m0_13
  have m1_7 := checkRange_add rfl rfl m0_14 m0_15
  have m1_8 := checkRange_add rfl rfl m0_16 m0_17
  have m1_9 := checkRange_add rfl rfl m0_18 m0_19
  have m1_10 := checkRange_add rfl rfl m0_20 m0_21
  have m1_11 := checkRange_add rfl rfl m0_22 m0_23
  have m1_12 := checkRange_add rfl rfl m0_24 m0_25
  have m1_13 := checkRange_add rfl rfl m0_26 m0_27
  have m1_14 := checkRange_add rfl rfl m0_28 m0_29
  have m1_15 := checkRange_add rfl rfl m0_30 m0_31
  have m1_16 := checkRange_add rfl rfl m0_32 m0_33
  have m1_17 := checkRange_add rfl rfl m0_34 m0_35
  have m2_0 := checkRange_add rfl rfl m1_0 m1_1
  have m2_1 := checkRange_add rfl rfl m1_2 m1_3
  have m2_2 := checkRange_add rfl rfl m1_4 m1_5
  have m2_3 := checkRange_add rfl rfl m1_6 m1_7
  have m2_4 := checkRange_add rfl rfl m1_8 m1_9
  have m2_5 := checkRange_add rfl rfl m1_10 m1_11
  have m2_6 := checkRange_add rfl rfl m1_12 m1_13
  have m2_7 := checkRange_add rfl rfl m1_14 m1_15
  have m2_8 := checkRange_add rfl rfl m1_16 m1_17
  have m3_0 := checkRange_add rfl rfl m2_0 m2_1
  have m3_1 := checkRange_add rfl rfl m2_2 m2_3
  have m3_2 := checkRange_add rfl rfl m2_4 m2_5
  have m3_3 := checkRange_add rfl rfl m2_6 m2_7
  have m3_4 := checkRange_add rfl rfl m2_8 c72
  have m4_0 := checkRange_add rfl rfl m3_0 m3_1
  have m4_1 := checkRange_add rfl rfl m3_2 m3_3
  have m5_0 := checkRange_add rfl rfl m4_0 m4_1
  have m6_0 := checkRange_add rfl rfl m5_0 m3_4
  intro idx hidx
  exact checkRange_mem m6_0 (Nat.zero_le _) hidx)

private theorem all_rows_checked : ∀ idx < rowsCount, checkIdx [3] 4 rowsCount rowsTree idx = true :=
  all_rows_checked_wrap.down

private theorem init_row_0 : (rowsTree.get? 0).map Row.blocks = some [15, 56, 200, 776] := by decide
private theorem init_row_1 : (rowsTree.get? 1).map Row.blocks = some [15, 530, 548, 584, 896] := by decide
private theorem init_row_2 : (rowsTree.get? 2).map Row.blocks = some [15, 545, 578, 644, 776] := by decide

private theorem erase_disj {L : Finset (Finset (Fin 12))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {A B : Finset (Fin 12)} (hA : A ∈ L) (hB : B ∈ L) (hne : A ≠ B) {v : Fin 12}
    (hvA : v ∈ A) (hvB : v ∈ B) {x : Fin 12} (hxA : x ∈ A) (hxv : x ≠ v) : x ∉ B := by
  intro hxB
  have hsub : ({v, x} : Finset (Fin 12)) ⊆ A ∩ B := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hvA, hvB⟩
    · exact Finset.mem_inter.mpr ⟨hxA, hxB⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hxv.symm] at hcard
  have := hlin A hA B hB hne
  omega

private theorem block_eq_insert_pair {T : Finset (Fin 12)} {v : Fin 12}
    (hT3 : T.card = 3) (hv : v ∈ T) :
    ∃ x y : Fin 12, x ≠ y ∧ x ≠ v ∧ y ≠ v ∧ T = {v, x, y} := by
  have h2 : (T.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hT3]
  obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp h2
  have hx : x ∈ T.erase v := heq ▸ by simp
  have hy : y ∈ T.erase v := heq ▸ by simp
  refine ⟨x, y, hxy, (Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hy).1, ?_⟩
  rw [← Finset.insert_erase hv, heq]

private theorem solve : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro L hsize hlin hcov hle5 hLcard hm4 hw10 hm5_0 hm4_1 hdeg4
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  obtain ⟨B, hB4⟩ := Finset.card_eq_one.mp hm4_1
  have hBmem : B ∈ L.filter (fun b => b.card = 4) := hB4 ▸ Finset.mem_singleton_self B
  have hBL : B ∈ L := (Finset.mem_filter.mp hBmem).1
  have hBcard : B.card = 4 := (Finset.mem_filter.mp hBmem).2
  have hBL3 : B ∈ L3 := Finset.mem_filter.mpr ⟨hBL, by omega⟩
  have hother3 : ∀ A ∈ L3, A ≠ B → A.card = 3 := by
    intro A hAL3 hne
    have hAL := (Finset.mem_filter.mp hAL3).1
    have hA3 := (Finset.mem_filter.mp hAL3).2
    have hA5 := hle5 A hAL
    have hne5 : A.card ≠ 5 := by
      intro h5
      have hpos : 0 < (L.filter fun x => x.card = 5).card :=
        Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAL, h5⟩⟩
      omega
    have hne4 : A.card ≠ 4 := by
      intro h4
      have hmem : A ∈ L.filter (fun x => x.card = 4) := Finset.mem_filter.mpr ⟨hAL, h4⟩
      rw [hB4, Finset.mem_singleton] at hmem
      exact hne hmem
    omega
  have hdeg_all : ∀ u : Fin 12, ((L.filter fun b => 3 ≤ b.card).filter fun U => u ∈ U).card ≤ 4 := by
    intro u
    have heq : (L.filter fun b => 3 ≤ b.card).filter (fun U => u ∈ U) = L.filter fun b => 3 ≤ b.card ∧ u ∈ b := by
      ext b; simp [and_assoc]
    rw [heq]
    exact deg3_le_4 L hlin hw10 u
  obtain ⟨v, hv_deg⟩ := hdeg4
  let Sv := L.filter fun b => 3 ≤ b.card ∧ v ∈ b
  have hSv_card : Sv.card = 4 := hv_deg
  have hSv_L3 : ∀ T ∈ Sv, T ∈ L3 := fun T hT =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2.1⟩
  have hSv_v : ∀ T ∈ Sv, v ∈ T := fun T hT => (Finset.mem_filter.mp hT).2.2
  have hfinish : ∀ (e : Fin 12 ≃ Fin 12)
      (he_dom : ∀ x ∈ W, (e x).val < 10)
      (initIdx : Nat) (hinit_lt : initIdx < rowsCount)
      (seedBlocks : List Nat) (hinit_get : (rowsTree.get? initIdx).map Row.blocks = some seedBlocks)
      (hseed_sub : stateOf12 seedBlocks ⊆ (L.image (Finset.map e.toEmbedding)).filter fun b => 3 ≤ b.card)
      (hB_in_seed : B.map e.toEmbedding ∈ stateOf12 seedBlocks),
      ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro e he_dom initIdx hinit_lt seedBlocks hinit_get hseed_sub hB_in_seed
    refine close_of_seed all_rows_checked L hsize hlin hcov hle5 hLcard hm4 hw10 e he_dom
      hinit_lt hinit_get hseed_sub ?_ ?_ (Or.inr hdeg_all)
    · intro X hX U hU
      obtain ⟨hXJ, hXnot⟩ := Finset.mem_sdiff.mp hX
      obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
      obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
      have hAB : A ≠ B := fun h => hXnot (h ▸ hB_in_seed)
      have hA3 : A.card = 3 := hother3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩) hAB
      have hU3 : 3 ≤ U.card := (Finset.mem_filter.mp (hseed_sub hU)).2
      rw [Finset.card_map, hA3]; exact hU3
    · intro X hX
      obtain ⟨hXJ, hXnot⟩ := Finset.mem_sdiff.mp hX
      obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
      obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
      have hAB : A ≠ B := fun h => hXnot (h ▸ hB_in_seed)
      have hA3 : A.card = 3 := hother3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩) hAB
      rw [Finset.card_map, hA3]; simp
  by_cases hvB : v ∈ B
  · -- Case 1: v ∈ B -> Seed 0: [15, 56, 200, 776]
    have hBSv : B ∈ Sv := Finset.mem_filter.mpr ⟨hBL, by omega, hvB⟩
    have her_card : (Sv.erase B).card = 3 := by rw [Finset.card_erase_of_mem hBSv, hSv_card]
    obtain ⟨T1, T2, T3, h12, h13, h23, hSv_eq⟩ := Finset.card_eq_three.mp her_card
    have hT1_er : T1 ∈ Sv.erase B := hSv_eq ▸ by simp
    have hT2_er : T2 ∈ Sv.erase B := hSv_eq ▸ by simp
    have hT3_er : T3 ∈ Sv.erase B := hSv_eq ▸ by simp
    have hT1B : T1 ≠ B := (Finset.mem_erase.mp hT1_er).1
    have hT2B : T2 ≠ B := (Finset.mem_erase.mp hT2_er).1
    have hT3B : T3 ≠ B := (Finset.mem_erase.mp hT3_er).1
    have hT1Sv : T1 ∈ Sv := (Finset.mem_erase.mp hT1_er).2
    have hT2Sv : T2 ∈ Sv := (Finset.mem_erase.mp hT2_er).2
    have hT3Sv : T3 ∈ Sv := (Finset.mem_erase.mp hT3_er).2
    have hT1L : T1 ∈ L := (Finset.mem_filter.mp hT1Sv).1
    have hT2L : T2 ∈ L := (Finset.mem_filter.mp hT2Sv).1
    have hT3L : T3 ∈ L := (Finset.mem_filter.mp hT3Sv).1
    have hT1c : T1.card = 3 := hother3 T1 (hSv_L3 T1 hT1Sv) hT1B
    have hT2c : T2.card = 3 := hother3 T2 (hSv_L3 T2 hT2Sv) hT2B
    have hT3c : T3.card = 3 := hother3 T3 (hSv_L3 T3 hT3Sv) hT3B
    have hBv_card : (B.erase v).card = 3 := by rw [Finset.card_erase_of_mem hvB, hBcard]
    obtain ⟨b0, b1, b2, hb01, hb02, hb12, hBer⟩ := Finset.card_eq_three.mp hBv_card
    have hb0_er : b0 ∈ B.erase v := hBer ▸ by simp
    have hb1_er : b1 ∈ B.erase v := hBer ▸ by simp
    have hb2_er : b2 ∈ B.erase v := hBer ▸ by simp
    have hb0B : b0 ∈ B := (Finset.mem_erase.mp hb0_er).2
    have hb1B : b1 ∈ B := (Finset.mem_erase.mp hb1_er).2
    have hb2B : b2 ∈ B := (Finset.mem_erase.mp hb2_er).2
    have hb0v : b0 ≠ v := (Finset.mem_erase.mp hb0_er).1
    have hb1v : b1 ≠ v := (Finset.mem_erase.mp hb1_er).1
    have hb2v : b2 ≠ v := (Finset.mem_erase.mp hb2_er).1
    have hBeq : B = {b0, b1, b2, v} := by
      ext x; rw [← Finset.insert_erase hvB, hBer]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨x1, y1, hxy1, hx1v, hy1v, hT1eq⟩ := block_eq_insert_pair hT1c (hSv_v T1 hT1Sv)
    obtain ⟨x2, y2, hxy2, hx2v, hy2v, hT2eq⟩ := block_eq_insert_pair hT2c (hSv_v T2 hT2Sv)
    obtain ⟨x3, y3, hxy3, hx3v, hy3v, hT3eq⟩ := block_eq_insert_pair hT3c (hSv_v T3 hT3Sv)
    have hx1T1 : x1 ∈ T1 := hT1eq ▸ by simp
    have hy1T1 : y1 ∈ T1 := hT1eq ▸ by simp
    have hx2T2 : x2 ∈ T2 := hT2eq ▸ by simp
    have hy2T2 : y2 ∈ T2 := hT2eq ▸ by simp
    have hx3T3 : x3 ∈ T3 := hT3eq ▸ by simp
    have hy3T3 : y3 ∈ T3 := hT3eq ▸ by simp
    have hdisj_of : ∀ {P Q : Finset (Fin 12)} (hPL : P ∈ L) (hQL : Q ∈ L) (hne : P ≠ Q)
        (hvP : v ∈ P) (hvQ : v ∈ Q) {p q : Fin 12} (hpP : p ∈ P) (hqQ : q ∈ Q) (hpv : p ≠ v), p ≠ q :=
      fun {_P _Q} hPL hQL hne hvP hvQ {_p _q} hpP hqQ hpv heq =>
        erase_disj hlin hPL hQL hne hvP hvQ hpP hpv (heq ▸ hqQ)
    let xs : List (Fin 12) := [b0, b1, b2, v, x1, y1, x2, y2, x3, y3]
    have hnd : xs.Nodup := by
      simp only [xs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨hb01, hb02, hb0v,
        hdisj_of hBL hT1L hT1B.symm hvB (hSv_v T1 hT1Sv) hb0B hx1T1 hb0v,
        hdisj_of hBL hT1L hT1B.symm hvB (hSv_v T1 hT1Sv) hb0B hy1T1 hb0v,
        hdisj_of hBL hT2L hT2B.symm hvB (hSv_v T2 hT2Sv) hb0B hx2T2 hb0v,
        hdisj_of hBL hT2L hT2B.symm hvB (hSv_v T2 hT2Sv) hb0B hy2T2 hb0v,
        hdisj_of hBL hT3L hT3B.symm hvB (hSv_v T3 hT3Sv) hb0B hx3T3 hb0v,
        hdisj_of hBL hT3L hT3B.symm hvB (hSv_v T3 hT3Sv) hb0B hy3T3 hb0v⟩,
       ⟨hb12, hb1v,
        hdisj_of hBL hT1L hT1B.symm hvB (hSv_v T1 hT1Sv) hb1B hx1T1 hb1v,
        hdisj_of hBL hT1L hT1B.symm hvB (hSv_v T1 hT1Sv) hb1B hy1T1 hb1v,
        hdisj_of hBL hT2L hT2B.symm hvB (hSv_v T2 hT2Sv) hb1B hx2T2 hb1v,
        hdisj_of hBL hT2L hT2B.symm hvB (hSv_v T2 hT2Sv) hb1B hy2T2 hb1v,
        hdisj_of hBL hT3L hT3B.symm hvB (hSv_v T3 hT3Sv) hb1B hx3T3 hb1v,
        hdisj_of hBL hT3L hT3B.symm hvB (hSv_v T3 hT3Sv) hb1B hy3T3 hb1v⟩,
       ⟨hb2v,
        hdisj_of hBL hT1L hT1B.symm hvB (hSv_v T1 hT1Sv) hb2B hx1T1 hb2v,
        hdisj_of hBL hT1L hT1B.symm hvB (hSv_v T1 hT1Sv) hb2B hy1T1 hb2v,
        hdisj_of hBL hT2L hT2B.symm hvB (hSv_v T2 hT2Sv) hb2B hx2T2 hb2v,
        hdisj_of hBL hT2L hT2B.symm hvB (hSv_v T2 hT2Sv) hb2B hy2T2 hb2v,
        hdisj_of hBL hT3L hT3B.symm hvB (hSv_v T3 hT3Sv) hb2B hx3T3 hb2v,
        hdisj_of hBL hT3L hT3B.symm hvB (hSv_v T3 hT3Sv) hb2B hy3T3 hb2v⟩,
       ⟨hx1v.symm, hy1v.symm, hx2v.symm, hy2v.symm, hx3v.symm, hy3v.symm⟩,
       ⟨hxy1,
        hdisj_of hT1L hT2L h12 (hSv_v T1 hT1Sv) (hSv_v T2 hT2Sv) hx1T1 hx2T2 hx1v,
        hdisj_of hT1L hT2L h12 (hSv_v T1 hT1Sv) (hSv_v T2 hT2Sv) hx1T1 hy2T2 hx1v,
        hdisj_of hT1L hT3L h13 (hSv_v T1 hT1Sv) (hSv_v T3 hT3Sv) hx1T1 hx3T3 hx1v,
        hdisj_of hT1L hT3L h13 (hSv_v T1 hT1Sv) (hSv_v T3 hT3Sv) hx1T1 hy3T3 hx1v⟩,
       ⟨hdisj_of hT1L hT2L h12 (hSv_v T1 hT1Sv) (hSv_v T2 hT2Sv) hy1T1 hx2T2 hy1v,
        hdisj_of hT1L hT2L h12 (hSv_v T1 hT1Sv) (hSv_v T2 hT2Sv) hy1T1 hy2T2 hy1v,
        hdisj_of hT1L hT3L h13 (hSv_v T1 hT1Sv) (hSv_v T3 hT3Sv) hy1T1 hx3T3 hy1v,
        hdisj_of hT1L hT3L h13 (hSv_v T1 hT1Sv) (hSv_v T3 hT3Sv) hy1T1 hy3T3 hy1v⟩,
       ⟨hxy2,
        hdisj_of hT2L hT3L h23 (hSv_v T2 hT2Sv) (hSv_v T3 hT3Sv) hx2T2 hx3T3 hx2v,
        hdisj_of hT2L hT3L h23 (hSv_v T2 hT2Sv) (hSv_v T3 hT3Sv) hx2T2 hy3T3 hx2v⟩,
       ⟨hdisj_of hT2L hT3L h23 (hSv_v T2 hT2Sv) (hSv_v T3 hT3Sv) hy2T2 hx3T3 hy2v,
        hdisj_of hT2L hT3L h23 (hSv_v T2 hT2Sv) (hSv_v T3 hT3Sv) hy2T2 hy3T3 hy2v⟩,
       hxy3⟩
    have hxsW : ∀ x ∈ xs, x ∈ W := by
      intro x hx
      simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_biUnion.mpr ⟨B, hBL3, hb0B⟩
      · exact Finset.mem_biUnion.mpr ⟨B, hBL3, hb1B⟩
      · exact Finset.mem_biUnion.mpr ⟨B, hBL3, hb2B⟩
      · exact Finset.mem_biUnion.mpr ⟨B, hBL3, hvB⟩
      · exact Finset.mem_biUnion.mpr ⟨T1, hSv_L3 T1 hT1Sv, hx1T1⟩
      · exact Finset.mem_biUnion.mpr ⟨T1, hSv_L3 T1 hT1Sv, hy1T1⟩
      · exact Finset.mem_biUnion.mpr ⟨T2, hSv_L3 T2 hT2Sv, hx2T2⟩
      · exact Finset.mem_biUnion.mpr ⟨T2, hSv_L3 T2 hT2Sv, hy2T2⟩
      · exact Finset.mem_biUnion.mpr ⟨T3, hSv_L3 T3 hT3Sv, hx3T3⟩
      · exact Finset.mem_biUnion.mpr ⟨T3, hSv_L3 T3 hT3Sv, hy3T3⟩
    obtain ⟨e, he_dom, he_idx⟩ := exists_equiv_of_list W hw10 xs hnd hxsW
    have hBmap : B.map e.toEmbedding = decode12 15 := by
      rw [hBeq]
      exact map_quad_eq_decode12 e b0 b1 b2 v 0 1 2 3 15
        (he_idx 0 (by simp [xs])) (he_idx 1 (by simp [xs]))
        (he_idx 2 (by simp [xs])) (he_idx 3 (by simp [xs])) (by decide)
    have hT1map : T1.map e.toEmbedding = decode12 56 := by
      rw [hT1eq]
      exact map_triple_eq_decode12 e v x1 y1 3 4 5 56
        (he_idx 3 (by simp [xs])) (he_idx 4 (by simp [xs])) (he_idx 5 (by simp [xs])) (by decide) (by decide)
    have hT2map : T2.map e.toEmbedding = decode12 200 := by
      rw [hT2eq]
      exact map_triple_eq_decode12 e v x2 y2 3 6 7 200
        (he_idx 3 (by simp [xs])) (he_idx 6 (by simp [xs])) (he_idx 7 (by simp [xs])) (by decide) (by decide)
    have hT3map : T3.map e.toEmbedding = decode12 776 := by
      rw [hT3eq]
      exact map_triple_eq_decode12 e v x3 y3 3 8 9 776
        (he_idx 3 (by simp [xs])) (he_idx 8 (by simp [xs])) (he_idx 9 (by simp [xs])) (by decide) (by decide)
    refine hfinish e he_dom 0 (by decide : 0 < rowsCount) [15, 56, 200, 776] init_row_0 ?_ ?_
    · intro X hX
      simp only [stateOf12, Finset.mem_image, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with ⟨m, rfl | rfl | rfl | rfl, rfl⟩
      · rw [← hBmap]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hBL, by rw [Finset.card_map, hBcard]; omega⟩
      · rw [← hT1map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT1L, by rw [Finset.card_map, hT1c]⟩
      · rw [← hT2map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT2L, by rw [Finset.card_map, hT2c]⟩
      · rw [← hT3map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT3L, by rw [Finset.card_map, hT3c]⟩
    · rw [hBmap]; exact Finset.mem_image.mpr ⟨15, by simp, rfl⟩
  · -- Case 2: v ∉ B -> Sv has four 3-blocks T1, T2, T3, T4
    obtain ⟨T1, T2, T3, T4, h12, h13, h14, h23, h24, h34, hSv_eq⟩ := card_eq_four hSv_card
    have hTi_mem : ∀ T ∈ ({T1, T2, T3, T4} : Finset (Finset (Fin 12))), T ∈ Sv := fun T hT => hSv_eq ▸ hT
    have hTi_neB : ∀ T ∈ Sv, T ≠ B := fun T hT heq => hvB (heq ▸ hSv_v T hT)
    have hTi_c3 : ∀ T ∈ Sv, T.card = 3 := fun T hT => hother3 T (hSv_L3 T hT) (hTi_neB T hT)
    have hT1Sv : T1 ∈ Sv := hTi_mem T1 (by simp)
    have hT2Sv : T2 ∈ Sv := hTi_mem T2 (by simp)
    have hT3Sv : T3 ∈ Sv := hTi_mem T3 (by simp)
    have hT4Sv : T4 ∈ Sv := hTi_mem T4 (by simp)
    have hBT_le1 : ∀ T ∈ Sv, (B ∩ T).card ≤ 1 := fun T hT =>
      hlin B hBL T (Finset.mem_filter.mp hT).1 (hTi_neB T hT).symm
    -- Union of Sv has size 9: {v} plus four disjoint pairs
    let U := Sv.biUnion id
    have hU_sub : U ⊆ W := by
      intro x hx
      obtain ⟨T, hTSv, hxT⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨T, hSv_L3 T hTSv, hxT⟩
    have hvU : v ∈ U := Finset.mem_biUnion.mpr ⟨T1, hT1Sv, hSv_v T1 hT1Sv⟩
    have hU_er : U.erase v = Sv.biUnion fun T => T.erase v := by
      ext x; simp only [U, Finset.mem_erase, Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨hxv, T, hTSv, hxT⟩; exact ⟨T, hTSv, hxv, hxT⟩
      · rintro ⟨T, hTSv, hxv, hxT⟩; exact ⟨hxv, T, hTSv, hxT⟩
    have hdisj_Sv : ∀ P ∈ Sv, ∀ Q ∈ Sv, P ≠ Q → Disjoint (P.erase v) (Q.erase v) := by
      intro P hP Q hQ hne
      rw [Finset.disjoint_left]; intro z hzP hzQ
      exact erase_disj hlin (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hQ).1 hne
        (hSv_v P hP) (hSv_v Q hQ) (Finset.mem_erase.mp hzP).2 (Finset.mem_erase.mp hzP).1
        (Finset.mem_erase.mp hzQ).2
    have hU_card : U.card = 9 := by
      have her : (U.erase v).card = 8 := by
        rw [hU_er, Finset.card_biUnion hdisj_Sv]
        have hsum : ∑ T ∈ Sv, (T.erase v).card = ∑ _ ∈ Sv, 2 := by
          apply Finset.sum_congr rfl; intro T hT
          rw [Finset.card_erase_of_mem (hSv_v T hT), hTi_c3 T hT]
        rw [hsum, Finset.sum_const, smul_eq_mul, hSv_card]
      have := Finset.card_erase_of_mem hvU
      omega
    have hW_sdiff_U : (W \ U).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub, hw10, hU_card]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hW_sdiff_U
    have hw_mem : w ∈ W \ U := hw_eq ▸ Finset.mem_singleton_self w
    have hwW : w ∈ W := (Finset.mem_sdiff.mp hw_mem).1
    have hwU : w ∉ U := (Finset.mem_sdiff.mp hw_mem).2
    have hWU_eq : W = insert w U := by
      ext x; by_cases hxU : x ∈ U
      · simp [hxU, hU_sub hxU]
      · simp only [Finset.mem_insert, hxU, or_false]
        constructor
        · intro hxW
          have : x ∈ W \ U := Finset.mem_sdiff.mpr ⟨hxW, hxU⟩
          rw [hw_eq, Finset.mem_singleton] at this; exact this
        · rintro rfl; exact hwW
    have hB_sub_W : B ⊆ W := fun x hx => Finset.mem_biUnion.mpr ⟨B, hBL3, hx⟩
    have hB_inter_U : B ∩ U = Sv.biUnion fun T => B ∩ T := by
      ext x; simp only [U, Finset.mem_inter, Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨hxB, T, hTSv, hxT⟩; exact ⟨T, hTSv, hxB, hxT⟩
      · rintro ⟨T, hTSv, hxB, hxT⟩; exact ⟨hxB, T, hTSv, hxT⟩
    have hdisj_BT : ∀ P ∈ Sv, ∀ Q ∈ Sv, P ≠ Q → Disjoint (B ∩ P) (B ∩ Q) := by
      intro P hP Q hQ hne
      rw [Finset.disjoint_left]; intro z hzP hzQ
      have hzv : z ≠ v := fun h => hvB (h ▸ (Finset.mem_inter.mp hzP).1)
      exact erase_disj hlin (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hQ).1 hne
        (hSv_v P hP) (hSv_v Q hQ) (Finset.mem_inter.mp hzP).2 hzv (Finset.mem_inter.mp hzQ).2
    have hBU_card_sum : (B ∩ U).card = ∑ T ∈ Sv, (B ∩ T).card := by
      rw [hB_inter_U, Finset.card_biUnion hdisj_BT]
    let M := Sv.filter fun T => (B ∩ T).Nonempty
    have hM_card : M.card = (B ∩ U).card := by
      rw [hBU_card_sum]
      calc M.card = ∑ _ ∈ M, 1 := by simp
        _ = ∑ T ∈ Sv, if (B ∩ T).Nonempty then 1 else 0 := by rw [Finset.sum_filter]
        _ = ∑ T ∈ Sv, (B ∩ T).card := by
          apply Finset.sum_congr rfl; intro T hT
          split_ifs with hne
          · have h1 := hBT_le1 T hT
            have h0 := Finset.card_pos.mpr hne
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    have hB_split : ∀ x ∈ B, x = w ∨ x ∈ U := by
      intro x hx
      have hxW := hB_sub_W hx
      rw [hWU_eq, Finset.mem_insert] at hxW
      exact hxW
    -- Helper to split a 3-block T ∈ Sv meeting B into its unique point in B and its other point != v
    have hsplit_hit : ∀ T ∈ Sv, (B ∩ T).Nonempty →
        ∃ a b : Fin 12, a ∈ B ∧ a ≠ v ∧ b ≠ v ∧ a ≠ b ∧ b ∉ B ∧ T = {a, b, v} := by
      intro T hT hne
      have h1 : (B ∩ T).card = 1 := by
        have := hBT_le1 T hT; have := Finset.card_pos.mpr hne; omega
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
      have haBT : a ∈ B ∩ T := ha_eq ▸ Finset.mem_singleton_self a
      have haB : a ∈ B := (Finset.mem_inter.mp haBT).1
      have haT : a ∈ T := (Finset.mem_inter.mp haBT).2
      have hav : a ≠ v := fun h => hvB (h ▸ haB)
      have hvT : v ∈ T := hSv_v T hT
      have hrem : ((T.erase v).erase a).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hav, haT⟩),
          Finset.card_erase_of_mem hvT, hTi_c3 T hT]
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hrem
      have hb_mem : b ∈ (T.erase v).erase a := hb_eq ▸ Finset.mem_singleton_self b
      have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
      have hbv : b ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).1
      have hbT : b ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).2
      have hbB : b ∉ B := by
        intro hbB
        have : b ∈ B ∩ T := Finset.mem_inter.mpr ⟨hbB, hbT⟩
        rw [ha_eq, Finset.mem_singleton] at this
        exact hba this
      refine ⟨a, b, haB, hav, hbv, hba.symm, hbB, ?_⟩
      ext x
      have hTeq : T = insert v (insert a ((T.erase v).erase a)) := by
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hav, haT⟩), Finset.insert_erase hvT]
      rw [hTeq, hb_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hdisj_Sv_elem : ∀ {P Q : Finset (Fin 12)} (hP : P ∈ Sv) (hQ : Q ∈ Sv) (hne : P ≠ Q)
        {p q : Fin 12} (hp : p ∈ P) (hq : q ∈ Q) (hpv : p ≠ v), p ≠ q :=
      fun {P Q} hP hQ hne {_p _q} hp hq hpv heq =>
        erase_disj hlin (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hQ).1 hne
          (hSv_v P hP) (hSv_v Q hQ) hp hpv (heq ▸ hq)
    have hne_w_of_Sv : ∀ {P : Finset (Fin 12)} (hP : P ∈ Sv) {p : Fin 12} (hp : p ∈ P), w ≠ p :=
      fun {P} hP {_p} hp heq => hwU (Finset.mem_biUnion.mpr ⟨P, hP, heq ▸ hp⟩)
    by_cases hwB : w ∈ B
    · -- Subcase 2a: w ∈ B -> Seed 1: [15, 530, 548, 584, 896]
      have hBU_eq : B ∩ U = B.erase w := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hxB, hxU⟩; exact ⟨fun h => hwU (h ▸ hxU), hxB⟩
        · rintro ⟨hxw, hxB⟩
          rcases hB_split x hxB with rfl | hxU
          · exact (hxw rfl).elim
          · exact ⟨hxB, hxU⟩
      have hM3 : M.card = 3 := by rw [hM_card, hBU_eq, Finset.card_erase_of_mem hwB, hBcard]
      have hM_sub : M ⊆ Sv := Finset.filter_subset _ _
      have hSv_sdiff_M : (Sv \ M).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hM_sub, hSv_card, hM3]
      obtain ⟨S1, S2, S3, hs12, hs13, hs23, hM_eq⟩ := Finset.card_eq_three.mp hM3
      obtain ⟨S4, hS4_eq⟩ := Finset.card_eq_one.mp hSv_sdiff_M
      have hS1M : S1 ∈ M := hM_eq ▸ by simp
      have hS2M : S2 ∈ M := hM_eq ▸ by simp
      have hS3M : S3 ∈ M := hM_eq ▸ by simp
      have hS4_sd : S4 ∈ Sv \ M := hS4_eq ▸ Finset.mem_singleton_self S4
      have hS1Sv : S1 ∈ Sv := hM_sub hS1M
      have hS2Sv : S2 ∈ Sv := hM_sub hS2M
      have hS3Sv : S3 ∈ Sv := hM_sub hS3M
      have hS4Sv : S4 ∈ Sv := (Finset.mem_sdiff.mp hS4_sd).1
      have hS4notM : S4 ∉ M := (Finset.mem_sdiff.mp hS4_sd).2
      have hs14 : S1 ≠ S4 := fun h => hS4notM (h ▸ hS1M)
      have hs24 : S2 ≠ S4 := fun h => hS4notM (h ▸ hS2M)
      have hs34 : S3 ≠ S4 := fun h => hS4notM (h ▸ hS3M)
      obtain ⟨a1, b1, ha1B, ha1v, hb1v, hab1, _, hS1eq⟩ := hsplit_hit S1 hS1Sv (Finset.mem_filter.mp hS1M).2
      obtain ⟨a2, b2, ha2B, ha2v, hb2v, hab2, _, hS2eq⟩ := hsplit_hit S2 hS2Sv (Finset.mem_filter.mp hS2M).2
      obtain ⟨a3, b3, ha3B, ha3v, hb3v, hab3, _, hS3eq⟩ := hsplit_hit S3 hS3Sv (Finset.mem_filter.mp hS3M).2
      obtain ⟨c1, c2, hc12, hc1v, hc2v, hS4eq⟩ := block_eq_insert_pair (hTi_c3 S4 hS4Sv) (hSv_v S4 hS4Sv)
      have ha1S1 : a1 ∈ S1 := hS1eq ▸ by simp
      have hb1S1 : b1 ∈ S1 := hS1eq ▸ by simp
      have ha2S2 : a2 ∈ S2 := hS2eq ▸ by simp
      have hb2S2 : b2 ∈ S2 := hS2eq ▸ by simp
      have ha3S3 : a3 ∈ S3 := hS3eq ▸ by simp
      have hb3S3 : b3 ∈ S3 := hS3eq ▸ by simp
      have hc1S4 : c1 ∈ S4 := hS4eq ▸ by simp
      have hc2S4 : c2 ∈ S4 := hS4eq ▸ by simp
      have hwa1 : w ≠ a1 := hne_w_of_Sv hS1Sv ha1S1
      have hwa2 : w ≠ a2 := hne_w_of_Sv hS2Sv ha2S2
      have hwa3 : w ≠ a3 := hne_w_of_Sv hS3Sv ha3S3
      have ha12 : a1 ≠ a2 := hdisj_Sv_elem hS1Sv hS2Sv hs12 ha1S1 ha2S2 ha1v
      have ha13 : a1 ≠ a3 := hdisj_Sv_elem hS1Sv hS3Sv hs13 ha1S1 ha3S3 ha1v
      have ha23 : a2 ≠ a3 := hdisj_Sv_elem hS2Sv hS3Sv hs23 ha2S2 ha3S3 ha2v
      have hBeq : B = {w, a1, a2, a3} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        · rw [hBcard, Finset.card_insert_of_notMem (by simp [hwa1, hwa2, hwa3]),
            Finset.card_insert_of_notMem (by simp [ha12, ha13]),
            Finset.card_insert_of_notMem (by simp [ha23]), Finset.card_singleton]
      let xs : List (Fin 12) := [w, a1, a2, a3, b1, b2, b3, c1, c2, v]
      have hnd : xs.Nodup := by
        simp only [xs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hwa1, hwa2, hwa3,
          hne_w_of_Sv hS1Sv hb1S1, hne_w_of_Sv hS2Sv hb2S2, hne_w_of_Sv hS3Sv hb3S3,
          hne_w_of_Sv hS4Sv hc1S4, hne_w_of_Sv hS4Sv hc2S4, hne_w_of_Sv hS1Sv (hSv_v S1 hS1Sv)⟩,
         ⟨ha12, ha13, hab1,
          hdisj_Sv_elem hS1Sv hS2Sv hs12 ha1S1 hb2S2 ha1v,
          hdisj_Sv_elem hS1Sv hS3Sv hs13 ha1S1 hb3S3 ha1v,
          hdisj_Sv_elem hS1Sv hS4Sv hs14 ha1S1 hc1S4 ha1v,
          hdisj_Sv_elem hS1Sv hS4Sv hs14 ha1S1 hc2S4 ha1v, ha1v⟩,
         ⟨ha23,
          hdisj_Sv_elem hS2Sv hS1Sv hs12.symm ha2S2 hb1S1 ha2v, hab2,
          hdisj_Sv_elem hS2Sv hS3Sv hs23 ha2S2 hb3S3 ha2v,
          hdisj_Sv_elem hS2Sv hS4Sv hs24 ha2S2 hc1S4 ha2v,
          hdisj_Sv_elem hS2Sv hS4Sv hs24 ha2S2 hc2S4 ha2v, ha2v⟩,
         ⟨hdisj_Sv_elem hS3Sv hS1Sv hs13.symm ha3S3 hb1S1 ha3v,
          hdisj_Sv_elem hS3Sv hS2Sv hs23.symm ha3S3 hb2S2 ha3v, hab3,
          hdisj_Sv_elem hS3Sv hS4Sv hs34 ha3S3 hc1S4 ha3v,
          hdisj_Sv_elem hS3Sv hS4Sv hs34 ha3S3 hc2S4 ha3v, ha3v⟩,
         ⟨hdisj_Sv_elem hS1Sv hS2Sv hs12 hb1S1 hb2S2 hb1v,
          hdisj_Sv_elem hS1Sv hS3Sv hs13 hb1S1 hb3S3 hb1v,
          hdisj_Sv_elem hS1Sv hS4Sv hs14 hb1S1 hc1S4 hb1v,
          hdisj_Sv_elem hS1Sv hS4Sv hs14 hb1S1 hc2S4 hb1v, hb1v⟩,
         ⟨hdisj_Sv_elem hS2Sv hS3Sv hs23 hb2S2 hb3S3 hb2v,
          hdisj_Sv_elem hS2Sv hS4Sv hs24 hb2S2 hc1S4 hb2v,
          hdisj_Sv_elem hS2Sv hS4Sv hs24 hb2S2 hc2S4 hb2v, hb2v⟩,
         ⟨hdisj_Sv_elem hS3Sv hS4Sv hs34 hb3S3 hc1S4 hb3v,
          hdisj_Sv_elem hS3Sv hS4Sv hs34 hb3S3 hc2S4 hb3v, hb3v⟩,
         ⟨hc12, hc1v⟩, hc2v⟩
      have hxsW : ∀ x ∈ xs, x ∈ W := by
        intro x hx
        simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hwW
        · exact Finset.mem_biUnion.mpr ⟨S1, hSv_L3 S1 hS1Sv, ha1S1⟩
        · exact Finset.mem_biUnion.mpr ⟨S2, hSv_L3 S2 hS2Sv, ha2S2⟩
        · exact Finset.mem_biUnion.mpr ⟨S3, hSv_L3 S3 hS3Sv, ha3S3⟩
        · exact Finset.mem_biUnion.mpr ⟨S1, hSv_L3 S1 hS1Sv, hb1S1⟩
        · exact Finset.mem_biUnion.mpr ⟨S2, hSv_L3 S2 hS2Sv, hb2S2⟩
        · exact Finset.mem_biUnion.mpr ⟨S3, hSv_L3 S3 hS3Sv, hb3S3⟩
        · exact Finset.mem_biUnion.mpr ⟨S4, hSv_L3 S4 hS4Sv, hc1S4⟩
        · exact Finset.mem_biUnion.mpr ⟨S4, hSv_L3 S4 hS4Sv, hc2S4⟩
        · exact Finset.mem_biUnion.mpr ⟨S1, hSv_L3 S1 hS1Sv, hSv_v S1 hS1Sv⟩
      obtain ⟨e, he_dom, he_idx⟩ := exists_equiv_of_list W hw10 xs hnd hxsW
      have hBmap : B.map e.toEmbedding = decode12 15 := by
        rw [hBeq]
        exact map_quad_eq_decode12 e w a1 a2 a3 0 1 2 3 15
          (he_idx 0 (by simp [xs])) (he_idx 1 (by simp [xs]))
          (he_idx 2 (by simp [xs])) (he_idx 3 (by simp [xs])) (by decide)
      have hS1map : S1.map e.toEmbedding = decode12 530 := by
        rw [hS1eq]
        exact map_triple_eq_decode12 e a1 b1 v 1 4 9 530
          (he_idx 1 (by simp [xs])) (he_idx 4 (by simp [xs])) (he_idx 9 (by simp [xs])) (by decide) (by decide)
      have hS2map : S2.map e.toEmbedding = decode12 548 := by
        rw [hS2eq]
        exact map_triple_eq_decode12 e a2 b2 v 2 5 9 548
          (he_idx 2 (by simp [xs])) (he_idx 5 (by simp [xs])) (he_idx 9 (by simp [xs])) (by decide) (by decide)
      have hS3map : S3.map e.toEmbedding = decode12 584 := by
        rw [hS3eq]
        exact map_triple_eq_decode12 e a3 b3 v 3 6 9 584
          (he_idx 3 (by simp [xs])) (he_idx 6 (by simp [xs])) (he_idx 9 (by simp [xs])) (by decide) (by decide)
      have hS4map : S4.map e.toEmbedding = decode12 896 := by
        rw [hS4eq]
        exact map_triple_eq_decode12 e v c1 c2 9 7 8 896
          (he_idx 9 (by simp [xs])) (he_idx 7 (by simp [xs])) (he_idx 8 (by simp [xs])) (by decide) (by decide)
      refine hfinish e he_dom 1 (by decide : 1 < rowsCount) [15, 530, 548, 584, 896] init_row_1 ?_ ?_
      · intro X hX
        simp only [stateOf12, Finset.mem_image, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with ⟨m, rfl | rfl | rfl | rfl | rfl, rfl⟩
        · rw [← hBmap]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hBL, by rw [Finset.card_map, hBcard]; omega⟩
        · rw [← hS1map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hS1Sv).1, by rw [Finset.card_map, hTi_c3 S1 hS1Sv]⟩
        · rw [← hS2map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hS2Sv).1, by rw [Finset.card_map, hTi_c3 S2 hS2Sv]⟩
        · rw [← hS3map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hS3Sv).1, by rw [Finset.card_map, hTi_c3 S3 hS3Sv]⟩
        · rw [← hS4map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hS4Sv).1, by rw [Finset.card_map, hTi_c3 S4 hS4Sv]⟩
      · rw [hBmap]; exact Finset.mem_image.mpr ⟨15, by simp, rfl⟩
    · -- Subcase 2b: w ∉ B -> Seed 2: [15, 545, 578, 644, 776]
      have hBU_eq : B ∩ U = B := by
        apply Finset.inter_eq_left.mpr
        intro x hxB
        rcases hB_split x hxB with rfl | hxU
        · exact (hwB hxB).elim
        · exact hxU
      have hM4 : M.card = 4 := by rw [hM_card, hBU_eq, hBcard]
      have hM_eq_Sv : M = Sv := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hT1hit : (B ∩ T1).Nonempty := (Finset.mem_filter.mp (by rw [hM_eq_Sv]; exact hT1Sv : T1 ∈ M)).2
      have hT2hit : (B ∩ T2).Nonempty := (Finset.mem_filter.mp (by rw [hM_eq_Sv]; exact hT2Sv : T2 ∈ M)).2
      have hT3hit : (B ∩ T3).Nonempty := (Finset.mem_filter.mp (by rw [hM_eq_Sv]; exact hT3Sv : T3 ∈ M)).2
      have hT4hit : (B ∩ T4).Nonempty := (Finset.mem_filter.mp (by rw [hM_eq_Sv]; exact hT4Sv : T4 ∈ M)).2
      obtain ⟨a1, b1, ha1B, ha1v, hb1v, hab1, _, hT1eq⟩ := hsplit_hit T1 hT1Sv hT1hit
      obtain ⟨a2, b2, ha2B, ha2v, hb2v, hab2, _, hT2eq⟩ := hsplit_hit T2 hT2Sv hT2hit
      obtain ⟨a3, b3, ha3B, ha3v, hb3v, hab3, _, hT3eq⟩ := hsplit_hit T3 hT3Sv hT3hit
      obtain ⟨a4, b4, ha4B, ha4v, hb4v, hab4, _, hT4eq⟩ := hsplit_hit T4 hT4Sv hT4hit
      have ha1T1 : a1 ∈ T1 := hT1eq ▸ by simp
      have hb1T1 : b1 ∈ T1 := hT1eq ▸ by simp
      have ha2T2 : a2 ∈ T2 := hT2eq ▸ by simp
      have hb2T2 : b2 ∈ T2 := hT2eq ▸ by simp
      have ha3T3 : a3 ∈ T3 := hT3eq ▸ by simp
      have hb3T3 : b3 ∈ T3 := hT3eq ▸ by simp
      have ha4T4 : a4 ∈ T4 := hT4eq ▸ by simp
      have hb4T4 : b4 ∈ T4 := hT4eq ▸ by simp
      have ha12 : a1 ≠ a2 := hdisj_Sv_elem hT1Sv hT2Sv h12 ha1T1 ha2T2 ha1v
      have ha13 : a1 ≠ a3 := hdisj_Sv_elem hT1Sv hT3Sv h13 ha1T1 ha3T3 ha1v
      have ha14 : a1 ≠ a4 := hdisj_Sv_elem hT1Sv hT4Sv h14 ha1T1 ha4T4 ha1v
      have ha23 : a2 ≠ a3 := hdisj_Sv_elem hT2Sv hT3Sv h23 ha2T2 ha3T3 ha2v
      have ha24 : a2 ≠ a4 := hdisj_Sv_elem hT2Sv hT4Sv h24 ha2T2 ha4T4 ha2v
      have ha34 : a3 ≠ a4 := hdisj_Sv_elem hT3Sv hT4Sv h34 ha3T3 ha4T4 ha3v
      have hBeq : B = {a1, a2, a3, a4} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        · rw [hBcard, Finset.card_insert_of_notMem (by simp [ha12, ha13, ha14]),
            Finset.card_insert_of_notMem (by simp [ha23, ha24]),
            Finset.card_insert_of_notMem (by simp [ha34]), Finset.card_singleton]
      let xs : List (Fin 12) := [a1, a2, a3, a4, w, b1, b2, b3, b4, v]
      have hnd : xs.Nodup := by
        simp only [xs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨ha12, ha13, ha14, (hne_w_of_Sv hT1Sv ha1T1).symm, hab1,
          hdisj_Sv_elem hT1Sv hT2Sv h12 ha1T1 hb2T2 ha1v,
          hdisj_Sv_elem hT1Sv hT3Sv h13 ha1T1 hb3T3 ha1v,
          hdisj_Sv_elem hT1Sv hT4Sv h14 ha1T1 hb4T4 ha1v, ha1v⟩,
         ⟨ha23, ha24, (hne_w_of_Sv hT2Sv ha2T2).symm,
          hdisj_Sv_elem hT2Sv hT1Sv h12.symm ha2T2 hb1T1 ha2v, hab2,
          hdisj_Sv_elem hT2Sv hT3Sv h23 ha2T2 hb3T3 ha2v,
          hdisj_Sv_elem hT2Sv hT4Sv h24 ha2T2 hb4T4 ha2v, ha2v⟩,
         ⟨ha34, (hne_w_of_Sv hT3Sv ha3T3).symm,
          hdisj_Sv_elem hT3Sv hT1Sv h13.symm ha3T3 hb1T1 ha3v,
          hdisj_Sv_elem hT3Sv hT2Sv h23.symm ha3T3 hb2T2 ha3v, hab3,
          hdisj_Sv_elem hT3Sv hT4Sv h34 ha3T3 hb4T4 ha3v, ha3v⟩,
         ⟨(hne_w_of_Sv hT4Sv ha4T4).symm,
          hdisj_Sv_elem hT4Sv hT1Sv h14.symm ha4T4 hb1T1 ha4v,
          hdisj_Sv_elem hT4Sv hT2Sv h24.symm ha4T4 hb2T2 ha4v,
          hdisj_Sv_elem hT4Sv hT3Sv h34.symm ha4T4 hb3T3 ha4v, hab4, ha4v⟩,
         ⟨hne_w_of_Sv hT1Sv hb1T1, hne_w_of_Sv hT2Sv hb2T2, hne_w_of_Sv hT3Sv hb3T3,
          hne_w_of_Sv hT4Sv hb4T4, hne_w_of_Sv hT1Sv (hSv_v T1 hT1Sv)⟩,
         ⟨hdisj_Sv_elem hT1Sv hT2Sv h12 hb1T1 hb2T2 hb1v,
          hdisj_Sv_elem hT1Sv hT3Sv h13 hb1T1 hb3T3 hb1v,
          hdisj_Sv_elem hT1Sv hT4Sv h14 hb1T1 hb4T4 hb1v, hb1v⟩,
         ⟨hdisj_Sv_elem hT2Sv hT3Sv h23 hb2T2 hb3T3 hb2v,
          hdisj_Sv_elem hT2Sv hT4Sv h24 hb2T2 hb4T4 hb2v, hb2v⟩,
         ⟨hdisj_Sv_elem hT3Sv hT4Sv h34 hb3T3 hb4T4 hb3v, hb3v⟩, hb4v⟩
      have hxsW : ∀ x ∈ xs, x ∈ W := by
        intro x hx
        simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_biUnion.mpr ⟨T1, hSv_L3 T1 hT1Sv, ha1T1⟩
        · exact Finset.mem_biUnion.mpr ⟨T2, hSv_L3 T2 hT2Sv, ha2T2⟩
        · exact Finset.mem_biUnion.mpr ⟨T3, hSv_L3 T3 hT3Sv, ha3T3⟩
        · exact Finset.mem_biUnion.mpr ⟨T4, hSv_L3 T4 hT4Sv, ha4T4⟩
        · exact hwW
        · exact Finset.mem_biUnion.mpr ⟨T1, hSv_L3 T1 hT1Sv, hb1T1⟩
        · exact Finset.mem_biUnion.mpr ⟨T2, hSv_L3 T2 hT2Sv, hb2T2⟩
        · exact Finset.mem_biUnion.mpr ⟨T3, hSv_L3 T3 hT3Sv, hb3T3⟩
        · exact Finset.mem_biUnion.mpr ⟨T4, hSv_L3 T4 hT4Sv, hb4T4⟩
        · exact Finset.mem_biUnion.mpr ⟨T1, hSv_L3 T1 hT1Sv, hSv_v T1 hT1Sv⟩
      obtain ⟨e, he_dom, he_idx⟩ := exists_equiv_of_list W hw10 xs hnd hxsW
      have hBmap : B.map e.toEmbedding = decode12 15 := by
        rw [hBeq]
        exact map_quad_eq_decode12 e a1 a2 a3 a4 0 1 2 3 15
          (he_idx 0 (by simp [xs])) (he_idx 1 (by simp [xs]))
          (he_idx 2 (by simp [xs])) (he_idx 3 (by simp [xs])) (by decide)
      have hT1map : T1.map e.toEmbedding = decode12 545 := by
        rw [hT1eq]
        exact map_triple_eq_decode12 e a1 b1 v 0 5 9 545
          (he_idx 0 (by simp [xs])) (he_idx 5 (by simp [xs])) (he_idx 9 (by simp [xs])) (by decide) (by decide)
      have hT2map : T2.map e.toEmbedding = decode12 578 := by
        rw [hT2eq]
        exact map_triple_eq_decode12 e a2 b2 v 1 6 9 578
          (he_idx 1 (by simp [xs])) (he_idx 6 (by simp [xs])) (he_idx 9 (by simp [xs])) (by decide) (by decide)
      have hT3map : T3.map e.toEmbedding = decode12 644 := by
        rw [hT3eq]
        exact map_triple_eq_decode12 e a3 b3 v 2 7 9 644
          (he_idx 2 (by simp [xs])) (he_idx 7 (by simp [xs])) (he_idx 9 (by simp [xs])) (by decide) (by decide)
      have hT4map : T4.map e.toEmbedding = decode12 776 := by
        rw [hT4eq]
        exact map_triple_eq_decode12 e a4 b4 v 3 8 9 776
          (he_idx 3 (by simp [xs])) (he_idx 8 (by simp [xs])) (he_idx 9 (by simp [xs])) (by decide) (by decide)
      refine hfinish e he_dom 2 (by decide : 2 < rowsCount) [15, 545, 578, 644, 776] init_row_2 ?_ ?_
      · intro X hX
        simp only [stateOf12, Finset.mem_image, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with ⟨m, rfl | rfl | rfl | rfl | rfl, rfl⟩
        · rw [← hBmap]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hBL, by rw [Finset.card_map, hBcard]; omega⟩
        · rw [← hT1map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hT1Sv).1, by rw [Finset.card_map, hTi_c3 T1 hT1Sv]⟩
        · rw [← hT2map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hT2Sv).1, by rw [Finset.card_map, hTi_c3 T2 hT2Sv]⟩
        · rw [← hT3map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hT3Sv).1, by rw [Finset.card_map, hTi_c3 T3 hT3Sv]⟩
        · rw [← hT4map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hT4Sv).1, by rw [Finset.card_map, hTi_c3 T4 hT4Sv]⟩
      · rw [hBmap]; exact Finset.mem_image.mpr ⟨15, by simp, rfl⟩

end E19Leaf_H3_H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := E19Leaf_H3_H2.solve
