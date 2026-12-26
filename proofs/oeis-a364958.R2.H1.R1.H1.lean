import OMAReductions.R_oeis_a364958_R2_H1_R1

-- Credit: @kumagi. Prefix check adapted from the local argument of
-- @jh005479-sudo in ParallelA364958.sycamore_facts (reduction R2).
-- The table was regenerated from the greedy rule for Sycamore's D(3).

namespace CoreWindow364958

open OMA.S_oeis_a364958

def verified_step (L : List ℕ) (z : ℕ) : Bool :=
  let n:=L.length+1
  let r:=n-3^Nat.log 3 n
  let y:=L.getD (r-1) 0
  let p:=z/y
  if r=0 then decide (z=n) else
    decide (p.Prime ∧ p≠3 ∧ z=p*y ∧ L.contains z = false) &&
      (List.range p).all (fun q => decide (q.Prime → q≠3 → L.contains (q*y) = true))

theorem verified_step_sound (L : List ℕ) (z : ℕ) (h : verified_step L z=true) : step L=z := by
  let n:=L.length+1
  let r:=n-3^Nat.log 3 n
  let y:=L.getD (r-1) 0
  let p:=z/y
  change (if r=0 then decide (z=n) else decide (p.Prime ∧ p≠3 ∧ z=p*y ∧ L.contains z = false) && (List.range p).all (fun q => decide (q.Prime → q≠3 → L.contains (q*y) = true))) = true at h
  by_cases stop : r=0
  · have e : z=n := by simpa only [if_pos stop,decide_eq_true_eq] using h
    change (if r=0 then n else _) = z
    rw [if_pos stop,e]
  · have hh : (p.Prime ∧ p≠3 ∧ z=p*y ∧ z∉L) ∧ ∀ q < p,q.Prime → q≠3 → q*y∈L := by
      simpa [stop, List.all_eq_true, imp_iff_not_or] using h
    change (if r=0 then n else _) = z
    rw [if_neg stop]
    let S:= {x : ℕ | ∃ q : ℕ,q.Prime ∧ q≠3 ∧ x=q*y ∧ x∉L}
    have member : z∈S:=⟨p,hh.1⟩
    refine le_antisymm (Nat.sInf_le member) ?_
    obtain ⟨q,hq,q3,eq,un⟩:=Nat.sInf_mem (show S.Nonempty from ⟨z,member⟩)
    have le : p ≤ q := by
      by_contra! lo
      exact un (eq ▸ hh.2 q lo hq q3)
    rw [hh.1.2.2.1,eq];exact Nat.mul_le_mul_right _ le

theorem take_next (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.take (i+1)=l.take i ++ [l.getD i 0] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change x :: xs.take (i+1) = x :: (xs.take i ++ [xs.getD i 0])
      rw [ih i (by simpa using hi)]


def table : List ℕ := [
    1, 2, 3, 5, 4, 6, 10, 8, 9, 7, 14, 15, 25, 20, 12,
    50, 16, 18, 35, 28, 30, 125, 40, 24, 100, 32, 27, 11, 22, 21,
    55, 44, 42, 70, 56, 45, 49, 98, 75, 175, 140, 60, 250, 80, 36,
    245, 196, 150, 625, 200, 48, 500, 64, 54, 77, 110, 105, 275, 88, 84,
    350, 112, 90, 343, 490, 375, 875, 280, 120, 1250, 160, 72, 1225, 392, 300,
    3125, 400, 96, 1000, 128, 81, 13, 26, 33, 65, 52, 66, 130, 104, 63,
    91, 154, 165, 325, 220, 132, 550, 176, 126, 385, 308, 210, 1375, 440, 168,
    700, 224, 135, 121, 242, 147, 605, 484, 294, 770, 616, 225, 539, 686, 525,
    1925, 980, 420, 1750, 560, 180, 1715, 1372, 750, 4375, 1400, 240, 2500, 320, 108,
    847, 1210, 735, 3025, 968, 588, 2450, 784, 450, 2401, 3430, 1875, 6125, 1960, 600,
    6250, 800, 144, 8575, 2744, 1500, 15625, 2000, 192, 5000, 256, 162, 143, 182, 231,
    455, 260, 330, 650, 208, 315, 637, 1078, 825, 1625, 1100, 264, 2750, 352, 252,
    2695, 1540, 1050, 6875, 880, 336, 3500, 448, 270, 1331, 1694, 1029, 4235, 2420, 1470,
    3850, 1232, 1125, 3773, 4802, 2625, 9625, 4900, 840, 8750, 1120, 360, 12005, 6860, 3750,
    21875, 2800, 480, 12500, 640, 216, 5929, 6050, 3675, 15125, 1936, 1176, 12250, 1568, 900,
    16807, 17150, 9375, 30625, 3920, 1200, 31250, 1600, 288, 42875, 5488, 3000, 78125, 4000, 384,
    10000, 512, 243, 17, 34, 39, 85, 68, 78, 170, 136, 99, 119, 238, 195,
    425, 340, 156, 850, 272, 198, 595, 364, 390, 2125, 520, 312, 1300, 416, 189,
    187, 286, 273, 715, 572, 462, 910, 728, 495, 833, 1274, 975, 2275, 1820, 660,
    3250, 1040, 396, 3185, 2156, 1650, 8125, 2200, 528, 5500, 704, 378, 1001, 1430, 1155,
    3575, 1144, 924, 4550, 1456, 630, 4459, 5390, 4125, 11375, 3080, 1320, 13750, 1760, 504,
    13475, 4312, 2100, 34375, 4400, 672, 7000, 896, 405, 169, 338, 363, 845, 676, 726,
    1690, 1352, 441, 1183, 2002, 1815, 4225, 2860, 1452, 7150, 2288, 882, 5005, 3388, 2310,
    17875, 4840, 1848, 7700, 2464, 675, 1573, 2662, 1617, 6655, 5324, 2058, 8470, 6776, 1575,
    7007, 7546, 5775, 21175, 10780, 2940, 19250, 6160, 1260, 18865, 9604, 5250, 48125, 9800, 1680,
    17500, 2240, 540, 9317, 13310, 5145, 33275, 10648, 4116, 26950, 8624, 2250, 26411, 24010, 13125,
    67375]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked (i : ℕ) (hi : i < 391) :
    verified_step (table.take i) (table.getD i 0) = true := by
  have blocks (b : Fin 8) : ∀ j : Fin 50, b.val * 50 + j.val < 391 →
      verified_step (table.take (b.val * 50 + j.val)) (table.getD (b.val * 50 + j.val) 0) = true := by
    fin_cases b <;> decide +kernel
  let b : Fin 8 := ⟨i / 50, by omega⟩
  let j : Fin 50 := ⟨i % 50, by omega⟩
  have eq : b.val * 50 + j.val = i := by dsimp [b,j]; omega
  have good := blocks b j
  rw [eq] at good
  exact good hi

set_option maxRecDepth 4096 in
theorem prefix_eq (k : ℕ) (hk : k ≤ 391) : seqList k = table.take k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ht : table.length = 391 := rfl
    have good := checked k hk
    rw [seqList, ih (by omega), verified_step_sound _ _ good, take_next table k (by omega)]

set_option maxRecDepth 4096 in
theorem excluded (n : ℕ) (lo : 91 < n) (hi : n ≤ 391) (core : ¬3 ∣ n) : a n ≠ n := by
  have entries : ∀ i : Fin 300, ¬3 ∣ (92 + i.val) →
      table.getD (91 + i.val) 0 ≠ 92 + i.val := by decide +kernel
  let i : Fin 300 := ⟨n - 92, by omega⟩
  have h : 92 + i.val = n := by dsimp [i]; omega
  have h' : 91 + i.val = n - 1 := by omega
  have result := entries i
  rw [h, h'] at result
  unfold a
  rw [prefix_eq n hi, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
  simpa only [List.getD_eq_getElem?_getD] using result core

-- The same exclusion holds on the full infinite family above each such core.
theorem scaled (n : ℕ) (lo : 91 < n) (hi : n ≤ 391) (core : ¬3 ∣ n) (k : ℕ) :
    a (n * 3^k) ≠ n * 3^k := by
  induction k with
  | zero => simpa using excluded n lo hi core
  | succ k ih =>
    have hn : 0 < n := by omega
    rw [pow_succ, ← mul_assoc, mul_comm (n * 3^k), ParallelA364958.ternary_scaling _ (by positivity)]
    exact fun e => ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) e)

end CoreWindow364958

theorem OMA.solution : OMA.R_oeis_a364958_R2_H1_R1.H1 := by
  intro n lo hi core _ _
  exact CoreWindow364958.excluded n lo hi core
