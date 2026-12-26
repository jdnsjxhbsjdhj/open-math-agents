import OMAStatements.S_oeis_a284025
import Mathlib

/-!
# Rule 782: a conservation law for the two signals near the origin

At odd times t ≥ 23 the bit at (2,1) is the sum, over the naturals,
of the bits at (1,0) at t and t+2. Thus the latter stream has upper
density at most half. H1 asks that this upper bound be sharp; H2 asks
for positive lower frequency of the colors that occur at (2,1).
Together they exclude even a single dropout. Neither hypothesis assumes
a pointwise phase or an explicit orbit. The leading wedge repeats by
translation, proved by one comparison at 22 and 30 and finite propagation.
-/

-- Credit: @erubboli
namespace OMA.R_oeis_a284025_R2
open OMA.S_oeis_a284025 Finset PowerSeries

/-- The odd-time axis bit attains upper frequency at least one half. -/
def H1 : Prop := ∀ k N : ℕ, ∃ n ≥ N,
  k*n ≤ 2*k*(∑ i ∈ range n, (cell 782 (23+2*i) 1 0).toNat) + n

/-- Each color seen at the support site has positive lower frequency. -/
def H2 : Prop := ∀ b : Bool, (∃ i : ℕ, cell 782 (23+2*i) 2 1 = b) →
  ∃ k N : ℕ, ∀ n ≥ N, n ≤ k * (∑ i ∈ range n, if cell 782 (23+2*i) 2 1 = b then 1 else 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc5448a6f33f264e747649edb8d1a55b49331671/reductions/oeis-a284025.R1.lean#L10-L44 (via LTS Wiki)
-- Credit: @perturbedmuffin
lemma reflectY (t : ℕ) (x y : ℤ) :
    cell 782 t x (-y) = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell, show -y + 1 = -(y - 1) by ring,
      show -y - 1 = -(y + 1) by ring, ih]
    congr 1
    ring

private theorem swapCoordinates (t : ℕ) (x y : ℤ) :
    cell 782 t y x = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell, ih y x, ih y (x + 1), ih y (x - 1),
      ih (y + 1) x, ih (y - 1) x]
    congr 1
    ring

private theorem axisNext (t : ℕ) (x : ℤ) :
    cell 782 (t + 1) x 0 =
      (782 : ℕ).testBit ((cell 782 t x 0).toNat +
        2 * ((cell 782 t (x + 1) 0).toNat + (cell 782 t (x - 1) 0).toNat +
          (cell 782 t x 1).toNat + (cell 782 t x 1).toNat)) := by
  simp only [cell, zero_add, zero_sub, reflectY]

private theorem originOn (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [axisNext, ih, zero_add, zero_sub, swapCoordinates t 0 (-1),
      reflectY, swapCoordinates t 1 0]
    cases h : cell 782 t 1 0 <;> decide

-- Checkerboard stuttering, adapted from the certificate of @qu1r0ra and @thehalvo.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc5448a6f33f264e747649edb8d1a55b49331671/proofs/oeis-a284025.R1.H1.R1.H1.lean#L365-L394 (via LTS Wiki)
private theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  let update := fun c e w n s : Bool =>
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have evolve (t : ℕ) (i j : ℤ) :
      cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
        (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl
  have idempotent (c e w n s : Bool) : update (update c e w n s) e w n s = update c e w n s := by
    unfold update
    cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide +kernel
  have isolated (c : Bool) : update c false false false false = c := by cases c <;> rfl
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

private theorem beyond (t : ℕ) (x y : ℤ) (h : (t : ℤ) < x + y) : cell 782 t x y = false := by
  induction t generalizing x y with
  | zero => simp [cell,show ¬(x = 0 ∧ y = 0) by omega]
  | succ t ih =>
    simp only [cell,ih x y (by omega),ih (x+1) y (by omega),ih (x-1) y (by omega),
        ih x (y+1) (by omega),ih x (y-1) (by omega)]
    rfl

-- Adapted finite quadrant certificate and power-series prefix check.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc5448a6f33f264e747649edb8d1a55b49331671/proofs/oeis-a284025.R1.H3.lean#L5-L171
private theorem denominator_eq :
    ((X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) *
        (100 * X ^ 2 + 1) * (X ^ 4 + 1) : PowerSeries ℚ) =
      1 - C (10 : ℚ) * X ^ 1 + C (100 : ℚ) * X ^ 2 - C (1000 : ℚ) * X ^ 3 - X ^ 8 +
        C (10 : ℚ) * X ^ 9 - C (100 : ℚ) * X ^ 10 + C (1000 : ℚ) * X ^ 11 := by
  simp only [map_ofNat]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
private theorem initial :
    (∀ i j : Fin 23, 7+j.val ≤ i.val →
      cell 782 30 ((i.val : ℤ)+8) j.val = cell 782 22 i.val j.val) ∧
    (∀ t : Fin 8, ∀ d : Fin 16, 14 ≤ d.val →
      cell 782 (22+t.val) ((22+t.val-d.val : ℕ) : ℤ) 0 = false) ∧
    cell 782 22 1 0 = true ∧ cell 782 22 2 1 = true ∧
    (∀ k : ℕ, 2 ≤ k → k + 14 ≤ 22 → cell 782 22 (k : ℤ) 0 = false) ∧
    (cell 782 23 1 0 = false ∧ cell 782 23 1 1 = true ∧ cell 782 23 2 1 = true ∧
      cell 782 23 2 2 = false ∧ cell 782 23 3 1 = false) ∧
    (
      let denominator : PowerSeries ℚ :=
        (X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) * (100 * X ^ 2 + 1) * (X ^ 4 + 1)
      let numerator : PowerSeries ℚ :=
        100000000000000000000 * X ^ 32 + 101000000000000000000 * X ^ 30 + 1000000000000000000 * X ^ 28 +
        1010000000000000000 * X ^ 27 - 10000000000000000 * X ^ 26 - 9900000000000000 * X ^ 25 -
        100010001000000000000 * X ^ 24 - 101000000000000 * X ^ 23 - 101000099010000000000 * X ^ 22 -
        1010000000000 * X ^ 21 - 999999010000000000 * X ^ 20 - 1010000000000000000 * X ^ 19 +
        9999999900000000 * X ^ 18 + 9899990100000000 * X ^ 17 + 999900000000 * X ^ 16 +
        100990000000000 * X ^ 15 - 990100000000 * X ^ 14 - 100000000 * X ^ 13 -
        100000000 * X ^ 12 - 9999010000 * X ^ 11 - 1000000 * X ^ 10 - 99999900 * X ^ 9 +
        1000000 * X ^ 8 + 990001 * X ^ 7 + 101 * X ^ 6 + 101 * X ^ 5 + X ^ 4 + X ^ 3 +
        101 * X ^ 2 + X + 1
      ∀ n : ℕ, n ≤ 32 → coeff n (mk (fun j => (a j : ℚ)) * denominator) = coeff n numerator) := by
  let rows : Array (Array ℕ) := #[
    #[1],
    #[3, 1],
    #[7, 1, 1],
    #[13, 4, 3, 1],
    #[25, 4, 2, 1, 1],
    #[59, 21, 2, 1, 3, 1],
    #[127, 23, 19, 1, 7, 1, 1],
    #[215, 67, 57, 20, 13, 4, 3, 1],
    #[407, 73, 41, 30, 9, 4, 2, 1, 1],
    #[957, 328, 33, 27, 9, 5, 2, 1, 3, 1],
    #[2029, 328, 289, 19, 8, 5, 3, 1, 7, 1,
      1],
    #[3429, 1112, 937, 278, 10, 5, 3, 4, 13, 4,
      3, 1],
    #[6437, 1136, 697, 284, 270, 7, 2, 4, 25, 4,
      2, 1, 1],
    #[15245, 5476, 659, 265, 900, 258, 2, 21, 59, 21,
      2, 1, 3, 1],
    #[32665, 6116, 5010, 265, 1989, 258, 274, 23, 127, 23,
      19, 1, 7, 1, 1],
    #[55067, 17317, 14610, 5193, 3429, 1106, 952, 322, 215, 67,
      57, 20, 13, 4, 3, 1],
    #[103967, 18855, 10579, 7881, 2341, 1138, 748, 458, 150, 73,
      41, 30, 9, 4, 2, 1, 1],
    #[245271, 84131, 8657, 7048, 2341, 1330, 580, 398, 188, 73,
      33, 27, 9, 5, 2, 1, 3, 1],
    #[518935, 84641, 73937, 4904, 2149, 1434, 596, 294, 169, 75,
      32, 19, 8, 5, 3, 1, 7, 1, 1],
    #[876821, 285348, 239731, 71464, 2629, 1422, 596, 290, 169, 90,
      40, 22, 10, 5, 3, 4, 13, 4, 3, 1],
    #[1646865, 291500, 178546, 73130, 69189, 1934, 596, 298, 173, 114,
      56, 28, 14, 7, 2, 4, 25, 4, 2, 1,
      1],
    #[3899667, 1402813, 168434, 67818, 230471, 66190, 604, 302, 135, 98,
      18, 8, 4, 2, 2, 21, 59, 21, 2, 1,
      3, 1],
    #[8355843, 1568023, 1283234, 67656, 508994, 66180, 67160, 292, 130, 96,
      86, 10, 4, 2, 18, 23, 127, 23, 19, 1,
      7, 1, 1],
    #[14090241, 4434198, 3743402, 1329244, 877674, 279188, 232536, 66852, 130, 36,
      212, 78, 4, 18, 56, 66, 215, 67, 57, 20,
      13, 4, 3, 1],
    #[26607617, 4827412, 2710206, 2017916, 603198, 281244, 170312, 66852, 66754, 44,
      400, 110, 84, 18, 44, 74, 406, 73, 41, 30,
      9, 4, 2, 1, 1],
    #[62783491, 21540117, 2216598, 1805176, 605342, 346760, 176456, 70964, 233162, 66860,
      914, 314, 212, 82, 36, 334, 956, 329, 33, 27,
      9, 5, 2, 1, 3, 1],
    #[132841475, 21671223, 18928514, 1255888, 535690, 346754, 238920, 70972, 511950, 67364,
      66514, 314, 132, 90, 292, 326, 2025, 331, 288, 19,
      8, 5, 3, 1, 7, 1, 1],
    #[224460801, 73051510, 61371170, 18294992, 664586, 351878, 238922, 282664, 879942, 279076,
      229746, 65834, 164, 350, 932, 1090, 3433, 1114, 936, 278,
      10, 5, 3, 4, 13, 4, 3, 1],
    #[421593089, 74624340, 45707810, 18713296, 17704010, 489092, 189786, 290856, 1649986, 281132,
      164210, 66314, 65700, 502, 740, 1098, 6445, 1138, 696, 284,
      270, 7, 2, 4, 25, 4, 2, 1, 1],
    #[998309891, 359116117, 43111074, 17336976, 59024490, 16986772, 183634, 1388588, 3908930, 1399340,
      166226, 67146, 230052, 65970, 580, 5470, 15271, 5474, 658, 264,
      900, 258, 2, 21, 59, 21, 2, 1, 3, 1],
    #[2139095043, 401419607, 328520354, 17312400, 130327674, 16847508, 18074962, 1511468, 8365378, 1561132,
      1280338, 66634, 508580, 65818, 70212, 5972, 32738, 6080, 5014, 266,
      1988, 258, 274, 23, 127, 23, 19, 1, 7, 1,
      1],
    #[3607101441, 1135160662, 958329506, 340273808, 224830554, 72700548, 62483794, 21123116, 14101826, 4444716,
      3737938, 1328458, 877220, 282974, 244452, 82452, 55138, 17300, 14644, 5198,
      3428, 1106, 952, 322, 215, 67, 57, 20, 13, 4,
      3, 1],
    #[6811549697, 1235823956, 693809826, 516426384, 153265226, 74805892, 48840018, 30076972, 9846082, 4805164,
      2689362, 2016586, 599012, 291318, 191136, 116884, 38498, 18836, 10528, 7886,
      2340, 1138, 748, 458, 150, 73, 41, 30, 9, 4,
      2, 1, 1],
  ]

  let grid := fun (t : ℕ) (x y : ℤ) =>
    if -(t : ℤ) ≤ x ∧ x ≤ t ∧ -(t : ℤ) ≤ y ∧ y ≤ t then
      ((rows[t]?.getD #[])[y.natAbs]?.getD 0).testBit x.natAbs
    else false

  let step := fun (f : ℤ → ℤ → Bool) (x y : ℤ) =>
    (782 : ℕ).testBit ((f x y).toNat + 2 * ((f (x + 1) y).toNat + (f (x - 1) y).toNat +
      (f x (y + 1)).toNat + (f x (y - 1)).toNat))

  have transition (t : ℕ) (ht : t < 32) :
      ∀ i j : Fin (2 * (t + 1) + 1),
        grid (t + 1) ((i : ℕ) - ((t : ℤ) + 1)) ((j : ℕ) - ((t : ℤ) + 1)) =
          step (grid t) ((i : ℕ) - ((t : ℤ) + 1)) ((j : ℕ) - ((t : ℤ) + 1)) := by
    unfold step grid rows
    interval_cases t <;> decide +kernel

  have gridCorrect (t : ℕ) (ht : t ≤ 32) (x y : ℤ) :
      grid t x y = cell 782 t x y := by
    induction t generalizing x y with
    | zero =>
      by_cases h : x = 0 ∧ y = 0
      · obtain ⟨rfl, rfl⟩ := h
        unfold grid rows
        decide +kernel
      · have hout : ¬ (-((0 : ℕ) : ℤ) ≤ x ∧ x ≤ (0 : ℕ) ∧ -((0 : ℕ) : ℤ) ≤ y ∧ y ≤ (0 : ℕ)) := by
          omega
        simp only [grid, if_neg hout, cell, decide_eq_false_iff_not.mpr h]
    | succ t ih =>
      have prev (x y : ℤ) := ih (by omega) x y
      change grid (t + 1) x y = step (cell 782 t) x y
      simp only [step, ← prev]
      change grid (t + 1) x y = step (grid t) x y
      by_cases h : -((t + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ (t + 1 : ℕ) ∧
          -((t + 1 : ℕ) : ℤ) ≤ y ∧ y ≤ (t + 1 : ℕ)
      · let i : Fin (2 * (t + 1) + 1) := ⟨(x + (t + 1 : ℕ)).toNat, by omega⟩
        let j : Fin (2 * (t + 1) + 1) := ⟨(y + (t + 1 : ℕ)).toNat, by omega⟩
        have hi : ((i : ℕ) : ℤ) - ((t : ℤ) + 1) = x := by dsimp [i]; omega
        have hj : ((j : ℕ) : ℤ) - ((t : ℤ) + 1) = y := by dsimp [j]; omega
        simpa only [hi, hj] using transition t (by omega) i j
      · have outside (i j : ℤ) (hxi : x - 1 ≤ i ∧ i ≤ x + 1)
            (hyj : y - 1 ≤ j ∧ j ≤ y + 1) : grid t i j = false := by
          have hout : ¬ (-(t : ℤ) ≤ i ∧ i ≤ t ∧ -(t : ℤ) ≤ j ∧ j ≤ t) := by omega
          simp only [grid, if_neg hout]
        have hz : grid (t + 1) x y = false := by simp only [grid, if_neg h]
        rw [hz]
        simp only [step, outside x y (by omega) (by omega),
          outside (x + 1) y (by omega) (by omega), outside (x - 1) y (by omega) (by omega),
          outside x (y + 1) (by omega) (by omega), outside x (y - 1) (by omega) (by omega)]
        decide

  let axisValue := fun t : ℕ =>
    ∑ k ∈ range (t + 1), if grid t k 0 then (10 : ℤ) ^ (t - k) else 0

  have axis_eq (t : ℕ) (ht : t ≤ 32) : axisValue t = a t := by
    simp only [axisValue, a, gridCorrect t ht]

  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [← gridCorrect 22 (by decide),← gridCorrect 30 (by decide)]
    unfold grid rows
    decide +kernel
  · have test : ∀ t : Fin 8, ∀ d : Fin 16, 14 ≤ d.val →
        grid (22+t.val) ((22+t.val-d.val : ℕ) : ℤ) 0 = false := by
      unfold grid rows
      decide +kernel
    intro t d hd
    rw [← gridCorrect (22+t.val) (by omega)]
    exact test t d hd
  · rw [← gridCorrect 22 (by decide)]
    unfold grid rows
    decide +kernel
  · rw [← gridCorrect 22 (by decide)]
    unfold grid rows
    decide +kernel
  · intro k hk hgap
    rw [← gridCorrect 22 (by decide)]
    have hk8 : k ≤ 8 := by omega
    unfold grid rows
    interval_cases k <;> decide +kernel
  · simp only [← gridCorrect 23 (by decide)]
    unfold grid rows
    decide +kernel
  · dsimp only
    intro n hn
    have useAxis : (fun j => (a j : ℚ)) =
        fun j => if j ≤ 32 then (axisValue j : ℚ) else a j := by
      funext j
      by_cases hj : j ≤ 32
      · rw [if_pos hj, axis_eq j hj]
      · rw [if_neg hj]
    rw [useAxis, denominator_eq]
    conv_rhs => simp only [← map_ofNat (C : ℚ →+* PowerSeries ℚ)]
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
      coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_C, coeff_X_pow, coeff_X, coeff_one]
    unfold axisValue grid rows
    interval_cases n <;> decide +kernel

/-- Rightward translation on an entire wedge follows from a single
finite comparison. Every predecessor remains in the previous wedge. -/
lemma translation (t : ℕ) (ht : 22 ≤ t) (x y : ℤ) (inside : (t : ℤ) + y.natAbs ≤ x+15) :
    cell 782 (t+8) (x+8) y = cell 782 t x y := by
  induction t,ht using Nat.le_induction generalizing x y with
  | base =>
    have cmp (j : ℤ) (hj : 0 ≤ j) (hx : 7 + j ≤ x) :
        cell 782 30 (x+8) j = cell 782 22 x j := by
      by_cases far : 22 < x+j
      · rw [beyond _ _ _ (by omega),beyond _ _ _ (by omega)]
      have d := initial.1 ⟨x.toNat,by omega⟩ ⟨j.toNat,by omega⟩ (by simp; omega)
      simpa only [Int.toNat_of_nonneg hj,Int.toNat_of_nonneg (by omega : 0 ≤ x)] using d
    by_cases pos : 0 ≤ y
    · exact cmp y pos (by omega)
    have c := cmp (-y) (by omega) (by omega)
    rwa [reflectY,reflectY] at c
  | succ t ht ih =>
    rw [show t+1+8 = t+8+1 by omega]
    have advance (n : ℕ) (i j : ℤ) : cell 782 (n+1) i j =
        (782 : ℕ).testBit ((cell 782 n i j).toNat + 2 * ((cell 782 n (i+1) j).toNat +
          (cell 782 n (i-1) j).toNat + (cell 782 n i (j+1)).toNat + (cell 782 n i (j-1)).toNat)) := rfl
    rw [advance (t+8),advance t,
        show x+8+1 = x+1+8 by omega,show x+8-1 = x-1+8 by omega,
        ih x y (by omega),ih (x+1) y (by omega),ih (x-1) y (by omega),
        ih x (y+1) (by omega), ih x (y-1) (by omega)]

lemma tip (t : ℕ) (ht : 22 ≤ t) (d : ℕ) (hd : d ≤ 15) :
    cell 782 (t+8) ((t+8-d : ℕ) : ℤ) 0 = cell 782 t ((t-d : ℕ) : ℤ) 0 := by
  rw [show ((t+8-d : ℕ) : ℤ) = ((t-d : ℕ) : ℤ)+8 by omega]
  exact translation t ht _ _ (by omega)

lemma dark (t : ℕ) (ht : 22 ≤ t) (d : ℕ) (hd : 14 ≤ d) (hd' : d ≤ 15) :
    cell 782 t ((t-d : ℕ) : ℤ) 0 = false := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t < 30
    · have c := initial.2.1 ⟨t-22,by omega⟩ ⟨d,by omega⟩ hd
      simpa only [Nat.add_sub_of_le ht] using c
    have c := tip (t-8) (by omega) d hd'
    rw [Nat.sub_add_cancel (by omega : 8 ≤ t)] at c
    exact c.trans (ih (t-8) (by omega) (by omega))


-- The middle gap propagates from a dark second cell and the two moving zeros.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc5448a6f33f264e747649edb8d1a55b49331671/reductions/oeis-a284025.R1.lean#L64-L116 (via LTS Wiki)
lemma grow (t : ℕ) (ht : 22 ≤ t)
    (gap : ∀ k : ℕ, 2 ≤ k → k+14 ≤ t → cell 782 t k 0 = false)
    (second : cell 782 (t+1) 2 0 = false) :
    ∀ k : ℕ, 2 ≤ k → k+14 ≤ t+1 → cell 782 (t+1) k 0 = false := by
  intro k hk top
  by_cases h : k=2
  · subst k; exact second
  by_cases deep : k+15 ≤ t
  · rw [axisNext,gap k hk (by omega),show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by omega,
        show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega,gap (k+1) (by omega) (by omega),
        gap (k-1) (by omega) (by omega)]
    cases cell 782 t k 1 <;> decide
  rcases (show k = t+1-14 ∨ k = t+1-15 by omega) with rfl|rfl
  · exact dark _ (by omega) _ (by decide) (by decide)
  · exact dark _ (by omega) _ (by decide) (by decide)

/-- The odd-time support bit counts exactly the live axis samples in
the corresponding overlapping pair. Only the two exterior bits at
(3,2) and (4,1) enter the two-step verification, with arbitrary values. -/
lemma signal (i : ℕ) :
    (cell 782 (23+2*i) 2 1).toNat =
      (cell 782 (23+2*i) 1 0).toNat + (cell 782 (23+2*(i+1)) 1 0).toNat := by
  let F := fun c e w n s : Bool =>
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have next (t : ℕ) (x y : ℤ) : cell 782 (t+1) x y =
      F (cell 782 t x y) (cell 782 t (x+1) y) (cell 782 t (x-1) y)
        (cell 782 t x (y+1)) (cell 782 t x (y-1)) := rfl
  let ok := fun a b s p q : Bool => b = !a ∧
    (a = true → s = true ∧ ¬(p = true ∧ q = true)) ∧ (a = false → s = !(p || q))
  have cert : ∀ a b s p q h j : Bool, ok a b s p q →
      let b' := F b s a s a
      let p' := F p h s h s
      let q' := F q j s h false
      let a' := F a false true b' b'
      let s' := F s q' b' p' false
      F false false a s s = false ∧ ok a' b' s' p' q' ∧ s.toNat = a.toNat + a'.toNat := by
    unfold ok F
    decide +kernel
  let inv := fun t : ℕ => (∀ k : ℕ, 2 ≤ k → k+14 ≤ t → cell 782 t k 0 = false) ∧
    ok (cell 782 t 1 0) (cell 782 t 1 1) (cell 782 t 2 1) (cell 782 t 2 2) (cell 782 t 3 1)
  have step (t : ℕ) (ht : 23 ≤ t) (odd : t%2 = 1) (old : inv t) :
      inv (t+2) ∧ (cell 782 t 2 1).toNat = (cell 782 t 1 0).toNat + (cell 782 (t+2) 1 0).toNat := by
    have c2 : cell 782 t 2 0 = false := old.1 2 (by decide) (by omega)
    have c3 : cell 782 t 3 0 = false := old.1 3 (by decide) (by omega)
    have c := cert _ _ _ _ _ (cell 782 t 3 2) (cell 782 t 4 1) old.2
    have e2 : cell 782 (t+1) 2 0 = false := by
      rw [axisNext,show (2:ℤ)+1 = 3 by decide,show (2:ℤ)-1 = 1 by decide,c2,c3]
      exact c.1
    have o2 : cell 782 (t+2) 2 0 = false := (paired (t+1) 2 0 (by omega)).trans e2
    have h10 := paired t 1 0 (by omega)
    have h21 := paired t 2 1 (by omega)
    have h11 : cell 782 (t+1) 1 1 = F (cell 782 t 1 1) (cell 782 t 2 1) (cell 782 t 1 0)
        (cell 782 t 2 1) (cell 782 t 1 0) := by
      rw [next]; norm_num only; rw [swapCoordinates t 1 0,swapCoordinates t 2 1]
    have h22 : cell 782 (t+1) 2 2 = F (cell 782 t 2 2) (cell 782 t 3 2) (cell 782 t 2 1)
        (cell 782 t 3 2) (cell 782 t 2 1) := by
      rw [next]; norm_num only; rw [swapCoordinates t 2 1,swapCoordinates t 3 2]
    have h31 : cell 782 (t+1) 3 1 = F (cell 782 t 3 1) (cell 782 t 4 1) (cell 782 t 2 1)
        (cell 782 t 3 2) false := by rw [next]; norm_num only; rw [c3]
    refine ⟨⟨grow (t+1) (by omega) (grow t (by omega) old.1 e2) o2,?_⟩,?_⟩
    · rw [paired (t+1) 1 1 (by omega),paired (t+1) 2 2 (by omega),paired (t+1) 3 1 (by omega),
          next (t+1) 2 1,axisNext]
      norm_num only
      rw [h10,h21,h11,h22,h31,e2,originOn]
      exact c.2.1
    · rw [axisNext]; norm_num only
      rw [h10,h11,e2,originOn]
      exact c.2.2
  have init : inv 23 := by
    obtain ⟨_,_,_,_,gap,⟨a,b,s,p,q⟩,_⟩ := initial
    refine ⟨grow 22 le_rfl gap ((paired 22 2 0 (by decide)).trans (gap 2 (by decide) (by decide))),?_⟩
    rw [a,b,s,p,q]; unfold ok; decide
  have all (j : ℕ) : inv (23+2*j) := by
    induction j with
    | zero => exact init
    | succ j ih => rw [show 23+2*(j+1) = 23+2*j+2 by omega]; exact (step (23+2*j) (by omega) (by omega) ih).1
  rw [show 23+2*(i+1) = 23+2*i+2 by omega]
  exact (step (23+2*i) (by omega) (by omega) (all i)).2

/-- Each lost support sample produces one unit of deficit. The
unpaired final axis bit is the only boundary term. -/
lemma deficit (n : ℕ) :
    2 * (∑ i ∈ range n, (cell 782 (23+2*i) 1 0).toNat) + (cell 782 (23+2*n) 1 0).toNat +
    (∑ i ∈ range n, if cell 782 (23+2*i) 2 1 = false then 1 else 0) = n := by
  induction n with
  | zero =>
    have init := initial.2.2.2.2.2.1.1
    simp [init]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    have link := signal n
    have color : (cell 782 (23+2*n) 2 1).toNat +
        (if cell 782 (23+2*n) 2 1 = false then 1 else 0) = 1 := by
      cases cell 782 (23+2*n) 2 1 <;> decide
    omega

lemma support (freq : H1) (recurs : H2) (t : ℕ) (ht : 22 ≤ t) : cell 782 t 2 1 = true := by
  have odd (i : ℕ) : cell 782 (23+2*i) 2 1 = true := by
    by_contra! miss
    obtain ⟨k,N,lower⟩ := recurs false ⟨i,by simpa using miss⟩
    obtain ⟨n,hn,high⟩ := freq (2*k) (N+1)
    have loss := lower n (by omega)
    have eq := deficit n
    have bound := congrArg (fun u : ℕ => 2*k*u) eq
    linarith only [bound,hn,high,loss,Nat.zero_le N, Nat.zero_le (2*k*(cell 782 (23+2*n) 1 0).toNat)]
  by_cases start : t = 22
  · subst t; exact initial.2.2.2.1
  let i := (t-23)/2
  have e : t = 23+2*i ∨ t = (23+2*i)+1 := by unfold i; omega
  rcases e with e|e
  · rw [e]; exact odd i
  · rw [e,paired _ _ _ (by omega)]; exact odd i

-- Axis-to-recurrence and generating-function algebra, adapted from @perturbedmuffin.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc5448a6f33f264e747649edb8d1a55b49331671/reductions/oeis-a284025.R1.lean#L45-L231 (via LTS Wiki)
private theorem adjacentNext (t : ℕ) (hzero : cell 782 t 2 0 = false) :
    cell 782 (t + 1) 1 0 = !(cell 782 t 1 1) := by
  rw [axisNext, show (1 : ℤ) + 1 = 2 by decide, sub_self, hzero, originOn]
  cases hc : cell 782 t 1 0 <;> cases hd : cell 782 t 1 1 <;> decide

private theorem diagonalNext (t : ℕ) (hsupport : cell 782 t 2 1 = true) :
    cell 782 (t + 1) 1 1 = cell 782 t 1 0 := by
  simp only [cell]
  rw [show (1 : ℤ) + 1 = 2 by decide, sub_self,
    swapCoordinates t 2 1, swapCoordinates t 1 0, hsupport]
  cases hc : cell 782 t 1 0 <;> cases hd : cell 782 t 1 1 <;> decide

private theorem firstGapNext (t : ℕ) (hsupport : cell 782 t 2 1 = true)
    (hzero : cell 782 t 2 0 = false) (hthree : cell 782 t 3 0 = false) :
    cell 782 (t + 1) 2 0 = false := by
  rw [axisNext, show (2 : ℤ) + 1 = 3 by decide,
    show (2 : ℤ) - 1 = 1 by decide, hzero, hthree, hsupport]
  cases hc : cell 782 t 1 0 <;> decide

private theorem gapNext (t : ℕ) (x : ℤ) (hc : cell 782 t x 0 = false)
    (hr : cell 782 t (x + 1) 0 = false) (hl : cell 782 t (x - 1) 0 = false) :
    cell 782 (t + 1) x 0 = false := by
  rw [axisNext, hc, hr, hl]
  cases h : cell 782 t x 1 <;> decide

private theorem coreAndGapFromSupport
    (support : ∀ n : ℕ, 22 ≤ n → cell 782 n 2 1 = true)
    (tipZeros : ∀ n : ℕ, 22 ≤ n →
      cell 782 n ((n - 14 : ℕ) : ℤ) 0 = false ∧
      cell 782 n ((n - 15 : ℕ) : ℤ) 0 = false)
    (initialAdjacent : cell 782 22 1 0 = true)
    (initialDiagonal : cell 782 22 1 1 = true)
    (initialGap : ∀ k : ℕ, 2 ≤ k → k + 14 ≤ 22 → cell 782 22 (k : ℤ) 0 = false)
    (n : ℕ) (hn : 22 ≤ n) :
    (cell 782 n 0 0 = true ∧ cell 782 n 1 0 = decide (n % 4 = 1 ∨ n % 4 = 2)) ∧
      ∀ k : ℕ, 2 ≤ k → k + 14 ≤ n → cell 782 n (k : ℤ) 0 = false := by
  have state :
      (cell 782 n 1 0 = decide (n % 4 = 1 ∨ n % 4 = 2)) ∧
      (cell 782 n 1 1 = decide (n % 4 = 2 ∨ n % 4 = 3)) ∧
      ∀ k : ℕ, 2 ≤ k → k + 14 ≤ n → cell 782 n (k : ℤ) 0 = false := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨initialAdjacent, initialDiagonal, initialGap⟩
    | succ t ht ih =>
      obtain ⟨hAdj, hDiag, hGap⟩ := ih
      have hsupport := support t ht
      have h2 := hGap 2 (by decide) (by omega)
      have h3 := hGap 3 (by decide) (by omega)
      have hphase : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [adjacentNext t h2, hDiag]
        rcases hphase with h | h | h | h <;> simp [Nat.add_mod, h]
      · rw [diagonalNext t hsupport, hAdj]
        rcases hphase with h | h | h | h <;> simp [Nat.add_mod, h]
      · intro k hk hkt
        by_cases hfirst : k = 2
        · subst k
          exact firstGapNext t hsupport h2 h3
        by_cases hinterior : k + 15 ≤ t
        · apply gapNext t (k : ℤ) (hGap k hk (by omega))
          · have hp : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
            rw [hp]
            exact hGap (k + 1) (by omega) (by omega)
          · have hm : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
            rw [hm]
            exact hGap (k - 1) (by omega) (by omega)
        · obtain ⟨h14, h15⟩ := tipZeros (t + 1) (by omega)
          have he : k = t + 1 - 14 ∨ k = t + 1 - 15 := by omega
          rcases he with rfl | rfl
          · exact h14
          · exact h15
  exact ⟨⟨originOn n, state.1⟩, state.2.2⟩

private theorem axis_decomposition
    (core : ∀ n : ℕ, 22 ≤ n → cell 782 n 0 0 = true ∧
      cell 782 n 1 0 = decide (n % 4 = 1 ∨ n % 4 = 2))
    (middle : ∀ n : ℕ, 22 ≤ n → ∀ k : ℕ, 2 ≤ k → k + 14 ≤ n →
      cell 782 n (k : ℤ) 0 = false)
    (n : ℕ) (hn : 22 ≤ n) :
    a n = (10 : ℤ) ^ n + (if n % 4 = 1 ∨ n % 4 = 2 then 10 ^ (n - 1) else 0) +
      ∑ d ∈ range 14, if cell 782 n ((n - d : ℕ) : ℤ) 0 then (10 : ℤ) ^ d else 0 := by
  let digit (k : ℕ) : ℤ := if cell 782 n (k : ℤ) 0 then 10 ^ (n - k) else 0
  let tipDigit (d : ℕ) : ℤ := if cell 782 n ((n - d : ℕ) : ℤ) 0 then 10 ^ d else 0
  obtain ⟨origin, adjacent⟩ := core n hn
  have origin_digit : digit 0 = 10 ^ n := by simp [digit, origin]
  have adjacent_digit : digit 1 =
      (if n % 4 = 1 ∨ n % 4 = 2 then 10 ^ (n - 1) else 0) := by
    by_cases h : n % 4 = 1 ∨ n % 4 = 2 <;> simp [digit, adjacent, h]
  have prefix_sum : (∑ k ∈ range (n - 13), digit k) = digit 0 + digit 1 := by
    have split : n - 13 = 2 + (n - 15) := by omega
    rw [split, sum_range_add]
    have zeros : (∑ k ∈ range (n - 15), digit (2 + k)) = 0 := by
      apply sum_eq_zero
      intro k hk
      have hk' := mem_range.mp hk
      simp only [digit, middle n hn (2 + k) (by omega) (by omega), Bool.false_eq_true, if_false]
    rw [zeros, add_zero]
    simp [sum_range_succ]
  have tip : (∑ k ∈ range 14, digit (n - 13 + k)) = ∑ d ∈ range 14, tipDigit d := by
    calc
      (∑ k ∈ range 14, digit (n - 13 + k)) =
          ∑ k ∈ range 14, tipDigit (14 - 1 - k) := by
        apply sum_congr rfl
        intro k hk
        have hk' := mem_range.mp hk
        have position : n - (14 - 1 - k) = n - 13 + k := by omega
        have depth : n - (n - 13 + k) = 14 - 1 - k := by omega
        simp only [digit, tipDigit, position, depth]
      _ = _ := sum_range_reflect _ _
  have split : n + 1 = (n - 13) + 14 := by omega
  change (∑ k ∈ range (n + 1), digit k) = _ + _ + (∑ d ∈ range 14, tipDigit d)
  rw [split, sum_range_add, prefix_sum, tip, origin_digit, adjacent_digit]

private theorem recurrence_from_profile (b : ℕ → ℤ)
    (hprofile : ∀ n : ℕ, 22 ≤ n →
      a n = 10 ^ n + (if n % 4 = 1 ∨ n % 4 = 2 then 10 ^ (n - 1) else 0) + b n)
    (hperiod : ∀ n : ℕ, 22 ≤ n → b (n + 8) = b n) :
    ∀ n : ℕ, 33 ≤ n → (a n : ℚ) =
      10 * a (n - 1) - 100 * a (n - 2) + 1000 * a (n - 3) +
        a (n - 8) - 10 * a (n - 9) + 100 * a (n - 10) - 1000 * a (n - 11) := by
  intro n hn
  let t := n - 12
  have ht : 21 ≤ t := by dsimp [t]; omega
  have hform (i : ℕ) (hi : 1 ≤ i) :
      (a (t + i) : ℚ) = (10 : ℚ) ^ t *
        ((10 : ℚ)^i + (if (t % 4 + i) % 4 = 1 ∨ (t % 4 + i) % 4 = 2
           then (10 : ℚ)^(i - 1) else 0)) + (b (t + i) : ℚ) := by
    rw [hprofile (t + i) (by omega)]
    have hm : (t + i) % 4 = (t % 4 + i) % 4 := by omega
    rw [hm, show t + i - 1 = t + (i - 1) by omega]
    split <;> push_cast <;> simp only [pow_add] <;> ring
  have hb12 : b (t + 12) = b (t + 4) := hperiod (t + 4) (by omega)
  have hb11 : b (t + 11) = b (t + 3) := hperiod (t + 3) (by omega)
  have hb10 : b (t + 10) = b (t + 2) := hperiod (t + 2) (by omega)
  have hb9 : b (t + 9) = b (t + 1) := hperiod (t + 1) (by omega)
  have hcalc : (a (t + 12) : ℚ) =
      10 * a (t + 11) - 100 * a (t + 10) + 1000 * a (t + 9) +
        a (t + 4) - 10 * a (t + 3) + 100 * a (t + 2) - 1000 * a (t + 1) := by
    rw [hform 12 (by decide), hform 11 (by decide), hform 10 (by decide), hform 9 (by decide),
      hform 4 (by decide), hform 3 (by decide), hform 2 (by decide), hform 1 (by decide),
      hb12, hb11, hb10, hb9]
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> norm_num [h] <;> ring
  simpa only [show n = t + 12 by dsimp [t]; omega,
    show t + 12 - 1 = t + 11 by omega, show t + 12 - 2 = t + 10 by omega,
    show t + 12 - 3 = t + 9 by omega, show t + 12 - 8 = t + 4 by omega,
    show t + 12 - 9 = t + 3 by omega, show t + 12 - 10 = t + 2 by omega,
    show t + 12 - 11 = t + 1 by omega] using hcalc

/-- The recurrence determines the coefficients above degree 32, leaving only the initial
coefficients to verify in the proposed generating function. -/
private theorem rule782_generating_function
    (hrec : ∀ n : ℕ, 33 ≤ n → (a n : ℚ) =
      10 * a (n - 1) - 100 * a (n - 2) + 1000 * a (n - 3) + a (n - 8) -
      10 * a (n - 9) + 100 * a (n - 10) - 1000 * a (n - 11)) :
    let denominator : PowerSeries ℚ :=
      (X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) * (100 * X ^ 2 + 1) * (X ^ 4 + 1)
    let numerator : PowerSeries ℚ :=
      100000000000000000000 * X ^ 32 + 101000000000000000000 * X ^ 30 + 1000000000000000000 * X ^ 28 +
      1010000000000000000 * X ^ 27 - 10000000000000000 * X ^ 26 - 9900000000000000 * X ^ 25 -
      100010001000000000000 * X ^ 24 - 101000000000000 * X ^ 23 - 101000099010000000000 * X ^ 22 -
      1010000000000 * X ^ 21 - 999999010000000000 * X ^ 20 - 1010000000000000000 * X ^ 19 +
      9999999900000000 * X ^ 18 + 9899990100000000 * X ^ 17 + 999900000000 * X ^ 16 +
      100990000000000 * X ^ 15 - 990100000000 * X ^ 14 - 100000000 * X ^ 13 -
      100000000 * X ^ 12 - 9999010000 * X ^ 11 - 1000000 * X ^ 10 - 99999900 * X ^ 9 +
      1000000 * X ^ 8 + 990001 * X ^ 7 + 101 * X ^ 6 + 101 * X ^ 5 + X ^ 4 + X ^ 3 +
      101 * X ^ 2 + X + 1
    (∀ n : ℕ, n ≤ 32 → coeff n (mk (fun j => (a j : ℚ)) * denominator) = coeff n numerator) →
      mk (fun j => (a j : ℚ)) * denominator = numerator := by
  dsimp only
  intro hsmall
  ext n
  by_cases h : n ≤ 32
  · exact hsmall n h
  have hn : 33 ≤ n := by omega
  have hden : ((X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) *
        (100 * X ^ 2 + 1) * (X ^ 4 + 1) : PowerSeries ℚ) =
      1 - C (10 : ℚ) * X ^ 1 + C (100 : ℚ) * X ^ 2 - C (1000 : ℚ) * X ^ 3 - X ^ 8 +
        C (10 : ℚ) * X ^ 9 - C (100 : ℚ) * X ^ 10 + C (1000 : ℚ) * X ^ 11 := by
    simp only [map_ofNat]
    ring
  rw [hden]
  conv_rhs => simp only [← map_ofNat (C : ℚ →+* PowerSeries ℚ)]
  simp (disch := omega) only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
    coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_C, coeff_X_pow, coeff_X,
    coeff_one, if_pos, if_neg, add_zero, sub_zero]
  linear_combination hrec n hn

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284025.main := by
  intro freq recurs
  obtain ⟨_,_,hAdjacent,_,hGap,_,hCoefficients⟩ := initial
  have hDiagonal : cell 782 22 1 1 = true := by
    rw [← paired 22 1 1 (by decide)]
    exact initial.2.2.2.2.2.1.2.1
  have hCore := coreAndGapFromSupport (support freq recurs)
    (fun n hn => ⟨dark n hn 14 le_rfl (by decide),dark n hn 15 (by decide) le_rfl⟩)
    hAdjacent hDiagonal hGap
  let tail := fun n : ℕ => ∑ d ∈ range 14,
    if cell 782 n ((n - d : ℕ) : ℤ) 0 then (10 : ℤ) ^ d else 0
  have hTail (n : ℕ) (hn : 22 ≤ n) : tail (n+8) = tail n := by
    apply sum_congr rfl
    intro d hd
    have := mem_range.mp hd
    rw [tip n hn d (by omega)]
  have hProfile := axis_decomposition (fun n hn => (hCore n hn).1)
    (fun n hn => (hCore n hn).2)
  have hRecurrence := recurrence_from_profile tail hProfile hTail
  exact ⟨hRecurrence, rule782_generating_function hRecurrence hCoefficients⟩

end OMA.R_oeis_a284025_R2
