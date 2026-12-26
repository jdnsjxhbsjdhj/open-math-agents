import OMAReductions.R_oeis_a284025_R1

/-!
# Rule 782 and two triples on the sixteenth diagonal

It suffices to exclude two overlapping runs of three live cells at even times.
Individual cells on that diagonal are allowed to change. The proof tracks 49
cells of the octant, including only a finite segment of the horizontal axis.
On the inner boundary of the untracked region, the two preceding updates
share a neighbor. This prevents independent choices of the incoming bits.
-/
-- Credit: @ipt01titus

namespace OMA.R_oeis_a284025_R1_H1_R2
open OMA.S_oeis_a284025

/-- The three cells starting at (9,7) are never simultaneously live. -/
def H1 : Prop :=
  ∀ t : ℕ, 30 ≤ t → t % 2 = 0 →
    cell 782 t 9 7 = true → cell 782 t 10 6 = true → cell 782 t 11 5 = false

/-- The three cells ending at (12,4) are never simultaneously live. -/
def H2 : Prop :=
  ∀ t : ℕ, 30 ≤ t → t % 2 = 0 →
    cell 782 t 10 6 = true → cell 782 t 11 5 = true → cell 782 t 12 4 = false

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a284025.R1.lean#L10-L18 (via LTS Wiki)
theorem reflectY (t : ℕ) (x y : ℤ) :
    cell 782 t x (-y) = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell, show -y + 1 = -(y - 1) by ring,
      show -y - 1 = -(y + 1) by ring, ih]
    congr 1
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a284025.R1.lean#L20-L28 (via LTS Wiki)
theorem swapCoordinates (t : ℕ) (x y : ℤ) :
    cell 782 t y x = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell, ih y x, ih y (x + 1), ih y (x - 1),
      ih (y + 1) x, ih (y - 1) x]
    congr 1
    ring

/-- At a fixed neighbor count the operation on the center is idempotent. -/
private theorem repeatBit (c a b d e : Bool) :
    let k := 2 * (a.toNat + b.toNat + d.toNat + e.toNat)
    let v := (782 : ℕ).testBit (c.toNat + k)
    (782 : ℕ).testBit (v.toNat + k) = v := by
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> decide

/-- Only one color of the checkerboard can change in each step. -/
private theorem stutter782 (t : ℕ) (x y : ℤ) (hp : ((t : ℤ) + x + y) % 2 = 0) :
    cell 782 (t + 1) x y = cell 782 t x y := by
  induction t generalizing x y with
  | zero =>
    by_cases h : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h
      decide
    have e : ¬ (x + 1 = 0 ∧ y = 0) := by omega
    have w : ¬ (x - 1 = 0 ∧ y = 0) := by omega
    have n : ¬ (x = 0 ∧ y + 1 = 0) := by omega
    have s : ¬ (x = 0 ∧ y - 1 = 0) := by omega
    simp only [cell, decide_eq_false_iff_not.mpr h, decide_eq_false_iff_not.mpr e,
      decide_eq_false_iff_not.mpr w, decide_eq_false_iff_not.mpr n, decide_eq_false_iff_not.mpr s]
    decide
  | succ t ih =>
    rw [cell]
    dsimp only
    rw [ih (x+1) y (by omega), ih (x-1) y (by omega), ih x (y+1) (by omega),
      ih x (y-1) (by omega), cell]
    exact repeatBit (cell 782 t x y) (cell 782 t (x+1) y) (cell 782 t (x-1) y)
      (cell 782 t x (y+1)) (cell 782 t x (y-1))

-- Extend the finite quadrant certificate from the earlier column-three reduction.
-- It suffices to check the backward cones of the two initial patches.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91579942f5eaac752cad4b42c53a8268cb63bc9d/reductions/oeis-a284025.R1.H1.R1.lean#L37-L108 (via LTS Wiki)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem initial :
    (∀ t : ℕ, 22 ≤ t → t < 29 → cell 782 t 2 1 = true) ∧
    (∀ t : ℕ, t = 29 ∨ t = 30 →
      let f := cell 782 t
      f 2 1 = true ∧ f 2 0 = false ∧ f 3 0 = false ∧ f 4 0 = false ∧ f 5 0 = false ∧ f 6 0 = false ∧
      f 7 0 = false ∧ f 8 0 = false ∧ f 9 0 = false ∧ f 10 0 = false ∧ f 3 1 = false ∧
      f 4 1 = true ∧ f 5 1 = false ∧ f 6 1 = true ∧ f 7 1 = false ∧ f 8 1 = true ∧
      f 9 1 = false ∧ f 10 1 = true ∧ f 2 2 = false ∧ f 3 2 = false ∧ f 4 2 = false ∧
      f 5 2 = true ∧ f 6 2 = false ∧ f 7 2 = true ∧ f 8 2 = false ∧ f 9 2 = true ∧
      f 10 2 = false ∧ f 3 3 = false ∧ f 4 3 = true ∧ f 5 3 = false ∧ f 6 3 = false ∧
      f 7 3 = true ∧ f 8 3 = false ∧ f 9 3 = true ∧ f 10 3 = false ∧ f 6 4 = true ∧
      f 7 4 = false ∧ f 8 4 = false ∧ f 9 4 = false ∧ f 10 4 = true ∧ f 5 5 = false ∧
      f 6 5 = false ∧ f 7 5 = true ∧ f 8 5 = false ∧ f 9 5 = true ∧ f 6 6 = true ∧
      f 7 6 = false ∧ f 8 6 = true ∧ f 7 7 = false) := by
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
    #[2029, 328, 289, 19, 8, 5, 3, 1, 7, 1, 1],
    #[3429, 1112, 937, 278, 10, 5, 3, 4, 13, 4, 3, 1],
    #[6437, 1136, 697, 284, 270, 7, 2, 4, 25, 4, 2, 1, 1],
    #[15245, 5476, 659, 265, 900, 258, 2, 21, 59, 21, 2, 1, 3, 1],
    #[32665, 6116, 5010, 265, 1989, 258, 274, 23, 127, 23, 19, 1, 7, 1, 1],
    #[55067, 17317, 14610, 5193, 3429, 1106, 952, 322, 215, 67, 57, 20, 13, 4, 3, 1],
    #[103967, 18855, 10579, 7881, 2341, 1138, 748, 458, 150, 73, 41, 30, 9, 4, 2, 1, 1],
    #[245271, 84131, 8657, 7048, 2341, 1330, 580, 398, 188, 73, 33, 27, 9, 5, 2, 1, 3, 1],
    #[518935, 84641, 73937, 4904, 2149, 1434, 596, 294, 169, 75, 32, 19, 8, 5, 3, 1, 7, 1, 1],
    #[876821, 285348, 239731, 71464, 2629, 1422, 596, 290, 169, 90, 40, 22, 10, 5, 3, 4, 13, 4, 3, 1],
    #[1646865, 291500, 178546, 73130, 69189, 1934, 596, 298, 173, 114, 56, 28, 14, 7, 2, 4, 25, 4, 2, 1, 1],
    #[3899667, 1402813, 168434, 67818, 230471, 66190, 604, 302, 135, 98, 18, 8, 4, 2, 2, 21, 59, 21, 2, 1, 3, 1],
    #[8355843, 1568023, 1283234, 67656, 508994, 66180, 67160, 292, 130, 96, 86, 10, 4, 2, 18, 23, 127, 23, 19, 1, 7, 1, 1],
    #[14090241, 4434198, 3743402, 1329244, 877674, 279188, 232536, 66852, 130, 36, 212, 78, 4, 18, 56, 66, 215, 67, 57, 20, 13, 4, 3, 1],
    #[26607617, 4827412, 2710206, 2017916, 603198, 281244, 170312, 66852, 66754, 44, 400, 110, 84, 18, 44, 74, 406, 73, 41, 30, 9, 4, 2, 1, 1],
    #[62783491, 21540117, 2216598, 1805176, 605342, 346760, 176456, 70964, 233162, 66860, 914, 314, 212, 82, 36, 334, 956, 329, 33, 27, 9, 5, 2, 1, 3, 1],
    #[132841475, 21671223, 18928514, 1255888, 535690, 346754, 238920, 70972, 511950, 67364, 66514, 314, 132, 90, 292, 326, 2025, 331, 288, 19, 8, 5, 3, 1, 7, 1, 1],
    #[224460801, 73051510, 61371170, 18294992, 664586, 351878, 238922, 282664, 879942, 279076, 229746, 65834, 164, 350, 932, 1090, 3433, 1114, 936, 278, 10, 5, 3, 4, 13, 4, 3, 1],
    #[421593089, 74624340, 45707810, 18713296, 17704010, 489092, 189786, 290856, 1649986, 281132, 164210, 66314, 65700, 502, 740, 1098, 6445, 1138, 696, 284, 270, 7, 2, 4, 25, 4, 2, 1, 1],
    #[998309891, 359116117, 43111074, 17336976, 59024490, 16986772, 183634, 1388588, 3908930, 1399340, 166226, 67146, 230052, 65970, 580, 5470, 15271, 5474, 658, 264, 900, 258, 2, 21, 59, 21, 2, 1, 3, 1],
    #[2139095043, 401419607, 328520354, 17312400, 130327674, 16847508, 18074962, 1511468, 8365378, 1561132, 1280338, 66634, 508580, 65818, 70212, 5972, 32738, 6080, 5014, 266, 1988, 258, 274, 23, 127, 23, 19, 1, 7, 1, 1]]
  let v (t x y : ℕ) : Bool := ((rows[t]?.getD #[])[x]?.getD 0).testBit y
  have rule : ∀ t : Fin 30, ∀ x y : Fin 41,
      t.val + x.val < 40 → t.val + y.val < 40 →
      v (t.val+1) x y =
        (782 : ℕ).testBit ((v t x y).toNat + 2 * ((v t (x.val+1) y).toNat +
          (v t (if x.val=0 then 1 else x.val-1) y).toNat + (v t x (y.val+1)).toNat +
          (v t x (if y.val=0 then 1 else y.val-1)).toNat)) := by
    intro t
    fin_cases t <;> decide +kernel
  have negX (t : ℕ) (x y : ℤ) : cell 782 t (-x) y = cell 782 t x y := by
    rw [swapCoordinates t y (-x), reflectY, swapCoordinates t x y]
  have cert (t : ℕ) (ht : t ≤ 30) (x y : ℕ) (hx : t+x ≤ 40) (hy : t+y ≤ 40) :
      cell 782 t x y = v t x y := by
    induction t generalizing x y with
    | zero =>
      change decide ((x : ℤ) = 0 ∧ (y : ℤ) = 0) = v 0 x y
      have base : ∀ i j : Fin 41, decide (i.val=0 ∧ j.val=0) = v 0 i j := by decide
      simpa using base ⟨x, by omega⟩ ⟨y, by omega⟩
    | succ t ih =>
      have left : cell 782 t ((x:ℤ)-1) y = v t (if x=0 then 1 else x-1) y := by
        cases x with
        | zero => simpa using (negX t 1 y).trans (ih (by omega) 1 y (by omega) (by omega))
        | succ a => simpa using ih (by omega) a y (by omega) (by omega)
      have down : cell 782 t x ((y:ℤ)-1) = v t x (if y=0 then 1 else y-1) := by
        cases y with
        | zero => simpa using (reflectY t x 1).trans (ih (by omega) x 1 (by omega) (by omega))
        | succ b => simpa using ih (by omega) x b (by omega) (by omega)
      simp only [cell]
      rw [left, down, ih (by omega) x y (by omega) (by omega)]
      have east := ih (by omega) (x+1) y (by omega) (by omega)
      have north := ih (by omega) x (y+1) (by omega) (by omega)
      push_cast at east north
      rw [east, north]
      exact (rule ⟨t, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ (show t + x < 40 by omega) (show t + y < 40 by omega)).symm
  constructor
  · intro t ht hu
    apply (cert t (by omega) 2 1 (by omega) (by omega)).trans
    interval_cases t <;> decide
  · intro t ht
    have localCert (x y : ℕ) (hx : x ≤ 10) (hy : y ≤ 10) :=
      cert t (by omega) x y (by omega) (by omega)
    have bits : v t 2 1 = true ∧ v t 2 0 = false ∧ v t 3 0 = false ∧ v t 4 0 = false ∧ v t 5 0 = false ∧
        v t 6 0 = false ∧ v t 7 0 = false ∧ v t 8 0 = false ∧ v t 9 0 = false ∧
        v t 10 0 = false ∧ v t 3 1 = false ∧ v t 4 1 = true ∧ v t 5 1 = false ∧
        v t 6 1 = true ∧ v t 7 1 = false ∧ v t 8 1 = true ∧ v t 9 1 = false ∧ v t 10 1 = true ∧
        v t 2 2 = false ∧ v t 3 2 = false ∧ v t 4 2 = false ∧ v t 5 2 = true ∧
        v t 6 2 = false ∧ v t 7 2 = true ∧ v t 8 2 = false ∧ v t 9 2 = true ∧
        v t 10 2 = false ∧ v t 3 3 = false ∧ v t 4 3 = true ∧ v t 5 3 = false ∧
        v t 6 3 = false ∧ v t 7 3 = true ∧ v t 8 3 = false ∧ v t 9 3 = true ∧
        v t 10 3 = false ∧ v t 6 4 = true ∧ v t 7 4 = false ∧ v t 8 4 = false ∧
        v t 9 4 = false ∧ v t 10 4 = true ∧ v t 5 5 = false ∧ v t 6 5 = false ∧
        v t 7 5 = true ∧ v t 8 5 = false ∧ v t 9 5 = true ∧ v t 6 6 = true ∧ v t 7 6 = false ∧
        v t 8 6 = true ∧ v t 7 7 = false := by
      rcases ht with rfl | rfl <;> decide +kernel
    obtain ⟨b21, b20, b30, b40, b50, b60, b70, b80, b90, b100, b31, b41, b51, b61, b71, b81,
      b91, b101, b22, b32, b42, b52, b62, b72, b82, b92, b102, b33, b43, b53, b63,
      b73, b83, b93, b103, b64, b74, b84, b94, b104, b55, b65, b75, b85, b95, b66,
      b76, b86, b77⟩ := bits
    exact ⟨(localCert 2 1 (by decide) (by decide)).trans b21,
      (localCert 2 0 (by decide) (by decide)).trans b20,
      (localCert 3 0 (by decide) (by decide)).trans b30,
      (localCert 4 0 (by decide) (by decide)).trans b40,
      (localCert 5 0 (by decide) (by decide)).trans b50,
      (localCert 6 0 (by decide) (by decide)).trans b60,
      (localCert 7 0 (by decide) (by decide)).trans b70,
      (localCert 8 0 (by decide) (by decide)).trans b80,
      (localCert 9 0 (by decide) (by decide)).trans b90,
      (localCert 10 0 (by decide) (by decide)).trans b100,
      (localCert 3 1 (by decide) (by decide)).trans b31,
      (localCert 4 1 (by decide) (by decide)).trans b41,
      (localCert 5 1 (by decide) (by decide)).trans b51,
      (localCert 6 1 (by decide) (by decide)).trans b61,
      (localCert 7 1 (by decide) (by decide)).trans b71,
      (localCert 8 1 (by decide) (by decide)).trans b81,
      (localCert 9 1 (by decide) (by decide)).trans b91,
      (localCert 10 1 (by decide) (by decide)).trans b101,
      (localCert 2 2 (by decide) (by decide)).trans b22,
      (localCert 3 2 (by decide) (by decide)).trans b32,
      (localCert 4 2 (by decide) (by decide)).trans b42,
      (localCert 5 2 (by decide) (by decide)).trans b52,
      (localCert 6 2 (by decide) (by decide)).trans b62,
      (localCert 7 2 (by decide) (by decide)).trans b72,
      (localCert 8 2 (by decide) (by decide)).trans b82,
      (localCert 9 2 (by decide) (by decide)).trans b92,
      (localCert 10 2 (by decide) (by decide)).trans b102,
      (localCert 3 3 (by decide) (by decide)).trans b33,
      (localCert 4 3 (by decide) (by decide)).trans b43,
      (localCert 5 3 (by decide) (by decide)).trans b53,
      (localCert 6 3 (by decide) (by decide)).trans b63,
      (localCert 7 3 (by decide) (by decide)).trans b73,
      (localCert 8 3 (by decide) (by decide)).trans b83,
      (localCert 9 3 (by decide) (by decide)).trans b93,
      (localCert 10 3 (by decide) (by decide)).trans b103,
      (localCert 6 4 (by decide) (by decide)).trans b64,
      (localCert 7 4 (by decide) (by decide)).trans b74,
      (localCert 8 4 (by decide) (by decide)).trans b84,
      (localCert 9 4 (by decide) (by decide)).trans b94,
      (localCert 10 4 (by decide) (by decide)).trans b104,
      (localCert 5 5 (by decide) (by decide)).trans b55,
      (localCert 6 5 (by decide) (by decide)).trans b65,
      (localCert 7 5 (by decide) (by decide)).trans b75,
      (localCert 8 5 (by decide) (by decide)).trans b85,
      (localCert 9 5 (by decide) (by decide)).trans b95,
      (localCert 6 6 (by decide) (by decide)).trans b66,
      (localCert 7 6 (by decide) (by decide)).trans b76,
      (localCert 8 6 (by decide) (by decide)).trans b86,
      (localCert 7 7 (by decide) (by decide)).trans b77⟩

/- A first deviation from the patch would require one of the two triples. -/
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_oeis_a284025_R1.H1 := by
  intro left right
  let rule (c e w n s : Bool) :=
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  let patch (f : ℤ → ℤ → Bool) : Prop :=
    f 2 1 = true ∧ f 2 0 = false ∧ f 3 0 = false ∧ f 4 0 = false ∧ f 5 0 = false ∧ f 6 0 = false ∧
    f 7 0 = false ∧ f 8 0 = false ∧ f 9 0 = false ∧ f 10 0 = false ∧ f 3 1 = false ∧
    f 4 1 = true ∧ f 5 1 = false ∧ f 6 1 = true ∧ f 7 1 = false ∧ f 8 1 = true ∧
    f 9 1 = false ∧ f 10 1 = true ∧ f 2 2 = false ∧ f 3 2 = false ∧ f 4 2 = false ∧
    f 5 2 = true ∧ f 6 2 = false ∧ f 7 2 = true ∧ f 8 2 = false ∧ f 9 2 = true ∧
    f 10 2 = false ∧ f 3 3 = false ∧ f 4 3 = true ∧ f 5 3 = false ∧ f 6 3 = false ∧
    f 7 3 = true ∧ f 8 3 = false ∧ f 9 3 = true ∧ f 10 3 = false ∧ f 6 4 = true ∧
    f 7 4 = false ∧ f 8 4 = false ∧ f 9 4 = false ∧ f 10 4 = true ∧ f 5 5 = false ∧
    f 6 5 = false ∧ f 7 5 = true ∧ f 8 5 = false ∧ f 9 5 = true ∧ f 6 6 = true ∧
    f 7 6 = false ∧ f 8 6 = true ∧ f 7 7 = false
  have advance (t : ℕ) (ht : 29 ≤ t) (prev : patch (cell 782 t))
      (now : patch (cell 782 (t+1))) : patch (cell 782 (t+2)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, p104, _, _, _, _, p95, _, _, p86, p77⟩ := prev
    obtain ⟨h21, h20, h30, h40, h50, h60, h70, h80, h90, h100, h31, h41, h51, h61, h71, h81,
      h91, h101, h22, h32, h42, h52, h62, h72, h82, h92, h102, h33, h43, h53, h63,
      h73, h83, h93, h103, h64, h74, h84, h94, h104, h55, h65, h75, h85, h95, h66,
      h76, h86, h77⟩ := now
    -- The four outward neighbors of the three exceptional cells are
    -- (8,7), (9,6), (10,5), (11,4). No adjacent pair can be live
    -- at an odd time after a patch satisfying the triple exclusions.
    have bounds :
        cell 782 (t+2) 8 6 = true ∧ cell 782 (t+2) 9 5 = true ∧
        cell 782 (t+2) 10 4 = true := by
      by_cases even : t % 2 = 0
      · have l := left t (by omega) even
        have r := right t (by omega) even
        have live96 (h : cell 782 (t+1) 9 6 = true) :
            cell 782 t 9 7 = true ∧ cell 782 t 10 6 = true := by
          change rule (cell 782 t 9 6) (cell 782 t 10 6) (cell 782 t 8 6) (cell 782 t 9 7) (cell 782 t 9 5) = true at h
          rw [p86, p95] at h
          revert h
          cases cell 782 t 9 6 <;> cases cell 782 t 9 7 <;> cases cell 782 t 10 6 <;> decide
        have live105 (h : cell 782 (t+1) 10 5 = true) :
            cell 782 t 10 6 = true ∧ cell 782 t 11 5 = true := by
          change rule (cell 782 t 10 5) (cell 782 t 11 5) (cell 782 t 9 5) (cell 782 t 10 6) (cell 782 t 10 4) = true at h
          rw [p95, p104] at h
          revert h
          cases cell 782 t 10 5 <;> cases cell 782 t 10 6 <;> cases cell 782 t 11 5 <;> decide
        have noPair (a b : Bool) (ha : a = true → b = false) :
            rule true a false b false = true := by
          revert ha
          cases a <;> cases b <;> decide
        refine ⟨?_, ?_, ?_⟩
        · change rule (cell 782 (t+1) 8 6) (cell 782 (t+1) 9 6) (cell 782 (t+1) 7 6) (cell 782 (t+1) 8 7) (cell 782 (t+1) 8 5) = true
          rw [h86, h76, h85]
          apply noPair
          intro h
          change rule (cell 782 t 8 7) (cell 782 t 9 7) (cell 782 t 7 7) (cell 782 t 8 8) (cell 782 t 8 6) = false
          rw [(live96 h).1, p77, p86]
          cases cell 782 t 8 7 <;> cases cell 782 t 8 8 <;> decide
        · change rule (cell 782 (t+1) 9 5) (cell 782 (t+1) 10 5) (cell 782 (t+1) 8 5) (cell 782 (t+1) 9 6) (cell 782 (t+1) 9 4) = true
          rw [h95, h85, h94]
          apply noPair
          intro h
          cases h' : cell 782 (t+1) 9 6 with
          | false => rfl
          | true =>
            have off := l (live96 h').1 (live105 h).1
            exact Bool.noConfusion (off.symm.trans (live105 h).2)
        · change rule (cell 782 (t+1) 10 4) (cell 782 (t+1) 11 4) (cell 782 (t+1) 9 4) (cell 782 (t+1) 10 5) (cell 782 (t+1) 10 3) = true
          rw [h104, h94, h103]
          have off (h : cell 782 (t+1) 10 5 = true) : cell 782 (t+1) 11 4 = false := by
            obtain ⟨b, c⟩ := live105 h
            change rule (cell 782 t 11 4) (cell 782 t 12 4) (cell 782 t 10 4) (cell 782 t 11 5) (cell 782 t 11 3) = false
            rw [r b c, p104, c]
            cases cell 782 t 11 4 <;> cases cell 782 t 11 3 <;> decide
          revert off
          cases cell 782 (t+1) 11 4 <;> cases cell 782 (t+1) 10 5 <;> decide
      · exact ⟨(stutter782 (t+1) 8 6 (by omega)).trans h86,
          (stutter782 (t+1) 9 5 (by omega)).trans h95,
          (stutter782 (t+1) 10 4 (by omega)).trans h104⟩
    obtain ⟨safe86, safe95, safe104⟩ := bounds
    -- All other updates are forced even with arbitrary untracked neighbors.
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change rule (cell 782 (t+1) 2 1) (cell 782 (t+1) 3 1) (cell 782 (t+1) 1 1) (cell 782 (t+1) 2 2) (cell 782 (t+1) 2 0) = true
      rw [h21, h31, h22, h20]
      cases cell 782 (t+1) 1 1 <;> decide
    · change rule (cell 782 (t+1) 2 0) (cell 782 (t+1) 3 0) (cell 782 (t+1) 1 0) (cell 782 (t+1) 2 1) (cell 782 (t+1) 2 (-1)) = false
      rw [reflectY (t+1) 2 1, h20, h30, h21]
      cases cell 782 (t+1) 1 0 <;> decide
    · change rule (cell 782 (t+1) 3 0) (cell 782 (t+1) 4 0) (cell 782 (t+1) 2 0) (cell 782 (t+1) 3 1) (cell 782 (t+1) 3 (-1)) = false
      rw [reflectY (t+1) 3 1, h30, h40, h20, h31]
      decide
    · change rule (cell 782 (t+1) 4 0) (cell 782 (t+1) 5 0) (cell 782 (t+1) 3 0) (cell 782 (t+1) 4 1) (cell 782 (t+1) 4 (-1)) = false
      rw [reflectY (t+1) 4 1, h40, h50, h30, h41]
      decide
    · change rule (cell 782 (t+1) 5 0) (cell 782 (t+1) 6 0) (cell 782 (t+1) 4 0) (cell 782 (t+1) 5 1) (cell 782 (t+1) 5 (-1)) = false
      rw [reflectY (t+1) 5 1, h50, h60, h40, h51]
      decide
    · change rule (cell 782 (t+1) 6 0) (cell 782 (t+1) 7 0) (cell 782 (t+1) 5 0) (cell 782 (t+1) 6 1) (cell 782 (t+1) 6 (-1)) = false
      rw [reflectY (t+1) 6 1, h60, h70, h50, h61]
      decide
    · change rule (cell 782 (t+1) 7 0) (cell 782 (t+1) 8 0) (cell 782 (t+1) 6 0) (cell 782 (t+1) 7 1) (cell 782 (t+1) 7 (-1)) = false
      rw [reflectY (t+1) 7 1, h70, h80, h60, h71]
      decide
    · change rule (cell 782 (t+1) 8 0) (cell 782 (t+1) 9 0) (cell 782 (t+1) 7 0) (cell 782 (t+1) 8 1) (cell 782 (t+1) 8 (-1)) = false
      rw [reflectY (t+1) 8 1, h80, h90, h70, h81]
      decide
    · change rule (cell 782 (t+1) 9 0) (cell 782 (t+1) 10 0) (cell 782 (t+1) 8 0) (cell 782 (t+1) 9 1) (cell 782 (t+1) 9 (-1)) = false
      rw [reflectY (t+1) 9 1, h90, h100, h80, h91]
      decide
    · change rule (cell 782 (t+1) 10 0) (cell 782 (t+1) 11 0) (cell 782 (t+1) 9 0) (cell 782 (t+1) 10 1) (cell 782 (t+1) 10 (-1)) = false
      rw [reflectY (t+1) 10 1, h100, h90, h101]
      cases cell 782 (t+1) 11 0 <;> decide
    · change rule (cell 782 (t+1) 3 1) (cell 782 (t+1) 4 1) (cell 782 (t+1) 2 1) (cell 782 (t+1) 3 2) (cell 782 (t+1) 3 0) = false
      rw [h31, h41, h21, h32, h30]
      decide
    · change rule (cell 782 (t+1) 4 1) (cell 782 (t+1) 5 1) (cell 782 (t+1) 3 1) (cell 782 (t+1) 4 2) (cell 782 (t+1) 4 0) = true
      rw [h41, h51, h31, h42, h40]
      decide
    · change rule (cell 782 (t+1) 5 1) (cell 782 (t+1) 6 1) (cell 782 (t+1) 4 1) (cell 782 (t+1) 5 2) (cell 782 (t+1) 5 0) = false
      rw [h51, h61, h41, h52, h50]
      decide
    · change rule (cell 782 (t+1) 6 1) (cell 782 (t+1) 7 1) (cell 782 (t+1) 5 1) (cell 782 (t+1) 6 2) (cell 782 (t+1) 6 0) = true
      rw [h61, h71, h51, h62, h60]
      decide
    · change rule (cell 782 (t+1) 7 1) (cell 782 (t+1) 8 1) (cell 782 (t+1) 6 1) (cell 782 (t+1) 7 2) (cell 782 (t+1) 7 0) = false
      rw [h71, h81, h61, h72, h70]
      decide
    · change rule (cell 782 (t+1) 8 1) (cell 782 (t+1) 9 1) (cell 782 (t+1) 7 1) (cell 782 (t+1) 8 2) (cell 782 (t+1) 8 0) = true
      rw [h81, h91, h71, h82, h80]
      decide
    · change rule (cell 782 (t+1) 9 1) (cell 782 (t+1) 10 1) (cell 782 (t+1) 8 1) (cell 782 (t+1) 9 2) (cell 782 (t+1) 9 0) = false
      rw [h91, h101, h81, h92, h90]
      decide
    · change rule (cell 782 (t+1) 10 1) (cell 782 (t+1) 11 1) (cell 782 (t+1) 9 1) (cell 782 (t+1) 10 2) (cell 782 (t+1) 10 0) = true
      rw [h101, h91, h102, h100]
      cases cell 782 (t+1) 11 1 <;> decide
    · change rule (cell 782 (t+1) 2 2) (cell 782 (t+1) 3 2) (cell 782 (t+1) 1 2) (cell 782 (t+1) 2 3) (cell 782 (t+1) 2 1) = false
      rw [swapCoordinates (t+1) 2 1, swapCoordinates (t+1) 3 2, h22, h32, h21]
      decide
    · change rule (cell 782 (t+1) 3 2) (cell 782 (t+1) 4 2) (cell 782 (t+1) 2 2) (cell 782 (t+1) 3 3) (cell 782 (t+1) 3 1) = false
      rw [h32, h42, h22, h33, h31]
      decide
    · change rule (cell 782 (t+1) 4 2) (cell 782 (t+1) 5 2) (cell 782 (t+1) 3 2) (cell 782 (t+1) 4 3) (cell 782 (t+1) 4 1) = false
      rw [h42, h52, h32, h43, h41]
      decide
    · change rule (cell 782 (t+1) 5 2) (cell 782 (t+1) 6 2) (cell 782 (t+1) 4 2) (cell 782 (t+1) 5 3) (cell 782 (t+1) 5 1) = true
      rw [h52, h62, h42, h53, h51]
      decide
    · change rule (cell 782 (t+1) 6 2) (cell 782 (t+1) 7 2) (cell 782 (t+1) 5 2) (cell 782 (t+1) 6 3) (cell 782 (t+1) 6 1) = false
      rw [h62, h72, h52, h63, h61]
      decide
    · change rule (cell 782 (t+1) 7 2) (cell 782 (t+1) 8 2) (cell 782 (t+1) 6 2) (cell 782 (t+1) 7 3) (cell 782 (t+1) 7 1) = true
      rw [h72, h82, h62, h73, h71]
      decide
    · change rule (cell 782 (t+1) 8 2) (cell 782 (t+1) 9 2) (cell 782 (t+1) 7 2) (cell 782 (t+1) 8 3) (cell 782 (t+1) 8 1) = false
      rw [h82, h92, h72, h83, h81]
      decide
    · change rule (cell 782 (t+1) 9 2) (cell 782 (t+1) 10 2) (cell 782 (t+1) 8 2) (cell 782 (t+1) 9 3) (cell 782 (t+1) 9 1) = true
      rw [h92, h102, h82, h93, h91]
      decide
    · change rule (cell 782 (t+1) 10 2) (cell 782 (t+1) 11 2) (cell 782 (t+1) 9 2) (cell 782 (t+1) 10 3) (cell 782 (t+1) 10 1) = false
      rw [h102, h92, h103, h101]
      cases cell 782 (t+1) 11 2 <;> decide
    · change rule (cell 782 (t+1) 3 3) (cell 782 (t+1) 4 3) (cell 782 (t+1) 2 3) (cell 782 (t+1) 3 4) (cell 782 (t+1) 3 2) = false
      rw [swapCoordinates (t+1) 3 2, swapCoordinates (t+1) 4 3, h33, h43, h32]
      decide
    · change rule (cell 782 (t+1) 4 3) (cell 782 (t+1) 5 3) (cell 782 (t+1) 3 3) (cell 782 (t+1) 4 4) (cell 782 (t+1) 4 2) = true
      rw [h43, h53, h33, h42]
      cases cell 782 (t+1) 4 4 <;> decide
    · change rule (cell 782 (t+1) 5 3) (cell 782 (t+1) 6 3) (cell 782 (t+1) 4 3) (cell 782 (t+1) 5 4) (cell 782 (t+1) 5 2) = false
      rw [h53, h63, h43, h52]
      cases cell 782 (t+1) 5 4 <;> decide
    · change rule (cell 782 (t+1) 6 3) (cell 782 (t+1) 7 3) (cell 782 (t+1) 5 3) (cell 782 (t+1) 6 4) (cell 782 (t+1) 6 2) = false
      rw [h63, h73, h53, h64, h62]
      decide
    · change rule (cell 782 (t+1) 7 3) (cell 782 (t+1) 8 3) (cell 782 (t+1) 6 3) (cell 782 (t+1) 7 4) (cell 782 (t+1) 7 2) = true
      rw [h73, h83, h63, h74, h72]
      decide
    · change rule (cell 782 (t+1) 8 3) (cell 782 (t+1) 9 3) (cell 782 (t+1) 7 3) (cell 782 (t+1) 8 4) (cell 782 (t+1) 8 2) = false
      rw [h83, h93, h73, h84, h82]
      decide
    · change rule (cell 782 (t+1) 9 3) (cell 782 (t+1) 10 3) (cell 782 (t+1) 8 3) (cell 782 (t+1) 9 4) (cell 782 (t+1) 9 2) = true
      rw [h93, h103, h83, h94, h92]
      decide
    · change rule (cell 782 (t+1) 10 3) (cell 782 (t+1) 11 3) (cell 782 (t+1) 9 3) (cell 782 (t+1) 10 4) (cell 782 (t+1) 10 2) = false
      rw [h103, h93, h104, h102]
      cases cell 782 (t+1) 11 3 <;> decide
    · change rule (cell 782 (t+1) 6 4) (cell 782 (t+1) 7 4) (cell 782 (t+1) 5 4) (cell 782 (t+1) 6 5) (cell 782 (t+1) 6 3) = true
      rw [h64, h74, h65, h63]
      cases cell 782 (t+1) 5 4 <;> decide
    · change rule (cell 782 (t+1) 7 4) (cell 782 (t+1) 8 4) (cell 782 (t+1) 6 4) (cell 782 (t+1) 7 5) (cell 782 (t+1) 7 3) = false
      rw [h74, h84, h64, h75, h73]
      decide
    · change rule (cell 782 (t+1) 8 4) (cell 782 (t+1) 9 4) (cell 782 (t+1) 7 4) (cell 782 (t+1) 8 5) (cell 782 (t+1) 8 3) = false
      rw [h84, h94, h74, h85, h83]
      decide
    · change rule (cell 782 (t+1) 9 4) (cell 782 (t+1) 10 4) (cell 782 (t+1) 8 4) (cell 782 (t+1) 9 5) (cell 782 (t+1) 9 3) = false
      rw [h94, h104, h84, h95, h93]
      decide
    · exact safe104
    · change rule (cell 782 (t+1) 5 5) (cell 782 (t+1) 6 5) (cell 782 (t+1) 4 5) (cell 782 (t+1) 5 6) (cell 782 (t+1) 5 4) = false
      rw [swapCoordinates (t+1) 5 4, swapCoordinates (t+1) 6 5, h55, h65]
      cases cell 782 (t+1) 5 4 <;> decide
    · change rule (cell 782 (t+1) 6 5) (cell 782 (t+1) 7 5) (cell 782 (t+1) 5 5) (cell 782 (t+1) 6 6) (cell 782 (t+1) 6 4) = false
      rw [h65, h75, h55, h66, h64]
      decide
    · change rule (cell 782 (t+1) 7 5) (cell 782 (t+1) 8 5) (cell 782 (t+1) 6 5) (cell 782 (t+1) 7 6) (cell 782 (t+1) 7 4) = true
      rw [h75, h85, h65, h76, h74]
      decide
    · change rule (cell 782 (t+1) 8 5) (cell 782 (t+1) 9 5) (cell 782 (t+1) 7 5) (cell 782 (t+1) 8 6) (cell 782 (t+1) 8 4) = false
      rw [h85, h95, h75, h86, h84]
      decide
    · exact safe95
    · change rule (cell 782 (t+1) 6 6) (cell 782 (t+1) 7 6) (cell 782 (t+1) 5 6) (cell 782 (t+1) 6 7) (cell 782 (t+1) 6 5) = true
      rw [swapCoordinates (t+1) 6 5, swapCoordinates (t+1) 7 6, h66, h76, h65]
      decide
    · change rule (cell 782 (t+1) 7 6) (cell 782 (t+1) 8 6) (cell 782 (t+1) 6 6) (cell 782 (t+1) 7 7) (cell 782 (t+1) 7 5) = false
      rw [h76, h86, h66, h77, h75]
      decide
    · exact safe86
    · change rule (cell 782 (t+1) 7 7) (cell 782 (t+1) 8 7) (cell 782 (t+1) 6 7) (cell 782 (t+1) 7 8) (cell 782 (t+1) 7 6) = false
      rw [swapCoordinates (t+1) 7 6, swapCoordinates (t+1) 8 7, h77, h76]
      cases cell 782 (t+1) 8 7 <;> decide
  obtain ⟨early, start⟩ := initial
  have all (t : ℕ) (ht : 29 ≤ t) : patch (cell 782 t) ∧ patch (cell 782 (t+1)) := by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨start 29 (.inl rfl), start 30 (.inr rfl)⟩
    | succ t ht ih => exact ⟨ih.2, advance t ht ih.1 ih.2⟩
  intro t ht
  by_cases he : t < 29
  · exact early t ht he
  · exact (all t (by omega)).1.1

end OMA.R_oeis_a284025_R1_H1_R2
