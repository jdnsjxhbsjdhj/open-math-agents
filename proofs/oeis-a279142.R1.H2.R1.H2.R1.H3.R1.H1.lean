import OMAReductions.R_oeis_a279142_R1_H2_R1_H2_R1_H3_R1

-- Proof of oeis-a279142.R1.H2.R1.H2.R1.H3.R1.H1
-- Symmetric octant Nat-bitboard simulation on the exact causal cone for 12 <= t <= 312.

namespace OMA.P_oeis_a279142_R1_H2_R1_H2_R1_H3_R1_H1

open OMA.S_oeis_a279142

private def stepBool (c e w n s : Bool) : Bool :=
  ((!c) && !(e || w || n || s)) || (c && xor e (xor w (xor n s)))

private lemma stepBool_eq (c e w n s : Bool) :
    (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      stepBool c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

private lemma cell137_step (t : ℕ) (i j : ℤ) :
    cell 137 (t + 1) i j =
      stepBool (cell 137 t i j) (cell 137 t (i + 1) j) (cell 137 t (i - 1) j)
        (cell 137 t i (j + 1)) (cell 137 t i (j - 1)) :=
  stepBool_eq _ _ _ _ _

private lemma cell137_neg_fst (t : ℕ) (i j : ℤ) :
    cell 137 t (-i) j = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -i + 1 = -(i - 1) by omega, show -i - 1 = -(i + 1) by omega,
      ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

private lemma cell137_neg_snd (t : ℕ) (i j : ℤ) :
    cell 137 t i (-j) = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -j + 1 = -(j - 1) by omega, show -j - 1 = -(j + 1) by omega,
      ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

private lemma cell137_comm (t : ℕ) (i j : ℤ) :
    cell 137 t j i = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

private lemma cell137_ext (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 137 t i j = decide (t % 2 = 1) := by
  induction t generalizing i j with
  | zero =>
    have h0 : ¬(i = 0 ∧ j = 0) := by omega
    simp [cell, h0]
  | succ t ih =>
    rw [cell137_step, ih i j (by omega), ih (i + 1) j (by omega),
      ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · have ht1 : (t + 1) % 2 = 1 := by omega
      simp [stepBool, ht, ht1]
    · have ht1 : (t + 1) % 2 = 0 := by omega
      simp [stepBool, ht, ht1]

private def maskOf (w : ℕ) : ℕ := (1 <<< w) - 1

private lemma testBit_maskOf (w x : ℕ) :
    (maskOf w).testBit x = decide (x < w) := by
  unfold maskOf
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private lemma testBit_one_shiftLeft (k x : ℕ) :
    (1 <<< k).testBit x = decide (x = k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : x = k
  · simp [h]
  · simp [h, Ne.symm h]

private def stepRowDiag (y c n s : ℕ) (bg : Bool) (w : ℕ) : ℕ :=
  let mask := maskOf w
  let e := ((c >>> 1) &&& maskOf (w - 1)) ||| (if bg then 1 <<< (w - 1) else 0)
  let dm := 1 <<< y
  let nEff := (n &&& (mask ^^^ dm)) ||| (e &&& dm)
  let wEff := if y = 0 then ((c <<< 1) &&& mask) ||| ((c >>> 1) &&& 1)
              else ((c <<< 1) &&& (mask ^^^ dm)) ||| (s &&& dm)
  let sEff := if y = 0 then (s &&& (mask ^^^ 1)) ||| (e &&& 1) else s
  let or4 := e ||| wEff ||| nEff ||| sEff
  let xor4 := e ^^^ wEff ^^^ nEff ^^^ sEff
  (((mask ^^^ c) &&& (mask ^^^ or4)) ||| (c &&& xor4)) &&& mask

private lemma testBit_stepRowDiag (y c n s : ℕ) (bg : Bool) (w x : ℕ)
    (hw : 2 ≤ w) (hyx : y ≤ x) (hxw : x + 1 < w) :
    (stepRowDiag y c n s bg w).testBit x =
      stepBool (c.testBit x)
        (c.testBit (x + 1))
        (if x = y then (if y = 0 then c.testBit 1 else s.testBit y) else c.testBit (x - 1))
        (if x = y then c.testBit (x + 1) else n.testBit x)
        (if y = 0 ∧ x = 0 then c.testBit 1 else s.testBit x) := by
  have hm : (maskOf w).testBit x = true := by simp [testBit_maskOf]; omega
  have he : (((c >>> 1) &&& maskOf (w - 1)) ||| (if bg then 1 <<< (w - 1) else 0)).testBit x =
      c.testBit (x + 1) := by
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, testBit_maskOf]
    have hlt' : x < w - 1 := by omega
    cases bg
    · simp [hlt', Nat.add_comm]
    · simp [hlt', Nat.add_comm]
      intro hle; omega
  have hn : ((n &&& (maskOf w ^^^ (1 <<< y))) |||
      ((((c >>> 1) &&& maskOf (w - 1)) ||| (if bg then 1 <<< (w - 1) else 0)) &&& (1 <<< y))).testBit x =
      (if x = y then c.testBit (x + 1) else n.testBit x) := by
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hm, testBit_one_shiftLeft, he]
    by_cases h : x = y <;> simp [h]
  have hw' : (if y = 0 then ((c <<< 1) &&& maskOf w) ||| ((c >>> 1) &&& 1)
      else ((c <<< 1) &&& (maskOf w ^^^ (1 <<< y))) ||| (s &&& (1 <<< y))).testBit x =
      (if x = y then (if y = 0 then c.testBit 1 else s.testBit y) else c.testBit (x - 1)) := by
    by_cases hy0 : y = 0
    · subst hy0
      simp only [ite_true, Nat.testBit_or, Nat.testBit_and, hm, Bool.and_true, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have h1 : (1 : ℕ).testBit x = false := by
          simpa [hx0] using testBit_one_shiftLeft 0 x
        have hx1 : 1 ≤ x := by omega
        simp [hx0, hx1, h1]
    · simp only [hy0, ite_false, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hm,
        Nat.testBit_shiftLeft]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hx1 : 1 ≤ x := by omega
        have htb : (1 : ℕ).testBit (x - y) = false := by
          rw [show (1 : ℕ) = 1 <<< 0 by rfl, testBit_one_shiftLeft]
          simp [show x - y ≠ 0 by omega]
        simp [hxy, hx1, htb]
  have hs' : (if y = 0 then (s &&& (maskOf w ^^^ 1)) |||
      ((((c >>> 1) &&& maskOf (w - 1)) ||| (if bg then 1 <<< (w - 1) else 0)) &&& 1) else s).testBit x =
      (if y = 0 ∧ x = 0 then c.testBit 1 else s.testBit x) := by
    by_cases hy0 : y = 0
    · subst hy0
      simp only [ite_true, true_and, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hm, he]
      have h1 : (1 : ℕ).testBit x = decide (x = 0) := by
        simpa using testBit_one_shiftLeft 0 x
      by_cases hx0 : x = 0
      · subst hx0; simp [h1]
      · simp [hx0, h1]
    · simp [hy0]
  unfold stepRowDiag
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hm, Bool.and_true,
    Bool.true_xor, he, hn, hw', hs']
  have hbool : ∀ a b d f g : Bool,
      ((!a && !(((b || d) || f) || g)) || (a && (((b ^^ d) ^^ f) ^^ g))) =
        stepBool a b d f g := by
    intro a b d f g; cases a <;> cases b <;> cases d <;> cases f <;> cases g <;> rfl
  exact hbool _ _ _ _ _

private def padRow (r valid w : ℕ) (bg : Bool) : ℕ :=
  let vm := maskOf valid
  if bg then (r &&& vm) ||| (maskOf w ^^^ vm)
  else r &&& vm

private lemma testBit_padRow (r valid w : ℕ) (bg : Bool) (x : ℕ) (hxw : x < w) :
    (padRow r valid w bg).testBit x = if x < valid then r.testBit x else bg := by
  unfold padRow
  cases bg
  · simp only [Bool.false_eq_true, ite_false, Nat.testBit_and, testBit_maskOf]
    by_cases hv : x < valid <;> simp [hv]
  · simp only [ite_true, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, testBit_maskOf, hxw,
      decide_true]
    by_cases hv : x < valid <;> simp [hv]

private def rad (t : ℕ) : ℕ := min t (321 - t)

private def getPadded (rows : List ℕ) (rCur w : ℕ) (bg : Bool) (y : ℕ) : ℕ :=
  if y ≤ rCur then padRow (rows.getD y 0) (rCur - y + 1) w bg
  else if bg then maskOf w else 0

private lemma testBit_getPadded (rows : List ℕ) (t : ℕ) (ht : t < 312)
    (hinv : ∀ x y : ℕ, y ≤ x → x + y ≤ rad t →
      (rows.getD y 0).testBit x = cell 137 t (x : ℤ) (y : ℤ))
    (x y : ℕ) (hyx : y ≤ x) (hxy : x + y ≤ rad (t + 1) + 1) :
    (getPadded rows (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) y).testBit x =
      cell 137 t (x : ℤ) (y : ℤ) := by
  have hxw : x < rad (t + 1) + 2 := by omega
  unfold getPadded
  by_cases hyr : y ≤ rad t
  · simp only [hyr, ite_true]
    rw [testBit_padRow _ _ _ _ _ hxw]
    by_cases hv : x < rad t - y + 1
    · simp only [hv, ite_true]
      exact hinv x y hyx (by omega)
    · simp only [hv, ite_false]
      have hgt : t < x + y := by unfold rad at *; omega
      exact (cell137_ext t x y (by omega)).symm
  · simp only [hyr, ite_false]
    have hgt : t < x + y := by unfold rad at *; omega
    have hext := cell137_ext t x y (by omega)
    cases hbg : decide (t % 2 = 1)
    · simpa [hbg] using hext.symm
    · simp only [ite_true, testBit_maskOf, hxw, decide_true]
      simpa [hbg] using hext.symm

private def goRows (rows : List ℕ) (rCur w : ℕ) (bg : Bool) (y sPrev cCur : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let nNext := getPadded rows rCur w bg (y + 1)
    stepRowDiag y cCur nNext sPrev bg w :: goRows rows rCur w bg (y + 1) cCur nNext k

private lemma getD_goRows (rows : List ℕ) (rCur w : ℕ) (bg : Bool)
    (y sPrev cCur k i : ℕ) (hi : i < k)
    (hc : cCur = getPadded rows rCur w bg y) :
    (goRows rows rCur w bg y sPrev cCur k).getD i 0 =
      stepRowDiag (y + i)
        (getPadded rows rCur w bg (y + i))
        (getPadded rows rCur w bg (y + i + 1))
        (if i = 0 then sPrev else getPadded rows rCur w bg (y + i - 1))
        bg w := by
  induction k generalizing y sPrev cCur i with
  | zero => omega
  | succ k ih =>
    unfold goRows
    cases i with
    | zero =>
      simp [hc]
    | succ i' =>
      simp only [List.getD_cons_succ, Nat.succ_ne_zero, ite_false]
      have h := ih (y + 1) cCur (getPadded rows rCur w bg (y + 1)) i' (by omega) rfl
      rw [h]
      by_cases hi0 : i' = 0
      · subst hi0; simp [hc]
      · simp [hi0, show y + 1 + i' = y + (i' + 1) by omega]

private def simStep (t : ℕ) (rows : List ℕ) : List ℕ :=
  let rCur := rad t
  let rNext := rad (t + 1)
  let w := rNext + 2
  let bg := decide (t % 2 = 1)
  goRows rows rCur w bg 0 (getPadded rows rCur w bg 1) (getPadded rows rCur w bg 0) (rNext / 2 + 1)

private def simState : ℕ → List ℕ
  | 0 => [1]
  | t + 1 => simStep t (simState t)

private lemma simState_correct (t : ℕ) (ht : t ≤ 312) :
    ∀ x y : ℕ, y ≤ x → x + y ≤ rad t →
      ((simState t).getD y 0).testBit x = cell 137 t (x : ℤ) (y : ℤ) := by
  induction t with
  | zero =>
    intro x y hyx hxy
    have hx0 : x = 0 := by unfold rad at hxy; omega
    have hy0 : y = 0 := by omega
    subst hx0 hy0
    simp [simState, cell]
  | succ t ih =>
    have ht' : t < 312 := by omega
    have hinv := ih (by omega)
    intro x y hyx hxy
    have hyk : y < rad (t + 1) / 2 + 1 := by omega
    have hw : 2 ≤ rad (t + 1) + 2 := by omega
    have hxw : x + 1 < rad (t + 1) + 2 := by omega
    unfold simState simStep
    have hrow := getD_goRows (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1))
      0 (getPadded (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) 1)
      (getPadded (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) 0)
      (rad (t + 1) / 2 + 1) y hyk rfl
    rw [hrow]
    simp only [Nat.zero_add]
    rw [testBit_stepRowDiag y _ _ _ _ _ x hw hyx hxw]
    rw [cell137_step]
    have hgp := testBit_getPadded (simState t) t ht' hinv
    have hc : (getPadded (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) y).testBit x =
        cell 137 t (x : ℤ) (y : ℤ) := hgp x y hyx (by omega)
    have he : (getPadded (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) y).testBit (x + 1) =
        cell 137 t ((x : ℤ) + 1) (y : ℤ) := by
      have := hgp (x + 1) y (by omega) (by omega)
      simpa [Nat.cast_add] using this
    have hw_eq : (if x = y then
          (if y = 0 then (getPadded (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) y).testBit 1
           else (if y = 0 then getPadded (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) 1
                 else getPadded (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) (y - 1)).testBit y)
        else (getPadded (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) y).testBit (x - 1)) =
        cell 137 t ((x : ℤ) - 1) (y : ℤ) := by
      by_cases hxyeq : x = y
      · subst hxyeq
        by_cases hy0 : x = 0
        · subst hy0
          simp only [ite_true]
          have := hgp 1 0 (by omega) (by omega)
          rw [this]
          simpa using (cell137_neg_fst t 1 0).symm
        · simp only [ite_true, hy0, ite_false]
          have := hgp x (x - 1) (by omega) (by omega)
          rw [this, cell137_comm]
          congr 1; omega
      · simp only [hxyeq, ite_false]
        have := hgp (x - 1) y (by omega) (by omega)
        rw [this]
        congr 1; omega
    have hn_eq : (if x = y then
          (getPadded (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) y).testBit (x + 1)
        else (getPadded (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) (y + 1)).testBit x) =
        cell 137 t (x : ℤ) ((y : ℤ) + 1) := by
      by_cases hxyeq : x = y
      · subst hxyeq
        simp only [ite_true]
        have := hgp (x + 1) x (by omega) (by omega)
        rw [this, cell137_comm]
        simp [Nat.cast_add]
      · simp only [hxyeq, ite_false]
        have := hgp x (y + 1) (by omega) (by omega)
        simpa [Nat.cast_add] using this
    have hs_eq : (if y = 0 ∧ x = 0 then
          (getPadded (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) y).testBit 1
        else (if y = 0 then getPadded (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) 1
              else getPadded (simState t) (rad t) (rad (t + 1) + 2) (decide (t % 2 = 1)) (y - 1)).testBit x) =
        cell 137 t (x : ℤ) ((y : ℤ) - 1) := by
      by_cases hy0 : y = 0
      · subst hy0
        by_cases hx0 : x = 0
        · subst hx0
          simp only [and_self, ite_true]
          have := hgp 1 0 (by omega) (by omega)
          rw [this]
          change cell 137 t (1 : ℤ) (0 : ℤ) = cell 137 t (0 : ℤ) ((0 : ℤ) - 1)
          rw [show (0 : ℤ) - 1 = -(1 : ℤ) by omega, cell137_neg_snd, cell137_comm]
        · simp only [true_and, hx0, ite_false, ite_true]
          have := hgp x 1 (by omega) (by omega)
          rw [this]
          simpa using (cell137_neg_snd t x 1).symm
      · simp only [hy0, false_and, ite_false]
        have := hgp x (y - 1) (by omega) (by omega)
        rw [this]
        congr 1; omega
    rw [hs_eq, hn_eq, hw_eq, hc, he]

private def runChunk : ℕ → List ℕ → ℕ → List ℕ × Bool
  | 0, rows, _ => (rows, true)
  | k + 1, rows, t =>
    let ok := if 12 ≤ t && t % 3 == 0 then !((rows.getD 0 0).testBit 9) else true
    let (r', rest) := runChunk k (simStep t rows) (t + 1)
    (r', ok && rest)

private lemma runChunk_spec (k t : ℕ) (rows : List ℕ) (hr : rows = simState t) :
    (runChunk k rows t).1 = simState (t + k) ∧
    ((runChunk k rows t).2 = true →
      ∀ s : ℕ, t ≤ s → s < t + k → 12 ≤ s → s % 3 = 0 →
        ((simState s).getD 0 0).testBit 9 = false) := by
  induction k generalizing t rows with
  | zero =>
    subst hr
    exact ⟨rfl, fun _ s h1 h2 => by omega⟩
  | succ k ih =>
    subst hr
    unfold runChunk
    have hih := ih (t + 1) (simStep t (simState t)) rfl
    refine ⟨by simpa [simState, show t + 1 + k = t + (k + 1) by omega] using hih.1, ?_⟩
    intro hok s hs1 hs2 hs12 hs3
    simp only [Bool.and_eq_true] at hok
    by_cases hst : s = t
    · subst hst
      have h := hok.1
      rw [if_pos ⟨by simpa using hs12, by simpa using hs3⟩] at h
      simpa using h
    · exact hih.2 hok.2 s (by omega) (by omega) hs12 hs3

private def checkAll : Bool :=
  let (r, ok0) := runChunk 39 [1] 0
  let (r, ok1) := runChunk 39 r 39
  let (r, ok2) := runChunk 39 r 78
  let (r, ok3) := runChunk 39 r 117
  let (r, ok4) := runChunk 39 r 156
  let (r, ok5) := runChunk 39 r 195
  let (r, ok6) := runChunk 39 r 234
  let (_, ok7) := runChunk 40 r 273
  ok0 && ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma checkAll_eq_true : checkAll = true := by rfl

private lemma h1_proved : OMA.R_oeis_a279142_R1_H2_R1_H2_R1_H3_R1.H1 := by
  have hc := checkAll_eq_true
  unfold checkAll at hc
  simp only [Bool.and_eq_true] at hc
  have s0 := runChunk_spec 39 0 [1] rfl
  have s1 := runChunk_spec 39 39 _ s0.1
  have s2 := runChunk_spec 39 78 _ s1.1
  have s3 := runChunk_spec 39 117 _ s2.1
  have s4 := runChunk_spec 39 156 _ s3.1
  have s5 := runChunk_spec 39 195 _ s4.1
  have s6 := runChunk_spec 39 234 _ s5.1
  have s7 := runChunk_spec 40 273 _ s6.1
  intro t hlo hhi hmod
  have hbit : ((simState t).getD 0 0).testBit 9 = false := by
    by_cases h0 : t < 39
    · exact s0.2 hc.1.1.1.1.1.1.1 t (by omega) h0 hlo hmod
    by_cases h1 : t < 78
    · exact s1.2 hc.1.1.1.1.1.1.2 t (by omega) h1 hlo hmod
    by_cases h2 : t < 117
    · exact s2.2 hc.1.1.1.1.1.2 t (by omega) h2 hlo hmod
    by_cases h3 : t < 156
    · exact s3.2 hc.1.1.1.1.2 t (by omega) h3 hlo hmod
    by_cases h4 : t < 195
    · exact s4.2 hc.1.1.1.2 t (by omega) h4 hlo hmod
    by_cases h5 : t < 234
    · exact s5.2 hc.1.1.2 t (by omega) h5 hlo hmod
    by_cases h6 : t < 273
    · exact s6.2 hc.1.2 t (by omega) h6 hlo hmod
    · exact s7.2 hc.2 t (by omega) (by omega) hlo hmod
  have hcorr := simState_correct t hhi 9 0 (by omega) (by unfold rad; omega)
  simpa using hcorr.symm.trans hbit

end OMA.P_oeis_a279142_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a279142_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_oeis_a279142_R1_H2_R1_H2_R1_H3_R1_H1.h1_proved
