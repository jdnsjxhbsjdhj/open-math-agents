import OMAReductions.R_oeis_a131394_R2_H1_R1

namespace OMA.P_oeis_a131394_R2_H1_R1_H1

open OMA.S_oeis_a131394

private def M : Nat := 2800

private structure CState where
  cur : Nat
  delta : Int
  pos : Nat
  posRev : Nat
  dpos : Nat
  dneg : Nat
  deriving DecidableEq

private def cinit : CState :=
  { cur := 1
    delta := 0
    pos := 1 <<< 1
    posRev := 1 <<< (M - 1)
    dpos := 0
    dneg := 0 }

private def hasBit (mask k : Nat) : Bool :=
  mask.testBit k

private def allBitsSet (x n : Nat) : Bool :=
  let mask := (1 <<< n) - 1
  (x &&& mask) == mask

private def trailingOnes (x : Nat) : Nat :=
  let r := 0
  let (x, r) := if allBitsSet x 1024 then (x >>> 1024, r + 1024) else (x, r)
  let (x, r) := if allBitsSet x 512 then (x >>> 512, r + 512) else (x, r)
  let (x, r) := if allBitsSet x 256 then (x >>> 256, r + 256) else (x, r)
  let (x, r) := if allBitsSet x 128 then (x >>> 128, r + 128) else (x, r)
  let (x, r) := if allBitsSet x 64 then (x >>> 64, r + 64) else (x, r)
  let (x, r) := if allBitsSet x 32 then (x >>> 32, r + 32) else (x, r)
  let (x, r) := if allBitsSet x 16 then (x >>> 16, r + 16) else (x, r)
  let (x, r) := if allBitsSet x 8 then (x >>> 8, r + 8) else (x, r)
  let (x, r) := if allBitsSet x 4 then (x >>> 4, r + 4) else (x, r)
  let (x, r) := if allBitsSet x 2 then (x >>> 2, r + 2) else (x, r)
  let r := if x.testBit 0 then r + 1 else r
  r

private def hStart (delta : Int) : Nat :=
  if delta < 0 then (-delta).toNat + 1 else 1

private def cstep (c : CState) : Option CState :=
  if c.cur > M then none
  else
    let hs := hStart c.delta
    let blockedDown := c.dneg ||| (c.posRev >>> (M - c.cur))
    let lenDown := (c.cur - 1) - hs
    if hs < c.cur - 1 && !allBitsSet (blockedDown >>> hs) lenDown then
      let off := trailingOnes (blockedDown >>> hs)
      let h := hs + off
      if h < c.cur - 1 && !blockedDown.testBit h && allBitsSet (blockedDown >>> hs) off then
        let y := c.cur - h
        some {
          cur := y
          delta := -(h : Int)
          pos := c.pos ||| (1 <<< y)
          posRev := c.posRev ||| (1 <<< (M - y))
          dpos := c.dpos
          dneg := c.dneg ||| (1 <<< h)
        }
      else none
    else
      if hs < c.cur - 1 && !allBitsSet (blockedDown >>> hs) lenDown then none
      else
        let blockedUp := c.dpos ||| (c.pos >>> c.cur)
        let off := trailingOnes (blockedUp >>> 1)
        let h := 1 + off
        let y := c.cur + h
        if y ≤ M && !blockedUp.testBit h && allBitsSet (blockedUp >>> 1) off then
          some {
            cur := y
            delta := (h : Int)
            pos := c.pos ||| (1 <<< y)
            posRev := c.posRev ||| (1 <<< (M - y))
            dpos := c.dpos ||| (1 <<< h)
            dneg := c.dneg
          }
        else none

private def runSteps : Nat → CState → Option CState
  | 0, c => some c
  | k + 1, c =>
    match cstep c with
    | some c' => runSteps k c'
    | none => none

private def runChunks : Nat → Nat → CState → Option CState
  | 0, _, c => some c
  | m + 1, sz, c =>
    match runSteps sz c with
    | some c' => runChunks m sz c'
    | none => none

private def checkTarget : Bool :=
  match runChunks 69 25 cinit with
  | none => false
  | some c1725 =>
    match cstep c1725 with
    | none => false
    | some c1726 =>
      c1725.cur == 1962 &&
      c1726.cur == 2764 &&
      ((c1725.pos >>> 1963) &&& ((1 <<< 300) - 1)) == 0

private theorem checkTarget_eq_true : checkTarget = true := by decide

private lemma testBit_two_pow_sub_one {n k : Nat} (hk : k < n) :
    ((1 <<< n) - 1).testBit k = true := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

private lemma testBit_of_allBitsSet {x n : Nat} (h : allBitsSet x n = true) :
    ∀ k < n, x.testBit k = true := by
  intro k hk
  unfold allBitsSet at h
  simp only [beq_iff_eq] at h
  have hbit := congrArg (fun m => m.testBit k) h
  rw [Nat.testBit_and, testBit_two_pow_sub_one hk, Bool.and_true] at hbit
  exact hbit

private lemma testBit_or_one_shiftLeft (m idx k : Nat) :
    (m ||| (1 <<< idx)).testBit k = (m.testBit k || decide (idx = k)) := by
  rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private def Rel (c : CState) (s : State) : Prop :=
  c.cur = s.current ∧
  c.delta = s.delta ∧
  c.cur ≤ M ∧
  (∀ y, y ∈ s.positions → y ≤ M) ∧
  (∀ y, c.pos.testBit y = true ↔ y ∈ s.positions) ∧
  (∀ y ≤ M, c.posRev.testBit (M - y) = true ↔ y ∈ s.positions) ∧
  (0 : Int) ∈ s.deltas ∧
  (∀ h : Nat, 0 < h → (c.dpos.testBit h = true ↔ (h : Int) ∈ s.deltas)) ∧
  (∀ h : Nat, 0 < h → (c.dneg.testBit h = true ↔ -(h : Int) ∈ s.deltas))

private lemma rel_cinit : Rel cinit (trajectory 0) := by
  refine ⟨rfl, rfl, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    simp only [trajectory, Finset.mem_singleton] at hy
    subst hy; decide
  · intro y
    simp only [cinit, trajectory, Finset.mem_singleton, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq]
    exact eq_comm
  · intro y hy
    simp only [cinit, trajectory, Finset.mem_singleton, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, M] at hy ⊢
    constructor <;> intro h <;> omega
  · simp [trajectory]
  · intro h _
    simp only [cinit, trajectory, Finset.mem_singleton, Nat.zero_testBit, Bool.false_eq_true,
      false_iff]
    omega
  · intro h _
    simp only [cinit, trajectory, Finset.mem_singleton, Nat.zero_testBit, Bool.false_eq_true,
      false_iff]
    omega

private lemma mem_down_iff {c : CState} {s : State} (hrel : Rel c s) {y : Nat} :
    y ∈ down s ↔
      1 < y ∧ y < c.cur ∧
      hStart c.delta ≤ c.cur - y ∧
      (c.dneg ||| (c.posRev >>> (M - c.cur))).testBit (c.cur - y) = false := by
  rcases hrel with ⟨hcur, hdel, hleM, _, _, hposRev, _, _, hdneg⟩
  simp only [down, Finset.mem_filter, Finset.mem_range, ← hcur, ← hdel]
  constructor
  · rintro ⟨hlt, h1, hnotPos, hnotDel, hnegCond⟩
    have hhpos : 0 < c.cur - y := by omega
    have hhs : hStart c.delta ≤ c.cur - y := by
      unfold hStart
      split_ifs with hlt0
      · have := hnegCond hlt0
        omega
      · omega
    refine ⟨h1, hlt, hhs, ?_⟩
    rw [Nat.testBit_or, Nat.testBit_shiftRight]
    have hsub : M - c.cur + (c.cur - y) = M - y := by omega
    rw [hsub]
    have h1' : c.dneg.testBit (c.cur - y) = false := by
      cases hb : c.dneg.testBit (c.cur - y)
      · rfl
      · exfalso
        have hm := (hdneg (c.cur - y) hhpos).mp hb
        have heq : (y : Int) - (c.cur : Int) = -((c.cur - y : Nat) : Int) := by omega
        rw [heq] at hnotDel
        exact hnotDel hm
    have h2' : c.posRev.testBit (M - y) = false := by
      cases hb : c.posRev.testBit (M - y)
      · rfl
      · exfalso
        exact hnotPos ((hposRev y (by omega)).mp hb)
    simp [h1', h2']
  · rintro ⟨h1, hlt, hhs, hbit⟩
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_false_iff] at hbit
    have hsub : M - c.cur + (c.cur - y) = M - y := by omega
    rw [hsub] at hbit
    have hhpos : 0 < c.cur - y := by omega
    refine ⟨hlt, h1, ?_, ?_, ?_⟩
    · intro hm
      have := (hposRev y (by omega)).mpr hm
      rw [hbit.2] at this
      exact Bool.false_ne_true this
    · intro hm
      have heq : (y : Int) - (c.cur : Int) = -((c.cur - y : Nat) : Int) := by omega
      rw [heq] at hm
      have := (hdneg (c.cur - y) hhpos).mpr hm
      rw [hbit.1] at this
      exact Bool.false_ne_true this
    · intro hlt0
      unfold hStart at hhs
      rw [if_pos hlt0] at hhs
      omega

private lemma upOK_iff {c : CState} {s : State} (hrel : Rel c s) {h : Nat} :
    upOK s h ↔ 0 < h ∧ (c.dpos ||| (c.pos >>> c.cur)).testBit h = false := by
  rcases hrel with ⟨hcur, _, _, _, hpos, _, _, hdpos, _⟩
  simp only [upOK, ← hcur]
  constructor
  · rintro ⟨hhpos, hnotDel, hnotPos⟩
    refine ⟨hhpos, ?_⟩
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_false_iff]
    constructor
    · cases hb : c.dpos.testBit h
      · rfl
      · exact False.elim (hnotDel ((hdpos h hhpos).mp hb))
    · cases hb : c.pos.testBit (c.cur + h)
      · rfl
      · exact False.elim (hnotPos ((hpos (c.cur + h)).mp hb))
  · rintro ⟨hhpos, hbit⟩
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_false_iff] at hbit
    refine ⟨hhpos, ?_, ?_⟩
    · intro hm
      have := (hdpos h hhpos).mpr hm
      rw [hbit.1] at this
      exact Bool.false_ne_true this
    · intro hm
      have := (hpos (c.cur + h)).mpr hm
      rw [hbit.2] at this
      exact Bool.false_ne_true this

private lemma rel_cstep {c c' : CState} {s : State} (hrel : Rel c s) (hstep : cstep c = some c') :
    Rel c' (next s) := by
  have hcur := hrel.1
  have hdel := hrel.2.1
  have hleM := hrel.2.2.1
  have hposLe := hrel.2.2.2.1
  have hpos := hrel.2.2.2.2.1
  have hposRev := hrel.2.2.2.2.2.1
  have hzero := hrel.2.2.2.2.2.2.1
  have hdpos := hrel.2.2.2.2.2.2.2.1
  have hdneg := hrel.2.2.2.2.2.2.2.2
  unfold cstep at hstep
  have hnotgt : ¬ c.cur > M := by omega
  rw [if_neg hnotgt] at hstep
  dsimp only at hstep
  set hs := hStart c.delta
  set blockedDown := c.dneg ||| (c.posRev >>> (M - c.cur))
  set lenDown := (c.cur - 1) - hs
  by_cases hcond : (hs < c.cur - 1 && !allBitsSet (blockedDown >>> hs) lenDown) = true
  · rw [if_pos hcond] at hstep
    set off := trailingOnes (blockedDown >>> hs)
    set h := hs + off
    split_ifs at hstep with hok
    · simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      rcases hok with ⟨⟨hhlt, hbit0⟩, hall⟩
      have hhs_pos : 1 ≤ hs := by
        unfold hs hStart
        split_ifs <;> omega
      have hhpos : 0 < h := by omega
      have hy_gt1 : 1 < c.cur - h := by omega
      have hy_lt : c.cur - h < c.cur := by omega
      have hmem : c.cur - h ∈ down s := by
        rw [mem_down_iff hrel]
        have hsub : c.cur - (c.cur - h) = h := by omega
        rw [hsub]
        exact ⟨hy_gt1, hy_lt, by omega, hbit0⟩
      have hne : (down s).Nonempty := ⟨c.cur - h, hmem⟩
      have hmax : (down s).max' hne = c.cur - h := by
        apply le_antisymm
        · apply Finset.max'_le
          intro y hy
          rw [mem_down_iff hrel] at hy
          by_contra hgt
          push Not at hgt
          have hk_lt : (c.cur - y) - hs < off := by omega
          have hset := testBit_of_allBitsSet hall ((c.cur - y) - hs) hk_lt
          rw [Nat.testBit_shiftRight] at hset
          have hadd : hs + (c.cur - y - hs) = c.cur - y := by omega
          rw [hadd, hy.2.2.2] at hset
          exact Bool.false_ne_true hset
        · exact Finset.le_max' (down s) (c.cur - h) hmem
      have htarget : target s = c.cur - h := by
        unfold target
        rw [dif_pos hne, hmax]
      have hdelta_eq : ((c.cur - h : Nat) : Int) - (s.current : Int) = -(h : Int) := by omega
      refine ⟨?_, ?_, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [next, htarget]
      · simp [next, htarget, hdelta_eq]
      · intro y hy
        simp only [next, htarget, Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · omega
        · exact hposLe y hy
      · intro y
        simp only [next, htarget, Finset.mem_insert, testBit_or_one_shiftLeft, Bool.or_eq_true,
          decide_eq_true_eq, hpos y]
        exact ⟨fun h => h.elim Or.inr (fun he => Or.inl he.symm),
               fun h => h.elim (fun he => Or.inr he.symm) Or.inl⟩
      · intro y hyM
        simp only [next, htarget, Finset.mem_insert, testBit_or_one_shiftLeft, Bool.or_eq_true,
          decide_eq_true_eq, hposRev y hyM]
        constructor
        · rintro (h' | h')
          · exact Or.inr h'
          · exact Or.inl (by omega)
        · rintro (rfl | h')
          · exact Or.inr rfl
          · exact Or.inl h'
      · simp [next, hzero]
      · intro k hk
        simp only [next, htarget, hdelta_eq, Finset.mem_insert, hdpos k hk]
        constructor
        · intro h'; exact Or.inr h'
        · rintro (heq | h')
          · omega
          · exact h'
      · intro k hk
        simp only [next, htarget, hdelta_eq, Finset.mem_insert, testBit_or_one_shiftLeft,
          Bool.or_eq_true, decide_eq_true_eq, hdneg k hk]
        constructor
        · rintro (h' | rfl)
          · exact Or.inr h'
          · exact Or.inl rfl
        · rintro (heq | h')
          · exact Or.inr (by omega)
          · exact Or.inl h'
  · rw [if_neg hcond, if_neg hcond] at hstep
    set blockedUp := c.dpos ||| (c.pos >>> c.cur)
    set off := trailingOnes (blockedUp >>> 1)
    set h := 1 + off
    set y := c.cur + h
    split_ifs at hstep with hok
    · simp only [Option.some.injEq] at hstep
      subst hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
      rcases hok with ⟨⟨hyM, hbit0⟩, hall⟩
      have hdownEmpty : ¬ (down s).Nonempty := by
        rintro ⟨z, hz⟩
        rw [mem_down_iff hrel] at hz
        have hlt : hs < c.cur - 1 := by omega
        have hallDown : allBitsSet (blockedDown >>> hs) lenDown = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
          by_contra hne
          have hf : allBitsSet (blockedDown >>> hs) lenDown = false := by
            cases hb : allBitsSet (blockedDown >>> hs) lenDown <;> simp_all
          exact hcond ⟨hlt, hf⟩
        have hk_lt : (c.cur - z) - hs < lenDown := by omega
        have hset := testBit_of_allBitsSet hallDown ((c.cur - z) - hs) hk_lt
        rw [Nat.testBit_shiftRight] at hset
        have hadd : hs + (c.cur - z - hs) = c.cur - z := by omega
        rw [hadd, hz.2.2.2] at hset
        exact Bool.false_ne_true hset
      have hup_h : upOK s h := (upOK_iff hrel).mpr ⟨by omega, hbit0⟩
      have hmin : ∀ k < h, ¬ upOK s k := by
        intro k hk hupk
        rw [upOK_iff hrel] at hupk
        have hk_lt : k - 1 < off := by omega
        have hset := testBit_of_allBitsSet hall (k - 1) hk_lt
        rw [Nat.testBit_shiftRight] at hset
        have hadd : 1 + (k - 1) = k := by omega
        rw [hadd, hupk.2] at hset
        exact Bool.false_ne_true hset
      have hsInf : sInf {k | upOK s k} = h := by
        apply le_antisymm
        · exact Nat.sInf_le hup_h
        · exact le_csInf ⟨h, hup_h⟩ (fun k hk => not_lt.mp fun hlt => hmin k hlt hk)
      have htarget : target s = y := by
        unfold target
        rw [dif_neg hdownEmpty, hsInf, ← hcur]
      have hdelta_eq : (y : Int) - (s.current : Int) = (h : Int) := by omega
      refine ⟨?_, ?_, hyM, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [next, htarget]
      · simp [next, htarget, hdelta_eq]
      · intro z hz
        simp only [next, htarget, Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · exact hyM
        · exact hposLe z hz
      · intro z
        simp only [next, htarget, Finset.mem_insert, testBit_or_one_shiftLeft, Bool.or_eq_true,
          decide_eq_true_eq, hpos z]
        exact ⟨fun h => h.elim Or.inr (fun he => Or.inl he.symm),
               fun h => h.elim (fun he => Or.inr he.symm) Or.inl⟩
      · intro z hzM
        simp only [next, htarget, Finset.mem_insert, testBit_or_one_shiftLeft, Bool.or_eq_true,
          decide_eq_true_eq, hposRev z hzM]
        constructor
        · rintro (h' | h')
          · exact Or.inr h'
          · exact Or.inl (by omega)
        · rintro (rfl | h')
          · exact Or.inr rfl
          · exact Or.inl h'
      · simp [next, hzero]
      · intro k hk
        simp only [next, htarget, hdelta_eq, Finset.mem_insert, testBit_or_one_shiftLeft,
          Bool.or_eq_true, decide_eq_true_eq, hdpos k hk]
        constructor
        · rintro (h' | rfl)
          · exact Or.inr h'
          · exact Or.inl rfl
        · rintro (heq | h')
          · exact Or.inr (by omega)
          · exact Or.inl h'
      · intro k hk
        simp only [next, htarget, hdelta_eq, Finset.mem_insert, hdneg k hk]
        constructor
        · intro h'; exact Or.inr h'
        · rintro (heq | h')
          · omega
          · exact h'

private lemma rel_runSteps : ∀ n c s c', Rel c s → runSteps n c = some c' →
    Rel c' (Nat.iterate next n s)
  | 0, _, _, _, hrel, h => by
    simp only [runSteps, Option.some.injEq] at h
    subst h
    exact hrel
  | n + 1, c, s, c', hrel, h => by
    unfold runSteps at h
    cases hs : cstep c with
    | none => simp [hs] at h
    | some c1 =>
      rw [hs] at h
      have hrel1 := rel_cstep hrel hs
      have ih := rel_runSteps n c1 (next s) c' hrel1 h
      rwa [Function.iterate_succ_apply]

private lemma rel_runChunks : ∀ m sz c s c', Rel c s → runChunks m sz c = some c' →
    Rel c' (Nat.iterate next (m * sz) s)
  | 0, _, _, _, _, hrel, h => by
    simp only [runChunks, Option.some.injEq, Nat.zero_mul] at h ⊢
    subst h
    exact hrel
  | m + 1, sz, c, s, c', hrel, h => by
    unfold runChunks at h
    cases hs : runSteps sz c with
    | none => simp [hs] at h
    | some c1 =>
      rw [hs] at h
      have hrel1 := rel_runSteps sz c s c1 hrel hs
      have ih := rel_runChunks m sz c1 (Nat.iterate next sz s) c' hrel1 h
      rw [← Function.iterate_add_apply, show m * sz + sz = (m + 1) * sz by ring] at ih
      exact ih

private lemma trajectory_eq_iterate (n : Nat) :
    trajectory n = Nat.iterate next n (trajectory 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trajectory, ih, Function.iterate_succ_apply']

private lemma a_mem_positions : ∀ n i, i ≤ n → a i ∈ (trajectory n).positions := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [a, trajectory]
  | succ n ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · simp [a, trajectory, next]
    · simp only [trajectory, next, Finset.mem_insert]
      exact Or.inr (ih i (by omega))

private lemma h1_of_rel (n : Nat) (c c' : CState)
    (hrel : Rel c (trajectory n)) (hrel' : Rel c' (trajectory (n + 1)))
    (hc : c.cur = 1962) (hc' : c'.cur = 2764)
    (hgap : ((c.pos >>> 1963) &&& ((1 <<< 300) - 1)) = 0) :
    OMA.R_oeis_a131394_R2_H1_R1.H1 := by
  have han : a n = 1962 := by
    change (trajectory n).current = 1962
    rw [← hrel.1, hc]
  have han1 : a (n + 1) = 2764 := by
    change (trajectory (n + 1)).current = 2764
    rw [← hrel'.1, hc']
  intro k hklo hkhi
  refine ⟨n, ?_, ?_⟩
  · rw [han, han1]; omega
  · intro i hi
    rw [han]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hgt, hle⟩
    have hmem := a_mem_positions n i hi
    have hbit := (hrel.2.2.2.2.1 (a i)).mpr hmem
    have hidx : a i - 1963 < 300 := by omega
    have hzero := congrArg (fun m => m.testBit (a i - 1963)) hgap
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_two_pow_sub_one hidx,
      Bool.and_true, Nat.zero_testBit] at hzero
    have hadd : 1963 + (a i - 1963) = a i := by omega
    rw [hadd, hbit] at hzero
    exact Bool.noConfusion hzero

theorem main_aux : OMA.R_oeis_a131394_R2_H1_R1.H1 := by
  have hchk := checkTarget_eq_true
  unfold checkTarget at hchk
  cases hr : runChunks 69 25 cinit with
  | none => simp [hr] at hchk
  | some c1725 =>
    rw [hr] at hchk
    dsimp only at hchk
    cases hs : cstep c1725 with
    | none => simp [hs] at hchk
    | some c1726 =>
      rw [hs] at hchk
      dsimp only at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hc1725, hc1726⟩, hgap⟩
      have hrel1725 : Rel c1725 (trajectory (69 * 25)) := by
        rw [trajectory_eq_iterate]
        exact rel_runChunks 69 25 cinit (trajectory 0) c1725 rel_cinit hr
      have hrel1726 : Rel c1726 (trajectory (69 * 25 + 1)) := rel_cstep hrel1725 hs
      exact h1_of_rel (69 * 25) c1725 c1726 hrel1725 hrel1726 hc1725 hc1726 hgap

end OMA.P_oeis_a131394_R2_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a131394_R2_H1_R1.H1 :=
  OMA.P_oeis_a131394_R2_H1_R1_H1.main_aux
