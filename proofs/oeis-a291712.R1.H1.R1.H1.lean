-- Credit: @ordinarybob
import OMAReductions.R_oeis_a291712_R1_H1_R1
import Mathlib

namespace OMA.P_oeis_a291712_R1_H1_R1_H1

open OMA.S_oeis_a291712

structure State where
  len : ℕ
  last : ℕ
  pairs : ℕ
  evenMask : ℕ
  oddMask : ℕ
  deriving DecidableEq

def clearBit (x v : ℕ) : ℕ :=
  if x.testBit v then x ^^^ (1 <<< v) else x

def okFast (st : State) (m : ℕ) : Bool :=
  (1 ≤ m) &&
  !(st.pairs.testBit (64 * st.last + m)) &&
  !(if st.len % 2 == 0 then st.evenMask.testBit m else st.oddMask.testBit m)

def stepState (st : State) (v : ℕ) : State :=
  let pairs' := if st.len == 0 then st.pairs else st.pairs ||| (1 <<< (64 * st.last + v))
  if st.len % 2 == 0 then
    ⟨st.len + 1, v, pairs', st.evenMask ||| (1 <<< v), clearBit st.oddMask v⟩
  else
    ⟨st.len + 1, v, pairs', clearBit st.evenMask v, st.oddMask ||| (1 <<< v)⟩

def nextVal (st : State) (v : ℕ) : Bool :=
  (v < 64) && okFast st v && (List.range v).all (fun m => !okFast st m)

def runChunk (st : State) : List ℕ → Option State
  | [] => some st
  | v :: vs => if nextVal st v then runChunk (stepState st v) vs else none

lemma testBit_one_shiftLeft (m k : ℕ) : (1 <<< m).testBit k = decide (k = m) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hm : k = m
  · subst hm; simp
  · by_cases hle : m ≤ k
    · have hpos : 1 ≤ k - m := by omega
      have htb : (1 : ℕ).testBit (k - m) = false := by
        apply Nat.testBit_lt_two_pow
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k - m) := Nat.pow_le_pow_right (by norm_num) hpos
      simp [hm, hle, htb]
    · simp [hm, hle]

lemma testBit_setBit (x v k : ℕ) :
    (x ||| (1 <<< v)).testBit k = (x.testBit k || decide (k = v)) := by
  rw [Nat.testBit_lor, testBit_one_shiftLeft]

lemma testBit_clearBit (x v k : ℕ) :
    (clearBit x v).testBit k = (x.testBit k && decide (k ≠ v)) := by
  unfold clearBit
  by_cases hkv : k = v
  · subst hkv
    split_ifs with h
    · rw [Nat.testBit_xor, testBit_one_shiftLeft, h]; simp
    · simp [h]
  · split_ifs with h
    · rw [Nat.testBit_xor, testBit_one_shiftLeft]; simp [hkv]
    · simp [hkv]

def Inv (l : List ℕ) (st : State) : Prop :=
  st.len = l.length ∧
  st.last = l.getLastD 0 ∧
  (∀ x < 64, ∀ y < 64, st.pairs.testBit (64 * x + y) = true ↔
    ∃ i, i + 1 < l.length ∧ l.getD i 0 = x ∧ l.getD (i + 1) 0 = y) ∧
  (∀ m < 64, st.evenMask.testBit m = true ↔
    ∃ i, i < l.length ∧ l.getD i 0 = m ∧
      (∀ j, i < j → j < l.length → l.getD j 0 ≠ m) ∧ i % 2 = 0) ∧
  (∀ m < 64, st.oddMask.testBit m = true ↔
    ∃ i, i < l.length ∧ l.getD i 0 = m ∧
      (∀ j, i < j → j < l.length → l.getD j 0 ≠ m) ∧ i % 2 = 1) ∧
  (∀ i < l.length, l.getD i 0 < 64)

lemma inv_nil : Inv [] ⟨0, 0, 0, 0, 0⟩ := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro x _ y _; simp
  · intro m _; simp
  · intro m _; simp
  · intro i hi; simp at hi

lemma getLastD_eq_getD : ∀ {l : List ℕ}, 0 < l.length →
    l.getLastD 0 = l.getD (l.length - 1) 0
  | [], hl => by simp at hl
  | [a], _ => rfl
  | _ :: b :: t, _ => by
    have ih := getLastD_eq_getD (l := b :: t) (by simp)
    simpa [List.getLastD, List.getD] using ih

lemma inv_last_lt {l : List ℕ} {st : State} (hinv : Inv l st) : st.last < 64 := by
  obtain ⟨_, hlast, _, _, _, hbd⟩ := hinv
  rw [hlast]
  by_cases hl : 0 < l.length
  · rw [getLastD_eq_getD hl]
    exact hbd (l.length - 1) (by omega)
  · have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp

lemma okFast_iff_Ok {l : List ℕ} {st : State} (hinv : Inv l st) {m : ℕ} (hm : m < 64) :
    okFast st m = true ↔ Ok l m := by
  have hlast_lt : st.last < 64 := inv_last_lt hinv
  obtain ⟨hlen, hlast, hpairs, heven, hodd, _⟩ := hinv
  unfold okFast Ok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hm1, hnp⟩, hpar⟩
    refine ⟨hm1, ?_, ?_⟩
    · intro i hi heq
      have hx : l.getD i 0 = st.last := by
        have := congrArg Prod.fst heq; rw [hlast]; exact this
      have hy : l.getD (i + 1) 0 = m := congrArg Prod.snd heq
      have htrue : st.pairs.testBit (64 * st.last + m) = true :=
        (hpairs st.last hlast_lt m hm).mpr ⟨i, hi, hx, hy⟩
      rw [hnp] at htrue
      exact Bool.false_ne_true htrue
    · intro i hi him hlast_occ hmod
      by_cases h0 : st.len % 2 = 0
      · have h0b : (st.len % 2 == 0) = true := by simpa using h0
        rw [if_pos h0b] at hpar
        have hi0 : i % 2 = 0 := by omega
        have htrue : st.evenMask.testBit m = true :=
          (heven m hm).mpr ⟨i, hi, him, hlast_occ, hi0⟩
        rw [hpar] at htrue
        exact Bool.false_ne_true htrue
      · have h0b : (st.len % 2 == 0) = false := by simp [h0]
        rw [h0b, if_neg Bool.false_ne_true] at hpar
        have hi1 : i % 2 = 1 := by omega
        have htrue : st.oddMask.testBit m = true :=
          (hodd m hm).mpr ⟨i, hi, him, hlast_occ, hi1⟩
        rw [hpar] at htrue
        exact Bool.false_ne_true htrue
  · rintro ⟨hm1, hnp, hpar⟩
    refine ⟨⟨hm1, ?_⟩, ?_⟩
    · cases hb : st.pairs.testBit (64 * st.last + m)
      · rfl
      · exfalso
        obtain ⟨i, hi, hx, hy⟩ := (hpairs st.last hlast_lt m hm).mp hb
        exact hnp i hi (Prod.ext (by rw [hx, hlast]) hy)
    · split_ifs with h0
      · have h0' : st.len % 2 = 0 := by simpa using h0
        cases hb : st.evenMask.testBit m
        · rfl
        · exfalso
          obtain ⟨i, hi, him, hlast_occ, hi0⟩ := (heven m hm).mp hb
          exact hpar i hi him hlast_occ (by omega)
      · have h0' : st.len % 2 ≠ 0 := by simpa using h0
        cases hb : st.oddMask.testBit m
        · rfl
        · exfalso
          obtain ⟨i, hi, him, hlast_occ, hi1⟩ := (hodd m hm).mp hb
          exact hpar i hi him hlast_occ (by omega)

lemma getD_append_left {l : List ℕ} {v i : ℕ} (hi : i < l.length) :
    (l ++ [v]).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi]
  exact List.getElem_append_left hi

lemma getD_append_self (l : List ℕ) (v : ℕ) :
    (l ++ [v]).getD l.length 0 = v := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

lemma inv_step {l : List ℕ} {st : State} {v : ℕ} (hinv : Inv l st) (hv : v < 64) :
    Inv (l ++ [v]) (stepState st v) := by
  have hlast_lt : st.last < 64 := inv_last_lt hinv
  obtain ⟨hlen, hlast, hpairs, heven, hodd, hbd⟩ := hinv
  have hlen_app : (l ++ [v]).length = l.length + 1 := by simp
  have hlast_app : (l ++ [v]).getLastD 0 = v := by simp
  have hbd_app : ∀ i < (l ++ [v]).length, (l ++ [v]).getD i 0 < 64 := by
    intro i hi
    rw [hlen_app] at hi
    by_cases hilt : i < l.length
    · rw [getD_append_left hilt]; exact hbd i hilt
    · have rfl_i : i = l.length := by omega
      subst rfl_i; rw [getD_append_self]; exact hv
  have hpairs_app : ∀ x < 64, ∀ y < 64,
      (if st.len == 0 then st.pairs else st.pairs ||| (1 <<< (64 * st.last + v))).testBit (64 * x + y) = true ↔
      ∃ i, i + 1 < (l ++ [v]).length ∧ (l ++ [v]).getD i 0 = x ∧ (l ++ [v]).getD (i + 1) 0 = y := by
    intro x hx y hy
    by_cases h0 : st.len = 0
    · have hl0 : l.length = 0 := by omega
      have h0b : (st.len == 0) = true := by simpa using h0
      rw [if_pos h0b, hpairs x hx y hy]
      simp [hlen_app, hl0]
    · have h0b : (st.len == 0) = false := by simp [h0]
      rw [h0b, if_neg Bool.false_ne_true, testBit_setBit, Bool.or_eq_true, decide_eq_true_eq,
        hpairs x hx y hy]
      constructor
      · rintro (⟨i, hi, hix, hiy⟩ | heq)
        · refine ⟨i, by rw [hlen_app]; omega, ?_, ?_⟩
          · rw [getD_append_left (by omega)]; exact hix
          · rw [getD_append_left hi]; exact hiy
        · have hxy : x = st.last ∧ y = v := by omega
          refine ⟨l.length - 1, by rw [hlen_app]; omega, ?_, ?_⟩
          · rw [getD_append_left (by omega), ← getLastD_eq_getD (by omega), ← hlast, hxy.1]
          · rw [show l.length - 1 + 1 = l.length by omega, getD_append_self, hxy.2]
      · rintro ⟨i, hi, hix, hiy⟩
        rw [hlen_app] at hi
        by_cases hilt : i + 1 < l.length
        · left
          rw [getD_append_left (by omega)] at hix
          rw [getD_append_left hilt] at hiy
          exact ⟨i, hilt, hix, hiy⟩
        · right
          have hi_eq : i = l.length - 1 := by omega
          have hi1_eq : i + 1 = l.length := by omega
          rw [hi_eq, getD_append_left (by omega), ← getLastD_eq_getD (by omega), ← hlast] at hix
          rw [hi1_eq, getD_append_self] at hiy
          omega
  -- Helper for last-occurrence equivalence in l ++ [v]
  have hlast_occ_iff : ∀ m < 64, ∀ r : ℕ,
      (∃ i, i < (l ++ [v]).length ∧ (l ++ [v]).getD i 0 = m ∧
        (∀ j, i < j → j < (l ++ [v]).length → (l ++ [v]).getD j 0 ≠ m) ∧ i % 2 = r) ↔
      (if m = v then l.length % 2 = r
       else ∃ i, i < l.length ∧ l.getD i 0 = m ∧
         (∀ j, i < j → j < l.length → l.getD j 0 ≠ m) ∧ i % 2 = r) := by
    intro m _ r
    by_cases hmv : m = v
    · rw [if_pos hmv]
      constructor
      · rintro ⟨i, hi, him, hno, hmod⟩
        rw [hlen_app] at hi
        by_cases hilt : i < l.length
        · exfalso
          have := hno l.length hilt (by rw [hlen_app]; omega)
          rw [getD_append_self] at this
          exact this hmv.symm
        · have rfl_i : i = l.length := by omega
          subst rfl_i; exact hmod
      · intro hmod
        refine ⟨l.length, by rw [hlen_app]; omega, ?_, ?_, hmod⟩
        · rw [getD_append_self]; exact hmv.symm
        · intro j hj1 hj2; rw [hlen_app] at hj2; omega
    · rw [if_neg hmv]
      constructor
      · rintro ⟨i, hi, him, hno, hmod⟩
        rw [hlen_app] at hi
        have hilt : i < l.length := by
          by_contra hge
          have rfl_i : i = l.length := by omega
          subst rfl_i; rw [getD_append_self] at him
          exact hmv him.symm
        rw [getD_append_left hilt] at him
        refine ⟨i, hilt, him, fun j hj1 hj2 => ?_, hmod⟩
        have := hno j hj1 (by rw [hlen_app]; omega)
        rwa [getD_append_left hj2] at this
      · rintro ⟨i, hi, him, hno, hmod⟩
        refine ⟨i, by rw [hlen_app]; omega, ?_, ?_, hmod⟩
        · rw [getD_append_left hi]; exact him
        · intro j hj1 hj2
          rw [hlen_app] at hj2
          by_cases hjlt : j < l.length
          · rw [getD_append_left hjlt]; exact hno j hj1 hjlt
          · have rfl_j : j = l.length := by omega
            subst rfl_j; rw [getD_append_self]; exact Ne.symm hmv
  unfold stepState
  dsimp only
  by_cases hpar : st.len % 2 = 0
  · have hparb : (st.len % 2 == 0) = true := by simpa using hpar
    rw [if_pos hparb]
    have hpar0 : l.length % 2 = 0 := by omega
    refine ⟨by dsimp; omega, by dsimp; exact hlast_app.symm, by dsimp; exact hpairs_app, ?_, ?_, hbd_app⟩
    · intro m hm
      dsimp only
      rw [hlast_occ_iff m hm 0, testBit_setBit, Bool.or_eq_true, decide_eq_true_eq, heven m hm]
      by_cases hmv : m = v
      · simp [hmv, hpar0]
      · simp [hmv]
    · intro m hm
      dsimp only
      rw [hlast_occ_iff m hm 1, testBit_clearBit, Bool.and_eq_true, decide_eq_true_eq, hodd m hm]
      by_cases hmv : m = v
      · simp [hmv, hpar0]
      · simp [hmv]
  · have hparb : (st.len % 2 == 0) = false := by simp [hpar]
    rw [hparb, if_neg Bool.false_ne_true]
    have hpar1 : l.length % 2 = 1 := by omega
    refine ⟨by dsimp; omega, by dsimp; exact hlast_app.symm, by dsimp; exact hpairs_app, ?_, ?_, hbd_app⟩
    · intro m hm
      dsimp only
      rw [hlast_occ_iff m hm 0, testBit_clearBit, Bool.and_eq_true, decide_eq_true_eq, heven m hm]
      by_cases hmv : m = v
      · simp [hmv, hpar1]
      · simp [hmv]
    · intro m hm
      dsimp only
      rw [hlast_occ_iff m hm 1, testBit_setBit, Bool.or_eq_true, decide_eq_true_eq, hodd m hm]
      by_cases hmv : m = v
      · simp [hmv, hpar1]
      · simp [hmv]

lemma sInf_eq_of_nextVal {l : List ℕ} {st : State} {v : ℕ}
    (hinv : Inv l st) (hnext : nextVal st v = true) :
    sInf {m : ℕ | Ok l m} = v := by
  unfold nextVal at hnext
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hnext
  obtain ⟨⟨hv64, hok⟩, hlt_bad⟩ := hnext
  have hok_v : Ok l v := (okFast_iff_Ok hinv hv64).mp hok
  apply le_antisymm
  · exact Nat.sInf_le hok_v
  · apply le_csInf ⟨v, hok_v⟩
    intro m hm
    by_contra hlt
    have hm_lt : m < v := by omega
    have hbad : okFast st m = false := hlt_bad m (List.mem_range.mpr hm_lt)
    have htrue : okFast st m = true := (okFast_iff_Ok hinv (by omega)).mpr hm
    rw [hbad] at htrue
    exact Bool.false_ne_true htrue

lemma runChunk_sound : ∀ (vs : List ℕ) (N : ℕ) (st st' : State),
    Inv (tab N) st → runChunk st vs = some st' →
    tab (N + vs.length) = tab N ++ vs ∧ Inv (tab (N + vs.length)) st'
  | [], N, st, st', hinv, hrun => by
    simp only [runChunk, Option.some.injEq] at hrun
    subst hrun
    simpa using hinv
  | v :: vs, N, st, st', hinv, hrun => by
    unfold runChunk at hrun
    split_ifs at hrun with hnext
    have hv64 : v < 64 := by
      unfold nextVal at hnext
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hnext
      exact hnext.1.1
    have hsInf : sInf {m : ℕ | Ok (tab N) m} = v := sInf_eq_of_nextVal hinv hnext
    have htab1 : tab (N + 1) = tab N ++ [v] := by
      simp [tab, hsInf]
    have hinv1 : Inv (tab (N + 1)) (stepState st v) := by
      rw [htab1]
      exact inv_step hinv hv64
    obtain ⟨htab2, hinv2⟩ := runChunk_sound vs (N + 1) (stepState st v) st' hinv1 hrun
    have hlen_eq : N + (v :: vs).length = N + 1 + vs.length := by simp; omega
    rw [hlen_eq]
    refine ⟨?_, hinv2⟩
    rw [htab2, htab1, List.append_assoc]
    rfl

lemma tab_length : ∀ N, (tab N).length = N
  | 0 => rfl
  | N + 1 => by simp [tab, tab_length N]

lemma tab_getD_of_le {k N i : ℕ} (hk : k ≤ N) (hi : i < k) :
    (tab k).getD i 0 = (tab N).getD i 0 := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hke : k = N + 1
    · subst hke; rfl
    · have hkN : k ≤ N := by omega
      rw [ih hkN]
      have hlen : i < (tab N).length := by rw [tab_length]; omega
      exact (getD_append_left hlen).symm

lemma a_eq_tab713 {n : ℕ} (hn1 : 1 ≤ n) (hn713 : n ≤ 713) :
    a n = (tab 713).getD (n - 1) 0 := by
  unfold a
  exact tab_getD_of_le hn713 (by omega)

def t0 : List ℕ := [
  1, 1, 2, 2, 1, 3, 2, 4, 3, 1, 4, 2, 5, 3, 3, 4, 1, 5, 2, 3,
  5, 1, 6, 2, 7, 5, 4, 4, 5, 5, 8, 6, 1, 7, 2, 8, 3, 9, 4, 10,
  5, 11, 6, 3, 7, 1, 8, 2, 9, 5, 10, 4, 11, 7, 3, 6, 4, 8, 1, 9,
  2, 10, 6, 6, 5, 12, 6, 11, 8, 4, 7, 6, 9, 1, 10, 2, 6, 7, 4, 6,
  12, 3, 11, 4, 13, 5, 6, 8, 5, 9, 3, 10, 1, 11, 2, 12, 4, 14, 7, 7,
  8, 8, 7, 13, 8, 15, 9, 6, 10, 3, 12, 1, 13, 2, 11, 5, 14, 4, 15, 7,
  16, 8, 17, 9, 7, 10, 8, 11, 1, 12, 2, 13, 3, 8, 9, 9, 8, 14, 5, 7,
  9, 15, 4, 9, 10, 10, 7, 17, 6, 16, 9, 18, 10, 9, 11, 3, 13, 1, 14, 2,
  15, 5, 16, 4, 12, 7, 18, 6, 17, 8, 19, 10, 20, 11, 9, 12, 5, 13, 4, 16,
  1, 15, 2, 14, 3, 17, 7, 19, 6, 18, 8, 20, 10, 21, 11, 10, 12, 8, 10, 11
]
def t1 : List ℕ := [
  11, 12, 12, 9, 13, 6, 14, 1, 16, 2, 17, 3, 15, 10, 18, 4, 19, 5, 20, 7,
  21, 12, 10, 13, 7, 11, 13, 10, 22, 7, 12, 13, 9, 14, 6, 15, 1, 17, 2, 16,
  3, 18, 5, 19, 4, 20, 8, 12, 11, 21, 7, 22, 10, 23, 12, 24, 13, 11, 14, 8,
  16, 5, 15, 3, 19, 1, 18, 2, 20, 4, 17, 10, 24, 6, 21, 9, 22, 12, 23, 7,
  25, 13, 12, 14, 9, 16, 6, 19, 2, 18, 1, 20, 3, 21, 4, 22, 5, 17, 11, 15,
  8, 23, 10, 25, 7, 24, 14, 10, 15, 6, 13, 13, 16, 7, 20, 1, 19, 3, 22, 2,
  21, 5, 18, 9, 17, 4, 23, 8, 13, 14, 14, 11, 24, 12, 25, 14, 12, 15, 11, 16,
  10, 17, 1, 21, 2, 19, 7, 23, 3, 20, 5, 22, 4, 18, 14, 13, 15, 12, 16, 11,
  17, 5, 21, 1, 22, 3, 23, 2, 26, 4, 27, 7, 28, 10, 19, 14, 18, 15, 13, 17,
  12, 18, 3, 16, 14, 19, 8, 21, 6, 22, 1, 23, 4, 24, 2, 25, 5, 26, 7, 14
]
def t2 : List ℕ := [
  15, 15, 14, 27, 9, 28, 11, 29, 10, 14, 16, 12, 17, 13, 18, 7, 15, 16, 13, 30,
  7, 31, 12, 32, 14, 17, 16, 15, 17, 14, 20, 2, 22, 6, 23, 1, 24, 3, 14, 22,
  15, 18, 18, 11, 19, 9, 21, 8, 22, 13, 25, 4, 26, 5, 27, 10, 28, 7, 29, 12,
  30, 14, 31, 15, 32, 16, 16, 17, 15, 19, 11, 18, 12, 20, 6, 24, 1, 25, 2, 23,
  5, 28, 3, 26, 8, 27, 4, 21, 10, 16, 18, 22, 9, 29, 7, 30, 13, 31, 14, 32,
  17, 17, 19, 12, 21, 3, 24, 4, 25, 1, 26, 2, 27, 5, 23, 6, 20, 9, 30, 8,
  28, 13, 22, 11, 31, 7, 32, 10, 29, 14, 33, 15, 34, 18, 13, 19, 15, 20, 12, 22,
  8, 24, 5, 25, 3, 27, 1, 28, 2, 29, 4, 30, 6, 26, 9, 23, 11, 32, 7, 33,
  10, 31, 16, 21, 14, 34, 17, 35, 18, 16, 19, 13, 20, 14, 21, 15, 22, 17, 23, 9,
  24, 7, 26, 1, 27, 2, 28, 4, 29, 3, 25, 6, 30, 5, 31, 8, 32, 11, 33, 12
]
def t3 : List ℕ := [
  34, 10, 35, 19, 16, 20, 13, 21, 17, 18, 19, 17, 20, 16, 36, 13, 37, 19, 18, 20,
  15, 23, 13, 24, 8, 18, 17, 22, 14, 25, 9, 26, 3, 28, 1, 29, 2, 30, 4, 31,
  5, 32, 6, 27, 11, 34, 7, 35, 10, 33, 16, 37, 12, 36, 18, 38, 19, 19, 20, 17,
  21, 13, 23, 14, 24, 9, 19, 21, 21, 16, 22, 18, 25, 8, 26, 6, 28, 5, 29, 1,
  30, 2, 31, 3, 32, 4, 33, 7, 27, 12, 35, 11, 36, 10, 34, 15, 37, 20, 18, 21,
  20, 19, 38, 18, 39, 20, 20, 22, 16, 23, 15, 24, 10
]

def st0 : State := ⟨0, 0, 0, 0, 0⟩
def st1 : State := ⟨200, 11, 786401122433009054155429960401508736660165661420819777545318887640389753354883659586513494713912256488239025344030844690875123939164592878972054069289274462114570518547227930890899919302568380237273559626190587760687575929101597139109875266531141657163040999483425773839464142228549981280471614611196490188160422510422811049485789293246540700536426896072252851879834473603307037408040911707272308869361041408, 5886, 4188416⟩
def st2 : State := ⟨400, 14, 285793394306920833443547029460783446920719194153534641084804707379541097300817479991599610882046261251997848018532001407632358452803898349112735952719333943498301336738627386561106065359550116947739338548480707771531745928062347914167886222255817545137122874277330217526107210812247212011367714288792013188663676338554043345382409188918207630230713644767680375134593051284293784857952556864484377657428765035772403484937430103030015746264549726898755180088653657270436554057403312863622829685505761478763273564110165990207223297127678040080384, 402665982, 134204928⟩
def st3 : State := ⟨600, 12, 53177780769319347096374677276421249311428615072240737026909185184714824737653083280870197971482845894251117927070671006959164563521641327092352656772808028576281408419942254265564256027394383868437124968933657204894472166239736573136033669856919507650315192942584337012865448862790802037129888378619799420596981250853168566110300662572436248901604318980067961551130071946711057488796809671709730656579028411080115339382756653802784228569690196890131964936977994666289532273485288500759944909635770071355680677500785038332662350658171773553329098444431404576389119077935872726339065472300970321671643548081399235933256648179559609768941142626298162854384354147585066267005390159872, 17179608064, 51539868670⟩
def st4 : State := ⟨713, 10, 24630265345133851685594246509627642782983488362689556091835458911419250152350850403494359645141827386522176868079118979496281866449066042734089680716867955017839670512561010100572891301529396833876323009446078644503465923202020798290077492879196734194382465929606241333848321466394754110136693425497384860529512982730796800151769119185375598387203957136848740997161873683992856574292803567564396142125354210684958243035943931815747287899335337472083663651373761820173602768228992929277969777567897084147385526881596410629690599290337183903115664457220115567844733206730969708385494722960911266860947026289647459410152822242405030587318777869647491991046368289120971010748162438189408990206057940685005707916536499875486729865855800080756010407956579377741824, 1099479221248, 32406526⟩

theorem run0 : runChunk st0 t0 = some st1 := by decide +kernel
theorem run1 : runChunk st1 t1 = some st2 := by decide +kernel
theorem run2 : runChunk st2 t2 = some st3 := by decide +kernel
theorem run3 : runChunk st3 t3 = some st4 := by decide +kernel

theorem len_t0 : t0.length = 200 := by decide +kernel
theorem len_t1 : t1.length = 200 := by decide +kernel
theorem len_t2 : t2.length = 200 := by decide +kernel
theorem len_t3 : t3.length = 113 := by decide +kernel

def getPre (k : ℕ) : ℕ :=
  if k < 200 then t0.getD k 0
  else if k < 400 then t1.getD (k - 200) 0
  else if k < 600 then t2.getD (k - 400) 0
  else t3.getD (k - 600) 0

lemma getD_append_right {l₁ l₂ : List ℕ} {k : ℕ}
    (hk1 : l₁.length ≤ k) (hk2 : k < l₁.length + l₂.length) :
    (l₁ ++ l₂).getD k 0 = l₂.getD (k - l₁.length) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right hk1,
    List.getD_eq_getElem _ _ (by omega)]

theorem tab713_getD {k : ℕ} (hk : k < 713) : (tab 713).getD k 0 = getPre k := by
  obtain ⟨h200, hi200⟩ := runChunk_sound t0 0 st0 st1 inv_nil run0
  rw [len_t0, Nat.zero_add] at h200 hi200
  rw [show tab 0 = [] from rfl, List.nil_append] at h200
  obtain ⟨h400, hi400⟩ := runChunk_sound t1 200 st1 st2 hi200 run1
  rw [len_t1] at h400 hi400
  obtain ⟨h600, hi600⟩ := runChunk_sound t2 400 st2 st3 hi400 run2
  rw [len_t2] at h600 hi600
  obtain ⟨h713, _⟩ := runChunk_sound t3 600 st3 st4 hi600 run3
  rw [len_t3] at h713
  unfold getPre
  by_cases h1 : k < 200
  · rw [if_pos h1, ← tab_getD_of_le (k := 200) (N := 713) (by omega) h1, h200]
  · rw [if_neg h1]
    by_cases h2 : k < 400
    · rw [if_pos h2, ← tab_getD_of_le (k := 400) (N := 713) (by omega) h2, h400]
      rw [getD_append_right (by rw [tab_length]; omega) (by rw [tab_length, len_t1]; omega), tab_length]
    · rw [if_neg h2]
      by_cases h3 : k < 600
      · rw [if_pos h3, ← tab_getD_of_le (k := 600) (N := 713) (by omega) h3, h600]
        rw [getD_append_right (by rw [tab_length]; omega) (by rw [tab_length, len_t2]; omega), tab_length]
      · rw [if_neg h3, h713]
        rw [getD_append_right (by rw [tab_length]; omega) (by rw [tab_length, len_t3]; omega), tab_length]

def checkWitnessFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | i, j :: js =>
    let x := getPre (i - 1)
    let y := getPre i
    let ok := if x < y then (1 ≤ j) && (j ≤ 712) && (getPre (j - 1) == y) && (getPre j == x) else true
    ok && checkWitnessFrom (i + 1) js

lemma checkWitnessFrom_getD : ∀ (l : List ℕ) (base k : ℕ),
    k < l.length → checkWitnessFrom base l = true →
    getPre (base + k - 1) < getPre (base + k) →
    let j := l.getD k 0
    1 ≤ j ∧ j ≤ 712 ∧ getPre (j - 1) = getPre (base + k) ∧ getPre j = getPre (base + k - 1)
  | [], _, _, hlt, _, _ => by simp at hlt
  | j :: js, base, 0, _, hchk, hlt_xy => by
    simp only [checkWitnessFrom, Bool.and_eq_true] at hchk
    have h1 := hchk.1
    rw [Nat.add_zero] at hlt_xy ⊢
    rw [if_pos hlt_xy] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  | _ :: js, base, k + 1, hlt, hchk, hlt_xy => by
    simp only [checkWitnessFrom, Bool.and_eq_true] at hchk
    have heq1 : base + 1 + k = base + (k + 1) := by omega
    have ih := checkWitnessFrom_getD js (base + 1) k (by simpa using hlt) hchk.2 (by rwa [heq1])
    simpa [List.getD, heq1] using ih

def wj0 : List ℕ := [
  0, 4, 0, 0, 9, 0, 11, 0, 0, 16, 0, 18, 0, 0, 8, 0, 21, 0, 6, 13,
  0, 32, 0, 34, 0, 0, 0, 26, 0, 88, 0, 0, 45, 0, 47, 0, 90, 0, 51, 0,
  115, 0, 0, 54, 0, 58, 0, 60, 0, 40, 0, 83, 0, 0, 43, 0, 69, 0, 73, 0,
  75, 0, 0, 0, 176, 0, 42, 0, 0, 78, 0, 107, 0, 92, 0, 23, 71, 0, 56, 66,
  0, 155, 0, 178, 0, 64, 31, 0, 49, 0, 109, 0, 128, 0, 130, 0, 117, 0, 0, 102,
  0, 0, 224, 0, 300, 0, 0, 62, 0, 81, 0, 157, 0, 94, 0, 138, 0, 142, 0, 313,
  0, 169, 0, 0, 146, 0, 68, 0, 111, 0, 113, 0, 36, 136, 0, 0, 259, 0, 25, 124,
  106, 0, 38, 153, 0, 0, 186, 0, 286, 0, 323
]
def wj1 : List ℕ := [
  0, 0, 174, 0, 132, 0, 207, 0, 182, 0, 261, 0, 96, 0, 415, 0, 148, 0, 386, 0,
  192, 0, 0, 203, 0, 85, 0, 163, 0, 236, 0, 159, 0, 211, 0, 346, 0, 167, 0, 246,
  0, 488, 0, 0, 222, 0, 126, 195, 0, 248, 0, 0, 232, 0, 234, 0, 180, 0, 238, 0,
  263, 0, 152, 0, 244, 0, 350, 0, 250, 0, 0, 227, 0, 53, 257, 0, 252, 0, 165, 282,
  0, 284, 0, 309, 0, 342, 0, 209, 0, 382, 0, 217, 0, 269, 0, 197, 0, 194, 0, 229,
  0, 302, 0, 333, 0, 0, 331, 0, 121, 0, 161, 0, 317, 0, 290, 0, 431, 0, 325, 0,
  712, 0, 388, 0, 492, 0, 254, 0, 304, 0, 0, 336, 0, 150, 0, 188, 0, 267, 0, 315,
  0, 505, 0, 352, 0, 361, 0, 338, 0, 327
]

theorem check_wj0 : checkWitnessFrom 1 wj0 = true := by decide +kernel
theorem check_wj1 : checkWitnessFrom 152 wj1 = true := by decide +kernel
theorem len_wj0 : wj0.length = 151 := by decide +kernel
theorem len_wj1 : wj1.length = 150 := by decide +kernel

theorem h1_proof : OMA.R_oeis_a291712_R1_H1_R1.H1 := by
  intro i hi1 hi301 hlt
  have hai : a i = getPre (i - 1) := by rw [a_eq_tab713 hi1 (by omega), tab713_getD (by omega)]
  have hai1 : a (i + 1) = getPre i := by
    rw [a_eq_tab713 (by omega) (by omega), show i + 1 - 1 = i by omega, tab713_getD (by omega)]
  rw [hai, hai1] at hlt ⊢
  by_cases h151 : i ≤ 151
  · have h := checkWitnessFrom_getD wj0 1 (i - 1) (by rw [len_wj0]; omega) check_wj0
      (by simpa [show 1 + (i - 1) = i by omega] using hlt)
    rw [show 1 + (i - 1) = i by omega] at h
    set j := wj0.getD (i - 1) 0
    refine ⟨j, h.1, ?_, ?_⟩
    · rw [a_eq_tab713 h.1 (by omega), tab713_getD (by omega)]; exact h.2.2.1
    · rw [a_eq_tab713 (by omega) (by omega), show j + 1 - 1 = j by omega, tab713_getD (by omega)]
      exact h.2.2.2
  · have h := checkWitnessFrom_getD wj1 152 (i - 152) (by rw [len_wj1]; omega) check_wj1
      (by simpa [show 152 + (i - 152) = i by omega] using hlt)
    rw [show 152 + (i - 152) = i by omega] at h
    set j := wj1.getD (i - 152) 0
    refine ⟨j, h.1, ?_, ?_⟩
    · rw [a_eq_tab713 h.1 (by omega), tab713_getD (by omega)]; exact h.2.2.1
    · rw [a_eq_tab713 (by omega) (by omega), show j + 1 - 1 = j by omega, tab713_getD (by omega)]
      exact h.2.2.2

end OMA.P_oeis_a291712_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a291712_R1_H1_R1.H1 :=
  OMA.P_oeis_a291712_R1_H1_R1_H1.h1_proof
