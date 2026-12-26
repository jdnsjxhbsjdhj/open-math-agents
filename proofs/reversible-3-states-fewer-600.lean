import OMAStatements.S_reversible_3_states_fewer_600

/-!
A cyclic interpreter for bit stacks. The program lives on the tape.
The three physical states return to the left (0), transmit to the right (1),
and increment the receiving counter (2). The alphabet has 528 elements.

Only the small interpreter and its address books use finite computation.
The program compiled from a partial recursive function is never evaluated
by reduction in the kernel.
-/

namespace OMA.S_reversible_3_states_fewer_600
namespace Machine

open Relation

inductive S where
  | z | o | bar | gap
  deriving DecidableEq

inductive Op where
  | idle | put0 | put1 | test | gate
  deriving DecidableEq

inductive Q where
  | entry (a : Bool)
  | half (a b : Bool)
  | last (a : Bool)
  | holdIdle (a : Bool)
  | holdZero (a : Bool)
  | holdOne (a : Bool)
  | holdTest (a : Bool)
  | holdGate
  | body (a : Bool)
  | pop
  deriving DecidableEq

open S Op Q

abbrev Word := List S

/-- Decoding gate with a true accumulator blocks before any rotation.
Consequently gate requires just one rotation state. -/
def spin (a : Bool) : Op → Q
  | idle => holdIdle a
  | put0 => holdZero a
  | put1 => holdOne a
  | test => holdTest a
  | gate => holdGate

def digit : Bool → S | false => z | true => o

def spelling : Op → Word
  | idle => [z,z]
  | put0 => [z,o]
  | put1 => [o,z]
  | test => [o,o,z]
  | gate => [o,o,o]

/-- One letter is consumed from the front. The second component is appended. -/
def delta : Q → S → Option (Q × Word)
  | q, gap => some (q, [])
  | entry a, z => some (half a false, [])
  | entry a, o => some (half a true, [])
  | half a false, z => some (spin a idle, [])
  | half a false, o => some (spin a put0, [])
  | half a true, z => some (spin a put1, [])
  | half a true, o => some (last a, [])
  | last a, z => some (spin a test, [])
  | last false, o => some (spin false gate, [])
  | holdIdle a, z => some (holdIdle a, [z])
  | holdIdle a, o => some (holdIdle a, [o])
  | holdZero a, z => some (holdZero a, [z])
  | holdZero a, o => some (holdZero a, [o])
  | holdOne a, z => some (holdOne a, [z])
  | holdOne a, o => some (holdOne a, [o])
  | holdTest a, z => some (holdTest a, [z])
  | holdTest a, o => some (holdTest a, [o])
  | holdGate, z => some (holdGate, [z])
  | holdGate, o => some (holdGate, [o])
  | holdIdle a, bar => some (body a, [z,z,bar])
  | holdZero false, bar => some (body false, [z,o,bar])
  | holdZero true, bar => some (body true, [z,o,bar,z])
  | holdOne false, bar => some (body false, [o,z,bar])
  | holdOne true, bar => some (body true, [o,z,bar,o])
  | holdTest false, bar => some (body false, [o,o,z,bar])
  | holdTest true, bar => some (pop, [o,o,z,bar])
  | holdGate, bar => some (body true, [o,o,o,bar])
  | body a, z => some (body a, [z])
  | body a, o => some (body a, [o])
  | body a, bar => some (entry a, [bar])
  | pop, z => some (body false, [])
  | pop, o => some (body true, [])
  | pop, bar => some (entry false, [bar])
  | _, _ => none

def letters : List S := [z,o,bar,gap]
def ops : List Op := [idle,put0,put1,test,gate]
def spinners := ops.map (spin false) ++ [idle,put0,put1,test].map (spin true)
def controls : List Q :=
  [entry false, entry true, half false false, half false true,
   half true false, half true true, last false, last true] ++
  spinners ++ [body false, body true, pop]

def words : List Word :=
  [[], [z], [o], [bar], [o,o,z,bar], [z,z,bar], [z,o,bar],
   [o,z,bar], [z,o,bar,z], [o,z,bar,o], [o,o,o,bar]]

/-- The order groups the suffixes following a bar, then those following
zero, then those following one. Shorter counter tracks suffice for these letters. -/
def tails : List Word :=
  [[], [z], [o], [bar], [bar,o], [z,bar], [o,bar], [o,bar,z], [bar,z],
   [z,bar,o], [o,z,bar], [o,o,bar], [z,z,bar], [z,o,bar], [z,o,bar,z],
   [o,z,bar,o], [o,o,z,bar], [o,o,o,bar]]

def actions : List (Q × Word) :=
  controls.map (fun q => (q, [])) ++
  [(entry false, [bar]), (entry true, [bar])] ++
  (spinners ++ [body false, body true]).flatMap (fun q => [(q,[z]), (q,[o])]) ++
  [(body false, [z,z,bar]), (body true, [z,z,bar]), (body false, [z,o,bar]),
   (body true, [z,o,bar,z]), (body false, [o,z,bar]), (body true, [o,z,bar,o]),
   (body false, [o,o,z,bar]), (pop, [o,o,z,bar]), (body true, [o,o,o,bar])]

def rank (w : Word) : ℕ := 1 + words.idxOf w
def emit (w : Word) : ℕ := 12 + tails.idxOf w
def act (q : Q) (w : Word) : ℕ := 12 + actions.idxOf (q,w)

/-- Only two predecessors of a given command result ever need distinguishing. -/
def hist : Q → S → Bool
  | _, gap => true
  | pop, bar => true
  | _, _ => false

def origin : Bool → Q × Word → Option (Q × S)
  | true, (q, []) => some (q,gap)
  | true, (entry false, [bar]) => some (pop,bar)
  | false, (half a b, []) => some (entry a,digit b)
  | false, (last a, []) => some (half a true,o)
  | false, (holdIdle a, []) => some (half a false,z)
  | false, (holdZero a, []) => some (half a false,o)
  | false, (holdOne a, []) => some (half a true,z)
  | false, (holdTest a, []) => some (last a,z)
  | false, (holdGate, []) => some (last false,o)
  | false, (body a, []) => some (pop,digit a)
  | false, (q,[z]) => some (q,z)
  | false, (q,[o]) => some (q,o)
  | false, (entry a,[bar]) => some (body a,bar)
  | false, (body a,[z,z,bar]) => some (spin a idle,bar)
  | false, (body false,[z,o,bar]) => some (spin false put0,bar)
  | false, (body true,[z,o,bar,z]) => some (spin true put0,bar)
  | false, (body false,[o,z,bar]) => some (spin false put1,bar)
  | false, (body true,[o,z,bar,o]) => some (spin true put1,bar)
  | false, (body false,[o,o,z,bar]) => some (spin false test,bar)
  | false, (pop,[o,o,z,bar]) => some (spin true test,bar)
  | false, (body true,[o,o,o,bar]) => some (spin false gate,bar)
  | _, _ => none

def height : Q → ℕ
  | entry _ => 4
  | half _ _ => 1
  | last _ => 1
  | holdIdle _ | holdZero _ | holdOne _ | holdTest _ | holdGate => 3
  | body false => 8
  | body true => 11
  | pop => 5

def histCap : Bool → ℕ | false => 64 | true => 32

/-- The counters on each downward track have values 0 through cap, inclusive. -/
inductive Base where
  | plain (x : S)
  | mark (q : Q) (x : S)
  | junk (i : Bool)
  deriving DecidableEq

open Base

def cap : Base → ℕ
  | plain z => 19
  | plain o => 23
  | plain bar => 14
  | plain gap => 29
  | mark q _ => height q
  | junk i => histCap i

def ordinaryBook : List (Base × ℕ) :=
  letters.map (fun x => (plain x,0)) ++
  letters.flatMap (fun x => (List.range (cap (plain x))).map (fun k => (plain x,k+1)))

theorem plain_lo (x : S) : 11 ≤ cap (plain x) := by cases x <;> decide

def downBook : List (Base × ℕ) :=
  ((ordinaryBook ++
  controls.flatMap (fun q => (List.range (height q + 1)).flatMap
    (fun k => letters.map (fun x => (mark q x,k))))) ++
  (List.range 65).map (fun k => (junk false,k))) ++
  (List.range 33).map (fun k => (junk true,k))

def upBook : List (Option S × ℕ) :=
  (List.range 65).flatMap (fun k => (none :: letters.map some).map (fun x => (x,k)))

def down (b : Base) (k : ℕ) := 1 + downBook.idxOf (b,k)
def up (x : Option S) (k : ℕ) := upBook.idxOf (x,k)
def sym (x : S) := down (plain x) 0

set_option maxRecDepth 8192 in
theorem down_len : downBook.length = 527 := by decide
set_option maxRecDepth 8192 in
theorem up_len : upBook.length = 325 := by decide
theorem letter_mem (x : S) : x ∈ letters := by cases x <;> decide
theorem control_mem (q : Q) : q ∈ controls := by
  cases q with
  | entry a => cases a <;> decide
  | half a b => cases a <;> cases b <;> decide
  | last a => cases a <;> decide
  | holdIdle a => cases a <;> decide
  | holdZero a => cases a <;> decide
  | holdOne a => cases a <;> decide
  | holdTest a => cases a <;> decide
  | holdGate => decide
  | body a => cases a <;> decide
  | pop => decide

theorem down_mem (b : Base) {k : ℕ} (hk : k ≤ cap b) : (b,k) ∈ downBook := by
  unfold downBook
  cases b with
  | plain x =>
    refine List.mem_append.mpr (Or.inl ?_)
    refine List.mem_append.mpr (Or.inl ?_)
    refine List.mem_append.mpr (Or.inl ?_)
    unfold ordinaryBook
    cases k with
    | zero => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,letter_mem x,rfl⟩))
    | succ k =>
      refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨x,letter_mem x,?_⟩))
      exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩
  | mark q x =>
    refine List.mem_append.mpr (Or.inl ?_)
    refine List.mem_append.mpr (Or.inl ?_)
    refine List.mem_append.mpr (Or.inr ?_)
    exact List.mem_flatMap.mpr ⟨q, control_mem q, List.mem_flatMap.mpr
      ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), List.mem_map.mpr ⟨x, letter_mem x, rfl⟩⟩⟩
  | junk i =>
    cases i
    · refine List.mem_append.mpr (Or.inl ?_)
      refine List.mem_append.mpr (Or.inr ?_)
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
    · refine List.mem_append.mpr (Or.inr ?_)
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩

theorem up_mem (x : Option S) {k : ℕ} (hk : k ≤ 64) : (x,k) ∈ upBook := by
  have hx : x ∈ (none :: letters.map some) := by
    cases x with
    | none => exact .head _
    | some x => exact .tail _ (List.mem_map.mpr ⟨x, letter_mem x, rfl⟩)
  exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk),
    List.mem_map.mpr ⟨x,hx,rfl⟩⟩

theorem down_lt (b : Base) {k : ℕ} (hk : k ≤ cap b) : down b k < 528 := by
  have h := List.idxOf_lt_length_iff.mpr (down_mem b hk)
  rw [down_len] at h
  unfold down
  omega

theorem up_lt (x : Option S) {k : ℕ} (hk : k ≤ 64) : up x k < 528 := by
  have h := List.idxOf_lt_length_iff.mpr (up_mem x hk)
  rw [up_len] at h
  exact lt_trans h (by decide)

theorem up_zero (x : S) : up (some x) 0 = sym x := by cases x <;> decide
theorem up_blank : up none 0 = 0 := by decide

theorem rank_bounds {w : Word} (h : w ∈ words) : 1 ≤ rank w ∧ rank w ≤ 11 := by
  have u := List.idxOf_lt_length_iff.mpr h
  rw [show words.length = 11 by decide] at u
  unfold rank
  omega

theorem emit_bounds {w : Word} (h : w ∈ tails) : 12 ≤ emit w ∧ emit w ≤ 29 := by
  have u := List.idxOf_lt_length_iff.mpr h
  rw [show tails.length = 18 by decide] at u
  unfold emit
  omega

theorem act_bounds {q : Q} {w : Word} (h : (q,w) ∈ actions) :
    12 ≤ act q w ∧ act q w ≤ 64 := by
  have u := List.idxOf_lt_length_iff.mpr h
  rw [show actions.length = 53 by decide] at u
  unfold act
  omega

theorem tails_cons {x : S} {w : Word} (h : x :: w ∈ tails) :
    x ≠ gap ∧ w ∈ tails ∧ emit w ≤ cap (plain x) := by
  have ok : ∀ v ∈ tails, (match v with
    | [] => true
    | y :: u => decide (y ≠ gap ∧ u ∈ tails ∧ emit u ≤ cap (plain y))) = true := by decide
  exact of_decide_eq_true (ok _ h)

theorem word_tails {w : Word} (h : w ∈ words) : w ∈ tails := by
  have ok : ∀ v ∈ words, v ∈ tails := by decide
  exact ok _ h

theorem tail_clean {w : Word} (h : w ∈ tails) : gap ∉ w := by
  have ok : ∀ v ∈ tails, gap ∉ v := by decide
  exact ok _ h

/-- Local verification certificate. Its largest enumeration has 80 inputs. -/
theorem delta_ok {q q' : Q} {x : S} {w : Word} (h : delta q x = some (q',w)) :
    (q',w) ∈ actions ∧ w ∈ words ∧ rank w ≤ height q' ∧
    act q' w ≤ histCap (hist q x) ∧ origin (hist q x) (q',w) = some (q,x) := by
  have check : ∀ p ∈ controls, ∀ a ∈ letters,
       (match delta p a with
       | none => true
       | some (r,v) => decide ((r,v) ∈ actions ∧ v ∈ words ∧ rank v ≤ height r ∧
           act r v ≤ histCap (hist p a) ∧ origin (hist p a) (r,v) = some (p,a))) = true := by
    decide
  have hc := check q (control_mem q) x (letter_mem x)
  rw [h] at hc
  exact of_decide_eq_true hc


/-! ## From the two address books to physical quintuples -/

abbrev Port := ℕ × ℕ

def peekD (n : ℕ) : Option (Base × ℕ) :=
  if n = 0 then none else downBook[n - 1]?

def peekU (n : ℕ) : Option (Option S × ℕ) := upBook[n]?

theorem readD (b : Base) {k : ℕ} (hk : k ≤ cap b) :
    peekD (down b k) = some (b,k) := by
  have hp : down b k ≠ 0 := by unfold down; omega
  unfold peekD
  rw [if_neg hp, down, Nat.add_sub_cancel_left]
  exact List.getElem?_idxOf (down_mem b hk)

theorem readU (x : Option S) {k : ℕ} (hk : k ≤ 64) :
    peekU (up x k) = some (x,k) :=
  List.getElem?_idxOf (up_mem x hk)

def wordAt (k : ℕ) := (words[k-1]?).getD []
def tailAt (k : ℕ) := (tails[k-12]?).getD []
def actionAt (k : ℕ) := (actions[k-12]?).getD (entry false, [])

theorem wordAt_rank {w : Word} (hw : w ∈ words) : wordAt (rank w) = w := by
  unfold wordAt rank
  rw [Nat.add_sub_cancel_left, List.getElem?_idxOf hw] <;> rfl

theorem tailAt_emit {w : Word} (hw : w ∈ tails) : tailAt (emit w) = w := by
  unfold tailAt emit
  rw [Nat.add_sub_cancel_left, List.getElem?_idxOf hw] <;> rfl

theorem actionAt_act {q : Q} {w : Word} (h : (q,w) ∈ actions) :
    actionAt (act q w) = (q,w) := by
  unfold actionAt act
  rw [Nat.add_sub_cancel_left, List.getElem?_idxOf h] <;> rfl

def fromL : Base × ℕ → Option Port
  | (plain x, 0) => some (0, up (some x) 0)
  | (mark q x, 0) => (delta q x).map fun a => (1, down (junk (hist q x)) (act a.1 a.2))
  | (junk _, 0) => none
  | (b, 1) => some (1, down b 0)
  | (b, k+2) => some (2, down b (k+1))

def fromR (v : Option S × ℕ) : Option Port :=
  if v.2 = 0 then some (0, up v.1 1)
  else if v.2 ≤ 11 then
    match v.1 with
    | some x => some (1, down (plain x) v.2)
    | none => some (1, down (plain gap) (emit (wordAt v.2)))
  else
    match v.1 with
    | some x =>
        let a := actionAt v.2
        some (1, down (mark a.1 x) (rank a.2))
    | none =>
        if v.2 ≤ 29 then
          match tailAt v.2 with
          | [] => some (0, up none 0)
          | x :: w => some (1, down (plain x) (emit w))
        else none

def fromB (v : Option S × ℕ) : Option Port :=
  if 1 ≤ v.2 ∧ v.2 < 64 then some (0, up v.1 (v.2+1)) else none

def forward : ℕ → ℕ → Option Port
  | 0, s => (peekD s).bind fromL
  | 1, s => (peekU s).bind fromR
  | 2, s => (peekU s).bind fromB
  | _, _ => none

def intoL : Option S × ℕ → Option Port
  | (none, 0) => some (1, up none (emit []))
  | (some x, 0) => some (0, down (plain x) 0)
  | (x, 1) => some (1, up x 0)
  | (x, k+2) => some (2, up x (k+1))

def intoR (v : Base × ℕ) : Option Port :=
  if v.2 = 0 then some (0, down v.1 1)
  else
    match v.1 with
    | junk i => (origin i (actionAt v.2)).map fun a => (0, down (mark a.1 a.2) 0)
    | mark q x => some (1, up (some x) (act q (wordAt v.2)))
    | plain x =>
        if v.2 ≤ 11 then some (1, up (some x) v.2)
        else if x = gap then some (1, up none (rank (tailAt v.2)))
        else some (1, up none (emit (x :: tailAt v.2)))

def backward : ℕ → ℕ → Option Port
  | 0, t => (peekU t).bind intoL
  | 1, t => (peekD t).bind intoR
  | 2, t => (peekD t).map fun v => (0, down v.1 (v.2+1))
  | _, _ => none

def dir (q : ℕ) : ℤ := if q = 0 then -1 else 1

def rule (p s q t : ℕ) : Rule := ⟨p,s,t,dir q,q⟩

/-- Verify both addressing functions at construction time. -/
def pick (p s : ℕ) : Option Rule :=
  match forward p s with
  | none => none
  | some (q,t) =>
    if q < 3 ∧ t < 528 ∧ backward q t = some (p,s) then some (rule p s q t) else none

def table : List Rule :=
  (List.range 3).flatMap fun p => (List.range 528).filterMap (pick p)

set_option maxRecDepth 8192 in
theorem table_spec (r : Rule) : r ∈ table ↔
    r.p < 3 ∧ r.s < 528 ∧ r.q < 3 ∧ r.t < 528 ∧ r.d = dir r.q ∧
    forward r.p r.s = some (r.q,r.t) ∧ backward r.q r.t = some (r.p,r.s) := by
  constructor
  · intro hr
    obtain ⟨p,hp,hs⟩ := List.mem_flatMap.mp hr
    obtain ⟨s,hb,he⟩ := List.mem_filterMap.mp hs
    unfold pick at he
    cases hh : forward p s with
    | none => simp [hh] at he
    | some v =>
      obtain ⟨q,t⟩ := v
      rw [hh] at he
      change (if q < 3 ∧ t < 528 ∧ backward q t = some (p,s)
        then some (rule p s q t) else none) = some r at he
      by_cases h : q < 3 ∧ t < 528 ∧ backward q t = some (p,s)
      · rw [if_pos h] at he
        obtain rfl := Option.some.inj he
        exact ⟨List.mem_range.mp hp, List.mem_range.mp hb, h.1, h.2.1, rfl, hh, h.2.2⟩
      · rw [if_neg h] at he
        contradiction
  · rintro ⟨hp,hs,hq,ht,hd,hf,hb⟩
    refine List.mem_flatMap.mpr ⟨r.p,List.mem_range.mpr hp,
      List.mem_filterMap.mpr ⟨r.s,List.mem_range.mpr hs,?_⟩⟩
    have he : rule r.p r.s r.q r.t = r := by
      cases r with
      | mk p s t d q =>
        change d = dir q at hd
        subst d
        rfl
    unfold pick
    rw [hf]
    simp only [if_pos (show r.q < 3 ∧ r.t < 528 ∧ backward r.q r.t = some (r.p,r.s)
      from ⟨hq,ht,hb⟩), he]

theorem deterministic : Deterministic table := by
  intro r hr u hu hp hs
  obtain ⟨_,_,_,_,hd,hf,_⟩ := (table_spec r).mp hr
  obtain ⟨_,_,_,_,hd',hf',_⟩ := (table_spec u).mp hu
  rw [hp,hs,hf'] at hf
  obtain ⟨hq,ht⟩ := Prod.mk.inj (Option.some.inj hf)
  obtain ⟨p,s,t,d,q⟩ := r
  obtain ⟨p',s',t',d',q'⟩ := u
  change p = p' at hp
  change s = s' at hs
  change q' = q at hq
  change t' = t at ht
  change d = dir q at hd
  change d' = dir q' at hd'
  subst p'
  subst s'
  subst t'
  subst q'
  subst d
  subst d'
  rfl

theorem reversible : Reversible table := by
  intro r hr u hu hne hq
  obtain ⟨_,_,_,_,hd,_,hb⟩ := (table_spec r).mp hr
  obtain ⟨_,_,_,_,hd',_,hb'⟩ := (table_spec u).mp hu
  refine ⟨by rw [hd,hd',hq], ?_⟩
  intro ht
  rw [hq,ht,hb'] at hb
  obtain ⟨hp,hs⟩ := Prod.mk.inj (Option.some.inj hb)
  exact hne (deterministic r hr u hu hp.symm hs.symm)

theorem sized : Size table 3 528 := by
  intro r hr
  obtain ⟨hp,hs,hq,ht,hd,_⟩ := (table_spec r).mp hr
  refine ⟨hp,hq,hs,ht,?_⟩
  rw [hd,dir]
  split <;> simp

abbrev Has (p s q t : ℕ) := rule p s q t ∈ table

theorem has {p s q t : ℕ} (hp : p < 3) (hs : s < 528) (hq : q < 3) (ht : t < 528)
    (hf : forward p s = some (q,t)) (hb : backward q t = some (p,s)) :
    Has p s q t :=
  (table_spec _).mpr ⟨hp,hs,hq,ht,rfl,hf,hb⟩


/-! Each of the following lemmas checks a whole family of quintuples. -/

theorem lift_rule (x : Option S) : Has 1 (up x 0) 0 (up x 1) := by
  refine has (by decide) (up_lt _ (by decide)) (by decide) (up_lt _ (by decide)) ?_ ?_
  · rw [forward, readU x (k := 0) (by decide)]; rfl
  · rw [backward, readU x (k := 1) (by decide)]; cases x <;> rfl

theorem inc_rule (x : Option S) (k : ℕ) (h : k+2 ≤ 64) :
    Has 2 (up x (k+1)) 0 (up x (k+2)) := by
  have hk : k + 1 ≤ 64 := by omega
  refine has (by decide) (up_lt _ hk) (by decide) (up_lt _ h) ?_ ?_
  · have hc : 1 ≤ k+1 ∧ k+1 < 64 := by omega
    rw [forward, readU x hk]
    change fromB (x,k+1) = _
    simp [fromB, hc]
  · rw [backward, readU x h]; cases x <;> rfl

theorem dec_rule (b : Base) (k : ℕ) (h : k+2 ≤ cap b) :
    Has 0 (down b (k+2)) 2 (down b (k+1)) := by
  have hk : k+1 ≤ cap b := by omega
  refine has (by decide) (down_lt _ h) (by decide) (down_lt _ hk) ?_ ?_
  · rw [forward, readD b h]; cases b <;> rfl
  · rw [backward, readD b hk]; rfl

theorem drop_rule (b : Base) (h : 1 ≤ cap b) :
    Has 0 (down b 1) 1 (down b 0) := by
  refine has (by decide) (down_lt _ h) (by decide) (down_lt _ (Nat.zero_le _)) ?_ ?_
  · rw [forward, readD b h]; cases b <;> rfl
  · rw [backward, readD b (Nat.zero_le _)]; rfl

theorem back_rule (x : S) : Has 0 (sym x) 0 (sym x) := by
  have h := down_lt (plain x) (Nat.zero_le _)
  refine has (by decide) h (by decide) h ?_ ?_
  · rw [forward, sym, readD (plain x) (Nat.zero_le _)]
    change some (0,up (some x) 0) = _
    rw [up_zero] <;> rfl
  · rw [backward, ← up_zero, readU (some x) (k := 0) (by decide)]
    change some (0,sym x) = _
    rw [up_zero]

theorem begin_rule {q q' : Q} {x : S} {w : Word} (h : delta q x = some (q',w)) :
    Has 0 (down (mark q x) 0) 1 (down (junk (hist q x)) (act q' w)) := by
  obtain ⟨ha,_,_,hc,ho⟩ := delta_ok h
  have hn : act q' w ≠ 0 := by have := (act_bounds ha).1; omega
  refine has (by decide) (down_lt (mark q x) (Nat.zero_le _)) (by decide)
    (down_lt (junk (hist q x)) hc) ?_ ?_
  · rw [forward, readD (mark q x) (Nat.zero_le _)]
    change fromL (mark q x, 0) = _
    simp [fromL,h]
  · rw [backward, readD (junk (hist q x)) hc]
    change intoR (junk (hist q x), act q' w) = _
    simp [intoR, hn, actionAt_act ha, ho]

theorem place_rule {q q' : Q} {x : S} {w : Word} (h : delta q x = some (q',w)) (y : S) :
    Has 1 (up (some y) (act q' w)) 1 (down (mark q' y) (rank w)) := by
  obtain ⟨ha,hw,hc,_,_⟩ := delta_ok h
  obtain ⟨hlo,hhi⟩ := act_bounds ha
  have hn : act q' w ≠ 0 := by omega
  have hn' : ¬act q' w ≤ 11 := by omega
  have hr : rank w ≠ 0 := by have := (rank_bounds hw).1; omega
  refine has (by decide) (up_lt (some y) hhi) (by decide) (down_lt (mark q' y) hc) ?_ ?_
  · rw [forward, readU (some y) hhi]
    change fromR (some y, act q' w) = _
    simp [fromR,hn,hn',actionAt_act ha]
  · rw [backward, readD (mark q' y) hc]
    change intoR (mark q' y, rank w) = _
    simp [intoR,hr,wordAt_rank hw]

theorem pass_rule {w : Word} (hw : w ∈ words) (x : S) :
    Has 1 (up (some x) (rank w)) 1 (down (plain x) (rank w)) := by
  obtain ⟨hl,hh⟩ := rank_bounds hw
  have hn : rank w ≠ 0 := by omega
  have hu : rank w ≤ 64 := by omega
  have hd : rank w ≤ cap (plain x) := le_trans hh (plain_lo x)
  refine has (by decide) (up_lt _ hu) (by decide) (down_lt _ hd) ?_ ?_
  · rw [forward, readU (some x) hu]
    change fromR (some x, rank w) = _
    simp [fromR,hn,hh]
  · rw [backward, readD (plain x) hd]
    change intoR (plain x, rank w) = _
    simp [intoR,hn,hh]

theorem extend_rule {w : Word} (hw : w ∈ words) :
    Has 1 (up none (rank w)) 1 (down (plain gap) (emit w)) := by
  obtain ⟨hl,hh⟩ := rank_bounds hw
  have ht := word_tails hw
  obtain ⟨he,hh'⟩ := emit_bounds ht
  have hn : rank w ≠ 0 := by omega
  have hu : rank w ≤ 64 := by omega
  have hn' : emit w ≠ 0 := by omega
  have hn'' : ¬emit w ≤ 11 := by omega
  refine has (by decide) (up_lt _ hu) (by decide) (down_lt (plain gap) hh') ?_ ?_
  · rw [forward, readU none hu]
    change fromR (none, rank w) = _
    simp [fromR,hn,hh,wordAt_rank hw]
  · rw [backward, readD (plain gap) hh']
    change intoR (plain gap, emit w) = _
    simp [intoR,hn',hn'',tailAt_emit ht]

theorem write_rule {x : S} {w : Word} (h : x :: w ∈ tails) :
    Has 1 (up none (emit (x :: w))) 1 (down (plain x) (emit w)) := by
  obtain ⟨hx,hw,hcap⟩ := tails_cons h
  obtain ⟨hl,hh⟩ := emit_bounds h
  obtain ⟨hl',hh'⟩ := emit_bounds hw
  have hu : emit (x :: w) ≤ 64 := by omega
  have hf : emit (x :: w) ≠ 0 := by omega
  have hg : ¬emit (x :: w) ≤ 11 := by omega
  have hf' : emit w ≠ 0 := by omega
  have hg' : ¬emit w ≤ 11 := by omega
  refine has (by decide) (up_lt _ hu) (by decide) (down_lt (plain x) hcap) ?_ ?_
  · rw [forward, readU none hu]
    change fromR (none, emit (x :: w)) = _
    simp [fromR,hf,hg,hh,tailAt_emit h]
  · rw [backward, readD (plain x) hcap]
    change intoR (plain x, emit w) = _
    simp [intoR,hf',hg',hx,tailAt_emit hw]

theorem turn_rule : Has 1 (up none (emit [])) 0 0 := by
  have h : emit [] ≤ 64 := by decide
  refine has (by decide) (up_lt none h) (by decide) (by decide) ?_ ?_
  · rw [forward, readU none h] <;> rfl
  · rw [backward, ← up_blank, readU none (k := 0) (by decide)] <;> rfl


/-! ## Physical tape. The list on the left is in nearest-first order. -/

def ribbon (h : ℤ) (l r : List ℕ) (i : ℤ) : ℕ :=
  if h ≤ i then r.getD (i-h).toNat 0 else l.getD (h-i-1).toNat 0

def view (p : ℕ) (h : ℤ) (l r : List ℕ) : Config := ⟨p,h,ribbon h l r⟩

theorem read_head (h : ℤ) (l r : List ℕ) (s : ℕ) : ribbon h l (s::r) h = s := by
  simp [ribbon, List.getD_eq_getElem?_getD]

theorem ribbon_write (h : ℤ) (l r : List ℕ) (s t : ℕ) :
    Function.update (ribbon h l (s::r)) h t = ribbon h l (t::r) := by
  funext i
  rw [Function.update_apply]
  rcases lt_trichotomy i h with hi | heq | hi
  · simp [ribbon, ne_of_lt hi, not_le_of_gt hi]
  · subst i; simp [read_head]
  · have hi' : (i-h).toNat = (i-h-1).toNat+1 := by omega
    rw [if_neg (ne_of_gt hi), ribbon, if_pos (le_of_lt hi), ribbon, if_pos (le_of_lt hi), hi']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

theorem slide (h : ℤ) (l r : List ℕ) (t : ℕ) :
    ribbon (h+1) (t::l) r = ribbon h l (t::r) := by
  funext i
  rcases lt_trichotomy i h with hi | heq | hi
  · have he : (h+1-i-1).toNat = (h-i-1).toNat+1 := by omega
    rw [ribbon, if_neg (show ¬ h+1 ≤ i by omega), ribbon,
      if_neg (not_le_of_gt hi), he]
    simp [List.getD_eq_getElem?_getD]
  · subst i
    rw [read_head, ribbon, if_neg (show ¬ h+1 ≤ h by omega),
      show (h+1-h-1).toNat = 0 by omega] <;> simp [List.getD_eq_getElem?_getD]
  · have he : (i-h).toNat = (i-(h+1)).toNat+1 := by omega
    rw [ribbon, if_pos (show h+1 ≤ i by omega), ribbon, if_pos (le_of_lt hi), he]
    simp [List.getD_eq_getElem?_getD]

theorem pad_zero (p s : ℕ) (h : ℤ) (l : List ℕ) :
    view p h l [s,0] = view p h l [s] := by
  unfold view
  suffices ribbon h l [s,0] = ribbon h l [s] by rw [this]
  funext i
  unfold ribbon
  split
  · cases (i-h).toNat with
    | zero => simp [List.getD_eq_getElem?_getD]
    | succ n => cases n <;> simp [List.getD_eq_getElem?_getD]
  · rfl

abbrev Path := ReflTransGen (Step table)
abbrev March := TransGen (Step table)

theorem stepR {p s q t : ℕ} (hr : Has p s q t) (hdir : dir q = 1)
    (h : ℤ) (l r : List ℕ) :
    Step table (view p h l (s::r)) (view q (h+1) (t::l) r) := by
  refine ⟨rule p s q t,hr,rfl,(read_head h l r s).symm,?_⟩
  change view q (h+1) (t::l) r =
    (⟨q,h + dir q, Function.update (ribbon h l (s::r)) h t⟩ : Config)
  unfold view
  rw [hdir,ribbon_write,slide]

theorem stepL {p s t : ℕ} (hr : Has p s 0 t) (h : ℤ) (l r : List ℕ) (u : ℕ) :
    Step table (view p h (u::l) (s::r)) (view 0 (h-1) l (u::t::r)) := by
  refine ⟨rule p s 0 t,hr,rfl,(read_head h (u::l) r s).symm,?_⟩
  change view 0 (h-1) l (u::t::r) =
    (⟨0,h + dir 0,Function.update (ribbon h (u::l) (s::r)) h t⟩ : Config)
  unfold view
  rw [show h + dir 0 = h-1 by simp [dir,sub_eq_add_neg],
    ribbon_write, ← slide (h-1), sub_add_cancel]

theorem stuck {q : Q} {x : S} (h : delta q x = none)
    (n : ℤ) (l r : List ℕ) :
    ∀ c, ¬Step table (view 0 n l (down (mark q x) 0 :: r)) c := by
  rintro c ⟨u,hu,hp,hs,_⟩
  have hf := ((table_spec u).mp hu).2.2.2.2.2.1
  change u.p = 0 at hp
  change u.s = ribbon n l (down (mark q x) 0 :: r) n at hs
  rw [read_head] at hs
  rw [hp,hs,forward,readD (mark q x) (Nat.zero_le _)] at hf
  change fromL (mark q x,0) = some _ at hf
  simp [fromL,h] at hf

/-- The receiver is one cell to the right, already carrying j+1. -/
theorem bounce (b : Base) (x : Option S) (k j : ℕ)
    (hd : k+1 ≤ cap b) (hu : j+1+k ≤ 64)
    (h : ℤ) (l r : List ℕ) :
    Path (view 0 h l (down b (k+1) :: up x (j+1) :: r))
      (view 1 (h+1) (down b 0::l) (up x (j+1+k)::r)) := by
  induction k generalizing j with
  | zero => exact .single (stepR (drop_rule b hd) rfl h l _)
  | succ k ih =>
    have a := stepR (dec_rule b k hd) rfl h l (up x (j+1)::r)
    have c := stepL (inc_rule x j (by omega)) (h+1) l r (down b (k+1))
    rw [add_sub_cancel_right] at c
    rw [show j+1+k.succ = j+1+1+k by omega]
    exact .head a (.head c (ih (j+1) (by omega) (by omega)))

theorem transfer {p s : ℕ} {b : Base} {k : ℕ} (hr : Has p s 1 (down b k))
    (hk : 1 ≤ k) (hd : k ≤ cap b) (hu : k ≤ 64)
    (x : Option S) (h : ℤ) (l r : List ℕ) :
    March (view p h l (s :: up x 0 :: r))
      (view 1 (h+1) (down b 0::l) (up x k::r)) := by
  cases k with
  | zero => omega
  | succ k =>
    have a := stepR hr rfl h l (up x 0 :: r)
    have c := stepL (lift_rule x) (h+1) l r (down b (k+1))
    rw [add_sub_cancel_right] at c
    have d := bounce b x k 0 hd (by omega) h l r
    rw [show 0+1+k = k.succ by omega] at d
    exact TransGen.head' a (.head c d)

theorem transfer_sym {p s : ℕ} {b : Base} {k : ℕ} (hr : Has p s 1 (down b k))
    (hk : 1 ≤ k) (hd : k ≤ cap b) (hu : k ≤ 64)
    (x : S) (h : ℤ) (l r : List ℕ) :
    March (view p h l (s :: sym x :: r))
      (view 1 (h+1) (down b 0::l) (up (some x) k::r)) := by
  rw [← up_zero]
  exact transfer hr hk hd hu _ h l r

theorem transfer_blank {p s : ℕ} {b : Base} {k : ℕ} (hr : Has p s 1 (down b k))
    (hk : 1 ≤ k) (hd : k ≤ cap b) (hu : k ≤ 64) (h : ℤ) (l : List ℕ) :
    March (view p h l [s]) (view 1 (h+1) (down b 0::l) [up none k]) := by
  have a := transfer hr hk hd hu none h l []
  rw [up_blank, pad_zero] at a
  exact a

theorem return_sym (x : S) (h : ℤ) (l r : List ℕ) (u : ℕ) :
    Step table (view 0 (h+1) (u::l) (sym x::r)) (view 0 h l (u::sym x::r)) := by
  have a := stepL (back_rule x) (h+1) l r u
  rw [add_sub_cancel_right] at a
  exact a

/-- Given a pending suffix to write, turn on blank and retrace the new suffix. -/
theorem emit_path (w : Word) (hw : w ∈ tails) (p s : ℕ) (b : Base)
    (hr : Has p s 1 (down b (emit w))) (hd : emit w ≤ cap b) (h : ℤ) (l : List ℕ) :
    Path (view p h l [s]) (view 0 h l (down b 0 :: w.map sym)) := by
  induction w generalizing p s b h l with
  | nil =>
    obtain ⟨hl,hh⟩ := emit_bounds hw
    have a := transfer_blank hr (by omega) hd (by omega) h l
    have c := stepL turn_rule (h+1) l [] (down b 0)
    rw [add_sub_cancel_right,pad_zero] at c
    exact a.to_reflTransGen.tail c
  | cons x w ih =>
    obtain ⟨hl,hh⟩ := emit_bounds hw
    have a := transfer_blank hr (by omega) hd (by omega) h l
    obtain ⟨_,ht,hcap⟩ := tails_cons hw
    have c := ih ht 1 (up none (emit (x::w))) (plain x)
      (write_rule hw) hcap (h+1) (down b 0::l)
    exact (a.to_reflTransGen.trans c).tail (return_sym x h l (w.map sym) (down b 0))

/-- Carry a word across the undisturbed queue, insert a gap, and append it. -/
theorem sweep (w : Word) (hw : w ∈ words) (xs : Word) (p s : ℕ) (b : Base)
    (hr : Has p s 1 (down b (rank w))) (hd : rank w ≤ cap b) (h : ℤ) (l : List ℕ) :
    Path (view p h l (s :: xs.map sym))
      (view 0 h l (down b 0 :: (xs ++ gap::w).map sym)) := by
  obtain ⟨hl,hh⟩ := rank_bounds hw
  induction xs generalizing p s b h l with
  | nil =>
    have a := transfer_blank hr hl hd (by omega) h l
    have ht := word_tails hw
    have c := emit_path w ht 1 (up none (rank w)) (plain gap)
      (extend_rule hw) (emit_bounds ht).2 (h+1) (down b 0::l)
    exact (a.to_reflTransGen.trans c).tail (return_sym gap h l (w.map sym) (down b 0))
  | cons x xs ih =>
    have a := transfer_sym hr hl hd (by omega) x h l (xs.map sym)
    have c := ih 1 (up (some x) (rank w)) (plain x) (pass_rule hw x)
      (le_trans hh (plain_lo x)) (h+1) (down b 0::l)
    exact (a.to_reflTransGen.trans c).tail
      (return_sym x h l ((xs ++ gap::w).map sym) (down b 0))

def frame (q : Q) : Word → List ℕ
  | [] => []
  | x :: xs => down (mark q x) 0 :: xs.map sym

theorem queue_step {q q' : Q} {x : S} {w : Word} (he : delta q x = some (q',w))
    (y : S) (ys : Word) (h : ℤ) (l : List ℕ) :
    March (view 0 h l (frame q (x::y::ys)))
      (view 0 (h+1) (down (junk (hist q x)) 0 :: l) (frame q' (y :: (ys ++ gap::w)))) := by
  obtain ⟨ha,hw,hc,hj,_⟩ := delta_ok he
  obtain ⟨hl,hh⟩ := act_bounds ha
  have a := transfer_sym (begin_rule he) (by omega) hj hh y h l (ys.map sym)
  have c := sweep w hw ys 1 (up (some y) (act q' w)) (mark q' y)
    (place_rule he y) hc (h+1) (down (junk (hist q x)) 0 :: l)
  exact a.trans_left c


/-! ## Hiding consumed history and the gaps between batches -/

abbrev Region := Config → Prop
def Flow (A B : Region) : Prop := ∀ c, A c → ∃ d, Path c d ∧ B d
def Advance (A B : Region) : Prop := ∀ c, A c → ∃ d, March c d ∧ B d
def Final : Region := fun c => ∀ d, ¬Step table c d

theorem Flow.refl (A : Region) : Flow A A := fun c h => ⟨c,.refl,h⟩

theorem Flow.trans {A B C : Region} (h : Flow A B) (k : Flow B C) : Flow A C := by
  intro c hc
  obtain ⟨d,hd,hb⟩ := h c hc
  obtain ⟨e,he,he'⟩ := k d hb
  exact ⟨e,hd.trans he,he'⟩

theorem Advance.flow {A B : Region} (h : Advance A B) : Flow A B := by
  intro c hc
  obtain ⟨d,hd,hb⟩ := h c hc
  exact ⟨d,hd.to_reflTransGen,hb⟩

theorem Advance.thenFlow {A B C : Region} (h : Advance A B) (k : Flow B C) :
    Advance A C := by
  intro c hc
  obtain ⟨d,hd,hb⟩ := h c hc
  obtain ⟨e,he,he'⟩ := k d hb
  exact ⟨e,hd.trans_left he,he'⟩

def clean : Word → Word
  | [] => []
  | x::xs => if x = gap then clean xs else x :: clean xs

@[simp] theorem clean_append (a b : Word) : clean (a ++ b) = clean a ++ clean b := by
  induction a with
  | nil => rfl
  | cons x xs ih => by_cases h : x = gap <;> simp [clean,h,ih]

theorem clean_eq {v : Word} (hv : gap ∉ v) : clean v = v := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    have a : x ≠ gap := by
      intro hx
      subst x
      exact hv (.head _)
    have b : gap ∉ xs := fun he => hv (.tail _ he)
    simp [clean,a,ih b]

def At (q : Q) (v : Word) : Region := fun c =>
  ∃ (n : ℤ) (l : List ℕ) (r : Word), clean r = v ∧ c = view 0 n l (frame q r)

/-- The induction is on the old front, with a variable suffix of new gaps.
In particular a run cannot get trapped in an infinite sequence of padding steps. -/
theorem expose (q : Q) (x : S) (xs r : Word) (he : clean r = x::xs)
    (a : Word) (ha : clean a = []) (n : ℤ) (l : List ℕ) :
    ∃ (m : ℤ) (u : List ℕ) (v : Word), clean v = xs ∧
      Path (view 0 n l (frame q (r ++ a))) (view 0 m u (frame q (x::v))) := by
  induction r generalizing a n l with
  | nil => simp [clean] at he
  | cons y r ih =>
    by_cases hy : y = gap
    · subst y
      have he' : clean r = x::xs := by simpa [clean] using he
      have hn : r ++ a ≠ [] := by
        intro hh
        have hv := congrArg clean hh
        simp [clean_append,he',ha,clean] at hv
      have hd : delta q gap = some (q,[]) := by cases q <;> rfl
      have hs : March (view 0 n l (frame q (gap :: (r ++ a))))
          (view 0 (n+1) (down (junk (hist q gap)) 0 :: l)
            (frame q ((r ++ a) ++ [gap]))) := by
        cases e : r ++ a with
        | nil => exact (hn e).elim
        | cons t ts => exact queue_step hd t ts n l
      obtain ⟨m,u,v,hv,hp⟩ := ih he' (a ++ [gap]) (by simp [ha,clean])
        (n+1) (down (junk (hist q gap)) 0 :: l)
      rw [List.append_assoc] at hs
      exact ⟨m,u,v,hv,hs.to_reflTransGen.trans hp⟩
    · have hh : y :: clean r = x :: xs := by simpa [clean,hy] using he
      obtain ⟨rfl,hr⟩ := List.cons.inj hh
      exact ⟨n,l,r++a,by simp [hr,ha],.refl⟩

theorem next_front {q : Q} {x : S} {xs : Word} {c : Config} (hc : At q (x::xs) c) :
    ∃ (n : ℤ) (l : List ℕ) (v : Word), clean v = xs ∧
      Path c (view 0 n l (frame q (x::v))) := by
  obtain ⟨n,l,r,hr,rfl⟩ := hc
  simpa only [List.append_nil] using expose q x xs r hr [] rfl n l

theorem logical_step {q q' : Q} {x : S} {w : Word} (h : delta q x = some (q',w))
    (xs : Word) (hn : xs ≠ []) : Advance (At q (x::xs)) (At q' (xs++w)) := by
  intro c hc
  obtain ⟨n,l,v,hv,hp⟩ := next_front hc
  cases v with
  | nil => exact (hn hv.symm).elim
  | cons y ys =>
    have hm := queue_step h y ys n l
    have hw := clean_eq (tail_clean (word_tails (delta_ok h).2.1))
    refine ⟨_,TransGen.trans_right hp hm, n+1, down (junk (hist q x)) 0 :: l,
      (y::ys) ++ gap::w, ?_, rfl⟩
    rw [clean_append,hv]
    simp [clean,hw]

theorem logical_stuck {q : Q} {x : S} (h : delta q x = none) (xs : Word) :
    Flow (At q (x::xs)) Final := by
  intro c hc
  obtain ⟨n,l,v,_,hp⟩ := next_front hc
  exact ⟨_,hp,stuck h n l (v.map sym)⟩

/-- Process a prefix in front of an arbitrary nonempty reserve. -/
def Reads (q : Q) (xs : Word) (q' : Q) (ys : Word) : Prop :=
  ∀ r : Word, r ≠ [] → Flow (At q (xs++r)) (At q' (r++ys))

def Blocks (q : Q) (xs : Word) : Prop :=
  ∀ r : Word, r ≠ [] → Flow (At q (xs++r)) Final

theorem Reads.nil (q : Q) : Reads q [] q [] := by
  intro r _
  rw [List.nil_append,List.append_nil]
  exact Flow.refl _

theorem Reads.one {q q' : Q} {x : S} {w : Word} (h : delta q x = some (q',w)) :
    Reads q [x] q' w :=
  fun r hr => (logical_step h r hr).flow

theorem Reads.join {p q s : Q} {a b c d : Word} (h : Reads p a q b)
    (k : Reads q c s d) : Reads p (a++c) s (b++d) := by
  intro r hr
  have f := h (c++r) (by simp [hr])
  have g := k (r++b) (by simp [hr])
  simp only [List.append_assoc] at f g ⊢
  exact f.trans g

theorem Reads.block {p q : Q} {a b c : Word} (h : Reads p a q b)
    (k : Blocks q c) : Blocks p (a++c) := by
  intro r hr
  have f := h (c++r) (by simp [hr])
  have g := k (r++b) (by simp [hr])
  simp only [List.append_assoc] at f g ⊢
  exact f.trans g

theorem Blocks.more {q : Q} {xs : Word} (h : Blocks q xs) (ys : Word) :
    Blocks q (xs++ys) := by
  intro r hr
  rw [List.append_assoc]
  exact h (ys++r) (by simp [hr])


/-! ## Cyclic bit-stack modules -/

abbrev Stack := List Bool
def bits (d : Stack) : Word := d.map digit
def script (ops' : List Op) : Word := ops'.flatMap spelling
def segment (ops' : List Op) (d : Stack) : Word := script ops' ++ bar :: (bits d ++ [bar])

/-- The test is conditional. An active test pops and loads the top bit.
The empty stack supplies false. The gate halts on true and sets false to true. -/
def perform : Op → Bool → Stack → Option (Bool × Stack)
  | idle, a, d => some (a,d)
  | put0, true, d => some (true,false::d)
  | put1, true, d => some (true,true::d)
  | test, true, [] => some (false,[])
  | test, true, b::d => some (b,d)
  | gate, true, _ => none
  | gate, false, d => some (true,d)
  | _, false, d => some (false,d)

theorem first_bit (a b : Bool) :
    Reads (entry a) [digit b] (half a b) [] :=
  Reads.one (by cases b <;> rfl)

theorem two_ones (a : Bool) : Reads (entry a) [o,o] (last a) [] :=
  (first_bit a true).join (Reads.one (q' := last a) (x := o) (w := []) rfl)

theorem read_op (a : Bool) (op : Op) (h : ¬(a = true ∧ op = gate)) :
    Reads (entry a) (spelling op) (spin a op) [] := by
  cases op with
  | idle => exact (first_bit a false).join (Reads.one (x := z) (w := []) rfl)
  | put0 => exact (first_bit a false).join (Reads.one (x := o) (w := []) rfl)
  | put1 => exact (first_bit a true).join (Reads.one (x := z) (w := []) rfl)
  | test => exact (two_ones a).join (Reads.one (x := z) (w := []) rfl)
  | gate =>
    cases a with
    | false => exact (two_ones false).join (Reads.one (x := o) (w := []) rfl)
    | true => exact (h ⟨rfl,rfl⟩).elim

theorem block_gate : Blocks (entry true) (spelling gate) := by
  have b : Blocks (last true) [o] :=
    fun r _ => logical_stuck (q := last true) (x := o) rfl r
  exact (two_ones true).block b

theorem spin_script (a : Bool) (op : Op) (ps : List Op) :
    Reads (spin a op) (script ps) (spin a op) (script ps) := by
  have hz : Reads (spin a op) [z] (spin a op) [z] :=
    Reads.one (by cases a <;> cases op <;> rfl)
  have ho : Reads (spin a op) [o] (spin a op) [o] :=
    Reads.one (by cases a <;> cases op <;> rfl)
  induction ps with
  | nil => exact Reads.nil _
  | cons x ps ih =>
    have hh : Reads (spin a op) (spelling x) (spin a op) (spelling x) := by
      cases x with
      | idle => exact hz.join hz
      | put0 => exact hz.join ho
      | put1 => exact ho.join hz
      | test => exact (ho.join ho).join hz
      | gate => exact (ho.join ho).join ho
    exact hh.join ih

theorem copy_stack (a : Bool) (d : Stack) :
    Reads (body a) (bits d ++ [bar]) (entry a) (bits d ++ [bar]) := by
  induction d with
  | nil => exact Reads.one (x := bar) rfl
  | cons b d ih =>
    have h : Reads (body a) [digit b] (body a) [digit b] :=
      Reads.one (by cases b <;> rfl)
    exact h.join ih

theorem op_tail {a a' : Bool} {op : Op} {d d' : Stack}
    (h : perform op a d = some (a',d')) :
    Reads (spin a op) (bar :: (bits d ++ [bar])) (entry a')
      (spelling op ++ bar :: (bits d' ++ [bar])) := by
  cases op with
  | idle =>
    simp only [perform, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨ha,hd⟩ := h
    subst a'
    subst d'
    exact (Reads.one (q := spin a idle) (q' := body a) (x := bar)
      (w := [z,z,bar]) rfl).join (copy_stack a d)
  | put0 =>
    cases a <;> simp only [perform, Option.some.injEq, Prod.mk.injEq] at h
    · obtain ⟨ha,hd⟩ := h
      subst a'
      subst d'
      exact (Reads.one (q := spin false put0) (q' := body false) (x := bar)
        (w := [z,o,bar]) rfl).join (copy_stack false d)
    · obtain ⟨ha,hd⟩ := h
      subst a'
      subst d'
      exact (Reads.one (q := spin true put0) (q' := body true) (x := bar)
        (w := [z,o,bar,z]) rfl).join (copy_stack true d)
  | put1 =>
    cases a <;> simp only [perform, Option.some.injEq, Prod.mk.injEq] at h
    · obtain ⟨ha,hd⟩ := h
      subst a'
      subst d'
      exact (Reads.one (q := spin false put1) (q' := body false) (x := bar)
        (w := [o,z,bar]) rfl).join (copy_stack false d)
    · obtain ⟨ha,hd⟩ := h
      subst a'
      subst d'
      exact (Reads.one (q := spin true put1) (q' := body true) (x := bar)
        (w := [o,z,bar,o]) rfl).join (copy_stack true d)
  | test =>
    cases a with
    | false =>
      simp only [perform, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨ha,hd⟩ := h
      subst a'
      subst d'
      exact (Reads.one (q := spin false test) (q' := body false) (x := bar)
        (w := [o,o,z,bar]) rfl).join (copy_stack false d)
    | true =>
      have g : Reads (spin true test) [bar] pop [o,o,z,bar] := Reads.one rfl
      cases d with
      | nil =>
        simp only [perform, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨ha,hd⟩ := h
        subst a'
        subst d'
        exact g.join (Reads.one (q' := entry false) (x := bar) (w := [bar]) rfl)
      | cons b t =>
        simp only [perform, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨ha,hd⟩ := h
        subst a'
        subst d'
        have j : Reads pop [digit b] (body b) [] := Reads.one (by cases b <;> rfl)
        exact (g.join j).join (copy_stack b t)
  | gate =>
    cases a with
    | false =>
      simp only [perform, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨ha,hd⟩ := h
      subst a'
      subst d'
      exact (Reads.one (q := spin false gate) (q' := body true) (x := bar)
        (w := [o,o,o,bar]) rfl).join (copy_stack true d)
    | true => simp [perform] at h

theorem run_cell {a a' : Bool} {op : Op} {d d' : Stack} (ps : List Op)
    (h : perform op a d = some (a',d')) :
    Reads (entry a) (segment (op::ps) d) (entry a') (segment (ps++[op]) d') := by
  have hn : ¬(a = true ∧ op = gate) := by
    rintro ⟨rfl,rfl⟩
    simp [perform] at h
  have f := ((read_op a op hn).join (spin_script a op ps)).join (op_tail h)
  simpa only [segment,script,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
    List.append_nil,List.nil_append,List.append_assoc] using f

theorem stop_cell {a : Bool} {op : Op} {d : Stack} (ps : List Op)
    (h : perform op a d = none) : Blocks (entry a) (segment (op::ps) d) := by
  have he : a = true ∧ op = gate := by
    cases op <;> cases a <;> cases d <;> simp_all [perform]
  obtain ⟨rfl,rfl⟩ := he
  simpa only [segment,script,List.flatMap_cons,List.append_assoc] using
    block_gate.more (script ps ++ bar :: (bits d ++ [bar]))


/-! ## Serializing a straight-line program

At time t, the addressed module has the t-th instruction in its column.
All the other modules have an idle instruction there. The four-letter
initial module is a nonempty reserve even when the last data stack is empty.
-/

abbrev Mem (I : Type) := I → Stack
abbrev Reg (I : Type) := Bool × Mem I
abbrev Program (I : Type) := List (I × Op)

section Serialize
variable {I : Type} [DecidableEq I]

def execute (c : I × Op) (r : Reg I) : Option (Reg I) :=
  (perform c.2 r.1 (r.2 c.1)).map fun v => (v.1, Function.update r.2 c.1 v.2)

def run : Program I → Reg I → Option (Reg I)
  | [], r => some r
  | c::ps, r => (execute c r).bind (run ps)

theorem run_append (p q : Program I) (r : Reg I) :
    run (p++q) r = (run p r).bind (run q) := by
  induction p generalizing r with
  | nil => rfl
  | cons c p ih =>
    rw [List.cons_append, run, run]
    cases execute c r with
    | none => rfl
    | some s => exact ih s

def localOp (i : I) (c : I × Op) := if i = c.1 then c.2 else idle

def pack (is : List I) (p : Program I) (m : Mem I) :=
  is.flatMap fun i => segment (p.map (localOp i)) (m i)

theorem pack_cons (i : I) (is : List I) (p : Program I) (m : Mem I) :
    pack (i::is) p m = segment (p.map (localOp i)) (m i) ++ pack is p m := rfl

theorem pack_ne {is : List I} (hn : is ≠ []) (p : Program I) (m : Mem I) :
    pack is p m ≠ [] := by
  cases is with
  | nil => contradiction
  | cons i is => simp [pack_cons,segment]

theorem pack_update {i : I} {is : List I} (h : i ∉ is) (p : Program I)
    (m : Mem I) (d : Stack) : pack is p (Function.update m i d) = pack is p m := by
  induction is with
  | nil => rfl
  | cons j js ih =>
    have hne : j ≠ i := by rintro rfl; exact h (.head _)
    have ht : i ∉ js := fun a => h (.tail _ a)
    rw [pack_cons,pack_cons,Function.update_of_ne hne,ih ht]

theorem inactive (a : Bool) (d : Stack) (j i : I) (h : j ≠ i) (op : Op) (ps : Program I) :
    Reads (entry a) (segment (((i,op)::ps).map (localOp j)) d)
      (entry a) (segment ((ps++[(i,op)]).map (localOp j)) d) := by
  have hu := run_cell (op := idle) (a := a) (d := d) (a' := a) (d' := d)
    (ps.map (localOp j)) rfl
  simpa [localOp,h] using hu

theorem inactive_pack (a : Bool) (m : Mem I) {i : I} {is : List I} (hn : i ∉ is)
    (op : Op) (ps : Program I) :
    Reads (entry a) (pack is ((i,op)::ps) m) (entry a) (pack is (ps++[(i,op)]) m) := by
  induction is with
  | nil => exact Reads.nil _
  | cons j js ih =>
    have hne : j ≠ i := by rintro rfl; exact hn (.head _)
    exact (inactive a (m j) j i hne op ps).join (ih (fun a => hn (.tail _ a)))

theorem active_pack {a b : Bool} {m : Mem I} {i : I} {is : List I} (hi : i ∈ is)
    (nd : is.Nodup) {op : Op} (ps : Program I) {d : Stack}
    (hc : perform op a (m i) = some (b,d)) :
    Reads (entry a) (pack is ((i,op)::ps) m)
      (entry b) (pack is (ps++[(i,op)]) (Function.update m i d)) := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨hn,nd'⟩ := List.nodup_cons.mp nd
    rw [pack_cons,pack_cons]
    by_cases he : j = i
    · subst j
      rw [Function.update_self,pack_update hn]
      have head := run_cell (ps.map (localOp i)) hc
      have tail := inactive_pack b m hn op ps
      simpa [localOp] using head.join tail
    · have ht : i ∈ js := (List.mem_cons.mp hi).resolve_left (Ne.symm he)
      rw [Function.update_of_ne he]
      exact (inactive a (m j) j i he op ps).join (ih ht nd')

theorem blocked_pack {a : Bool} {m : Mem I} {i : I} {is : List I} (hi : i ∈ is)
    {op : Op} (ps : Program I) (hc : perform op a (m i) = none) :
    Blocks (entry a) (pack is ((i,op)::ps) m) := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    rw [pack_cons]
    by_cases he : j = i
    · subst j
      have head := stop_cell (ps.map (localOp i)) hc
      simpa [localOp] using head.more (pack js ((i,op)::ps) m)
    · have ht : i ∈ js := (List.mem_cons.mp hi).resolve_left (Ne.symm he)
      exact (inactive a (m j) j i he op ps).block (ih ht)

def guardWord : Word := [z,z,bar,bar]

theorem guard_step (a : Bool) {v : Word} (hv : v ≠ []) :
    Advance (At (entry a) (guardWord++v)) (At (entry a) (v++guardWord)) := by
  have f := logical_step (q := entry a) (q' := half a false) (x := z) (w := [])
    rfl (z::bar::bar::v) (by simp)
  have g : Reads (half a false) [z] (spin a idle) [] := Reads.one rfl
  have j : Reads (spin a idle) [bar] (body a) [z,z,bar] := Reads.one rfl
  have k : Reads (body a) [bar] (entry a) [bar] := Reads.one rfl
  rw [List.append_nil] at f
  exact f.thenFlow (((g.join j).join k) v hv)

def scene (is : List I) (ps : Program I) (r : Reg I) : Region :=
  At (entry r.1) (guardWord ++ pack is ps r.2)

def outcome (is : List I) (ps : Program I) : Option (Reg I) → Region
  | none => Final
  | some r => scene is ps r

theorem round_step (is : List I) (nd : is.Nodup) (c : I × Op) (hi : c.1 ∈ is)
    (ps : Program I) (r : Reg I) :
    Advance (scene is (c::ps) r) (outcome is (ps++[c]) (execute c r)) := by
  obtain ⟨i,op⟩ := c
  obtain ⟨a,m⟩ := r
  change i ∈ is at hi
  have hs := guard_step a (pack_ne (List.ne_nil_of_mem hi) ((i,op)::ps) m)
  change Advance _ (outcome _ _ ((perform op a (m i)).map
    fun v => (v.1,Function.update m i v.2)))
  cases h : perform op a (m i) with
  | none => exact hs.thenFlow (blocked_pack hi ps h guardWord (by decide))
  | some t =>
    obtain ⟨b,d⟩ := t
    exact hs.thenFlow (active_pack hi nd ps h guardWord (by decide))

def Covered (is : List I) (ps : Program I) : Prop := ∀ c ∈ ps, c.1 ∈ is

theorem rotate_run (is : List I) (nd : is.Nodup) (todo passed : Program I)
    (cov : Covered is todo) (hn : todo ≠ []) (r : Reg I) :
    Advance (scene is (todo++passed) r) (outcome is (passed++todo) (run todo r)) := by
  induction todo generalizing passed r with
  | nil => contradiction
  | cons c ps ih =>
    have f := round_step is nd c (cov c (.head _)) (ps++passed) r
    rw [List.cons_append,run]
    cases h : execute c r with
    | none =>
      rw [h] at f
      exact f
    | some t =>
      rw [h] at f
      by_cases hp : ps = []
      · subst ps
        simpa only [List.nil_append, run, Option.bind_some] using f
      · have hc : Covered is ps := fun x hx => cov x (.tail _ hx)
        have g := ih (passed++[c]) hc hp t
        rw [List.append_assoc,List.singleton_append] at g
        rw [List.append_assoc] at f
        exact f.thenFlow g.flow

theorem cycle_run (is : List I) (nd : is.Nodup) (ps : Program I)
    (cov : Covered is ps) (hn : ps ≠ []) (r : Reg I) :
    Advance (scene is ps r) (outcome is ps (run ps r)) := by
  simpa only [List.append_nil,List.nil_append] using rotate_run is nd ps [] cov hn r

end Serialize


/-! ## A compiler for any finitely supported binary TM0

The two data stacks exclude the cell being scanned. The index of the
unique control token includes the scanned bit. An empty stack reads false.
-/

open Turing

abbrev Key (Λ : Type) := Λ × Bool

inductive Loc (Λ : Type) where
  | west | east | dry | tmp
  | src (i : Key Λ)
  | dst (i : Key Λ)
  deriving DecidableEq

open Loc

section Compile
variable {Λ : Type} [DecidableEq Λ]

/-- Only dry, west and east are excluded from token storage. -/
def tokenLoc (i : Loc Λ) : Prop := i ≠ west ∧ i ≠ east ∧ i ≠ dry

def store (l r : Stack) (f : Option (Loc Λ)) (i : Loc Λ) : Stack :=
  if i = west then l else if i = east then r else if i = dry then []
  else if f = some i then [true] else []

theorem get_store (l r : Stack) (f : Option (Loc Λ)) (i : Loc Λ) :
    store l r f i = if i = west then l else if i = east then r else if i = dry then []
    else if f = some i then [true] else [] := rfl

theorem store_west (l r d : Stack) (f : Option (Loc Λ)) :
    Function.update (store l r f) west d = store d r f := by
  funext i
  by_cases hi : i = west
  · subst i; simp [store]
  · simp [Function.update_of_ne hi, store, hi]

theorem store_east (l r d : Stack) (f : Option (Loc Λ)) :
    Function.update (store l r f) east d = store l d f := by
  funext i
  by_cases hi : i = east
  · subst i; simp [store]
  · simp [Function.update_of_ne hi, store, hi]

theorem store_set (l r : Stack) (i : Loc Λ) (hi : tokenLoc i) :
    Function.update (store l r none) i [true] = store l r (some i) := by
  funext j
  by_cases h : j = i
  · subst j; simp [store, hi.1, hi.2.1, hi.2.2]
  · simp [Function.update_of_ne h,store, Ne.symm h]

theorem store_clear (l r : Stack) (i : Loc Λ) (hi : tokenLoc i) :
    Function.update (store l r (some i)) i [] = store l r none := by
  funext j
  by_cases h : j = i
  · subst j; simp [store, hi.1, hi.2.1, hi.2.2]
  · simp [Function.update_of_ne h,store, Ne.symm h]

theorem store_same (m : Mem (Loc Λ)) (i : Loc Λ) (h : m i = []) :
    Function.update m i [] = m := by
  rw [← h, Function.update_eq_self]

theorem exec_off (m : Mem (Loc Λ)) (i : Loc Λ) (op : Op) (h : op ≠ gate) :
    execute (i,op) (false,m) = some (false,m) := by
  cases op <;> simp_all [execute,perform]

theorem exec_gate_off (m : Mem (Loc Λ)) (i : Loc Λ) :
    execute (i,gate) (false,m) = some (true,m) := by
  simp [execute,perform]

theorem exec_gate_on (m : Mem (Loc Λ)) (i : Loc Λ) :
    execute (i,gate) (true,m) = none := rfl

theorem exec_test (m : Mem (Loc Λ)) (i : Loc Λ) :
    execute (i,test) (true,m) =
      some ((m i).headI, Function.update m i (m i).tail) := by
  unfold execute
  change (perform test true (m i)).map (fun v => (v.1,Function.update m i v.2)) = _
  cases h : m i with
  | nil =>
    change some (false,Function.update m i []) = some (false,Function.update m i [])
    rfl
  | cons a d => rfl

theorem exec_put0 (m : Mem (Loc Λ)) (i : Loc Λ) :
    execute (i,put0) (true,m) = some (true,Function.update m i (false :: m i)) := rfl

theorem exec_put1 (m : Mem (Loc Λ)) (i : Loc Λ) :
    execute (i,put1) (true,m) = some (true,Function.update m i (true :: m i)) := rfl

/-- Clear the accumulator on the always empty stack, then use the gate to set it. -/
def resetBit : Program (Loc Λ) := [(dry,test), (dry,gate)]
def loadBit (i : Loc Λ) : Program (Loc Λ) := resetBit ++ [(i,test)]
def clearBit : Program (Loc Λ) := [(dry,test)]
def pushOp : Bool → Op | false => put0 | true => put1

/-- If active, leave a token on tmp until the result of the pop is known.
A true result removes that token. A false result leaves it for the second branch. -/
def branchBit (i : Loc Λ) (q : Λ) : Program (Loc Λ) :=
  [(tmp,put1), (i,test), (tmp,test), (dst (q,true),put1)] ++
  loadBit tmp ++ [(dst (q,false),put1)]

def translate (x : Bool) : Option (Λ × TM0.Stmt Bool) → Program (Loc Λ)
  | none => [(dry,gate)]
  | some (q,.write y) => [(dst (q,y),put1)]
  | some (q,.move .left) => (east,pushOp x) :: branchBit west q
  | some (q,.move .right) => (west,pushOp x) :: branchBit east q

def block (i : Key Λ) (v : Option (Λ × TM0.Stmt Bool)) : Program (Loc Λ) :=
  loadBit (src i) ++ translate i.2 v ++ clearBit

def commit (i : Key Λ) : Program (Loc Λ) :=
  loadBit (dst i) ++ [(src i,put1)] ++ clearBit

def live (f : Loc Λ) (l r : Stack) : Reg (Loc Λ) :=
  (false, store l r (some f))

/-- The next control token and the two finite stack representatives. -/
def advanceTape (x : Bool) (l r : Stack) :
    Λ × TM0.Stmt Bool → Key Λ × Stack × Stack
  | (q,.write y) => ((q,y),l,r)
  | (q,.move .left) => ((q,l.headI), l.tail, x::r)
  | (q,.move .right) => ((q,r.headI), x::l, r.tail)

def staged (v : Key Λ × Stack × Stack) : Reg (Loc Λ) := live (dst v.1) v.2.1 v.2.2
def current (v : Key Λ × Stack × Stack) : Reg (Loc Λ) := live (src v.1) v.2.1 v.2.2

section Blocks

theorem commit_on (i : Key Λ) (l r : Stack) :
    run (commit i) (live (dst i) l r) = some (live (src i) l r) := by
  simp [commit,live,loadBit,resetBit,clearBit,run,
    exec_off,exec_gate_off,exec_gate_on,exec_test,exec_put0,exec_put1,
    get_store,store_west,store_east,store_clear,store_set,store_same,Bool.default_bool]
  funext j; simp [store, Function.update_apply]; split_ifs <;> simp_all

theorem commit_off (i f : Key Λ) (l r : Stack) (hf : f ≠ i) :
    run (commit i) (live (dst f) l r) = some (live (dst f) l r) := by
  simp [commit,live,loadBit,resetBit,clearBit,run,hf,
    exec_off,exec_gate_off,exec_gate_on,exec_test,exec_put0,exec_put1,
    get_store,store_west,store_east,store_clear,store_set,store_same,Bool.default_bool]

theorem commit_src (i f : Key Λ) (l r : Stack) :
    run (commit i) (live (src f) l r) = some (live (src f) l r) := by
  simp [commit,live,loadBit,resetBit,clearBit,run,
    exec_off,exec_gate_off,exec_gate_on,exec_test,exec_put0,exec_put1,
    get_store,store_west,store_east,store_clear,store_set,store_same,Bool.default_bool]

theorem block_off (i : Key Λ) (v : Option (Λ × TM0.Stmt Bool)) (l r : Stack)
    (f : Loc Λ) (hn : f ≠ src i) (ht : f ≠ tmp) :
    run (block i v) (live f l r) = some (live f l r) := by
  have hp : pushOp i.2 ≠ gate := by cases i.2 <;> decide
  cases v with
  | none => simp [block,live,loadBit,resetBit,clearBit,translate,run,hn,
      exec_off,exec_gate_off,exec_gate_on,exec_test,exec_put0,exec_put1,
      get_store,store_west,store_east,store_clear,store_set,store_same,Bool.default_bool]
  | some val =>
    obtain ⟨q,s⟩ := val
    cases s with
    | move dir' =>
      cases dir' <;>
        simp [block,live,loadBit,resetBit,clearBit,translate,branchBit,run,hn,ht,hp,
          exec_off,exec_gate_off,exec_gate_on,exec_test,exec_put0,exec_put1,
          get_store,store_west,store_east,store_clear,store_set,store_same,Bool.default_bool]
    | write y => simp [block,live,loadBit,resetBit,clearBit,translate,run,hn,
        exec_off,exec_gate_off,exec_gate_on,exec_test,exec_put0,exec_put1,
        get_store,store_west,store_east,store_clear,store_set,store_same,Bool.default_bool]

set_option maxHeartbeats 1200000 in
theorem block_on (i : Key Λ) (v : Option (Λ × TM0.Stmt Bool)) (l r : Stack) :
    run (block i v) (live (src i) l r) =
      (v.map (advanceTape i.2 l r)).map staged := by
  obtain ⟨a,x⟩ := i
  cases v with
  | none => simp [block,live,loadBit,resetBit,clearBit,translate,run,
      exec_off,exec_gate_off,exec_gate_on,exec_test,exec_put0,exec_put1,
      get_store,store_west,store_east,store_clear,store_set,store_same,Bool.default_bool]
  | some val =>
    obtain ⟨q,s⟩ := val
    cases s with
    | write y =>
      simp [block,live,loadBit,resetBit,clearBit,translate,run,advanceTape,staged,
        exec_off,exec_gate_off,exec_gate_on,exec_test,exec_put0,exec_put1,
        get_store,store_west,store_east,store_clear,store_set,store_same,Bool.default_bool]
      funext j; simp [store, Function.update_apply]; split_ifs <;> simp_all
    | move dir' =>
      cases dir' with
      | left =>
        cases l with
        | nil =>
          cases x <;> (simp [block,live,loadBit,resetBit,clearBit,translate,pushOp,
            branchBit,run,advanceTape,staged,
            exec_off,exec_gate_off,exec_gate_on,exec_test,exec_put0,exec_put1,
            get_store,store_west,store_east,store_clear,store_set,store_same,Bool.default_bool]; funext j; simp [store, Function.update_apply]; split_ifs <;> simp_all)
        | cons b bs =>
          cases b <;> cases x <;> (simp [block,live,loadBit,resetBit,clearBit,translate,
            pushOp,branchBit,run,advanceTape,staged,
            exec_off,exec_gate_off,exec_gate_on,exec_test,exec_put0,exec_put1,
            get_store,store_west,store_east,store_clear,store_set,store_same,Bool.default_bool]; funext j; simp [store, Function.update_apply]; split_ifs <;> simp_all)
      | right =>
        cases r with
        | nil =>
          cases x <;> (simp [block,live,loadBit,resetBit,clearBit,translate,pushOp,
            branchBit,run,advanceTape,staged,
            exec_off,exec_gate_off,exec_gate_on,exec_test,exec_put0,exec_put1,
            get_store,store_west,store_east,store_clear,store_set,store_same,Bool.default_bool]; funext j; simp [store, Function.update_apply]; split_ifs <;> simp_all)
        | cons b bs =>
          cases b <;> cases x <;> (simp [block,live,loadBit,resetBit,clearBit,translate,
            pushOp,branchBit,run,advanceTape,staged,
            exec_off,exec_gate_off,exec_gate_on,exec_test,exec_put0,exec_put1,
            get_store,store_west,store_east,store_clear,store_set,store_same,Bool.default_bool]; funext j; simp [store, Function.update_apply]; split_ifs <;> simp_all)

end Blocks


/-- A whole bank of disabled instructions leaves its state unchanged. -/
theorem scan_neutral {α : Type} (f : α → Program (Loc Λ)) (ss : List α)
    (y : Option (Reg (Loc Λ))) (h : ∀ i, y.bind (run (f i)) = y) :
    y.bind (run (ss.flatMap f)) = y := by
  cases y with
  | none => rfl
  | some r =>
    change ∀ i, run (f i) r = some r at h
    change run (ss.flatMap f) r = some r
    induction ss with
    | nil => rfl
    | cons a ss ih =>
      rw [List.flatMap_cons,run_append,h]
      exact ih

theorem scan_one {α : Type} (f : α → Program (Loc Λ)) (ss : List α)
    (i : α) (hi : i ∈ ss) (x : Reg (Loc Λ)) (y : Option (Reg (Loc Λ)))
    (hoff : ∀ j, i ≠ j → run (f j) x = some x)
    (hon : run (f i) x = y) (hafter : ∀ j, y.bind (run (f j)) = y) :
    run (ss.flatMap f) x = y := by
  induction ss with
  | nil => contradiction
  | cons a ss ih =>
    rw [List.flatMap_cons,run_append]
    by_cases e : i = a
    · subst a
      rw [hon]
      exact scan_neutral f ss y hafter
    · rw [hoff a e]
      exact ih ((List.mem_cons.mp hi).resolve_left e)

theorem commit_correct (ss : List (Key Λ)) (v : Key Λ × Stack × Stack)
    (hi : v.1 ∈ ss) : run (ss.flatMap commit) (staged v) = some (current v) := by
  obtain ⟨i,l,r⟩ := v
  refine scan_one commit ss i hi _ _ ?_ (commit_on i l r) ?_
  · exact fun j hj => commit_off j i l r hj
  · exact fun j => commit_src j i l r

variable [Inhabited Λ]

def rows (M : TM0.Machine Bool Λ) (i : Key Λ) := block i (M i.1 i.2)

def schedule (M : TM0.Machine Bool Λ) (ss : List (Key Λ)) : Program (Loc Λ) :=
  ss.flatMap (rows M) ++ ss.flatMap commit

theorem schedule_ne (M : TM0.Machine Bool Λ) (ss : List (Key Λ))
    {i : Key Λ} (hi : i ∈ ss) : schedule M ss ≠ [] := by
  cases ss with
  | nil => contradiction
  | cons j ss =>
    simp [schedule, List.flatMap_cons, commit, loadBit, resetBit]

theorem stage_correct (M : TM0.Machine Bool Λ) (ss : List (Key Λ))
    (i : Key Λ) (hi : i ∈ ss) (l r : Stack) :
    run (ss.flatMap (rows M)) (live (src i) l r) =
      ((M i.1 i.2).map (advanceTape i.2 l r)).map staged := by
  refine scan_one (rows M) ss i hi _ _ ?_ (block_on i _ l r) ?_
  · intro j hne
    exact block_off j _ l r (src i) (by simp [hne]) (by simp)
  · intro j
    cases (M i.1 i.2).map (advanceTape i.2 l r) with
    | none => rfl
    | some v => exact block_off j _ v.2.1 v.2.2 (dst v.1) (by simp) (by simp)

noncomputable def keys (F : Finset Λ) : List (Key Λ) :=
  (F ×ˢ (Finset.univ : Finset Bool)).toList

theorem key_mem {F : Finset Λ} (i : Key Λ) (hi : i.1 ∈ F) : i ∈ keys F := by
  simp [keys,hi]

theorem advance_label (s : TM0.Stmt Bool) (q : Λ) (x : Bool) (l r : Stack) :
    (advanceTape x l r (q,s)).1.1 = q := by
  cases s with
  | move d => cases d <;> rfl
  | write _ => rfl

theorem scheduled (M : TM0.Machine Bool Λ) (F : Finset Λ)
    (hs : TM0.Supports M ↑F) (i : Key Λ) (hi : i.1 ∈ F) (l r : Stack) :
    run (schedule M (keys F)) (live (src i) l r) =
      ((M i.1 i.2).map (advanceTape i.2 l r)).map current := by
  rw [schedule,run_append,stage_correct M (keys F) i (key_mem i hi)]
  cases h : M i.1 i.2 with
  | none => rfl
  | some v =>
    obtain ⟨q,s⟩ := v
    have hq : q ∈ F := hs.2 (show (q, s) ∈ M i.1 i.2 from h) hi
    have hn : (advanceTape i.2 l r (q,s)).1.1 ∈ F := by rw [advance_label]; exact hq
    exact commit_correct (keys F) (advanceTape i.2 l r (q,s)) (key_mem _ hn)

/-- Put the only variable-length input stack first. All remaining initial modules
are fixed constants for a fixed machine and finite support. -/
def others (ps : Program (Loc Λ)) : List (Loc Λ) :=
  ((ps.map Prod.fst).filter (fun j => decide (j ≠ east))).dedup

def places (ps : Program (Loc Λ)) := east :: others ps

theorem east_out (ps : Program (Loc Λ)) : east ∉ others ps := by
  simp [others]

theorem places_nodup (ps : Program (Loc Λ)) : (places ps).Nodup :=
  List.nodup_cons.mpr ⟨east_out ps,List.nodup_dedup _⟩

theorem places_covered (ps : Program (Loc Λ)) : Covered (places ps) ps := by
  intro c hc
  by_cases he : c.1 = east
  · exact List.mem_cons.mpr (Or.inl he)
  have hm : c.1 ∈ ps.map Prod.fst := List.mem_map.mpr ⟨c,hc,rfl⟩
  apply List.mem_cons.mpr
  right
  unfold others
  exact List.mem_dedup.mpr (List.mem_filter.mpr ⟨hm,by simp [he]⟩)

noncomputable def interp (M : TM0.Machine Bool Λ) (F : Finset Λ) (v : Key Λ × Stack × Stack) :
    Region :=
  let ps := schedule M (keys F)
  scene (places ps) ps (current v)

def tapeCfg (v : Key Λ × Stack × Stack) : TM0.Cfg Bool Λ :=
  ⟨v.1.1, ⟨v.1.2, ListBlank.mk v.2.1, ListBlank.mk v.2.2⟩⟩

theorem binary_step (M : TM0.Machine Bool Λ) (i : Key Λ) (l r : Stack) :
    TM0.step M (tapeCfg (i,l,r)) = ((M i.1 i.2).map (advanceTape i.2 l r)).map tapeCfg := by
  simp only [TM0.step,tapeCfg]
  cases M i.1 i.2 with
  | none => rfl
  | some v =>
    obtain ⟨q,s⟩ := v
    cases s with
    | write _ => rfl
    | move d => cases d <;> rfl

def model (M : TM0.Machine Bool Λ) (F : Finset Λ)
    (a : TM0.Cfg Bool Λ) (c : Config) : Prop :=
  ∃ v : Key Λ × Stack × Stack, v.1.1 ∈ F ∧ a = tapeCfg v ∧ interp M F v c

theorem compiled (M : TM0.Machine Bool Λ) (F : Finset Λ) (hs : TM0.Supports M ↑F)
    (a : TM0.Cfg Bool Λ) (c : Config) (hc : model M F a c) :
    match TM0.step M a with
    | none => Halts table c
    | some b => ∃ d, March c d ∧ model M F b d := by
  obtain ⟨⟨i,l,r⟩,hi,rfl,hm⟩ := hc
  change i.1 ∈ F at hi
  let ps := schedule M (keys F)
  have hn : ps ≠ [] := schedule_ne M _ (key_mem i hi)
  have ha := cycle_run (places ps) (places_nodup ps) ps (places_covered ps)
    hn (live (src i) l r)
  obtain ⟨d,hd,hd'⟩ := ha c hm
  change outcome (places ps) ps (run (schedule M (keys F)) (live (src i) l r)) d at hd'
  rw [scheduled M F hs i hi l r] at hd'
  rw [binary_step]
  cases h : M i.1 i.2 with
  | none =>
    rw [h] at hd'
    exact ⟨d,hd.to_reflTransGen,hd'⟩
  | some v =>
    obtain ⟨q,s⟩ := v
    rw [h] at hd'
    have hq : q ∈ F := hs.2 (show (q, s) ∈ M i.1 i.2 from h) hi
    have hnew : (advanceTape i.2 l r (q,s)).1.1 ∈ F := by
      rw [advance_label]
      exact hq
    exact ⟨d,hd,advanceTape i.2 l r (q,s),hnew,rfl,hd'⟩

end Compile


/-! ## Reflection of termination

Since the physical rules are deterministic, each positive simulation path
strictly decreases the remaining time of any terminating run. The simulated
machine need not already be at a physical dead end when its own step is absent.
-/

inductive Budget : ℕ → Config → Prop
  | done {c} : Final c → Budget 0 c
  | more {n c d} : Step table c d → Budget n d → Budget (n+1) c

theorem finite_budget {c : Config} (hc : Halts table c) : ∃ n, Budget n c := by
  obtain ⟨d,p,hd⟩ := hc
  refine ReflTransGen.head_induction_on (motive := fun x _ => ∃ n, Budget n x)
    p ⟨0,.done hd⟩ ?_
  intro x y hxy _ ih
  obtain ⟨n,hn⟩ := ih
  exact ⟨n+1,.more hxy hn⟩

theorem unique_step {a b c : Config} (h : Step table a b) (k : Step table a c) :
    b = c := by
  obtain ⟨r,hr,hp,hs,rfl⟩ := h
  obtain ⟨u,hu,hp',hs',rfl⟩ := k
  rw [deterministic r hr u hu (hp.trans hp'.symm) (hs.trans hs'.symm)]

theorem shorter {n : ℕ} {c d : Config} (h : Budget n c) (s : Step table c d) :
    ∃ k < n, Budget k d := by
  cases h with
  | done hd => exact (hd d s).elim
  | more he h' =>
    rw [unique_step s he]
    exact ⟨_,Nat.lt_succ_self _,h'⟩

theorem shrinks {n : ℕ} {c d : Config} (h : Budget n c) (p : March c d) :
    ∃ k < n, Budget k d := by
  induction p with
  | single s => exact shorter h s
  | tail _ s ih =>
    obtain ⟨m,hm,h'⟩ := ih
    obtain ⟨k,hk,h''⟩ := shorter h' s
    exact ⟨k,lt_trans hk hm,h''⟩

theorem halts_before {c d : Config} (p : Path c d) (h : Halts table d) :
    Halts table c := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨b,p.trans hb,he⟩

open StateTransition

theorem simulation_iff {A : Type} (f : A → Option A) (R : A → Config → Prop)
    (law : ∀ a c, R a c → match f a with
      | none => Halts table c
      | some b => ∃ d, March c d ∧ R b d)
    {a : A} {c : Config} (hc : R a c) :
    Halts table c ↔ (StateTransition.eval f a).Dom := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := finite_budget h
    clear h
    suffices hrev : ∀ k : ℕ, ∀ u v, R u v → Budget k v → (StateTransition.eval f u).Dom from
      hrev n a c hc hn
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a c hc hn
      have hsim := law a c hc
      cases he : f a with
      | none => exact Part.dom_iff_mem.mpr ⟨a,mem_eval.mpr ⟨ReflTransGen.refl,he⟩⟩
      | some b =>
        rw [he] at hsim
        obtain ⟨d,p,hd⟩ := hsim
        obtain ⟨m,hm,hb⟩ := shrinks hn p
        have hreach : StateTransition.Reaches f a b := ReflTransGen.single he
        rw [reaches_eval hreach]
        exact ih m hm b d hd hb
  · intro h
    obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp h
    refine StateTransition.evalInduction (C := fun x => ∀ c, R x c → Halts table c)
      hb ?_ c hc
    intro x _ ih c hx
    have hsim := law x c hx
    cases he : f x with
    | none =>
      rw [he] at hsim
      exact hsim
    | some y =>
      rw [he] at hsim
      obtain ⟨d,p,hd⟩ := hsim
      exact halts_before p.to_reflTransGen (ih y he d hd)


/-! ## Computable, valid initial configurations -/

abbrev Input := ℕ × List ℕ × List ℕ

theorem bits_clean (d : Stack) : gap ∉ bits d := by
  intro h
  obtain ⟨x,_,hx⟩ := List.mem_map.mp h
  cases x <;> simp [digit] at hx

theorem script_clean (p : List Op) : gap ∉ script p := by
  intro h
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
  cases x <;> simp [spelling] at hx

theorem pack_clean {I : Type} [DecidableEq I] (is : List I) (p : Program I) (m : Mem I) :
    gap ∉ pack is p m := by
  intro h
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  simp [segment,script_clean,bits_clean] at hi

theorem frame_small (q : Q) (w : Word) : ∀ t ∈ frame q w, t < 528 := by
  intro t ht
  cases w with
  | nil => contradiction
  | cons x xs =>
    rcases List.mem_cons.mp ht with h | h
    · subst t
      exact down_lt _ (Nat.zero_le _)
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      exact down_lt (plain y) (Nat.zero_le _)

theorem start_view (p : ℕ) (r l : List ℕ) : start (p,r,l) = view p 0 l r := by
  simp only [start, view, Config.mk.injEq, true_and]
  funext i
  simp only [ribbon, sub_zero, zero_sub]

section Load
variable {Λ : Type} [DecidableEq Λ] [Inhabited Λ]

def boot (xs : Stack) : Reg (Loc Λ) :=
  live (src (default,xs.headI)) [] xs.tail

def initial (ps : Program (Loc Λ)) (xs : Stack) : Input :=
  (0, frame (entry false) (guardWord ++ pack (places ps) ps (boot (Λ := Λ) xs).2), [])

theorem initial_valid {N : ℕ} (hN : 528 ≤ N) (ps : Program (Loc Λ)) (xs : Stack) :
    Valid 3 N (initial ps xs) := by
  unfold initial
  refine ⟨show 0 < 3 by decide,?_,by simp⟩
  intro t ht
  dsimp at ht
  exact lt_of_lt_of_le (frame_small _ _ t ht) hN

theorem initial_scene (ps : Program (Loc Λ)) (xs : Stack) :
    scene (places ps) ps (boot (Λ := Λ) xs) (start (initial ps xs)) := by
  let w := guardWord ++ pack (places ps) ps (boot (Λ := Λ) xs).2
  have h : gap ∉ w := by simp [w,guardWord,pack_clean]
  exact ⟨0,[],w,clean_eq h,start_view 0 _ []⟩

def preamble (ps : Program (Loc Λ)) : List ℕ :=
  down (mark (entry false) z) 0 :: sym z :: sym bar :: sym bar ::
    ((script (ps.map (localOp east))).map sym ++ [sym bar])

def trailer (ps : Program (Loc Λ)) (b : Bool) : List ℕ :=
  sym bar :: (pack (others ps) ps (store [] [] (some (src (default,b))))).map sym

theorem initial_eq (ps : Program (Loc Λ)) (xs : Stack) :
    initial ps xs =
    (0, preamble ps ++ (xs.tail.map (sym ∘ digit) ++ trailer ps xs.headI), []) := by
  let f : Loc Λ := src (default,xs.headI)
  have hp : pack (others ps) ps (store [] xs.tail (some f)) =
      pack (others ps) ps (store [] [] (some f)) := by
    rw [← store_east [] [] xs.tail (some f),pack_update (east_out ps)]
  dsimp [f] at hp
  simp [initial,boot,live,places,guardWord,frame,pack_cons,segment,get_store,
    preamble,trailer,hp,bits,List.map_map,List.append_assoc]

theorem initial_prim (ps : Program (Loc Λ)) : Primrec (initial ps) := by
  have hmap : Primrec₂ (fun (_ : Stack) (b : Bool) => (sym ∘ digit) b) :=
    ((Primrec.dom_bool (sym ∘ digit)).comp Primrec.snd).to₂
  have hbits : Primrec (fun l : Stack => l.tail.map (sym ∘ digit)) :=
    Primrec.list_map Primrec.list_tail hmap
  have ht : Primrec (fun l : Stack => trailer ps l.headI) :=
    (Primrec.dom_bool (trailer ps)).comp Primrec.list_headI
  have hm := Primrec.list_append.comp (Primrec.const (preamble ps))
    (Primrec.list_append.comp hbits ht)
  exact ((Primrec.const (0 : ℕ)).pair (hm.pair (Primrec.const ([] : List ℕ)))).of_eq
    fun xs => (initial_eq ps xs).symm

theorem start_correct (M : TM0.Machine Bool Λ) {F : Finset Λ} (hs : TM0.Supports M ↑F)
    (xs : Stack) :
    Halts table (start (initial (schedule M (keys F)) xs)) ↔ (TM0.eval M xs).Dom := by
  let ps := schedule M (keys F)
  have hm : model M F (TM0.init xs) (start (initial ps xs)) :=
    ⟨((default,xs.headI),[],xs.tail),hs.1,rfl,initial_scene ps xs⟩
  exact simulation_iff (TM0.step M) (model M F)
    (fun a c hc => by
      have h := compiled M F hs a c hc
      cases hs' : TM0.step M a <;> simpa [hs'] using h) hm

end Load

theorem pull {A B : Type} [Primcodable A] [Primcodable B] {p : B → Prop} {q : A → Prop}
    {f : A → B} (hp : ComputablePred p) (hf : Computable f)
    (he : ∀ a, p (f a) ↔ q a) : ComputablePred q := by
  obtain ⟨g,hg,rfl⟩ := ComputablePred.computable_iff.mp hp
  have hc : ComputablePred (fun a => (g (f a) : Prop)) :=
    ComputablePred.computable_iff.mpr ⟨fun a => g (f a),hg.comp hf,rfl⟩
  exact hc.of_eq he

def Answer (N : ℕ) (c : Input) := Valid 3 N c ∧ Halts table (start c)

theorem decide_binary {N : ℕ} (hN : 528 ≤ N) (hp : ComputablePred (Answer N)) {Λ : Type} [Inhabited Λ]
    (M : TM0.Machine Bool Λ) {F : Finset Λ} (hs : TM0.Supports M ↑F) :
    ComputablePred (fun l : Stack => (TM0.eval M l).Dom) := by
  classical
  let ps := schedule M (keys F)
  refine pull hp (initial_prim ps).to_comp ?_
  intro l
  exact ⟨fun h => (start_correct M hs l).mp h.2,
    fun h => ⟨initial_valid hN ps l,(start_correct M hs l).mpr h⟩⟩


/-! ## Importing universality from Mathlib

We only ask about a fixed unary family of inputs to each fixed machine.
Therefore no effective coding of the types of machine labels, or of the
finite supports produced by the compiler, is needed.
-/

theorem repeated_block (v : List Bool) :
    Primrec (fun n : ℕ => (List.replicate n v).flatten) := by
  have step : Primrec₂ (fun (_ : ℕ) (l : List Bool) => v ++ l) :=
    (Primrec.list_append.comp (Primrec.const v) Primrec.snd).to₂
  refine (Primrec.nat_rec₁ ([] : List Bool) step).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change v ++ _ = _
    rw [ih,List.replicate_succ,List.flatten_cons]

theorem repeated_flatMap {A : Type} (g : A → List Bool) (x y z' : A) :
    Primrec (fun n : ℕ => (x::y::List.replicate n z').flatMap g) := by
  have hp := Primrec.list_append.comp (Primrec.const (g x))
    (Primrec.list_append.comp (Primrec.const (g y)) (repeated_block (g z')))
  refine hp.of_eq ?_
  intro n
  rw [List.flatMap_cons,List.flatMap_cons]
  have ht : (List.replicate n z').flatMap g = (List.replicate n (g z')).flatten := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.replicate_succ,List.flatMap_cons,
        List.flatten_cons,ih]
  rw [ht]

section Alphabet
variable {Γ Λ σ : Type} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]

theorem to_bits_dom (M : Λ → TM1.Stmt Γ Λ σ) {n : ℕ}
    (enc : Γ → List.Vector Bool n) (dec : List.Vector Bool n → Γ)
    (h0 : enc default = List.Vector.replicate n false) (he : ∀ a, dec (enc a) = a)
    (l : List Γ) :
    (TM1.eval (TM1to1.tr enc dec M) (l.flatMap (fun x => (enc x).toList))).Dom ↔
      (TM1.eval M l).Dom := by
  have ht : TM1to1.trTape h0 (Tape.mk₁ l) =
      Tape.mk₁ (l.flatMap (fun x => (enc x).toList)) := by
    rw [Tape.mk₁,Tape.mk₂,TM1to1.trTape_mk'] <;> rfl
  have hc : TM1to1.trCfg enc h0 (TM1.init l : TM1.Cfg Γ Λ σ) =
      (TM1.init (l.flatMap fun x => (enc x).toList) :
        TM1.Cfg Bool (TM1to1.Λ' Γ Λ σ) σ) := by
    simp only [TM1.init,TM1to1.trCfg,ht] <;> rfl
  exact StateTransition.tr_eval_dom
    (TM1to1.tr_respects (enc := enc) (dec := dec) (M := M) (enc0 := h0) (encdec := he)) hc

theorem decide_one [Fintype Γ] [Fintype σ]
    {N : ℕ} (hN : 528 ≤ N) (hp : ComputablePred (Answer N)) (M : Λ → TM1.Stmt Γ Λ σ)
    {F : Finset Λ} (h : TM1.Supports M F) (x y z' : Γ) :
    ComputablePred (fun n => (TM1.eval M (x :: y :: List.replicate n z')).Dom) := by
  obtain ⟨n,enc,dec,h0,he⟩ := TM1to1.exists_enc_dec (Γ := Γ)
  let B := TM1to1.tr enc dec M
  have hb : TM1.Supports B (TM1to1.trSupp M F) :=
    TM1to1.tr_supports (enc := enc) (dec := dec) (M := M) h
  have hu := decide_binary hN hp (TM1to0.tr B) (TM1to0.tr_supports B hb)
  refine pull hu (repeated_flatMap (fun a => (enc a).toList) x y z').to_comp ?_
  intro k
  rw [TM1to0.tr_eval]
  exact to_bits_dom M enc dec h0 he _

end Alphabet

theorem decide_stacks {K Λ σ : Type} {Γ : K → Type} [DecidableEq K] [Fintype K]
    [∀ k, Fintype (Γ k)] [Inhabited Λ] [Inhabited σ] [Fintype σ]
    {N : ℕ} (hN : 528 ≤ N) (hp : ComputablePred (Answer N)) (M : Λ → TM2.Stmt Γ Λ σ)
    {F : Finset Λ} (h : TM2.Supports M F) (k : K) (x y z' : Γ k) :
    ComputablePred (fun n =>
      (TM2.eval M k (x :: y :: List.replicate n z').reverse).Dom) := by
  let cell : Γ k → TM2to1.Γ' K Γ :=
    fun a => (false, Function.update (fun _ => none) k (some a))
  let top : TM2to1.Γ' K Γ := (true, (cell x).2)
  have hh := decide_one hN hp (TM2to1.tr M) (TM2to1.tr_supports M h)
    top (cell y) (cell z')
  apply hh.of_eq
  intro n
  have ht : TM2to1.trInit (Γ := Γ) k (x :: y :: List.replicate n z').reverse =
      top :: cell y :: List.replicate n (cell z') := by
    unfold TM2to1.trInit
    change (true, ((x :: y :: List.replicate n z').reverse.reverse.map cell).headI.2) ::
        ((x :: y :: List.replicate n z').reverse.reverse.map cell).tail =
      top :: cell y :: List.replicate n (cell z')
    rw [List.reverse_reverse, List.map_cons, List.map_cons, List.map_replicate]
    rfl
  rw [← ht]
  exact TM2to1.tr_eval_dom M k _

namespace Source

open Turing.PartrecToTM2

def oneBit : ℕ → PosNum
  | 0 => PosNum.one
  | n+1 => (oneBit n).bit0

theorem oneBit_value (n : ℕ) : (oneBit n : ℕ) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [oneBit, PosNum.cast_bit0,ih,pow_succ,mul_two]

theorem tr_oneBit (n : ℕ) : trPosNum (oneBit n) = List.replicate n Γ'.bit0 ++ [Γ'.bit1] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [oneBit,trPosNum,ih,List.replicate_succ,List.cons_append]

theorem input_pow (n : ℕ) :
    trList [2^n] = (Γ'.cons :: Γ'.bit1 :: List.replicate n Γ'.bit0).reverse := by
  have ht : trNat (2^n) = trPosNum (oneBit n) := by
    rw [trNat,← oneBit_value n,PosNum.of_to_nat] <;> rfl
  simp [trList,ht,tr_oneBit,List.append_assoc,List.reverse_replicate]

theorem decide_code {N : ℕ} (hN : 528 ≤ N) (hp : ComputablePred (Answer N)) (c : Turing.ToPartrec.Code) :
    ComputablePred (fun n : ℕ => (c.eval [2^n]).Dom) := by
  letI : Fintype K' :=
    ⟨{K'.main,K'.rev,K'.aux,K'.stack},by intro k; cases k <;> simp⟩
  letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
  let M : Λ' → TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ') := tr
  have hs : TM2.Supports M (codeSupp c Cont'.halt) := tr_supports c Cont'.halt
  have hd := decide_stacks (Γ := fun _ : K' => Γ') hN hp M hs
    K'.main Γ'.cons Γ'.bit1 Γ'.bit0
  apply hd.of_eq
  intro n
  rw [← input_pow]
  have ht : (TM2.init K'.main (trList [2^n]) :
       TM2.Cfg (fun _ : K' => Γ') Λ' (Option Γ')) = PartrecToTM2.init c [2^n] := by
    have he : Function.update (fun _ : K' => ([] : List Γ')) K'.main (trList [2^n]) =
        K'.elim (trList [2^n]) [] [] [] := by
      funext i
      cases i <;> simp [K'.elim,Function.update]
    unfold TM2.init PartrecToTM2.init
    rw [he] <;> rfl
  change (StateTransition.eval (TM2.step M) (TM2.init K'.main (trList [2^n]))).Dom ↔ _
  rw [ht]
  change (StateTransition.eval (TM2.step tr) (PartrecToTM2.init c [2^n])).Dom ↔ _
  rw [PartrecToTM2.tr_eval] <;> rfl

end Source


/-- Search only for an exponent. On our input family the answer is unique. -/
noncomputable def readExponent (m : ℕ) : Part ℕ :=
  Nat.rfind (fun k => Part.some (decide ((2:ℕ)^k = m)))

theorem exponent_part : Partrec readExponent := by
  have pp : Primrec₂ (fun m k : ℕ => m^k) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hpow : Primrec (fun n : ℕ => (2:ℕ)^n) := pp.comp (Primrec.const 2) Primrec.id
  have he : PrimrecPred (fun p : ℕ × ℕ => (2:ℕ)^p.2 = p.1) :=
    Primrec.eq.comp (hpow.comp Primrec.snd) Primrec.fst
  have hh : Primrec₂ (fun m k : ℕ => decide ((2:ℕ)^k = m)) := he.decide.to₂
  exact Partrec.rfind hh.to_comp.partrec₂

theorem exponent_pow (n : ℕ) : readExponent (2^n) = Part.some n := by
  apply Part.eq_some_iff.mpr
  refine Nat.mem_rfind.mpr ⟨?_,?_⟩
  · simp
  · intro k hk
    have hn : (2:ℕ)^k ≠ 2^n := ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hk)
    simp [hn]

noncomputable def universal (m : ℕ) : Part ℕ :=
  (readExponent m).bind fun n => Nat.Partrec.Code.eval
    (Denumerable.ofNat Nat.Partrec.Code n) 0

theorem universal_part : Partrec universal := by
  have h : Partrec₂ (fun (_ n : ℕ) => Nat.Partrec.Code.eval
      (Denumerable.ofNat Nat.Partrec.Code n) 0) :=
    (Nat.Partrec.Code.eval_part.comp
      ((Computable.ofNat Nat.Partrec.Code).comp Computable.snd) (Computable.const 0)).to₂
  exact exponent_part.bind h

theorem undecidable {N : ℕ} (hN : 528 ≤ N) : ¬ComputablePred (Answer N) := by
  intro hp
  obtain ⟨c,hc⟩ := Turing.ToPartrec.Code.exists_code
    (Nat.Partrec'.part_iff₁.mpr universal_part)
  have h := Source.decide_code hN hp c
  apply ComputablePred.halting_problem 0
  refine pull h (Computable.encode (α := Nat.Partrec.Code)) ?_
  intro i
  change (c.eval [2^Encodable.encode i]).Dom ↔ (Nat.Partrec.Code.eval i 0).Dom
  have hv := hc ⟨[2^Encodable.encode i],rfl⟩
  change c.eval [2^Encodable.encode i] =
    ((fun t : ℕ => [t]) <$> universal (2^Encodable.encode i)) at hv
  rw [hv]
  change (universal (2^Encodable.encode i)).Dom ↔ _
  rw [universal,exponent_pow,Part.bind_some,Denumerable.ofNat_encode]

/-- The same list meets the stronger alphabet bound, including the input condition. -/
theorem at_528 :
    Deterministic table ∧ Reversible table ∧ Size table 3 528 ∧
      ¬ComputablePred (fun c : Input => Valid 3 528 c ∧ Halts table (start c)) :=
  ⟨deterministic,reversible,sized,undecidable le_rfl⟩

end Machine

end OMA.S_reversible_3_states_fewer_600

theorem OMA.solution : type_of% @OMA.S_reversible_3_states_fewer_600.main := by
  open OMA.S_reversible_3_states_fewer_600 in
  refine ⟨Machine.table, Machine.deterministic, Machine.reversible, ?_,
    Machine.undecidable (N := 599) (by decide)⟩
  intro r hr
  obtain ⟨hp,hq,hs,ht,hd⟩ := Machine.sized r hr
  exact ⟨hp,hq,lt_trans hs (by decide),lt_trans ht (by decide),hd⟩
