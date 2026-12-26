import OMAStatements.S_palindromes_peg

/-!
# An ordinary total PEG for even binary palindromes

Credit: @mjkang-estrella

The statement uses Kim and Park, arXiv:2608.29592, Definitions 2.3–2.5.
This answers Conjecture 7 of Loff, Moreira and Reis, The Computational
Power of Parsing Expression Grammars, JCSS 111 (2020), in the affirmative
for existence, contrary to the conjecture.

The persistence idea was inspired by @Harry-Jing's 2026-12-24 note on
Left to Solve (including the suggested determinism proof). The independent,
unreviewed proposal of Meredith L. Patterson and Sol at
https://github.com/abiggerhammer/peg-palindrome-construction also targets
a real-time simulation, via Seiferas and Galil. Here the algorithm and
proof use a different construction, based directly on Knuth–Morris–Pratt
matching, with two staggered clocks and a one-sided bound on the delay.

* Process the word from right to left. At lengths M = 2^k and 3·2^k
  freeze a copy p of the suffix read so far. For lengths M ≤ n < 2M,
  the entire word is a palindrome iff p is a suffix of its reversal.
* Incrementally build a failure table for p and match against the
  growing chronological input. Each clock executes 128 elementary
  steps per letter. A potential argument proves that, once 5M ≤ 4n,
  any match that is still possible has already been found. These
  intervals cover all lengths ≥ 3. Short lengths are handled directly.
* Certify that a step is a finite program inspecting and constructing
  persistent binary trees. Compile any such program into the stated
  PEG type. A reference is a suffix together with a bounded slot.
  All recursive calls used in a state update start on shorter suffixes.
  We prove termination for every expression, including arbitrary
  nonterminal queries outside the start rule.
-/

namespace OMA.S_palindromes_peg

namespace Online

abbrev W := List Bool

/-- Match length, with a bound to exclude the whole pattern during preprocessing. -/
def Fits (p t : W) (b j : ℕ) : Prop :=
  j ≤ b ∧ p.take j <:+ t

def Best (p t : W) (b j : ℕ) : Prop :=
  Fits p t b j ∧ ∀ i, Fits p t b i → i ≤ j

/-- On a retry, longer matches may have been discarded if they cannot extend. -/
def Seeking (p t : W) (b j : ℕ) (u : W) : Prop :=
  Fits p t b j ∧ ∀ i, Fits p t b i →
    (∀ a v, u = a :: v → p[i]? = some a) → i ≤ j

noncomputable def border (p : W) (k : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun i => p.take i <:+ p.take k) (k - 1)

noncomputable def distBack (p : W) (k : ℕ) : ℕ := k - border p k

section
variable {p t u : W} {b i j k : ℕ} {a : Bool}

theorem Best.seek (h : Best p t b j) (u : W) : Seeking p t b j u :=
  ⟨h.1, fun i hi _ => h.2 i hi⟩

theorem Seeking.add (h : Seeking p t b j u) (a : Bool) : Seeking p t b j (u ++ [a]) := by
  refine ⟨h.1, fun i hi he => h.2 i hi ?_⟩
  rintro c v rfl
  exact he c (v ++ [a]) rfl

theorem border_best (p : W) (k : ℕ) : Best p (p.take k) (k - 1) (border p k) := by
  classical
  unfold border
  exact ⟨⟨Nat.findGreatest_le _, Nat.findGreatest_spec (P := fun i => p.take i <:+ p.take k) (Nat.zero_le _) (by simp)⟩,
    fun i hi => Nat.le_findGreatest hi.1 hi.2⟩

theorem Best.eq_border (h : Best p (p.take k) (k-1) j) : j = border p k :=
  le_antisymm ((border_best p k).2 j h.1) (h.2 _ (border_best p k).1)

theorem Seeking.retry (h : Seeking p t b j (a::u)) (hj : 0 < j) (hb : b ≤ p.length)
    (hn : p[j]? ≠ some a) : Seeking p t b (border p j) (a::u) := by
  have hle := h.1.1
  obtain ⟨⟨ha,hz⟩,hm⟩ := border_best p j
  refine ⟨⟨by omega, hz.trans h.1.2⟩, ?_⟩
  intro i hi he
  have hil := h.2 i hi he
  have ne : i ≠ j := by rintro rfl; exact hn (he a u rfl)
  apply hm
  refine ⟨by omega, List.suffix_of_suffix_length_le hi.2 h.1.2 ?_⟩
  simp only [List.length_take]; omega

theorem take_snoc (h : p[i]? = some a) : p.take (i+1) = p.take i ++ [a] := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.take_succ_eq_append_getElem hi

theorem fits_snoc (hb : b ≤ p.length) (h : Fits p (t ++ [a]) b (i+1)) :
    p.take i <:+ t ∧ p[i]? = some a := by
  obtain ⟨hle,h⟩ := h
  have hi : i < p.length := by omega
  rw [List.take_succ_eq_append_getElem hi, List.suffix_append_inj_of_length_eq (by simp)] at h
  simpa [hi] using h

theorem Seeking.consume (h : Seeking p t b j (a::u)) (hb : k ≤ p.length) (hk : k ≤ b+1)
    (hj : j < k ∨ p[j]? ≠ some a) (hz : p[j]? ≠ some a → j = 0) :
    Best p (t ++ [a]) k (if p[j]? = some a then j+1 else 0) := by
  constructor
  · split
    · next e =>
      refine ⟨hj.resolve_right (fun z => z e), ?_⟩
      rw [take_snoc e, List.suffix_append_self_iff]
      exact h.1.2
    · simp [Fits]
  · rintro (_|i) hi
    · omega
    obtain ⟨hs,he⟩ := fits_snoc hb hi
    have hle := hi.1
    have hm := h.2 i ⟨by omega,hs⟩ (by intro c v hc; simp at hc; rw [he,hc.1])
    split
    · omega
    · next ne =>
      have := hz ne
      rw [show i = j by omega] at he
      contradiction

theorem Seeking.possible (h : Seeking p t p.length j u) (hs : p <:+ t ++ u) :
    p.length ≤ j + u.length := by
  by_cases hlen : u.length ≥ p.length
  · omega
  let i := p.length - u.length
  have he : p.drop i = u ∧ p.take i <:+ t := by
    have he := hs
    rw [← List.take_append_drop i p] at he
    have hl : (p.drop i).length = u.length := by simp only [List.length_drop,i]; omega
    rw [List.suffix_append_inj_of_length_eq hl] at he
    exact ⟨he.2,he.1⟩
  have hle := h.2 i ⟨Nat.sub_le _ _,he.2⟩ (by
    intro a v hv
    rw [← List.head?_drop, he.1, hv]; rfl)
  dsimp [i] at hle
  omega
end

abbrev Frame := Bool × ℕ

noncomputable def tab (p : W) (k : ℕ) : List Frame :=
  (List.range k).map fun i => (p[i]?.getD false, distBack p i)

theorem tab_len (p : W) (k : ℕ) : (tab p k).length = k := by simp [tab]

/-- The split stack of frames has a cursor between l and r. New frames enter
at the far end via b. A reversal or a long backward move may be in progress. -/
structure Z where
  l : List Frame
  r : List Frame
  b : List Frame
  flip : Bool
  todo : ℕ
  off : ℕ
  d : ℕ

namespace Z

def j (z : Z) := z.l.length - z.todo
def val (z : Z) : ℤ := 5 * (z.l.length : ℤ) + 2 * z.b.length - 2 * z.todo

structure Ok (z : Z) (p : W) (k : ℕ) : Prop where
  full : z.l.reverse ++ (if z.flip then z.b.reverse ++ z.r else z.r ++ z.b.reverse) = tab p k
  lt : z.todo ≤ z.l.length
  eq : z.l.length + z.off = k
  dis : z.d = distBack p k
  inv : z.flip = true → z.b ≠ [] ∧ z.todo = 0

def busy (z : Z) : Bool :=
  !(z.todo == 0) || z.flip || (z.r.isEmpty && !z.b.isEmpty)

def pop (z : Z) : Z :=
  {z with l := z.l.tail, r := z.l.headD (false,0) :: z.r, off := z.off+1,
          todo := z.todo.pred}

def work (z : Z) : Z :=
  if z.todo = 0 then
    {z with b := z.b.tail, r := z.b.headD (false,0) :: z.r, flip := !z.b.tail.isEmpty}
  else z.pop

def letter (z : Z) : Option Bool :=
  if z.r.isEmpty then none else some (z.r.headD (false,0)).1

def jump (z : Z) : Z :=
  {z with todo := if z.r.isEmpty then z.d else (z.r.headD (false,0)).2}

def right (z : Z) : Z :=
  {z with r := z.r.tail, l := z.r.headD (false,0) :: z.l, off := z.off.pred}

def grow (z : Z) (a : Bool) : Z :=
  {z with b := (a,z.d) :: z.b, off := z.off+1, d := z.off+1}

variable {p : W} {k : ℕ} {z : Z}

theorem Ok.len (h : z.Ok p k) : z.l.length + (z.r.length + z.b.length) = k := by
  have hh := congrArg List.length h.full
  cases e : z.flip <;> simp [e,tab] at hh <;> omega

theorem Ok.jle (h : z.Ok p k) : z.j ≤ k := by
  have := h.eq
  unfold j
  omega

theorem Ok.val_le (h : z.Ok p k) : z.val ≤ 5 * (k : ℤ) := by
  have := h.len
  unfold val
  omega

theorem Ok.pop (h : z.Ok p k) (hl : z.l ≠ []) (hf : z.flip = false) :
    z.pop.Ok p k ∧ z.pop.val < z.val := by
  obtain ⟨f,l,e⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  rw [e,List.length_cons] at h2 h3
  rw [e,List.reverse_cons,List.append_assoc] at h1
  refine ⟨⟨?_,?_,?_,h4,by simp [Z.pop,hf]⟩,?_⟩
  · simpa [Z.pop,e,hf] using h1
  all_goals simp [Z.pop,e,val]; omega

theorem Ok.work (h : z.Ok p k) (hb : z.busy = true) :
    z.work.Ok p k ∧ z.work.val < z.val ∧ z.work.j = z.j := by
  unfold Z.work
  split
  · next et =>
    have hne : z.b ≠ [] := by
      intro he
      simp [busy,et,he] at hb
      exact (h.inv hb).1 he
    obtain ⟨f,l,e⟩ := List.exists_cons_of_ne_nil hne
    have ht := h.full
    have hb' : z.flip = false → z.r = [] := by
      intro hf
      simp [busy,et,hf,e] at hb
      exact hb
    rw [e,List.reverse_cons] at ht
    refine ⟨⟨?_,h.lt,h.eq,h.dis,?_⟩,?_,rfl⟩
    · cases hf : z.flip
      · specialize hb' hf
        cases l <;> simpa [e,hf,hb',List.append_assoc] using ht
      · cases l <;> simpa [e,hf,List.append_assoc] using ht
    · simp [et]
    · simp [val,e]
  · next et =>
    have := h.lt
    have hl : z.l ≠ [] := by intro he; simp [he] at this; contradiction
    obtain ⟨ho,hv⟩ := h.pop hl (Bool.eq_false_iff.mpr fun hf => et (h.inv hf).2)
    refine ⟨ho,hv,?_⟩
    simp [j,Z.pop]; omega

theorem quiet (h : z.busy = false) :
    z.todo = 0 ∧ z.flip = false ∧ (z.r = [] → z.b = []) := by
  simpa [busy,and_assoc] using h

theorem quiet_j (h : z.busy = false) : z.j = z.l.length := by
  simp [j,(quiet h).1]

theorem Ok.head (h : z.Ok p k) (hs : z.busy = false) (hr : z.r ≠ []) :
    z.r.headD (false,0) = (p[z.j]?.getD false, distBack p z.j) := by
  obtain ⟨f,l,e⟩ := List.exists_cons_of_ne_nil hr
  have hn := h.len
  rw [e,List.length_cons] at hn
  have hj : z.l.length < k := by omega
  have he := congrArg (fun l => l[z.l.length]?) h.full
  rw [quiet_j hs]
  simpa [e,(quiet hs).2.1,List.getElem?_append_right,tab,hj] using he

theorem Ok.empty (h : z.Ok p k) (hs : z.busy = false) :
    z.r = [] ↔ z.j = k := by
  rw [quiet_j hs]
  have he := h.len
  constructor
  · intro hr
    simpa [hr,(quiet hs).2.2 hr] using he
  · intro hl; exact List.length_eq_zero_iff.mp (by omega)

theorem Ok.read (h : z.Ok p k) (hs : z.busy = false) (hk : k ≤ p.length)
    (hj : z.j = k → k = p.length) : z.letter = p[z.j]? := by
  by_cases hr : z.r = []
  · have h' := (h.empty hs).mp hr
    simp [letter,hr,h',hj h']
  · have hn := mt (h.empty hs).mpr hr
    have := h.jle
    have hlt : z.j < p.length := by omega
    unfold letter; rw [h.head hs hr]; simp [hr,hlt]

theorem Ok.jump (h : z.Ok p k) (hs : z.busy = false) (hj : 0 < z.j) :
    z.jump.Ok p k ∧ z.jump.val < z.val ∧ z.jump.j = border p z.j := by
  have he : z.jump = {z with todo := distBack p z.j} := by
    by_cases hr : z.r = []
    · simp [Z.jump,hr,h.dis,(h.empty hs).mp hr]
    · unfold Z.jump; rw [h.head hs hr]; simp [hr]
  have hb := (border_best p z.j).1.1
  have h0 := (quiet hs).1
  rw [he]
  refine ⟨⟨h.full,?_,h.eq,h.dis,by simp [(quiet hs).2.1]⟩,?_,?_⟩
  all_goals simp only [val,j,distBack,h0,Nat.sub_zero] at *; omega

theorem Ok.right (h : z.Ok p k) (hs : z.busy = false) (hj : z.j < k) :
    z.right.Ok p k ∧ z.right.val = z.val + 5 ∧ z.right.j = z.j + 1 ∧
    z.right.todo = 0 := by
  have hr := mt (h.empty hs).mp (Nat.ne_of_lt hj)
  obtain ⟨f,l,e⟩ := List.exists_cons_of_ne_nil hr
  have he := h.eq
  have h0 := (quiet hs).1
  refine ⟨⟨?_,?_,?_,h.dis,by simp [Z.right,(quiet hs).2.1]⟩,?_,?_,h0⟩
  · simpa [Z.right,e,List.append_assoc,(quiet hs).2.1] using h.full
  all_goals simp [Z.right,j,val,h0] at * <;> omega

theorem Ok.grow {a : Bool} (h : z.Ok p k) (hf : z.flip = false) (ha : p[k]? = some a)
    (hj : z.l.length = border p (k+1)) :
    (z.grow a).Ok p (k+1) ∧ (z.grow a).val = z.val + 2 := by
  have he := h.eq
  refine ⟨⟨?_,h.lt,?_,?_,by simp [Z.grow,hf]⟩,?_⟩
  · have hu := congrArg (fun l => l ++ [(a,z.d)]) h.full
    simpa [Z.grow,hf,tab,List.range_succ,List.append_assoc,ha,h.dis] using hu
  all_goals simp [Z.grow,distBack,val]; omega
end Z

namespace Z

def good (z : Z) (a : Bool) : Bool :=
  !z.r.isEmpty && (z.r.headD (false,0)).1 == a

def go (z : Z) (a : Bool) : Bool := z.good a || z.l.isEmpty

def move (z : Z) (a : Bool) : Z :=
  if z.good a then z.right else z

variable {p t u : W} {b k : ℕ} {z : Z} {a : Bool}

theorem Ok.good_iff (h : z.Ok p k) (hs : z.busy = false) (hk : k ≤ p.length)
    (hj : z.j = k → k = p.length) :
    z.good a = true ↔ p[z.j]? = some a := by
  rw [← h.read hs hk hj]
  by_cases hr : z.r = [] <;> simp [good,letter,hr]

theorem Ok.again (h : z.Ok p k) (hs : z.busy = false) (hk : k ≤ p.length)
    (hj : z.j = k → k = p.length)
    (ht : Seeking p t b z.j (a::u)) (hb : b ≤ p.length) (hg : z.go a = false) :
    z.jump.Ok p k ∧ z.jump.val < z.val ∧ Seeking p t b z.jump.j (a::u) := by
  simp [go] at hg
  have hz : 0 < z.j := by rw [quiet_j hs]; exact List.length_pos_of_ne_nil hg.2
  obtain ⟨ho,hv,he⟩ := h.jump hs hz
  rw [he]
  exact ⟨ho,hv,ht.retry hz hb (by intro he; have hf := (h.good_iff hs hk hj).mpr he; simp [hg.1] at hf)⟩

theorem Ok.step (h : z.Ok p k) (hs : z.busy = false) (hk : k ≤ p.length)
    (hj : z.j = k → k = p.length)
    (ht : Seeking p t b z.j (a::u)) (hb : k ≤ b+1) (hg : z.go a = true) :
    (z.move a).Ok p k ∧ (z.move a).val ≤ z.val + 5 ∧
    Best p (t ++ [a]) k (z.move a).j ∧ (z.move a).j = (z.move a).l.length ∧
    (z.move a).flip = false := by
  have hiff := h.good_iff (a := a) hs hk hj
  have hjk : p[z.j]? = some a → z.j < k := by
    intro he
    have hle := h.jle
    by_contra! ht'
    have hje : z.j = k := by omega
    simp [hje,hj hje] at he
  have hbest := ht.consume hk hb (or_iff_not_imp_right.mpr (fun hn => hjk (not_not.mp hn))) (by
    intro hn
    simp [go,hiff,hn] at hg
    simp [quiet_j hs,hg])
  unfold Z.move
  split
  · next hy =>
    have he := hiff.mp hy
    obtain ⟨ho,hv,hl,h0⟩ := h.right hs (hjk he)
    rw [if_pos he] at hbest
    exact ⟨ho,le_of_eq hv,hl.symm ▸ hbest,by simp [j,h0],(quiet hs).2.1⟩
  · next hn =>
    have he := mt hiff.mpr hn
    simp [go,hn] at hg
    rw [if_neg he] at hbest
    exact ⟨h,by omega,by simpa [quiet_j hs,hg] using hbest,quiet_j hs,(quiet hs).2.1⟩
end Z

/-- A FIFO with incremental reversal. -/
structure Q where
  front : W
  rev : W
  back : W

namespace Q
def data (q : Q) : W := q.rev.reverse ++ q.front ++ q.back.reverse
def cost (q : Q) : ℤ := 10 * (q.data.length : ℤ) + q.rev.length + 2 * q.back.length
def add (q : Q) (a : Bool) : Q := {q with back := a :: q.back}
def empty (q : Q) : Bool := q.rev.isEmpty && q.front.isEmpty && q.back.isEmpty
def ready (q : Q) : Bool := q.rev.isEmpty && !q.front.isEmpty
def top (q : Q) : Bool := q.front.headD false
def takeOne (q : Q) : Q := {q with front := q.front.tail}
def shift (q : Q) : Q :=
  if q.rev.isEmpty then ⟨[],q.back,[]⟩
  else {q with rev := q.rev.tail, front := q.rev.headD false :: q.front}

theorem added (q : Q) (a : Bool) :
    (q.add a).data = q.data ++ [a] ∧ (q.add a).cost = q.cost + 12 := by
  simp [add,cost,data]
  omega

theorem isEmpty (q : Q) : q.empty = true ↔ q.data = [] := by
  simp [empty,data,and_assoc]

theorem dropped {q : Q} (hr : q.ready = true) :
    q.data = q.top :: q.takeOne.data ∧ q.takeOne.cost = q.cost - 10 := by
  simp [ready] at hr
  obtain ⟨a,l,he⟩ := List.exists_cons_of_ne_nil hr.2
  simp [takeOne,top,cost,data,hr.1,he]
  omega

theorem progress {q : Q} (hr : q.ready = false) (he : q.empty = false) :
    q.shift.data = q.data ∧ q.shift.cost < q.cost := by
  by_cases hw : q.rev = []
  · simp [ready,hw] at hr
    simp [empty,hw,hr] at he
    have hn := List.length_pos_of_ne_nil he
    simp [shift,cost,data,hw,hr]
    omega
  · obtain ⟨a,l,hl⟩ := List.exists_cons_of_ne_nil hw
    simp [shift,cost,data,hl]
end Q

structure Engine where
  z : Z
  q : Q
  prep : Bool
  rest : W

namespace Engine

def init (p : W) : Engine :=
  ⟨⟨[],[(p.headD false,0)],[],false,0,1,1⟩,⟨[],[],p⟩,true,p.tail⟩

def feed (e : Engine) (a : Bool) : Engine := {e with q := e.q.add a}

def prepStep (e : Engine) (a : Bool) : Engine :=
  if e.z.go a then
    {e with z := (e.z.move a).grow a, rest := e.rest.tail}
  else {e with z := e.z.jump}

def tick (e : Engine) : Engine :=
  if e.z.busy then {e with z := e.z.work}
  else if e.prep then
    if e.rest.isEmpty then
      if e.z.l.isEmpty then {e with prep := false} else {e with z := e.z.pop}
    else e.prepStep (e.rest.headD false)
  else if e.q.ready then
    if e.z.go e.q.top then {e with z := e.z.move e.q.top, q := e.q.takeOne}
    else {e with z := e.z.jump}
  else if e.q.empty then e else {e with q := e.q.shift}

def answer (e : Engine) : Bool :=
  !e.prep && !e.z.busy && e.q.empty && e.z.r.isEmpty

def val (e : Engine) (p : W) : ℤ :=
  e.z.val + e.q.cost + 10 * e.rest.length + (if e.prep then 1 else 0) - 5 * (p.length : ℤ)

def Ok (e : Engine) (p t : W) : Prop :=
  if e.prep then
    ∃ k, e.z.Ok p k ∧ 0 < k ∧ k ≤ p.length ∧ e.rest = p.drop k ∧
      e.q.data = t ∧ (e.rest ≠ [] → Seeking p (p.take k) (k-1) e.z.j e.rest)
  else
    e.z.Ok p p.length ∧ e.rest = [] ∧
      ∃ v, v ++ e.q.data = t ∧ Seeking p v p.length e.z.j e.q.data

variable {e : Engine} {p t : W}

theorem start (p : W) (hp : 0 < p.length) : (init p).Ok p p.reverse ∧
    (init p).val p ≤ 22 * (p.length : ℤ) := by
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hp)
  constructor
  · have hb : border (a::l) 1 = 0 := Nat.eq_zero_of_le_zero (border_best (a::l) 1).1.1
    simp only [Ok,init,if_true]
    refine ⟨1,⟨?_,by simp,by simp,?_,by simp⟩,by simp,by simp,rfl,by simp [Q.data],?_⟩
    · simp [tab,distBack]
    · simp [distBack,hb]
    · intro _
      apply Best.seek
      simp [Best,Fits,Z.j]
  · simp [val,init,Z.val,Q.cost,Q.data]
    omega

theorem Ok.feed (h : e.Ok p t) (a : Bool) :
    (e.feed a).Ok p (t ++ [a]) ∧ (e.feed a).val p = e.val p + 12 := by
  obtain ⟨hd,hc⟩ := e.q.added a
  constructor
  · unfold Engine.feed Ok
    simp only [hd]
    unfold Ok at h
    split at h
    · next hb =>
      rw [if_pos hb]
      obtain ⟨k,ho,hk,hl,hr,he,hs⟩ := h
      exact ⟨k,ho,hk,hl,hr,by rw [he],hs⟩
    · next hb =>
      rw [if_neg hb]
      obtain ⟨ho,hr,v,he,hs⟩ := h
      exact ⟨ho,hr,v,by rw [← List.append_assoc,he],hs.add a⟩
  · cases hp : e.prep <;> simp [val,Engine.feed,hc,hp] <;> omega

def Advance (p t : W) (e f : Engine) : Prop :=
  f.Ok p t ∧ f.val p ≤ max 0 (e.val p - 1)

theorem busyProgress (h : e.Ok p t) (hb : e.z.busy = true) :
    Advance p t e {e with z := e.z.work} := by
  suffices h' : Ok {e with z := e.z.work} p t ∧ e.z.work.val < e.z.val by
    refine ⟨h'.1, le_max_of_le_right ?_⟩
    have := h'.2
    simp only [val]; omega
  simp only [Ok] at *
  split at h
  · next hp =>
    rw [if_pos hp]
    obtain ⟨k,ho,hk,hl,hr,he,hs⟩ := h
    obtain ⟨hw,hv,hj⟩ := ho.work hb
    exact ⟨⟨k,hw,hk,hl,hr,he,by rw [hj]; exact hs⟩,hv⟩
  · next hp =>
    rw [if_neg hp]
    obtain ⟨ho,hr,v,he,hs⟩ := h
    obtain ⟨hw,hv,hj⟩ := ho.work hb
    exact ⟨⟨hw,hr,v,he,by rw [hj]; exact hs⟩,hv⟩

theorem prepProgress (h : e.Ok p t) (hb : e.z.busy = false) (hp : e.prep = true) :
    Advance p t e e.tick := by
  simp only [tick,hb,hp,Bool.false_eq_true,if_false,if_true]
  rw [Ok,if_pos hp] at h
  obtain ⟨k,ho,hk,hl,hr,he,hs⟩ := h
  by_cases hn : e.rest = []
  · have hkp : k = p.length := by
      have := congrArg List.length hr
      simp [hn] at this
      omega
    subst k
    simp only [hn,List.isEmpty_nil,if_true]
    by_cases hm : e.z.l = []
    · simp only [hm,List.isEmpty_nil,if_true]
      refine ⟨?_,le_max_of_le_right ?_⟩
      · simp only [Ok,Bool.false_eq_true,if_false]
        refine ⟨ho,trivial,[],by simp [he],?_⟩
        apply Best.seek
        simp [Best,Fits,Z.quiet_j hb,hm,List.ne_nil_of_length_pos hk]
      · simp only [val,hn,hp,if_true,Bool.false_eq_true,if_false]; omega
    · rw [if_neg (by simpa)]
      obtain ⟨hu,hv⟩ := ho.pop hm (Z.quiet hb).2.1
      refine ⟨?_,le_max_of_le_right ?_⟩
      · simp only [Ok,if_true]
        exact ⟨_,hu,hk,hl,by simp,he,by simp⟩
      · simp only [val,hn,hp,if_true]; omega
  · obtain ⟨a,l,ha⟩ := List.exists_cons_of_ne_nil hn
    have hlt : k < p.length := by
      have := congrArg List.length hr
      simp [ha] at this
      omega
    have hd : p[k]? = some a := by rw [← List.head?_drop,← hr,ha]; rfl
    have hr' : e.rest.tail = p.drop (k+1) := by simp [hr,List.tail_drop]
    specialize hs hn
    rw [ha] at hs
    simp only [ha,List.isEmpty_cons,Bool.false_eq_true,if_false,List.headD_cons,prepStep]
    split
    · next hg =>
      obtain ⟨ho',hv,hbest,hj,hf⟩ := ho.step hb hl (by have := hs.1.1; omega) hs (by omega) hg
      rw [← take_snoc hd] at hbest
      have hborder : (e.z.move a).l.length = border p (k+1) := by
        rw [← hj]
        exact Best.eq_border (by simpa using hbest)
      obtain ⟨hu,huv⟩ := ho'.grow hf hd hborder
      refine ⟨?_,le_max_of_le_right ?_⟩
      · simp only [Ok,hp,if_true]
        refine ⟨k+1,hu,by omega,hlt,by rw [← ha]; exact hr',he,fun _ => ?_⟩
        exact hbest.seek _
      · simp only [val,ha,List.length_cons,List.tail_cons,hp,if_true]; omega
    · next hg =>
      obtain ⟨hu,hv,hs'⟩ := ho.again hb hl (by have := hs.1.1; omega) hs (by omega) (by simpa using hg)
      refine ⟨?_,le_max_of_le_right ?_⟩
      · simp only [Ok,hp,if_true]
        exact ⟨k,hu,hk,hl,ha.symm.trans hr,he,fun _ => hs'⟩
      · simp only [val,ha,hp,if_true]; omega

theorem runProgress (h : e.Ok p t) (hb : e.z.busy = false) (hp : e.prep = false) :
    Advance p t e e.tick := by
  simp only [tick,hb,hp,Bool.false_eq_true,if_false]
  simp only [Ok,hp,Bool.false_eq_true,if_false] at h
  obtain ⟨ho,hr,v,he,hs⟩ := h
  by_cases hu : e.q.ready = true
  · rw [if_pos hu]
    obtain ⟨hd,hc⟩ := Q.dropped hu
    rw [hd] at he hs
    split
    · next hg =>
      obtain ⟨ho',hv,hbest,_⟩ := ho.step hb le_rfl (fun _ => rfl) hs (by omega) hg
      refine ⟨?_,le_max_of_le_right ?_⟩
      · simp only [Ok,Bool.false_eq_true,if_false]
        exact ⟨ho',hr,v ++ [e.q.top],by simpa using he,hbest.seek _⟩
      · simp only [val,hp,Bool.false_eq_true,if_false]; omega
    · next hg =>
      obtain ⟨ho',hv,hs'⟩ := ho.again hb le_rfl (fun _ => rfl) hs le_rfl (by simpa using hg)
      refine ⟨?_,le_max_of_le_right ?_⟩
      · simp only [Ok,Bool.false_eq_true,if_false]
        exact ⟨ho',hr,v,by rw [hd]; exact he,by rw [hd]; exact hs'⟩
      · simp only [val,hp,Bool.false_eq_true,if_false]; omega
  · rw [if_neg hu]
    split
    · next hn =>
      refine ⟨?_,le_max_of_le_left ?_⟩
      · simp only [Ok,hp,Bool.false_eq_true,if_false]
        exact ⟨ho,hr,v,he,hs⟩
      · have hv := ho.val_le
        have hc : e.q.cost = 0 := by
          simp [Q.empty] at hn
          simp [Q.cost,Q.data,hn.1.1,hn.1.2,hn.2]
        simp only [val,hp,hc,hr,List.length_nil,Bool.false_eq_true,if_false]; omega
    · next hn =>
      obtain ⟨hd,hc⟩ := Q.progress (q := e.q) (by simpa using hu) (by simpa using hn)
      refine ⟨?_,le_max_of_le_right ?_⟩
      · simp only [Ok,hd,Bool.false_eq_true,if_false]
        exact ⟨ho,hr,v,he,hs⟩
      · simp only [val,hp,Bool.false_eq_true,if_false]; omega

theorem advance (h : e.Ok p t) : Advance p t e e.tick := by
  cases hb : e.z.busy
  · cases hp : e.prep
    · exact runProgress h hb hp
    · exact prepProgress h hb hp
  · simpa only [tick,hb,if_true] using busyProgress h hb
end Engine

namespace Engine
variable {e : Engine} {p t : W}

theorem sound (h : e.Ok p t) (ha : e.answer = true) : p <:+ t := by
  simp [answer] at ha
  obtain ⟨⟨⟨hp,hb⟩,hq⟩,hr⟩ := ha
  simp only [Ok,hp,Bool.false_eq_true,if_false] at h
  obtain ⟨ho,_,v,he,hs⟩ := h
  have hj := (ho.empty hb).mp hr
  rw [(e.q.isEmpty).mp hq,List.append_nil] at he
  simpa [hj,he] using hs.1.2

/-- A delayed computation at nonpositive potential cannot miss a match.
If a match is possible, its missing part has to fit in the unprocessed text. -/
theorem complete (h : e.Ok p t) (hv : e.val p ≤ 0) (hl : p.length ≤ t.length)
    (hs : p <:+ t) : e.answer = true := by
  unfold Ok at h
  split at h
  · next hp =>
    obtain ⟨k,ho,_,_,_,hq,_⟩ := h
    have := ho.lt
    simp only [val,Q.cost,Z.val,hp,if_true,hq] at hv
    omega
  · next hp =>
    obtain ⟨ho,_,v,he,hm⟩ := h
    rw [← he] at hs
    have hd := hm.possible hs
    have hf := ho.len
    have ht := ho.lt
    simp only [val,Q.cost,Z.val,if_neg hp] at hv
    unfold Z.j at hd
    have hq := (e.q.isEmpty).mpr (List.length_eq_zero_iff.mp (by omega))
    have hr : e.z.r = [] := List.length_eq_zero_iff.mp (by omega)
    have hw : e.z.b = [] := List.length_eq_zero_iff.mp (by omega)
    have hz : e.z.todo = 0 := by omega
    have hu : e.z.flip = false := Bool.eq_false_iff.mpr fun hf => (ho.inv hf).1 hw
    simp [answer,hp,Z.busy,hz,hu,hw,hr,hq]

theorem steps (n : ℕ) (h : e.Ok p t) :
    (tick^[n] e).Ok p t ∧ (tick^[n] e).val p ≤ max 0 (e.val p - n) := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨ho,hv⟩ := advance ih.1
    have := ih.2
    exact ⟨ho,by omega⟩

def update (e : Engine) (a : Bool) : Engine := tick^[128] (e.feed a)

def Bound (e : Engine) (p t : W) : Prop :=
  e.Ok p t ∧ e.val p ≤ max 0 (22 * (p.length : ℤ) - 116 * ((t.length : ℤ) - p.length))

theorem bound_init (hp : 0 < p.length) : (init p).Bound p p.reverse := by
  obtain ⟨ho,hv⟩ := start p hp
  exact ⟨ho,le_max_of_le_right (by simpa using hv)⟩

theorem Bound.iter (h : e.Bound p t) (a : Bool) (n : ℕ) (hs : 128 ≤ n) : (tick^[n] (e.feed a)).Bound p (t ++ [a]) := by
  obtain ⟨ho,hv⟩ := h
  obtain ⟨ho',hc⟩ := ho.feed a
  obtain ⟨hn,hw⟩ := steps n ho'
  refine ⟨hn,?_⟩
  rw [List.length_append,List.length_singleton]
  omega

theorem Bound.update (h : e.Bound p t) (a : Bool) : (e.update a).Bound p (t ++ [a]) :=
  h.iter a 128 le_rfl

theorem Bound.enough (h : e.Bound p t) (hl : 5 * p.length ≤ 4 * t.length)
    (hs : p <:+ t) : e.answer = true := by
  have := h.2
  exact complete h.1 (by omega) (by omega) hs
end Engine

/-- In the first half of a word read from right to left we record a suffix p.
If p is at least half as long as the entire word, a successful search suffices. -/
theorem palindrome {p w : W} (hs : p <:+ w) (hm : p <:+ w.reverse)
    (hl : w.length ≤ 2 * p.length) : w.reverse = w := by
  obtain ⟨u,rfl⟩ := hs
  obtain ⟨v,hv⟩ := hm
  have hv' := congrArg List.length hv
  simp at hv' hl
  have hpr : p.reverse <+: u ++ p := by
    rw [← List.reverse_reverse (u ++ p),← hv,List.reverse_append]
    exact List.prefix_append _ _
  have hpr' : p.reverse <+: v ++ p := by
    rw [hv,List.reverse_append]
    exact List.prefix_append _ _
  have hu : u <+: p.reverse :=
    List.prefix_of_prefix_length_le (List.prefix_append _ _) hpr (by simp; omega)
  have hv'' : v <+: p.reverse :=
    List.prefix_of_prefix_length_le (List.prefix_append _ _) hpr' (by simp; omega)
  have he : u = v := (List.prefix_of_prefix_length_le hu hv'' (by omega)).eq_of_length (by omega)
  rw [← hv,he]

def Period (d m : ℕ) : Prop := ∃ k : ℕ, m = d * 2^k

theorem Period.next {d m : ℕ} (h : Period d m) : Period d (2*m) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k+1,by ring⟩

theorem Period.unique {d m n i : ℕ} (hm : Period d m) (hi : Period d i)
    (ha : m ≤ n) (hb : n < 2*m) (hc : i ≤ n) (hd : n < 2*i) : i = m := by
  obtain ⟨k,rfl⟩ := hm
  obtain ⟨l,rfl⟩ := hi
  rcases lt_trichotomy l k with h|h|h
  · have hle : d * 2^(l+1) ≤ d * 2^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
    rw [pow_succ,← mul_assoc] at hle
    omega
  · rw [h]
  · have hle : d * 2^(k+1) ≤ d * 2^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
    rw [pow_succ,← mul_assoc] at hle
    omega

theorem cover (n : ℕ) (hn : 3 ≤ n) :
    ∃ m, (Period 1 m ∨ Period 3 m) ∧ 5*m ≤ 4*n ∧ n < 2*m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 6 ≤ n
    · obtain ⟨m,hp,ha,hb⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨2*m,hp.imp Period.next Period.next,by omega,by omega⟩
    · by_cases hm : n = 3
      · exact ⟨2,.inl ⟨1,rfl⟩,by omega,by omega⟩
      · exact ⟨3,.inr ⟨0,rfl⟩,by omega,by omega⟩

structure Clock where
  count : ℕ
  active : Bool
  eng : Engine

namespace Clock

def start (d : ℕ) : Clock := ⟨d.pred,false,Engine.init []⟩
def update (c : Clock) (w : W) (n : ℕ) (a : Bool) : Clock :=
  if c.count = 0 then ⟨n,true,Engine.init (a::w)⟩
  else ⟨c.count.pred,c.active,c.eng.update a⟩

def read (c : Clock) := c.active && c.eng.answer

def Ok (c : Clock) (d : ℕ) (w : W) : Prop :=
  if c.active then
    ∃ p : W, Period d p.length ∧ p <:+ w ∧
      w.length + c.count + 1 = 2*p.length ∧ c.eng.Bound p w.reverse
  else w.length + c.count + 1 = d

variable {c : Clock} {d m : ℕ} {w : W}

theorem ok_start (hd : 0 < d) : (start d).Ok d [] := by
  simp [start,Ok]; omega

theorem Ok.update (h : c.Ok d w) (a : Bool) : (c.update w w.length a).Ok d (a::w) := by
  unfold Clock.update
  split
  · next hc =>
    simp only [Ok,if_true]
    refine ⟨a::w,?_,List.suffix_rfl,by simp; omega,Engine.bound_init (by simp)⟩
    unfold Ok at h
    rw [List.length_cons]
    split at h
    · obtain ⟨p,hp,_,he,_⟩ := h
      rw [show w.length + 1 = 2*p.length by omega]
      exact hp.next
    · exact ⟨0,by simp; omega⟩
  · next hc =>
    simp only [Ok,List.length_cons,Nat.pred_eq_sub_one] at h ⊢
    split at h
    · next ha =>
      rw [if_pos ha]
      obtain ⟨p,hp,hs,he,hb⟩ := h
      refine ⟨p,hp,hs.trans (List.suffix_cons _ _),by omega,?_⟩
      rw [List.reverse_cons]
      exact hb.update a
    · next ha =>
      rw [if_neg ha]; omega

theorem Ok.sound (h : c.Ok d w) (ha : c.read = true) : w.reverse = w := by
  obtain ⟨ht,he⟩ := Bool.and_eq_true_iff.mp ha
  rw [Ok,if_pos ht] at h
  obtain ⟨p,_,hs,hl,hb⟩ := h
  exact palindrome hs (Engine.sound hb.1 he) (by omega)

theorem Ok.complete (h : c.Ok d w) (he : w.reverse = w)
    (hm : Period d m) (hl : 5*m ≤ 4*w.length) (hu : w.length < 2*m) :
    c.read = true := by
  unfold Ok at h
  split at h
  · next ha =>
    obtain ⟨p,hp,hs,hc,hb⟩ := h
    have heq := hm.unique hp (by omega) hu hs.length_le (by omega)
    exact Bool.and_eq_true_iff.mpr ⟨ha,hb.enough (by rw [List.length_reverse,heq]; exact hl)
      (by rw [he]; exact hs)⟩
  · obtain ⟨k,rfl⟩ := hm
    have : d ≤ d * 2^k := Nat.le_mul_of_pos_right _ (by positivity)
    omega
end Clock

structure Mem where
  word : W
  size : ℕ
  even : Bool
  c : Clock
  d : Clock

def blank : Mem := ⟨[],0,true,Clock.start 1,Clock.start 3⟩

def push (a : Bool) (x : Mem) : Mem :=
  ⟨a :: x.word,x.size+1,!x.even,x.c.update x.word x.size a,x.d.update x.word x.size a⟩

def process : W → Mem
  | [] => blank
  | a::w => push a (process w)

def short (w : W) := w.tail.tail.isEmpty && (w.headD false == w.tail.headD false)
def result (x : Mem) := x.even && (short x.word || x.c.read || x.d.read)

theorem process_ok (w : W) : (process w).word = w ∧ (process w).size = w.length ∧
    ((process w).even = true ↔ Even w.length) ∧
    (process w).c.Ok 1 w ∧ (process w).d.Ok 3 w := by
  induction w with
  | nil => exact ⟨rfl,rfl,by simp [process,blank],Clock.ok_start (by decide),Clock.ok_start (by decide)⟩
  | cons a w ih =>
    obtain ⟨hw,hn,he,hc,hd⟩ := ih
    simp only [process,push,hw,hn,List.length_cons]
    exact ⟨trivial,trivial,by simp [Nat.even_add_one,← he],hc.update a,hd.update a⟩

theorem short_sound (w : W) (h : short w = true) : w.reverse = w := by
  match w with
  | [] => rfl
  | [a] => rfl
  | a::b::l =>
    simp [short] at h
    simp [h.1,h.2]

theorem recognized (w : W) :
    result (process w) = true ↔ w.reverse = w ∧ Even w.length := by
  obtain ⟨hw,_,he,hc,hd⟩ := process_ok w
  simp only [result,hw,Bool.and_eq_true,Bool.or_eq_true,he]
  constructor
  · rintro ⟨hev,(hs|hs)|hs⟩
    · exact ⟨short_sound w hs,hev⟩
    · exact ⟨hc.sound hs,hev⟩
    · exact ⟨hd.sound hs,hev⟩
  · rintro ⟨hs,hev⟩
    refine ⟨hev,?_⟩
    by_cases hl : 3 ≤ w.length
    · obtain ⟨m,hm,ht,hu⟩ := cover _ hl
      rcases hm with hm|hm
      · exact .inl (.inr (hc.complete hs hm ht hu))
      · exact .inr (hd.complete hs hm ht hu)
    · left; left
      match w with
      | [] => rfl
      | [a] => simp at hev
      | [a,b] =>
        simp at hs
        simp [short,hs.1]
      | a::b::c::l => simp at hl

/- A finite tree program. The old tree is persistent. Each new node has two
children, each of which may be copied wholesale from the old tree. Tests
query a single bit at a fixed path through that tree. -/
inductive Tree where
  | nil
  | pair (l r : Tree)

namespace Tree
def bit : Tree → Bool
  | nil => false
  | pair _ _ => true

def child : Tree → Bool → Tree
  | nil, _ => nil
  | pair l r, b => if b then r else l

def get (x : Tree) : W → Tree
  | [] => x
  | b::p => (x.child b).get p

theorem snoc (x : Tree) (p : W) (b : Bool) : x.get (p ++ [b]) = (x.get p).child b := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih => exact ih (x.child a)
end Tree

inductive Code where
  | old (p : W)
  | leaf
  | node (l r : Code)
  | test (p : W) (y n : Code)

namespace Code
def run : Code → Tree → Tree
  | old p, x => x.get p
  | leaf, _ => .nil
  | node l r, x => .pair (l.run x) (r.run x)
  | test p y n, x => if (x.get p).bit then y.run x else n.run x

def const : Tree → Code
  | .nil => .leaf
  | .pair l r => .node (const l) (const r)

theorem run_const (t x : Tree) : (const t).run x = t := by
  induction t <;> simp_all [run,const]

def sub (b : Bool) : Code → Code
  | old p => old (p ++ [b])
  | leaf => leaf
  | node l r => if b then r else l
  | test p y n => test p (sub b y) (sub b n)

theorem run_sub (c : Code) (b : Bool) (x : Tree) : (c.sub b).run x = (c.run x).child b := by
  induction c with
  | old p => exact Tree.snoc _ _ _
  | leaf => rfl
  | node l r => cases b <;> rfl
  | test p y n hy hn => simp only [sub,run,hy,hn]; split <;> rfl

def branch (y n : Code) : Code → Code
  | old p => test p y n
  | leaf => n
  | node _ _ => y
  | test p l r => test p (branch y n l) (branch y n r)

theorem run_branch (c y n : Code) (x : Tree) :
    (branch y n c).run x = if (c.run x).bit then y.run x else n.run x := by
  induction c with
  | old p => rfl
  | leaf => rfl
  | node l r => rfl
  | test p l r hl hr => simp only [branch,run,hl,hr]; split <;> rfl
end Code

class Enc (α : Type) where
  enc : α → Tree

open Enc

instance : Enc Tree := ⟨id⟩
instance : Enc Bool := ⟨fun b => if b then .pair .nil .nil else .nil⟩
instance : Enc ℕ := ⟨Nat.rec .nil (fun _ t => .pair .nil t)⟩
instance {α : Type} [Enc α] : Enc (List α) :=
  ⟨List.rec .nil (fun a _ t => .pair (enc a) t)⟩
instance {α β : Type} [Enc α] [Enc β] : Enc (α × β) :=
  ⟨fun v => .pair (enc v.1) (enc v.2)⟩

def Loc {I α : Type} [Enc α] (x : I → Tree) (f : I → α) : Prop :=
  ∃ c : Code, ∀ i, c.run (x i) = enc (f i)

namespace Loc
variable {I α β : Type} [Enc α] [Enc β] {x : I → Tree} {f : I → α} {g : I → β}

theorem self (x : I → Tree) : Loc x x := ⟨.old [],fun _ => rfl⟩

theorem const (x : I → Tree) (a : α) : Loc x (fun _ => a) :=
  ⟨Code.const (enc a),fun _ => Code.run_const _ _⟩

theorem left (h : Loc x f) : Loc x (fun i => (enc (f i)).child false) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c.sub false,fun i => by rw [Code.run_sub,hc]; rfl⟩

theorem right (h : Loc x f) : Loc x (fun i => (enc (f i)).child true) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c.sub true,fun i => by rw [Code.run_sub,hc]; rfl⟩

theorem switch {a : I → β} {n : I → α} (b : Loc x a) (hy : Loc x f) (hn : Loc x n) :
    Loc x (fun i => if (enc (a i)).bit then f i else n i) := by
  obtain ⟨c,hc⟩ := b
  obtain ⟨y,ey⟩ := hy
  obtain ⟨d,ed⟩ := hn
  exact ⟨Code.branch y d c,fun i => by simp only [Code.run_branch,hc,ey,ed]; split <;> rfl⟩

theorem ite {a : I → Bool} {n : I → α} (b : Loc x a) (hy : Loc x f) (hn : Loc x n) :
    Loc x (fun i => if a i then f i else n i) := by
  have he : (fun i => (enc (a i)).bit) = a := by funext i; cases a i <;> rfl
  have ht := switch b hy hn
  simpa only [show ∀ i, (enc (a i)).bit = a i from congrFun he] using ht

theorem zeroIf {a : I → ℕ} {n : I → α} (b : Loc x a) (hy : Loc x f) (hn : Loc x n) :
    Loc x (fun i => if a i = 0 then f i else n i) := by
  have he : (fun i => if a i = 0 then f i else n i) =
      (fun i => if (enc (a i)).bit then n i else f i) := by
    funext i; cases a i <;> rfl
  rw [he]
  exact switch b hn hy

theorem pair (h : Loc x f) (k : Loc x g) : Loc x (fun i => (f i,g i)) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := k
  exact ⟨.node c d,fun i => by rw [Code.run,hc,hd]; rfl⟩

theorem fst {a : I → α × β} (h : Loc x a) : Loc x (fun i => (a i).1) := h.left
theorem snd {a : I → α × β} (h : Loc x a) : Loc x (fun i => (a i).2) := h.right

theorem cons {l : I → List α} (h : Loc x f) (k : Loc x l) :
    Loc x (fun i => f i :: l i) := h.pair k

theorem tail {l : I → List α} (h : Loc x l) : Loc x (fun i => (l i).tail) := by
  obtain ⟨c,hc⟩ := h.right
  exact ⟨c,fun i => by simp only [hc]; cases l i <;> rfl⟩

theorem head {l : I → List α} (h : Loc x l) (d : α) :
    Loc x (fun i => (l i).headD d) := by
  obtain ⟨c,hc⟩ := switch h h.left (const x (enc d))
  exact ⟨c,fun i => by simp only [hc]; cases l i <;> rfl⟩

theorem empty {l : I → List α} (h : Loc x l) : Loc x (fun i => (l i).isEmpty) := by
  obtain ⟨c,hc⟩ := switch h (const x false) (const x true)
  exact ⟨c,fun i => by simp only [hc]; cases l i <;> rfl⟩

theorem pred {a : I → ℕ} (h : Loc x a) : Loc x (fun i => (a i).pred) := by
  obtain ⟨c,hc⟩ := h.right
  exact ⟨c,fun i => by simp only [hc]; cases a i <;> rfl⟩

theorem succ {a : I → ℕ} (h : Loc x a) : Loc x (fun i => a i + 1) :=
  (const x false).pair h

theorem zero {a : I → ℕ} (h : Loc x a) : Loc x (fun i => a i == 0) := by
  obtain ⟨c,hc⟩ := zeroIf h (const x true) (const x false)
  exact ⟨c,fun i => by simp only [hc]; cases a i <;> rfl⟩

theorem neg {a : I → Bool} (h : Loc x a) : Loc x (fun i => !a i) := by
  obtain ⟨c,hc⟩ := ite h (const x false) (const x true)
  exact ⟨c,fun i => by simp only [hc]; cases a i <;> rfl⟩

theorem both {a b : I → Bool} (h : Loc x a) (k : Loc x b) : Loc x (fun i => a i && b i) := by
  obtain ⟨c,hc⟩ := ite h k (const x false)
  exact ⟨c,fun i => by simp only [hc]; cases a i <;> rfl⟩

theorem either {a b : I → Bool} (h : Loc x a) (k : Loc x b) : Loc x (fun i => a i || b i) := by
  obtain ⟨c,hc⟩ := ite h (const x true) k
  exact ⟨c,fun i => by simp only [hc]; cases a i <;> rfl⟩

theorem same {a b : I → Bool} (h : Loc x a) (k : Loc x b) : Loc x (fun i => a i == b i) := by
  obtain ⟨c,hc⟩ := ite h k k.neg
  exact ⟨c,fun i => by simp only [hc]; cases a i <;> cases b i <;> rfl⟩
end Loc
instance : Enc Z := ⟨fun v => enc (v.l,v.r,v.b,v.flip,v.todo,v.off,v.d)⟩

namespace Loc
variable {I : Type} {x : I → Tree} {f : I → Z}

theorem Z_l (h : Loc x f) : Loc x (fun i => (f i).l) :=
  h.left

theorem Z_r (h : Loc x f) : Loc x (fun i => (f i).r) :=
  h.right.left

theorem Z_b (h : Loc x f) : Loc x (fun i => (f i).b) :=
  h.right.right.left

theorem Z_flip (h : Loc x f) : Loc x (fun i => (f i).flip) :=
  h.right.right.right.left

theorem Z_todo (h : Loc x f) : Loc x (fun i => (f i).todo) :=
  h.right.right.right.right.left

theorem Z_off (h : Loc x f) : Loc x (fun i => (f i).off) :=
  h.right.right.right.right.right.left

theorem Z_d (h : Loc x f) : Loc x (fun i => (f i).d) :=
  h.right.right.right.right.right.right

theorem mkZ {l : I → List Frame} (hl : Loc x l)
    {r : I → List Frame} (hr : Loc x r)
    {b : I → List Frame} (hb : Loc x b)
    {flip : I → Bool} (hflip : Loc x flip)
    {todo : I → ℕ} (htodo : Loc x todo)
    {off : I → ℕ} (hoff : Loc x off)
    {d : I → ℕ} (hd : Loc x d) :
    Loc x (fun i => Z.mk (l i) (r i) (b i) (flip i) (todo i) (off i) (d i)) :=
  hl.pair ( hr.pair ( hb.pair ( hflip.pair ( htodo.pair ( hoff.pair (hd))))))
end Loc

instance : Enc Q := ⟨fun v => enc (v.front,v.rev,v.back)⟩

namespace Loc
variable {I : Type} {x : I → Tree} {f : I → Q}

theorem Q_front (h : Loc x f) : Loc x (fun i => (f i).front) :=
  h.left

theorem Q_rev (h : Loc x f) : Loc x (fun i => (f i).rev) :=
  h.right.left

theorem Q_back (h : Loc x f) : Loc x (fun i => (f i).back) :=
  h.right.right

theorem mkQ {front : I → W} (hfront : Loc x front)
    {rev : I → W} (hrev : Loc x rev)
    {back : I → W} (hback : Loc x back) :
    Loc x (fun i => Q.mk (front i) (rev i) (back i)) :=
  hfront.pair ( hrev.pair (hback))
end Loc

instance : Enc Engine := ⟨fun v => enc (v.z,v.q,v.prep,v.rest)⟩

namespace Loc
variable {I : Type} {x : I → Tree} {f : I → Engine}

theorem Engine_z (h : Loc x f) : Loc x (fun i => (f i).z) :=
  h.left

theorem Engine_q (h : Loc x f) : Loc x (fun i => (f i).q) :=
  h.right.left

theorem Engine_prep (h : Loc x f) : Loc x (fun i => (f i).prep) :=
  h.right.right.left

theorem Engine_rest (h : Loc x f) : Loc x (fun i => (f i).rest) :=
  h.right.right.right

theorem mkEngine {z : I → Z} (hz : Loc x z)
    {q : I → Q} (hq : Loc x q)
    {prep : I → Bool} (hprep : Loc x prep)
    {rest : I → W} (hrest : Loc x rest) :
    Loc x (fun i => Engine.mk (z i) (q i) (prep i) (rest i)) :=
  hz.pair ( hq.pair ( hprep.pair (hrest)))
end Loc

instance : Enc Clock := ⟨fun v => enc (v.count,v.active,v.eng)⟩

namespace Loc
variable {I : Type} {x : I → Tree} {f : I → Clock}

theorem Clock_count (h : Loc x f) : Loc x (fun i => (f i).count) :=
  h.left

theorem Clock_active (h : Loc x f) : Loc x (fun i => (f i).active) :=
  h.right.left

theorem Clock_eng (h : Loc x f) : Loc x (fun i => (f i).eng) :=
  h.right.right

theorem mkClock {count : I → ℕ} (hcount : Loc x count)
    {active : I → Bool} (hactive : Loc x active)
    {eng : I → Engine} (heng : Loc x eng) :
    Loc x (fun i => Clock.mk (count i) (active i) (eng i)) :=
  hcount.pair ( hactive.pair (heng))
end Loc

instance : Enc Mem := ⟨fun v => enc (v.word,v.size,v.even,v.c,v.d)⟩

namespace Loc
variable {I : Type} {x : I → Tree} {f : I → Mem}

theorem Mem_word (h : Loc x f) : Loc x (fun i => (f i).word) :=
  h.left

theorem Mem_size (h : Loc x f) : Loc x (fun i => (f i).size) :=
  h.right.left

theorem Mem_even (h : Loc x f) : Loc x (fun i => (f i).even) :=
  h.right.right.left

theorem Mem_c (h : Loc x f) : Loc x (fun i => (f i).c) :=
  h.right.right.right.left

theorem Mem_d (h : Loc x f) : Loc x (fun i => (f i).d) :=
  h.right.right.right.right

theorem mkMem {word : I → W} (hword : Loc x word)
    {size : I → ℕ} (hsize : Loc x size)
    {even : I → Bool} (heven : Loc x even)
    {c : I → Clock} (hc : Loc x c)
    {d : I → Clock} (hd : Loc x d) :
    Loc x (fun i => Mem.mk (word i) (size i) (even i) (c i) (d i)) :=
  hword.pair ( hsize.pair ( heven.pair ( hc.pair (hd))))
end Loc


namespace Loc
variable {I : Type} {x : I → Tree} {z : I → Z} {a : I → Bool} {q : I → Q}
    {e : I → Engine} {w : I → W} {n : I → ℕ} {c : I → Clock} {m : I → Mem}

theorem busy (h : Loc x z) : Loc x (fun i => (z i).busy) :=
  (h.Z_todo.zero.neg.either h.Z_flip).either (h.Z_r.empty.both h.Z_b.empty.neg)

theorem pop (h : Loc x z) : Loc x (fun i => (z i).pop) :=
  mkZ h.Z_l.tail ((h.Z_l.head (false,0)).cons h.Z_r) h.Z_b h.Z_flip
    h.Z_todo.pred h.Z_off.succ h.Z_d

theorem work (h : Loc x z) : Loc x (fun i => (z i).work) :=
  h.Z_todo.zeroIf (mkZ h.Z_l ((h.Z_b.head (false,0)).cons h.Z_r) h.Z_b.tail
    h.Z_b.tail.empty.neg h.Z_todo h.Z_off h.Z_d) h.pop

theorem jump (h : Loc x z) : Loc x (fun i => (z i).jump) :=
  mkZ h.Z_l h.Z_r h.Z_b h.Z_flip
    (h.Z_r.empty.ite h.Z_d (h.Z_r.head (false,0)).snd) h.Z_off h.Z_d

theorem zright (h : Loc x z) : Loc x (fun i => (z i).right) :=
  mkZ ((h.Z_r.head (false,0)).cons h.Z_l) h.Z_r.tail h.Z_b h.Z_flip
    h.Z_todo h.Z_off.pred h.Z_d

theorem grow (h : Loc x z) (b : Loc x a) : Loc x (fun i => (z i).grow (a i)) :=
  mkZ h.Z_l h.Z_r ((b.pair h.Z_d).cons h.Z_b) h.Z_flip h.Z_todo h.Z_off.succ h.Z_off.succ

theorem good (h : Loc x z) (b : Loc x a) : Loc x (fun i => (z i).good (a i)) :=
  h.Z_r.empty.neg.both ((h.Z_r.head (false,0)).fst.same b)

theorem go (h : Loc x z) (b : Loc x a) : Loc x (fun i => (z i).go (a i)) :=
  (h.good b).either h.Z_l.empty

theorem move (h : Loc x z) (b : Loc x a) : Loc x (fun i => (z i).move (a i)) :=
  (h.good b).ite h.zright h

theorem qadd (h : Loc x q) (b : Loc x a) : Loc x (fun i => (q i).add (a i)) :=
  mkQ h.Q_front h.Q_rev (b.cons h.Q_back)

theorem qempty (h : Loc x q) : Loc x (fun i => (q i).empty) :=
  (h.Q_rev.empty.both h.Q_front.empty).both h.Q_back.empty

theorem ready (h : Loc x q) : Loc x (fun i => (q i).ready) :=
  h.Q_rev.empty.both h.Q_front.empty.neg

theorem top (h : Loc x q) : Loc x (fun i => (q i).top) :=
  h.Q_front.head false

theorem takeOne (h : Loc x q) : Loc x (fun i => (q i).takeOne) :=
  mkQ h.Q_front.tail h.Q_rev h.Q_back

theorem shift (h : Loc x q) : Loc x (fun i => (q i).shift) :=
  h.Q_rev.empty.ite (mkQ (const x ([] : W)) h.Q_back (const x ([] : W)))
    (mkQ ((h.Q_rev.head false).cons h.Q_front) h.Q_rev.tail h.Q_back)

theorem feed (h : Loc x e) (b : Loc x a) : Loc x (fun i => (e i).feed (a i)) :=
  mkEngine h.Engine_z (h.Engine_q.qadd b) h.Engine_prep h.Engine_rest

theorem init (h : Loc x w) : Loc x (fun i => Engine.init (w i)) :=
  mkEngine
    (mkZ (const x ([] : List Frame))
      (((h.head false).pair (const x (0 : ℕ))).cons (const x ([] : List Frame)))
      (const x ([] : List Frame)) (const x false) (const x 0) (const x 1) (const x 1))
    (mkQ (const x ([] : W)) (const x ([] : W)) h) (const x true) h.tail

theorem prepStep (h : Loc x e) (b : Loc x a) : Loc x (fun i => (e i).prepStep (a i)) :=
  (h.Engine_z.go b).ite
    (mkEngine ((h.Engine_z.move b).grow b) h.Engine_q h.Engine_prep h.Engine_rest.tail)
    (mkEngine h.Engine_z.jump h.Engine_q h.Engine_prep h.Engine_rest)

theorem tick (h : Loc x e) : Loc x (fun i => (e i).tick) :=
  let hz := h.Engine_z
  let hq := h.Engine_q
  let hp := h.Engine_prep
  let hr := h.Engine_rest
  hz.busy.ite (mkEngine hz.work hq hp hr)
    (hp.ite
      (hr.empty.ite
        (hz.Z_l.empty.ite (mkEngine hz hq (const x false) hr) (mkEngine hz.pop hq hp hr))
        (h.prepStep (hr.head false)))
      (hq.ready.ite
        ((hz.go hq.top).ite (mkEngine (hz.move hq.top) hq.takeOne hp hr)
          (mkEngine hz.jump hq hp hr))
        (hq.qempty.ite h (mkEngine hz hq.shift hp hr))))

theorem iter (h : Loc x e) (k : ℕ) : Loc x (fun i => Engine.tick^[k] (e i)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.tick

theorem update (h : Loc x e) (b : Loc x a) : Loc x (fun i => (e i).update (a i)) :=
  (h.feed b).iter 128

theorem answer (h : Loc x e) : Loc x (fun i => (e i).answer) :=
  ((h.Engine_prep.neg.both h.Engine_z.busy.neg).both h.Engine_q.qempty).both h.Engine_z.Z_r.empty

theorem read (h : Loc x c) : Loc x (fun i => (c i).read) :=
  h.Clock_active.both h.Clock_eng.answer

theorem clock (h : Loc x c) (hw : Loc x w) (hn : Loc x n) (b : Loc x a) :
    Loc x (fun i => (c i).update (w i) (n i) (a i)) :=
  h.Clock_count.zeroIf (mkClock hn (const x true) (b.cons hw).init)
    (mkClock h.Clock_count.pred h.Clock_active (h.Clock_eng.update b))

theorem pushMem (h : Loc x m) (b : Loc x a) : Loc x (fun i => push (a i) (m i)) :=
  mkMem (b.cons h.Mem_word) h.Mem_size.succ h.Mem_even.neg
    (h.Mem_c.clock h.Mem_word h.Mem_size b) (h.Mem_d.clock h.Mem_word h.Mem_size b)

theorem small (h : Loc x w) : Loc x (fun i => short (w i)) :=
  h.tail.tail.empty.both ((h.head false).same (h.tail.head false))

theorem output (h : Loc x m) : Loc x (fun i => result (m i)) :=
  h.Mem_even.both ((h.Mem_word.small.either h.Mem_c.read).either h.Mem_d.read)
end Loc

def state (w : W) := enc (result (process w), process w)

theorem localStep (a : Bool) : Loc state (fun w => state (a::w)) := by
  have h : Loc state process := (Loc.self state).right
  have hu := h.pushMem (Loc.const state a)
  exact hu.output.pair hu

theorem stateBit (w : W) :
    ((state w).child false).bit = true ↔ w.reverse = w ∧ Even w.length := by
  rw [← recognized]
  change (enc (result (process w))).bit = true ↔ _
  cases result (process w) <;> rfl

/- PEG combinators and their big-step laws. -/
namespace Build
abbrev Exp (N : Type) := PExpr N Bool
abbrev Rules (N : Type) := N → Exp N
variable {N : Type} {R : Rules N} {e f : Exp N} {w v : W} {r s : Option W}

theorem uniq (h : Eval R e w r) (k : Eval R e w s) : r = s := by
  induction h generalizing s with
  | eps | fail | term_succ | term_fail_nil | term_fail_cons => cases k <;> first | rfl | contradiction
  | var _ _ _ _ ih => cases k; exact ih (by assumption)
  | seq_succ _ _ _ _ _ _ _ ih ij =>
    cases k with
    | seq_succ _ _ _ _ _ h1 h2 =>
      obtain rfl := Option.some.inj (ih h1)
      exact ij h2
    | seq_fail _ _ _ hf => cases ih hf
  | seq_fail _ _ _ _ ih =>
    cases k with
    | seq_succ _ _ _ _ _ h1 _ => cases ih h1
    | seq_fail => rfl
  | choice_left _ _ _ _ _ ih =>
    cases k with
    | choice_left _ _ _ _ h1 => exact ih h1
    | choice_right _ _ _ _ h1 _ => cases ih h1
  | choice_right _ _ _ _ _ _ ih ij =>
    cases k with
    | choice_left _ _ _ _ h1 => cases ih h1
    | choice_right _ _ _ _ _ h2 => exact ij h2
  | not_succ _ _ _ ih =>
    cases k with
    | not_succ => rfl
    | not_fail _ _ _ h1 => cases ih h1
  | not_fail _ _ _ _ ih =>
    cases k with
    | not_fail => rfl
    | not_succ _ _ h1 => cases ih h1

def Total (R : Rules N) (e : Exp N) (w : W) : Prop := ∃ r, Eval R e w r
def Hit (R : Rules N) (e : Exp N) (w : W) : Prop := ∃ v, Eval R e w (some v)

theorem totalAll (h : ∀ i w, Total R (.nonterm i) w) (e : Exp N) (w : W) : Total R e w := by
  induction e generalizing w with
  | eps => exact ⟨_,.eps _⟩
  | fail => exact ⟨_,.fail _⟩
  | term a =>
    cases w with
    | nil => exact ⟨_,.term_fail_nil _⟩
    | cons b w =>
      by_cases he : b = a
      · subst b; exact ⟨_,.term_succ _ _⟩
      · exact ⟨_,.term_fail_cons _ _ _ he⟩
  | nonterm i => exact h i w
  | seq a b ia ib =>
    obtain ⟨_|v,hv⟩ := ia w
    · exact ⟨_,.seq_fail _ _ _ hv⟩
    · obtain ⟨_,hy⟩ := ib v
      exact ⟨_,.seq_succ _ _ _ _ _ hv hy⟩
  | choice a b ia ib =>
    obtain ⟨_|v,hv⟩ := ia w
    · obtain ⟨_,hy⟩ := ib w
      exact ⟨_,.choice_right _ _ _ _ hv hy⟩
    · exact ⟨_,.choice_left _ _ _ _ hv⟩
  | not a ia =>
    obtain ⟨_|v,hv⟩ := ia w
    · exact ⟨_,.not_succ _ _ hv⟩
    · exact ⟨_,.not_fail _ _ _ hv⟩

def anyChar : Exp N := .choice (.term false) (.term true)

theorem anyCons (R : Rules N) (a : Bool) (v : W) : Eval R anyChar (a::v) (some v) := by
  cases a
  · exact .choice_left _ _ _ _ (.term_succ _ _)
  · exact .choice_right _ _ _ _ (.term_fail_cons _ _ _ (by decide)) (.term_succ _ _)

theorem anyNil (R : Rules N) : Eval R anyChar [] none :=
  .choice_right _ _ _ _ (.term_fail_nil _) (.term_fail_nil _)

def guardE (e : Exp N) := PExpr.not (.not e)

theorem guard_yes (h : Eval R e w (some v)) : Eval R (guardE e) w (some w) :=
  .not_succ _ _ (.not_fail _ _ _ h)

theorem guard_no (h : Eval R e w none) : Eval R (guardE e) w none :=
  .not_fail _ _ _ (.not_succ _ _ h)

def selectE (e y n : Exp N) : Exp N := .choice (.seq e y) (.seq (.not e) n)

theorem pickY {y n : Exp N} (ht : Eval R e w (some w)) (h : Eval R y w r) :
    Eval R (selectE e y n) w r := by
  cases r
  · exact .choice_right _ _ _ _ (.seq_succ _ _ _ _ _ ht h) (.seq_fail _ _ _ (.not_fail _ _ _ ht))
  · exact .choice_left _ _ _ _ (.seq_succ _ _ _ _ _ ht h)

theorem pickN {y n : Exp N} (ht : Eval R e w none) (h : Eval R n w r) :
    Eval R (selectE e y n) w r :=
  .choice_right _ _ _ _ (.seq_fail _ _ _ ht) (.seq_succ _ _ _ _ _ (.not_succ _ _ ht) h)

variable {J : Type}
def alts (f : J → Exp N) : List J → Exp N
  | [] => .fail
  | j::l => .choice (f j) (alts f l)

theorem alternatives (f : J → Exp N) (ht : ∀ i, Total R (f i) w) (l : List J) :
    (Eval R (alts f l) w none ∧ ∀ i ∈ l, Eval R (f i) w none) ∨
    ∃ i ∈ l, ∃ v, Eval R (alts f l) w (some v) ∧ Eval R (f i) w (some v) := by
  induction l with
  | nil => exact .inl ⟨.fail _,by simp⟩
  | cons j l ih =>
    obtain ⟨_|y,he⟩ := ht j
    · rcases ih with ⟨hf,ha⟩|⟨i,hi,v,hv,hf⟩
      · left
        exact ⟨.choice_right _ _ _ _ he hf,by simpa using And.intro he ha⟩
      · exact .inr ⟨i,List.mem_cons_of_mem _ hi,v,.choice_right _ _ _ _ he hv,hf⟩
    · exact .inr ⟨j,by simp,y,.choice_left _ _ _ _ he,he⟩

noncomputable def sumE [Fintype J] (f : J → Exp N) : Exp N :=
  alts f Finset.univ.toList

theorem sumE_spec [Fintype J] (f : J → Exp N) (ht : ∀ i, Total R (f i) w) :
    (Eval R (sumE f) w none ∧ ∀ i, Eval R (f i) w none) ∨
    ∃ i v, Eval R (sumE f) w (some v) ∧ Eval R (f i) w (some v) := by
  simpa [sumE] using alternatives f ht Finset.univ.toList

end Build

namespace Build
variable {N J : Type} {R : Rules N} {w : W} {S : W → J → Tree}
    {f g : J → Exp N} {a : Option Tree} {t : Tree}

/-- Each component is a parsing expression returning at most one reference.
The family either fails everywhere or returns a reference to the desired
tree. Every successful answer must be correct. -/
structure Offers (R : Rules N) (S : W → J → Tree) (f : J → Exp N)
    (w : W) (a : Option Tree) : Prop where
  total : ∀ i, Total R (f i) w
  ok : ∀ i v, Eval R (f i) w (some v) → v <:+ w ∧ a = some (S v i)
  full : a ≠ none → ∃ i, Hit R (f i) w

theorem Offers.transfer (h : Offers R S f w a)
    (he : ∀ i r, Eval R (f i) w r → Eval R (g i) w r) : Offers R S g w a := by
  constructor
  · intro i
    obtain ⟨r,hr⟩ := h.total i
    exact ⟨r,he i r hr⟩
  · intro i v hv
    obtain ⟨r,hr⟩ := h.total i
    have hu := uniq (he i r hr) hv
    subst r
    exact h.ok i v hr
  · intro hn
    obtain ⟨i,v,hv⟩ := h.full hn
    exact ⟨i,v,he i _ hv⟩

theorem Offers.consume (b : Bool) (h : Offers R S f w a) :
    Offers R S (fun i => .seq anyChar (f i)) (b::w) a := by
  have ha := anyCons R b w
  constructor
  · intro i
    obtain ⟨r,hr⟩ := h.total i
    exact ⟨r,.seq_succ _ _ _ _ _ ha hr⟩
  · intro i v hv
    obtain ⟨r,hr⟩ := h.total i
    have hu := uniq (.seq_succ _ _ _ _ _ ha hr) hv
    subst r
    obtain ⟨hh,he⟩ := h.ok i v hr
    exact ⟨hh.trans (List.suffix_cons _ _),he⟩
  · intro hn
    obtain ⟨i,v,hv⟩ := h.full hn
    exact ⟨i,v,.seq_succ _ _ _ _ _ ha hv⟩

theorem Offers.pick {e : Exp N} {b : Bool}
    (he : Eval R e w (if b then some w else none))
    (h : Offers R S (if b then f else g) w a) :
    Offers R S (fun i => selectE e (f i) (g i)) w a := by
  cases b
  · exact h.transfer (fun _ _ hr => pickN he hr)
  · exact h.transfer (fun _ _ hr => pickY he hr)

def point [DecidableEq J] (j i : J) : Exp N := if i = j then .eps else .fail

theorem point_spec [DecidableEq J] (i : J) :
    Offers R S (point i) w (some (S w i)) := by
  constructor
  · intro j
    by_cases he : j = i
    · rw [point,if_pos he]; exact ⟨_,.eps _⟩
    · rw [point,if_neg he]; exact ⟨_,.fail _⟩
  · intro j v hv
    unfold point at hv
    split at hv
    · next hj => cases hv; subst j; exact ⟨List.suffix_rfl,rfl⟩
    · cases hv
  · exact fun _ => ⟨i,w,by rw [point,if_pos rfl]; exact .eps _⟩

theorem nothing : Offers R S (fun _ => .fail) w none :=
  ⟨fun _ => ⟨_,.fail _⟩,(fun _ _ h => by cases h),by simp⟩

variable [Fintype J]

noncomputable def checkE (f : J → Exp N) := guardE (sumE f)

theorem Offers.check (h : Offers R S f w a) :
    Eval R (checkE f) w (if a.isSome then some w else none) := by
  rcases sumE_spec f h.total with ⟨hf,ha⟩|⟨i,v,hv,hi⟩
  · have h0 : a = none := by
      by_contra hn
      obtain ⟨i,v,hi⟩ := h.full hn
      cases uniq (ha i) hi
    rw [h0]
    exact guard_no hf
  · rw [(h.ok i v hi).2]
    exact guard_yes hv

noncomputable def chain (f : J → Exp N) (g : J → J → Exp N) (j : J) :=
  sumE (fun i => PExpr.seq (f i) (g i j))

theorem Offers.chain {k : J → J → Exp N} (h : Offers R S f w (some t))
    (hk : ∀ i v, v <:+ w → S v i = t → Offers R S (k i) v a) :
    Offers R S (Build.chain f k) w a := by
  have cont : ∀ i v, Eval R (f i) w (some v) → Offers R S (k i) v a := by
    intro i v hv
    obtain ⟨hs,he⟩ := h.ok i v hv
    exact hk i v hs (Option.some.inj he.symm)
  have ha (j : J) := sumE_spec (R := R) (w := w) (fun i => PExpr.seq (f i) (k i j)) (by
    intro i
    obtain ⟨_|v,hv⟩ := h.total i
    · exact ⟨_,.seq_fail _ _ _ hv⟩
    · obtain ⟨r,hr⟩ := (cont i v hv).total j
      exact ⟨r,.seq_succ _ _ _ _ _ hv hr⟩)
  constructor
  · intro j
    rcases ha j with ⟨hf,_⟩|⟨i,v,hv,_⟩
    · exact ⟨_,hf⟩
    · exact ⟨_,hv⟩
  · intro j v hv
    rcases ha j with ⟨hf,_⟩|⟨i,y,hy,hs⟩
    · cases uniq hf hv
    · obtain rfl := Option.some.inj (uniq hy hv)
      cases hs with
      | seq_succ _ _ _ u _ hu hu' =>
        obtain ⟨hs',he⟩ := (cont i u hu).ok j _ hu'
        exact ⟨hs'.trans (h.ok i u hu).1,he⟩
  · intro hn
    obtain ⟨i,v,hv⟩ := h.full (by simp)
    obtain ⟨j,y,hy⟩ := (cont i v hv).full hn
    rcases ha j with ⟨_,hf⟩|⟨l,u,hu,_⟩
    · cases uniq (hf i) (.seq_succ _ _ _ _ _ hv hy)
    · exact ⟨j,u,hu⟩

abbrev Query := Option Bool

def ask (t : Tree) : Query → Option Tree
  | none => if t.bit then some t else none
  | some b => some (t.child b)

theorem ask_bit (t : Tree) : (ask t none).isSome = t.bit := by
  cases t <;> rfl

abbrev Commands (J N : Type) := J → Query → J → Exp N

def Ready (R : Rules N) (S : W → J → Tree) (cmd : Commands J N) (w : W) : Prop :=
  ∀ v, v <:+ w → ∀ i q, Offers R S (cmd i q) v (ask (S v i) q)

noncomputable def walk (cmd : Commands J N) (q : Query) : W → J → J → Exp N
  | [], i => cmd i q
  | b::p, i => chain (cmd i (some b)) (walk cmd q p)

theorem walk_spec {cmd : Commands J N} (h : Ready R S cmd w)
    (i : J) (q : Query) (p : W) :
    Offers R S (walk cmd q p i) w (ask ((S w i).get p) q) := by
  induction p generalizing w i with
  | nil => exact h _ List.suffix_rfl i q
  | cons b p ih =>
    rw [walk]
    have hb : Offers R S (cmd i (some b)) w (some ((S w i).child b)) := h _ List.suffix_rfl _ _
    apply hb.chain
    intro j v hs he
    rw [Tree.get,← he]
    exact ih (fun y hy => h y (hy.trans hs)) _
end Build

def Tree.depth : Tree → ℕ
  | .nil => 0
  | .pair l r => max l.depth r.depth + 1

theorem Tree.deep (p : W) (t : Tree) (h : t.depth ≤ p.length) : t.get p = .nil := by
  induction p generalizing t with
  | nil => cases t <;> simp_all [get,depth]
  | cons b p ih =>
    rw [get]
    apply ih
    cases t <;> cases b <;> simp [child,depth] at h ⊢ <;> omega

namespace Code
def depth : Code → ℕ
  | old _ | leaf => 0
  | node l r => max l.depth r.depth + 1
  | test _ l r => max l.depth r.depth

theorem depth_sub (c : Code) (b : Bool) : (c.sub b).depth ≤ c.depth - 1 := by
  induction c <;> cases b <;> simp [sub,depth] <;> omega

def atPath (c : Code) : W → Code
  | [] => c
  | b::p => (c.sub b).atPath p

theorem at_spec (c : Code) (x : Tree) (p : W) :
    (c.atPath p).run x = (c.run x).get p ∧ (c.atPath p).depth ≤ c.depth - p.length := by
  induction p generalizing c with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons b p ih =>
    obtain ⟨he,hb⟩ := ih (c.sub b)
    have := depth_sub c b
    rw [atPath,Tree.get,he,run_sub,List.length_cons]
    exact ⟨rfl,by omega⟩
end Code

namespace Build

abbrev Slot (d : ℕ) := {p : W // p.length ≤ d}

noncomputable instance slotFintype (d : ℕ) : Fintype (Slot d) :=
  (List.finite_length_le Bool d).fintype

variable {d : ℕ} {N : Type} {R : Rules N} {s : W → Tree} {w : W}

def zeroSlot (d : ℕ) : Slot d := ⟨[],Nat.zero_le _⟩

def down (i : Slot d) (b : Bool) : Slot d :=
  if h : i.val.length < d then ⟨i.val ++ [b],by simp; omega⟩ else i

def mem (s : W → Tree) (w : W) (i : Slot d) : Tree := (s w).get i.val

def direct (i : Slot d) (v : Bool) : Query → Slot d → Exp N
  | none => if v then point i else fun _ => .fail
  | some b => point (if v then down i b else i)

theorem direct_spec (i : Slot d) (v : Bool)
    (he : v = (mem s w i).bit) (hl : v = true → i.val.length < d) (q : Query) :
    Offers R (mem s) (direct i v q) w (ask (mem s w i) q) := by
  subst v
  cases q with
  | none =>
    rw [direct,ask]
    split
    · exact point_spec _
    · exact nothing
  | some b =>
    rw [direct,ask]
    have heq : (mem s w i).child b = mem s w (if (mem s w i).bit then down i b else i) := by
      split
      · next hb =>
        rw [down,dif_pos (hl hb)]
        exact (Tree.snoc _ _ _).symm
      · next hb =>
        cases h : mem s w i
        · rfl
        · simp [h,Tree.bit] at hb
    rw [heq]
    exact point_spec _

noncomputable def initial (s : W → Tree) (i : Slot d) : Query → Slot d → Exp N :=
  direct i (mem s [] i).bit

theorem init_spec (i : Slot d) (hd : (s []).depth ≤ d) (q : Query) :
    Offers R (mem s) (initial s i q) [] (ask (mem s [] i) q) := by
  apply direct_spec i _ rfl
  intro h
  by_contra! h'
  rw [mem, Tree.deep _ _ (hd.trans h')] at h
  cases h

noncomputable def prev (cmd : Commands (Slot d) N) (p : W) (q : Query) (i : Slot d) : Exp N :=
  .seq anyChar (walk cmd q p (zeroSlot d) i)

theorem prev_spec {cmd : Commands (Slot d) N} (h : Ready R (mem s) cmd w)
    (a : Bool) (p : W) (q : Query) :
    Offers R (mem s) (prev cmd p q) (a::w) (ask ((s w).get p) q) :=
  (walk_spec h (zeroSlot d) q p).consume a

noncomputable def emit (cmd : Commands (Slot d) N) (i : Slot d) (q : Query) :
    Code → Slot d → Exp N
  | .old p => prev cmd p q
  | .leaf => direct i false q
  | .node _ _ => direct i true q
  | .test p l r => fun j => selectE (checkE (prev cmd p none)) (emit cmd i q l j) (emit cmd i q r j)

theorem emit_spec {cmd : Commands (Slot d) N} (h : Ready R (mem s) cmd w)
    (a : Bool) (i : Slot d) (q : Query) (c : Code)
    (he : c.run (s w) = mem s (a::w) i) (hd : c.depth + i.val.length ≤ d) :
    Offers R (mem s) (emit cmd i q c) (a::w) (ask (mem s (a::w) i) q) := by
  induction c with
  | old p =>
    rw [emit,← he,Code.run]
    exact prev_spec h a p q
  | leaf =>
    rw [emit]
    exact direct_spec i false (by rw [← he]; rfl) (by simp) _
  | node l r =>
    rw [emit]
    exact direct_spec i true (by rw [← he]; rfl) (by simp [Code.depth] at hd; omega) _
  | test p l r il ir =>
    have ht := (prev_spec h a p none).check
    rw [ask_bit] at ht
    rw [emit]
    apply Offers.pick ht
    simp only [Code.depth] at hd
    rw [Code.run] at he
    split at he
    · next hb => rw [if_pos hb]; exact il he (by omega)
    · next hb => rw [if_neg hb]; exact ir he (by omega)
end Build

namespace Build
variable {d : ℕ} {N : Type} {s : W → Tree} {w : W} {R : Rules N}

/-- Dispatch according to the next terminal or EOF. -/
def dispatch (emptyCase : Exp N) (step : Bool → Exp N) : Exp N :=
  selectE (guardE anyChar)
    (selectE (guardE (.term true)) (step true) (step false)) emptyCase

theorem dispatch_nil {e : Exp N} {f : Bool → Exp N} {r : Option W} (h : Eval R e [] r) :
    Eval R (dispatch e f) [] r := pickN (guard_no (anyNil R)) h

theorem dispatch_cons {e : Exp N} {f : Bool → Exp N} {r : Option W} {a : Bool}
    (h : Eval R (f a) (a::w) r) : Eval R (dispatch e f) (a::w) r := by
  apply pickY (guard_yes (anyCons R a w))
  cases a
  · exact pickN (guard_no (.term_fail_cons _ _ _ (by decide))) h
  · exact pickY (guard_yes (.term_succ _ _)) h

abbrev Label (d : ℕ) := Bool ⊕ (Slot d × Query × Slot d)
abbrev Index (d : ℕ) := Fin (Fintype.card (Label d))

noncomputable def number (d : ℕ) : Label d ≃ Index d := Fintype.equivFin _

noncomputable def cmds (d : ℕ) : Commands (Slot d) (Index d) :=
  fun i q j => .nonterm (number d (.inr (i,q,j)))

noncomputable def entry (d : ℕ) : Exp (Index d) :=
  .seq (checkE (walk (cmds d) none [false] (zeroSlot d))) (.nonterm (number d (.inl true)))

noncomputable def drain (d : ℕ) : Exp (Index d) :=
  .choice (.seq anyChar (.nonterm (number d (.inl true)))) .eps

noncomputable def body (s : W → Tree) (c : Bool → Code) (d : ℕ) :
    Label d → Exp (Index d)
  | .inl false => entry d
  | .inl true => drain d
  | .inr (i,q,j) => dispatch (initial s i q j)
      (fun a => emit (cmds d) i q ((c a).atPath i.val) j)

noncomputable def rules (s : W → Tree) (c : Bool → Code) (d : ℕ) : Rules (Index d) :=
  fun i => body s c d ((number d).symm i)

noncomputable def grammar (s : W → Tree) (c : Bool → Code) (d : ℕ) : PEG Bool :=
  ⟨_,number d (.inl false),rules s c d⟩

variable {c : Bool → Code}

theorem call {j : Label d} {r : Option W}
    (h : Eval (rules s c d) (body s c d j) w r) :
    Eval (rules s c d) (.nonterm (number d j)) w r := by
  apply Eval.var
  rwa [show rules s c d (number d j) = body s c d j by simp [rules]]

theorem drain_ok (w : W) :
    Eval (rules s c d) (.nonterm (number d (.inl true))) w (some []) := by
  induction w with
  | nil => exact call (.choice_right _ _ _ _ (.seq_fail _ _ _ (anyNil _)) (.eps _))
  | cons a w ih =>
    exact call (.choice_left _ _ _ _ (.seq_succ _ _ _ _ _ (anyCons _ a w) ih))

structure Program (s : W → Tree) (c : Bool → Code) (d : ℕ) : Prop where
  start : (s []).depth ≤ d
  bound : ∀ a, (c a).depth ≤ d
  step : ∀ a w, (c a).run (s w) = s (a::w)

theorem ready (h : Program s c d) (w : W) :
    Ready (rules s c d) (mem s) (cmds d) w := by
  induction w with
  | nil =>
    intro v hv i q
    have he := List.eq_nil_of_suffix_nil hv
    subst v
    apply (init_spec i h.start q).transfer
    intro j r hr
    apply call (j := .inr (i,q,j))
    rw [body]
    exact dispatch_nil hr
  | cons a w ih =>
    intro v hv i q
    rcases List.suffix_cons_iff.mp hv with rfl|hs
    · obtain ⟨he,hl⟩ := Code.at_spec (c a) (s w) i.val
      rw [h.step] at he
      have hb := h.bound a
      have hi := i.property
      have hw := emit_spec ih a i q ((c a).atPath i.val) he (by omega)
      apply hw.transfer
      intro j r hr
      apply call (j := .inr (i,q,j))
      rw [body]
      exact dispatch_cons hr
    · exact ih v hs i q

theorem entry_ok (h : Program s c d) (w : W) :
    Eval (rules s c d) (.nonterm (number d (.inl false))) w
      (if ((s w).child false).bit then some [] else none) := by
  have ht := (walk_spec (ready h w) (zeroSlot d) none [false]).check
  rw [ask_bit] at ht
  change Eval _ _ w (if ((s w).child false).bit then some w else none) at ht
  apply call
  split
  · next hb =>
    rw [if_pos hb] at ht
    exact .seq_succ _ _ _ _ _ ht (drain_ok w)
  · next hb =>
    rw [if_neg hb] at ht
    exact .seq_fail _ _ _ ht

theorem total (h : Program s c d) : IsTotal (grammar s c d) := by
  intro e w
  apply totalAll
  change ∀ i w, Total (rules s c d) (.nonterm i) w
  intro i w
  obtain ⟨j,rfl⟩ := (number d).surjective i
  rcases j with (_|_)|⟨i,q,k⟩
  · exact ⟨_,entry_ok h w⟩
  · exact ⟨_,drain_ok w⟩
  · exact (ready h w w List.suffix_rfl i q).total k

theorem accepts (h : Program s c d) (w : W) :
    Accepts (grammar s c d) w ↔ ((s w).child false).bit = true := by
  have ht := entry_ok h w
  constructor
  · intro ha
    have hu := uniq ht ha
    split at hu
    · assumption
    · contradiction
  · intro hb
    rw [if_pos hb] at ht
    exact ht

theorem compile (s : W → Tree) (h : ∀ a : Bool, Loc s (fun w => s (a::w))) :
    ∃ G : PEG Bool, IsTotal G ∧ ∀ w : W, Accepts G w ↔ ((s w).child false).bit = true := by
  choose c hc using h
  let d := max (s []).depth (max (c false).depth (c true).depth)
  have hp : Program s c d :=
    ⟨le_max_left _ _,fun a => by cases a <;> unfold d <;> omega,hc⟩
  exact ⟨grammar s c d,total hp,accepts hp⟩
end Build

end Online
end OMA.S_palindromes_peg

open OMA.S_palindromes_peg.Online

theorem OMA.solution : type_of% @OMA.S_palindromes_peg.main := by
  obtain ⟨G,ht,ha⟩ := Build.compile state localStep
  exact ⟨G,ht,fun w => (ha w).trans (stateBit w)⟩
