import OMAReductions.R_beltway_ring_distances_polynomial_time_R1
-- Credit: @longvvy

namespace BeltSort

open Turing StateTransition
open OMA.S_beltway_ring_distances_polynomial_time
open OMA.R_beltway_ring_distances_polynomial_time_R1

abbrev W := List Bool

/- Each instruction tree is one TM2 statement. The only register is the
result of a pop. Jumping clears this register, also on the last step. -/
inductive Port where
  | i | u | a | b | t
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.i, .u, .a, .b, .t}, by intro k; cases k <;> simp⟩

structure Mem where
  i : W
  u : W
  a : W
  b : W
  t : W

def Mem.get (m : Mem) : Port → W
  | .i => m.i
  | .u => m.u
  | .a => m.a
  | .b => m.b
  | .t => m.t

def Mem.set (m : Mem) (p : Port) (s : W) : Mem :=
  match p with
  | .i => { m with i := s }
  | .u => { m with u := s }
  | .a => { m with a := s }
  | .b => { m with b := s }
  | .t => { m with t := s }

theorem Mem.get_set (m : Mem) (p : Port) (s : W) :
    (m.set p s).get = Function.update m.get p s := by
  funext k
  cases p <;> cases k <;> rfl

inductive PC where
  | scan (boundary : Bool) | start | read | ins | cmp (le : Bool)
  | test (le : Bool) | retry | restore (finish : Bool) | drain (last : Bool)
  | emit (last : Bool) | unwind | clear | done
  deriving DecidableEq, Fintype

def label : PC → Option PC
  | .done => none
  | p => some p

inductive Op where
  | go (q : PC)
  | put (k : Port) (v : Bool) (c : Op)
  | take (k : Port) (c : Option Bool → Op)
  | look (k : Port) (c : Option Bool → Op)

abbrev St := TM2.Stmt (fun _ : Port => Bool) PC (Option Bool)
abbrev Cfg := TM2.Cfg (fun _ : Port => Bool) PC (Option Bool)

def pack (p : PC) (m : Mem) : Cfg := ⟨label p, none, m.get⟩

def Op.act : Op → Mem → PC × Mem
  | .go q, m => (q, m)
  | .put k v c, m => c.act (m.set k (v :: m.get k))
  | .take k c, m => (c (m.get k).head?).act (m.set k (m.get k).tail)
  | .look k c, m => (c (m.get k).head?).act m

def selectSt (e f t : St) : St :=
  .branch Option.isSome (.branch (fun v => v.getD false) t f) e

def Op.compile : Op → St
  | .go q => .load (fun _ => none) (match label q with
      | none => .halt
      | some p => .goto (fun _ => p))
  | .put k v c => .push k (fun _ => v) c.compile
  | .take k c => .pop k (fun _ x => x)
      (selectSt (c none).compile (c (some false)).compile (c (some true)).compile)
  | .look k c => .peek k (fun _ x => x)
      (selectSt (c none).compile (c (some false)).compile (c (some true)).compile)

theorem compile_spec (c : Op) (m : Mem) (v : Option Bool) :
    TM2.stepAux c.compile v m.get = pack (c.act m).1 (c.act m).2 := by
  induction c generalizing m v with
  | go q => cases q <;> rfl
  | put k b c ih =>
    simp only [Op.compile, Op.act, TM2.stepAux, ← Mem.get_set]
    exact ih _ _
  | take k c ih =>
    simp only [Op.compile, Op.act, TM2.stepAux, ← Mem.get_set]
    rcases (m.get k).head? with _ | (_ | _) <;> exact ih _ _ _
  | look k c ih =>
    simp only [Op.compile, Op.act, TM2.stepAux]
    rcases (m.get k).head? with _ | (_ | _) <;> exact ih _ _ _

open Op

def tag : W := [true, false]

def putTag (k : Port) (c : Op) : Op := put k false (put k true c)
def twice (k : Port) (b : Bool) (c : Op) : Op := put k b (put k b c)

def upd (r x y : Bool) : Bool := if x == y then r else y

def compareStep (r : Bool) : Op :=
  take .i fun x =>
  take .t fun y =>
  take .t fun z =>
  let endY := y == some true && z == some false
  match x with
  | none =>
    if endY then go (.test r)
    else twice .b (y.getD false) (go (.cmp (upd r false (y.getD false))))
  | some d =>
    put .a d <|
    if endY then putTag .t (go (.cmp (upd r d false)))
    else twice .b (y.getD false) (go (.cmp (upd r d (y.getD false))))

/- In check mode a failed comparison rejects immediately. In sort mode
the larger word is retried beyond the smaller one saved on stack b. -/
def program (check : Bool) : PC → Op
  | .scan boundary =>
    take .i fun
    | none => go (if boundary then .start else .clear)
    | some x => take .i fun
      | none => go .clear
      | some y =>
        if x == y then twice .u x (go (.scan false))
        else if x then put .u true (put .u false (go (.scan true)))
        else go .clear
  | .start => take .u fun
    | none => go .done
    | some _ => take .u fun _ => go .read
  | .read => take .u fun
    | none => go (.drain true)
    | some x => take .u fun y =>
      if y == some x then put .i x (go .read) else go .ins
  | .ins => look .t fun
    | none => go (.drain false)
    | some _ => put .b true (put .b false (go (.cmp true)))
  | .cmp r => compareStep r
  | .test r =>
    if r then putTag .t (go (.restore true))
    else if check then go .clear else go .retry
  | .retry => take .a fun
    | none => go .ins
    | some x => put .i x (go .retry)
  | .restore f => take .b fun x => take .b fun y =>
    if x == y then twice .t (x.getD false) (go (.restore f))
    else if f then putTag .t (go (.emit false)) else go .unwind
  | .drain last => take .i fun
    | none => putTag .t (go (.emit last))
    | some x => put .a x (go (.drain last))
  | .emit last => take .a fun
    | none => go (if last then .done else .unwind)
    | some x => twice .t x (go (.emit last))
  | .unwind => look .b fun
    | none => go .read
    | some _ => putTag .t (go (.restore false))
  | .clear =>
    take .i fun x => if x.isSome then go .clear else
    take .u fun y => if y.isSome then go .clear else
    take .a fun z => if z.isSome then go .clear else
    take .b fun w => if w.isSome then go .clear else
    take .t fun v => if v.isSome then go .clear else go .done
  | .done => go .done

def machine (c : Bool) : FinTM2 where
  K := Port
  k₀ := .i
  k₁ := .t
  Γ _ := Bool
  Λ := PC
  main := .scan true
  σ := Option Bool
  initialState := none
  m p := (program c p).compile

def Run (c : Bool) (p : PC) (m : Mem) (q : PC) (n : Mem) (k : ℕ) : Prop :=
  Nonempty (EvalsToInTime (TM2.step (fun l => (program c l).compile))
    (pack p m) (some (pack q n)) k)

variable {c : Bool} {p q r : PC} {m n o : Mem} {j k l : ℕ}

theorem tick (hp : label p = some p) (h : (program c p).act m = (q, n)) :
    Run c p m q n 1 := by
  refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
  change TM2.step _ (pack p m) = some (pack q n)
  unfold pack at *
  rw [hp, TM2.step, compile_spec, h]
  rfl

theorem Run.trans (h : Run c p m q n j) (g : Run c q n r o k) :
    Run c p m r o (j + k) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ h g⟩

theorem Run.le (h : Run c p m q n j) (hj : j ≤ k) : Run c p m q n k := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hj⟩⟩

theorem same : Run c p m p m 0 := ⟨EvalsToInTime.refl _ _⟩

def empty : Mem := ⟨[], [], [], [], []⟩

theorem clearing (i u a b t : W) :
    Run c .clear ⟨i,u,a,b,t⟩ .done empty
      (i.length + u.length + a.length + b.length + t.length + 1) := by
  induction i with
  | cons d i ih =>
    refine (Run.trans (tick rfl ?_) ih).le ?_
    · rfl
    · simp only [List.length_cons]; omega
  | nil =>
    induction u with
    | cons d u ih =>
      refine (Run.trans (tick rfl ?_) ih).le ?_
      · rfl
      · simp only [List.length_cons]; omega
    | nil =>
      induction a with
      | cons d a ih =>
        refine (Run.trans (tick rfl ?_) ih).le ?_
        · rfl
        · simp only [List.length_cons]; omega
      | nil =>
        induction b with
        | cons d b ih =>
          refine (Run.trans (tick rfl ?_) ih).le ?_
          · rfl
          · simp only [List.length_cons]; omega
        | nil =>
          induction t with
          | cons d t ih =>
            refine (Run.trans (tick rfl ?_) ih).le ?_
            · rfl
            · simp only [List.length_cons]; omega
          | nil => exact tick rfl rfl

def dbl (x : W) : W := x.flatMap fun d => [d,d]
def word (x : W) : W := dbl x ++ tag
def stream (s : List W) : W := s.flatMap word

@[simp] theorem dbl_nil : dbl [] = [] := rfl
@[simp] theorem dbl_cons (d : Bool) (x : W) : dbl (d :: x) = d :: d :: dbl x := rfl
@[simp] theorem dbl_len (x : W) : (dbl x).length = 2 * x.length := by
  induction x <;> simp_all [Nat.mul_add]
@[simp] theorem word_len (x : W) : (word x).length = 2 * x.length + 2 := by
  simp [word, tag]
@[simp] theorem stream_nil : stream [] = [] := rfl
@[simp] theorem stream_cons (x : W) (s : List W) :
    stream (x :: s) = word x ++ stream s := rfl

theorem dbl_rev (x : W) : dbl x.reverse = (dbl x).reverse := by
  induction x with
  | nil => rfl
  | cons d x ih =>
    rw [List.reverse_cons, dbl_cons, List.reverse_cons, List.reverse_cons, ← ih]
    simp [dbl]

def value : W → ℕ
  | [] => 0
  | d :: x => d.toNat + 2 * value x

theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rw [Nat.zero_bits]; rfl
  | bit d n h ih =>
    rw [Nat.bits_append_bit n d h, value, ih]
    cases d <;> simp [Nat.bit, Nat.add_comm]

/- The comparison flag records whether the low bits seen so far are
in order. Missing high digits are read as zero. -/
def cmp : W → W → Bool → Bool
  | [], [], r => r
  | [], y :: ys, r => cmp [] ys (upd r false y)
  | x :: xs, [], r => cmp xs [] (upd r x false)
  | x :: xs, y :: ys, r => cmp xs ys (upd r x y)

theorem cmp_spec (x y : W) (r : Bool) :
    cmp x y r = true ↔ value x < value y ∨ (value x = value y ∧ r = true) := by
  induction x, y, r using cmp.induct with
  | case1 r => simp [cmp, value]
  | case2 y ys r ih =>
    rw [cmp, ih, value, value]
    cases y <;> cases r <;> simp [upd] <;> omega
  | case3 x xs r ih =>
    rw [cmp, ih, value, value]
    cases x <;> simp [upd]
  | case4 x xs y ys r ih =>
    rw [cmp, ih, value, value]
    cases x <;> cases y <;> simp [upd] <;> omega

theorem cmp_true (x y : W) : cmp x y true = true ↔ value x ≤ value y := by
  simp only [cmp_spec, and_true]
  omega

theorem comparison (x y : W) (r : Bool) (u a b t : W) :
    Run c (.cmp r) ⟨x,u,a,b,word y ++ t⟩ (.test (cmp x y r))
      ⟨[],u,x.reverse ++ a,(dbl y).reverse ++ b,t⟩ (x.length + y.length + 1) := by
  induction x, y, r using cmp.induct generalizing a b with
  | case1 r => rw [cmp]; exact tick rfl rfl
  | case2 y ys r ih =>
    rw [cmp, dbl_cons, List.reverse_cons, List.reverse_cons, List.append_assoc, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih a (y :: y :: b))).le ?_
    · cases y <;> rfl
    · simp only [List.length_cons]; omega
  | case3 x xs r ih =>
    rw [cmp, List.reverse_cons, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih (x :: a) b)).le ?_
    · cases x <;> rfl
    · simp only [List.length_cons]; omega
  | case4 x xs y ys r ih =>
    simp only [cmp, dbl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    refine (Run.trans (tick rfl ?_) (ih (x :: a) (y :: y :: b))).le ?_
    · cases x <;> cases y <;> rfl
    · simp only [List.length_cons]; omega

theorem readBits (x i u t : W) :
    Run c .read ⟨i,dbl x ++ u,[],[],t⟩ .read ⟨x.reverse ++ i,u,[],[],t⟩ x.length := by
  induction x generalizing i with
  | nil => exact same
  | cons d x ih =>
    rw [List.reverse_cons, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih (d :: i))).le ?_
    · cases d <;> rfl
    · simp [Nat.add_comm]

theorem retryBits (x i u b t : W) :
    Run c .retry ⟨i,u,x,b,t⟩ .ins ⟨x.reverse ++ i,u,[],b,t⟩ (x.length + 1) := by
  induction x generalizing i with
  | nil => exact tick rfl rfl
  | cons d x ih =>
    rw [List.reverse_cons, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih (d :: i))).le ?_
    · rfl
    · simp [Nat.add_comm]

theorem drainBits (f : Bool) (x u a b t : W) :
    Run c (.drain f) ⟨x,u,a,b,t⟩ (.emit f)
      ⟨[],u,x.reverse ++ a,b,tag ++ t⟩ (x.length + 1) := by
  induction x generalizing a with
  | nil => exact tick rfl rfl
  | cons d x ih =>
    rw [List.reverse_cons, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih (d :: a))).le ?_
    · rfl
    · simp [Nat.add_comm]

theorem emitBits (f : Bool) (x u b t : W) :
    Run c (.emit f) ⟨[],u,x,b,t⟩ (if f then .done else .unwind)
      ⟨[],u,[],b,dbl x.reverse ++ t⟩ (x.length + 1) := by
  induction x generalizing t with
  | nil => exact tick rfl rfl
  | cons d x ih =>
    rw [dbl_rev, dbl_cons, List.reverse_cons, List.reverse_cons, List.append_assoc,
      List.append_assoc]
    have h := ih (d :: d :: t)
    rw [dbl_rev] at h
    refine (Run.trans (tick rfl ?_) h).le ?_
    · rfl
    · simp [Nat.add_comm]

theorem drainEmit (f : Bool) (x u b t : W) :
    Run c (.drain f) ⟨x,u,[],b,t⟩ (if f then .done else .unwind)
      ⟨[],u,[],b,word x ++ t⟩ (2 * x.length + 2) := by
  have h := drainBits (c := c) f x u [] b t
  rw [List.append_nil] at h
  have g := h.trans (emitBits f x.reverse u b (tag ++ t))
  rw [List.reverse_reverse, List.length_reverse, ← List.append_assoc] at g
  exact g.le (by omega)


def saved (y : W) : W := (dbl y).reverse ++ tag.reverse

@[simp] theorem saved_len (y : W) : (saved y).length = 2 * y.length + 2 := by
  simp [saved, tag]

theorem restoreDigits (f : Bool) (y u a b t : W) :
    Run c (.restore f) ⟨[],u,a,dbl y ++ b,t⟩ (.restore f)
      ⟨[],u,a,b,dbl y.reverse ++ t⟩ y.length := by
  induction y generalizing t with
  | nil => exact same
  | cons d y ih =>
    rw [dbl_rev, dbl_cons, List.reverse_cons, List.reverse_cons,
      List.append_assoc, List.append_assoc]
    have h := ih (d :: d :: t)
    rw [dbl_rev] at h
    refine (Run.trans (tick rfl ?_) h).le ?_
    · cases d <;> rfl
    · simp [Nat.add_comm]

theorem restoreBits (f : Bool) (y u a b t : W) :
    Run c (.restore f) ⟨[],u,a,saved y ++ b,tag ++ t⟩ (.restore f)
      ⟨[],u,a,tag.reverse ++ b,word y ++ t⟩ y.length := by
  have h := restoreDigits (c := c) f y.reverse u a (tag.reverse ++ b) (tag ++ t)
  rw [List.reverse_reverse, List.length_reverse, dbl_rev, ← List.append_assoc,
    ← List.append_assoc (dbl y)] at h
  exact h

theorem unwindWord (y u b t : W) :
    Run c .unwind ⟨[],u,[],saved y ++ b,t⟩ .unwind
      ⟨[],u,[],b,word y ++ t⟩ (y.length + 2) := by
  have h := restoreBits (c := c) false y u [] b t
  have h₁ : Run c .unwind ⟨[],u,[],saved y ++ b,t⟩ (.restore false)
      ⟨[],u,[],saved y ++ b,tag ++ t⟩ 1 := by
    apply tick rfl
    unfold saved
    rw [← dbl_rev]
    cases y.reverse <;> rfl
  refine ((h₁.trans h).trans (tick rfl ?_)).le ?_
  · rfl
  · omega

theorem inspectWord (x y u b t : W) :
    Run c .ins ⟨x,u,[],b,word y ++ t⟩ (.test (cmp x y true))
      ⟨[],u,x.reverse,saved y ++ b,t⟩ (x.length + y.length + 2) := by
  have h := comparison (c := c) x y true u [] (tag.reverse ++ b) t
  rw [List.append_nil, ← List.append_assoc] at h
  refine (Run.trans (tick rfl ?_) h).le ?_
  · cases y <;> rfl
  · omega

theorem insertHere (x y u b t : W) :
    Run c (.test true) ⟨[],u,x.reverse,saved y ++ b,t⟩ .unwind
      ⟨[],u,[],b,word x ++ (word y ++ t)⟩ (x.length + y.length + 3) := by
  have h := restoreBits (c := c) true y u x.reverse b t
  have h₁ : Run c (.test true) ⟨[],u,x.reverse,saved y ++ b,t⟩ (.restore true)
      ⟨[],u,x.reverse,saved y ++ b,tag ++ t⟩ 1 := tick rfl rfl
  have g := emitBits (c := c) false x.reverse u b (tag ++ (word y ++ t))
  rw [List.reverse_reverse, List.length_reverse, ← List.append_assoc (dbl x)] at g
  refine (((h₁.trans h).trans (tick rfl ?_)).trans g).le ?_
  · rfl
  · omega

theorem retryWord (x u b t : W) :
    Run false (.test false) ⟨[],u,x.reverse,b,t⟩ .ins
      ⟨x,u,[],b,t⟩ (x.length + 2) := by
  have h := retryBits (c := false) x.reverse [] u b t
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h
  refine (Run.trans (tick rfl ?_) h).le ?_
  · rfl
  · omega

abbrev rel (x y : W) := value x ≤ value y

def budget (N : ℕ) := 6 * N + 10

theorem insertRun (N : ℕ) (x : W) (ds : List W) (u b : W)
    (size : x.length + (stream ds).length ≤ N)
    (ok : c = true → ∀ y ∈ ds, rel x y) :
    Run c .ins ⟨x,u,[],b,stream ds⟩ .unwind
      ⟨[],u,[],b,stream (ds.orderedInsert rel x)⟩ ((ds.length + 1) * budget N) := by
  induction ds generalizing b with
  | nil =>
    simp only [List.orderedInsert_nil, stream_cons, stream_nil, List.length_nil, zero_add, one_mul]
    refine (Run.trans (tick rfl ?_) (drainEmit false x u b [])).le ?_
    · rfl
    · unfold budget; omega
  | cons y ds ih =>
    simp only [stream_cons, List.length_append, word_len] at size
    rw [List.orderedInsert_cons, List.length_cons, Nat.add_mul, one_mul]
    have h := inspectWord (c := c) x y u b (stream ds)
    by_cases hxy : rel x y
    · rw [if_pos hxy]
      rw [(cmp_true x y).mpr hxy] at h
      refine (h.trans (insertHere x y u b (stream ds))).le ?_
      unfold budget; omega
    · rw [if_neg hxy]
      have hc : c = false := Bool.eq_false_iff.mpr fun he => hxy (ok he y List.mem_cons_self)
      subst c
      rw [Bool.eq_false_iff.mpr (mt (cmp_true x y).mp hxy)] at h
      have g := h.trans (retryWord x u (saved y ++ b) (stream ds))
      have f := ih (saved y ++ b) (by omega) (by simp)
      refine ((g.trans f).trans (unwindWord y u b _)).le ?_
      unfold budget; omega

/- A pending word on stack u is its doubled digits in reverse order
followed by a reversed delimiter. This delimiter originally belonged to
the previous word. The first word (the circumference) has none. -/
def pending (x : W) (u : W) := (dbl x).reverse ++ (tag.reverse ++ u)

def queue : List W → W → W
  | [], u => u
  | x :: ds, u => queue ds (pending x u)

@[simp] theorem pending_len (x u : W) :
    (pending x u).length = 2 * x.length + 2 + u.length := by
  simp [pending, tag]; omega

theorem queue_rev (ds : List W) (u : W) :
    (stream ds).reverse ++ (tag.reverse ++ u) = tag.reverse ++ queue ds u := by
  induction ds generalizing u with
  | nil => rfl
  | cons x ds ih =>
    rw [stream_cons, List.reverse_append, List.append_assoc, queue, ← ih]
    simp only [word, List.reverse_append, List.append_assoc, pending]

def ready (u : W) (ds : List W) : Mem := ⟨[],u,[],[],stream ds⟩

theorem readWord (x u t : W) :
    Run c .read ⟨[],pending x u,[],[],t⟩ .ins ⟨x,u,[],[],t⟩ (x.length + 1) := by
  have h := readBits (c := c) x.reverse [] (tag.reverse ++ u) t
  rw [List.reverse_reverse, List.append_nil, dbl_rev, List.length_reverse] at h
  exact h.trans (tick rfl rfl)

theorem readLast (x t : W) :
    Run c .read ⟨[],(dbl x).reverse,[],[],t⟩ .done
      ⟨[],[],[],[],word x ++ t⟩ (3 * x.length + 3) := by
  have h := readBits (c := c) x.reverse [] [] t
  rw [List.reverse_reverse, List.append_nil, dbl_rev, List.append_nil, List.length_reverse] at h
  refine ((h.trans (tick rfl ?_)).trans (drainEmit true x [] [] t)).le ?_
  · rfl
  · omega

theorem stream_count (ds : List W) : ds.length ≤ (stream ds).length := by
  induction ds with
  | nil => exact le_rfl
  | cons x ds ih =>
    rw [List.length_cons, stream_cons, List.length_append, word_len]; omega

def passCost (N : ℕ) := (N + 2) * budget N

theorem onePass (N : ℕ) (x u : W) (ds : List W)
    (size : u.length + (stream (x :: ds)).length ≤ N)
    (ok : c = true → ∀ y ∈ ds, rel x y) :
    Run c .read (ready (pending x u) ds) .read
      (ready u (ds.orderedInsert rel x)) (passCost N) := by
  rw [stream_cons, List.length_append, word_len] at size
  have h := (readWord (c := c) x u (stream ds)).trans (insertRun N x ds u [] (by omega) ok)
  refine (h.trans (tick rfl ?_)).le ?_
  · rfl
  · have hs := stream_count ds
    have hb := Nat.mul_le_mul_right (budget N) (show ds.length + 1 ≤ N + 1 by omega)
    unfold passCost
    rw [show N + 2 = N + 1 + 1 by rfl, Nat.add_mul (N + 1) 1, one_mul]
    unfold budget at *
    omega

theorem badPass (N : ℕ) (x y u : W) (ds : List W)
    (size : u.length + (stream (x :: y :: ds)).length ≤ N)
    (bad : ¬ rel x y) :
    Run true .read (ready (pending x u) (y :: ds)) .done empty (passCost N) := by
  have h := inspectWord (c := true) x y u [] (stream ds)
  rw [Bool.eq_false_iff.mpr (mt (cmp_true x y).mp bad)] at h
  have g := (readWord x u (stream (y :: ds))).trans h
  refine ((g.trans (tick rfl ?_)).trans (clearing [] u x.reverse (saved y ++ []) (stream ds))).le ?_
  · rfl
  · simp only [stream_cons, List.length_append, word_len] at size
    simp only [List.length_nil, List.length_reverse, List.append_nil, saved_len]
    unfold passCost budget
    rw [Nat.add_mul]; omega

theorem sortLength (ds : List W) :
    (stream (ds.insertionSort rel)).length = (stream ds).length :=
  ((List.perm_insertionSort rel ds).flatMap_right word).length_eq

theorem sortRun (N : ℕ) (ds : List W) (u : W)
    (size : u.length + (stream ds).length ≤ N)
    (ok : c = true → ds.Pairwise rel) :
    Run c .read (ready (queue ds u) []) .read
      (ready u (ds.insertionSort rel)) (ds.length * passCost N) := by
  induction ds generalizing u with
  | nil => rw [List.length_nil, zero_mul]; exact same
  | cons x ds ih =>
    rw [queue, List.insertionSort_cons, List.length_cons, Nat.add_mul, one_mul]
    rw [stream_cons, List.length_append, word_len] at size
    apply Run.trans (ih (pending x u) (by rw [pending_len]; omega)
      (fun hc => (ok hc).of_cons))
    apply onePass
    · rw [stream_cons, List.length_append, word_len, sortLength]; omega
    · intro hc y hy
      exact (List.pairwise_cons.mp (ok hc)).1 y ((List.mem_insertionSort rel).mp hy)

theorem rejectRun (N : ℕ) (ds : List W) (u : W)
    (size : u.length + (stream ds).length ≤ N) (bad : ¬ ds.Pairwise rel) :
    Run true .read (ready (queue ds u) []) .done empty (ds.length * passCost N) := by
  induction ds generalizing u with
  | nil => exact (bad .nil).elim
  | cons x ds ih =>
    rw [queue, List.length_cons, Nat.add_mul, one_mul]
    have hs : (pending x u).length + (stream ds).length ≤ N := by
      rw [stream_cons, List.length_append, word_len] at size
      rw [pending_len]; omega
    by_cases h : ds.Pairwise rel
    · have g := sortRun (c := true) N ds (pending x u) hs (fun _ => h)
      rw [h.insertionSort_eq] at g
      apply g.trans
      cases ds with
      | nil => exact (bad (List.pairwise_singleton _ _)).elim
      | cons y ds =>
        apply badPass N x y u ds size
        intro hxy
        apply bad
        refine List.pairwise_cons.mpr ⟨?_, h⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact Nat.le_trans hxy ((List.pairwise_cons.mp h).1 z hz)
    · exact (ih (pending x u) hs h).le (Nat.le_add_right _ _)

def scanning (i u : W) : Mem := ⟨i,u,[],[],[]⟩

theorem scanWord (x i u : W) (f : Bool) :
    Run c (.scan f) (scanning (word x ++ i) u) (.scan true)
      (scanning i ((word x).reverse ++ u)) (x.length + 1) := by
  induction x generalizing u f with
  | nil => exact tick rfl rfl
  | cons d x ih =>
    have he : word (d :: x) = d :: d :: word x := rfl
    rw [he, List.reverse_cons, List.reverse_cons, List.append_assoc, List.append_assoc]
    refine (Run.trans (tick rfl ?_) (ih (d :: d :: u) false)).le ?_
    · cases d <;> rfl
    · simp [Nat.add_comm]

theorem scanStream (ds : List W) (u : W) :
    Run c (.scan true) (scanning (stream ds) u) .start
      (scanning [] ((stream ds).reverse ++ u)) ((stream ds).length + 1) := by
  induction ds generalizing u with
  | nil => exact tick rfl rfl
  | cons x ds ih =>
    rw [stream_cons, List.reverse_append, List.append_assoc]
    refine ((scanWord x (stream ds) u true).trans (ih _)).le ?_
    rw [List.length_append, word_len]; omega

def Chunked (s : W) : Prop := ∃ ds, s = stream ds

def Seen (u : W) (f : Bool) : Prop :=
  ∃ ds x, u.reverse = stream ds ++ dbl x ∧ (f = true → x = [])

theorem Seen.digit {u : W} {f : Bool} (h : Seen u f) (d : Bool) :
    Seen (d :: d :: u) false := by
  obtain ⟨ds,x,he,_⟩ := h
  refine ⟨ds,x ++ [d], ?_, by simp⟩
  simp [List.reverse_cons, he, dbl]

theorem Seen.mark {u : W} {f : Bool} (h : Seen u f) :
    Seen (false :: true :: u) true := by
  obtain ⟨ds,x,he,_⟩ := h
  refine ⟨ds ++ [x],[], ?_, fun _ => rfl⟩
  simp [List.reverse_cons, he, stream, word, tag]

theorem badScan (i u : W) (f : Bool) (h : Seen u f) (bad : ¬ Chunked (u.reverse ++ i)) :
    Run c (.scan f) (scanning i u) .done empty (2 * i.length + u.length + 2) := by
  induction i using List.twoStepInduction generalizing u f with
  | nil =>
    cases f with
    | false =>
      refine (Run.trans (tick rfl ?_) (clearing [] u [] [] [])).le ?_
      · rfl
      · simp; omega
    | true =>
      obtain ⟨ds,x,he,hx⟩ := h
      exact (bad ⟨ds, by simp [he, hx rfl]⟩).elim
  | singleton d =>
    refine (Run.trans (tick rfl ?_) (clearing [] u [] [] [])).le ?_
    · rfl
    · simp; omega
  | cons_cons d e i ih _ =>
    by_cases he : d = e
    · subst e
      refine (Run.trans (tick rfl ?_) (ih _ _ (h.digit d) ?_)).le ?_
      · cases d <;> rfl
      · simpa [List.reverse_cons] using bad
      · simp only [List.length_cons]; omega
    · cases d <;> cases e
      · contradiction
      · refine (Run.trans (tick rfl ?_) (clearing i u [] [] [])).le ?_
        · rfl
        · simp; omega
      · refine (Run.trans (tick rfl ?_) (ih _ _ h.mark ?_)).le ?_
        · rfl
        · simpa [List.reverse_cons] using bad
        · simp only [List.length_cons]; omega
      · contradiction

def input (s : W) := scanning s []
def output (s : W) : Mem := ⟨[],[],[],[],s⟩

def time (n : ℕ) := 6 * n + 6 + n * passCost n

def Computes (c : Bool) (s t : W) : Prop :=
  Run c (.scan true) (input s) .done (output t) (time s.length)

theorem launch (l : W) (ds : List W) :
    Run c (.scan true) (input (stream (l :: ds))) .read
      (ready (queue ds (dbl l).reverse) []) ((stream (l :: ds)).length + 2) := by
  have h := scanStream (c := c) (l :: ds) []
  rw [List.append_nil, stream_cons, List.reverse_append, word, List.reverse_append, queue_rev] at h
  exact h.trans (tick rfl rfl)

theorem runOrdered (l : W) (ds : List W) (ok : c = true → ds.Pairwise rel) :
    Computes c (stream (l :: ds)) (stream (l :: ds.insertionSort rel)) := by
  let N := (stream (l :: ds)).length
  have size : (dbl l).reverse.length + (stream ds).length ≤ N := by
    unfold N
    rw [List.length_reverse, dbl_len, stream_cons, List.length_append, word_len]; omega
  have h := (launch l ds).trans (sortRun N ds (dbl l).reverse size ok)
  refine (h.trans (readLast l (stream (ds.insertionSort rel)))).le ?_
  have hc := stream_count ds
  rw [List.length_reverse, dbl_len] at size
  have hb := Nat.mul_le_mul_right (passCost N) (show ds.length ≤ N by omega)
  change N + 2 + ds.length * passCost N + (3 * l.length + 3) ≤ 6 * N + 6 + N * passCost N
  omega

theorem runRejected (l : W) (ds : List W) (bad : ¬ ds.Pairwise rel) :
    Computes true (stream (l :: ds)) [] := by
  let N := (stream (l :: ds)).length
  have size : (dbl l).reverse.length + (stream ds).length ≤ N := by
    unfold N
    rw [List.length_reverse, dbl_len, stream_cons, List.length_append, word_len]; omega
  have h := (launch l ds).trans (rejectRun N ds (dbl l).reverse size bad)
  refine h.le ?_
  have hc := stream_count ds
  have hb := Nat.mul_le_mul_right (passCost N) (show ds.length ≤ N by omega)
  change N + 2 + ds.length * passCost N ≤ 6 * N + 6 + N * passCost N
  omega

theorem runInvalid (s : W) (bad : ¬ ∃ l ds, s = stream (l :: ds)) :
    Computes c s [] := by
  by_cases h : Chunked s
  · obtain ⟨ds,rfl⟩ := h
    cases ds with
    | nil =>
      have h₀ : Run c (.scan true) (input []) .start empty 1 := tick rfl rfl
      exact (h₀.trans (tick rfl rfl)).le (by change 2 ≤ time 0; unfold time; omega)
    | cons l ds => exact (bad ⟨l,ds,rfl⟩).elim
  · have hs : Seen [] true := ⟨[],[],rfl,fun _ => rfl⟩
    exact (badScan s [] true hs h).le (by unfold time; simp only [List.length_nil]; omega)

open Polynomial

noncomputable def timer : Polynomial ℕ :=
  C 6 * X + C 6 + X * ((X + C 2) * (C 6 * X + C 10))

theorem timer_eq (n : ℕ) : timer.eval n = time n := by
  simp only [timer, eval_add, eval_mul, eval_C, eval_X, time, passCost, budget]

theorem init_eq (s : W) :
    initList (machine c) s = pack (.scan true) (input s) := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

theorem halt_eq (t : W) :
    haltList (machine c) t = pack .done (output t) := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

theorem polynomial (f : W → W) (hf : ∀ s, Computes c s (f s)) :
    Nonempty (TM2ComputableInPolyTime (id : W → W) (id : W → W) f) := by
  refine ⟨{ tm := machine c
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := timer
            outputsFun := ?_ }⟩
  intro s
  change EvalsToInTime (machine c).step (initList (machine c) (s.map id))
    (some (haltList (machine c) ((f s).map id))) (timer.eval s.length)
  erw [List.map_id, List.map_id, init_eq, halt_eq, timer_eq]
  exact Classical.choice (hf s)

/- Raw words are kept verbatim, even if their digits are noncanonical.
Unique parsing and permutation of complete words suffice to prevent
a malformed instance from being turned into a yes-instance. -/
theorem word_cancel (x y s t : W) (h : word x ++ s = word y ++ t) :
    x = y ∧ s = t := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simpa [word, tag] using h
    | cons d y => cases d <;> simp [word, tag] at h
  | cons d x ih =>
    cases y with
    | nil => cases d <;> simp [word, tag] at h
    | cons e y =>
      change d :: d :: (word x ++ s) = e :: e :: (word y ++ t) at h
      obtain ⟨rfl, h⟩ := List.cons.inj h
      obtain ⟨rfl, rfl⟩ := ih y (List.cons.inj h).2
      exact ⟨rfl,rfl⟩

theorem stream_injective : Function.Injective stream := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys =>
      have e := congrArg List.length h
      simp [stream_cons] at e
      omega
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have e := congrArg List.length h
      simp [stream_cons] at e
    | cons y ys =>
      obtain ⟨rfl, he⟩ := word_cancel x y (stream xs) (stream ys) h
      rw [ih he]

theorem instance_stream (L : ℕ) (D : List ℕ) :
    encInstance L D = stream (L.bits :: D.map Nat.bits) := by
  rw [stream_cons]
  unfold stream
  rw [List.flatMap_map]
  rfl

theorem parse_instance {l : W} {ds : List W} {L : ℕ} {D : List ℕ}
    (h : stream (l :: ds) = encInstance L D) :
    l = L.bits ∧ ds = D.map Nat.bits := by
  rw [instance_stream] at h
  exact List.cons.inj (stream_injective h)

theorem ordered_bits (D : List ℕ) :
    (D.map Nat.bits).Pairwise rel ↔ D.Pairwise (· ≤ ·) := by
  simp only [List.pairwise_map, rel, value_bits]

theorem belt_perm {l : W} {ds es : List W} (hp : ds.Perm es)
    (h : Beltway (stream (l :: ds))) : Beltway (stream (l :: es)) := by
  obtain ⟨L,D,n,hs,hn,hlen,hb,hL,a,ha,harc⟩ := h
  obtain ⟨rfl, rfl⟩ := parse_instance hs
  have ex : Relation.Comp (fun x y => x = List.map Nat.bits y) List.Perm es D := by
    rw [List.eq_map_comp_perm]
    exact hp.symm
  obtain ⟨E,rfl,he⟩ := ex
  refine ⟨L,E,n,(instance_stream L E).symm,hn,he.length_eq.trans hlen,
    fun d hd => hb d (he.mem_iff.mp hd),hL,a,ha,?_⟩
  rw [Multiset.coe_eq_coe.mpr he]
  exact harc

def Core : List Bool → Prop := fun s =>
    ∃ (L : ℕ) (D : List ℕ) (n : ℕ) (hn : 2 ≤ n), s = encInstance L D ∧ 0 < L ∧
      D.length = n * (n - 1) ∧ D.Pairwise (· ≤ ·) ∧
      (∀ d ∈ D, 0 < d ∧ d < L) ∧
      ((D : Multiset ℕ).map fun d => L - d) = (D : Multiset ℕ) ∧
      2 * D.sum = n * (n - 1) * L ∧
      ∃ b : Fin n → ℕ, b ⟨0, by omega⟩ = 0 ∧ (∀ i, b i < L) ∧ Function.Injective b ∧
        ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).val.map
          fun p => (b p.1 + L - b p.2) % L) = (D : Multiset ℕ)

theorem core_stream (l : W) (ds : List W) :
    Core (stream (l :: ds)) ↔ Beltway (stream (l :: ds)) ∧ ds.Pairwise rel := by
  constructor
  · rintro ⟨L,D,n,hn,hs,hL,hlen,hsort,hb,hrest⟩
    refine ⟨⟨L,D,n,hs,hn,hlen,hb,(beltway_iff_integer L D n hn hlen hb).mpr
      ⟨hL, List.pairwise_iff_get.mpr (fun _ _ _ => trivial),hrest⟩⟩, ?_⟩
    rw [(parse_instance hs).2, ordered_bits]
    exact hsort
  · rintro ⟨⟨L,D,n,hs,hn,hlen,hb,hreal⟩,hsort⟩
    obtain ⟨hL,_,hrest⟩ := (beltway_iff_integer L D n hn hlen hb).mp hreal
    rw [(parse_instance hs).2, ordered_bits] at hsort
    exact ⟨L,D,n,hn,hs,hL,hlen,hsort,hb,hrest⟩

theorem ordered_sort (ds : List W) : (ds.insertionSort rel).Pairwise rel := by
  let _ : Std.Total rel := ⟨fun _ _ => Nat.le_total _ _⟩
  let _ : IsTrans W rel := ⟨fun _ _ _ => Nat.le_trans⟩
  exact List.pairwise_insertionSort rel ds

theorem invalid_no {s : W} (bad : ¬ ∃ l ds, s = stream (l :: ds)) :
    ¬ Beltway s ∧ ¬ Core s := by
  constructor
  · rintro ⟨L,D,n,h,_⟩
    exact bad ⟨_,_,h.trans (instance_stream L D)⟩
  · rintro ⟨L,D,n,hn,h,_⟩
    exact bad ⟨_,_,h.trans (instance_stream L D)⟩

theorem nil_no : ¬ Beltway [] ∧ ¬ Core [] := by
  apply invalid_no
  rintro ⟨l,ds,h⟩
  have e := congrArg List.length h
  simp at e
  omega

theorem realize (c : Bool) (A B : W → Prop)
    (h : ∀ s, ∃ t, Computes c s t ∧ (A s ↔ B t)) : PolyReduces A B := by
  choose f hf he using h
  exact ⟨f, polynomial f hf, he⟩

theorem forward : PolyReduces Beltway Core := by
  apply realize false
  intro s
  by_cases h : ∃ l ds, s = stream (l :: ds)
  · obtain ⟨l,ds,rfl⟩ := h
    refine ⟨_,runOrdered l ds (by simp),?_⟩
    rw [core_stream]
    have hp := List.perm_insertionSort rel ds
    exact ⟨fun h => ⟨belt_perm hp.symm h, ordered_sort ds⟩,fun h => belt_perm hp h.1⟩
  · exact ⟨[],runInvalid s h,iff_of_false (invalid_no h).1 nil_no.2⟩

theorem backward : PolyReduces Core Beltway := by
  apply realize true
  intro s
  by_cases h : ∃ l ds, s = stream (l :: ds)
  · obtain ⟨l,ds,rfl⟩ := h
    by_cases hs : ds.Pairwise rel
    · have g := runOrdered (c := true) l ds (fun _ => hs)
      rw [hs.insertionSort_eq] at g
      exact ⟨_,g,(core_stream l ds).trans (and_iff_left hs)⟩
    · refine ⟨[],runRejected l ds hs,iff_of_false ?_ nil_no.1⟩
      exact fun h => hs ((core_stream l ds).mp h).2
  · exact ⟨[],runInvalid s h,iff_of_false (invalid_no h).2 nil_no.1⟩

theorem reductions : H3 := by
  exact ⟨forward,backward⟩

end BeltSort

theorem OMA.solution : OMA.R_beltway_ring_distances_polynomial_time_R1.H3 := by
  exact BeltSort.reductions
