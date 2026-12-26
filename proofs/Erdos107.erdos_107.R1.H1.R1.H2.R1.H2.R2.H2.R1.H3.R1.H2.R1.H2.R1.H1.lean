import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Original resolution checker by @fastnormal1 at commit 9c0a4944613ddb05f9aa7cc1d7447250c1557686.
-- Adapted from @dzako’s sibling proof, with chain conversions credited to @bajisci.
-- Donor: https://github.com/lefttosolve2/open-math-agents/blob/4fb47657c80183c6dc35002957a1de35021af222/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H4.lean
-- Donor Git blob: 539458aadc31a02808c542f21f48b3288bc5ea4c.
-- New H1 certificate. 4373 used clauses including premises, 31251 tokens.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bbb6516520f25cab040f7d79443838f3ec29202c/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.lean (via LTS Wiki)

/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (5,3) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise pins`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def premise (pins : List Clause) (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat (pins : List Clause) {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise pins code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Two-bit tags encode
end-of-clause and new-premise tokens. References use twelve or fourteen payload bits.
The original soundness proof is independent of the token decoder. -/

def rdv (_ s _ _ : Nat) : Nat × Nat :=
  let tag := Nat.land s 3
  cond (Nat.beq tag 0) (0, Nat.shiftRight s 2)
    (cond (Nat.beq tag 1) (1, Nat.shiftRight s 2)
      (cond (Nat.beq tag 2)
        (Nat.add (Nat.land (Nat.shiftRight s 2) 4095) 2, Nat.shiftRight s 14)
        (Nat.add (Nat.land (Nat.shiftRight s 2) 16383) 4098, Nat.shiftRight s 16)))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 1

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner (pins : List Clause) : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner pins f t s'
            | some c => inner pins f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise pins (Nat.land s' 268435455))
              inner pins f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner pins f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (pins : List Clause) (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner pins F t (blk j)
       cond (Nat.beq t'.n 0) (outer pins blk NB F f (j + 1) t') (outer pins blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok (pins : List Clause) {g : Table} (hprem : ∀ code, Sat (value g) (premise pins code)) :
    ∀ f t s, St.ok g t → St.ok g (inner pins f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok (pins : List Clause) {g : Table} (hprem : ∀ code, Sat (value g) (premise pins code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer pins blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok pins hprem F t (blk j) ht
      cases Nat.beq (inner pins F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute (pins : List Clause) {g : Table} (hprem : ∀ code, Sat (value g) (premise pins code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer pins blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok pins hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer pins blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8


namespace CC8

def Witness (h : Table) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

theorem from_certificate (pins : List Clause) (blk : Nat → Nat) (NB F G : Nat)
    (hok : empty (outer pins blk NB F G 0 start).last = true)
    (h : Table) (hp : Packet h) (hs : ∀ r ∈ pins, Sat (value h) r) : Witness h := by
  refine Classical.byContradiction fun hc => ?_
  refine refute pins (g := h) ?_ blk NB F G hok
  apply premise_sat pins hp hs
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

theorem single_sat (h : Table) (a b c : P) (color : Bool) (hc : h a b c = color) :
    Sat (value h) [(turn a b c, color)] := by
  refine ⟨(turn a b c, color), by simp, ?_⟩
  exact (value_turn h a b c).trans hc

def pins : List Clause :=
  [[(turn 6 7 8, true)],
   [(turn 7 8 9, false)],
   [(turn 6 7 9, true)],
   [(turn 6 8 9, true)],
   [(turn 3 4 5, true)],
   [(turn 4 5 7, true)],
   [(turn 3 4 6, true)]]

def block0 : Nat := 0x10356176ae61d425034e174aa61d425033af98540940ccba615025032ad98540940c8b2615025031ab98540940c4aa61502503a6fed430940e7bb710c250396edb430940e3b72d0c250386eda430940dfbfa50c250376ed9430940dbba610c2502ca985420940c5bf90c82502ba985410940cdae50c425032e9843109414ca61c842502eef43210940b9b90c842502ded43210940b5b10c842502ceb43210940b1a90c842502be9432109411983fa61a1045e0fd9868411583b661a1044e0ec98684111837261a1043e0eb9868410d836e61a1042e0cb9868410983aa61a1041e0da98684105832a61a1040e0ba986840dc83b65da1036a0dc976840d8836e5da1035a0cb976840d4836a5da1034a0ca976840d082ea5da1048e0ed8768412183b21da1047e0dc8768411d83ee1da1046e0eb87684119836e1da1045e0cb8768411583ea1da1044e0ea87684111836a1da1043e0ca8768410d82ea1da1036e0f9863840d983a618e1035e0d9863840d5832618e1034e0b9863840d182a618e103fe0a8763840ed8371d0e103ae0db743840e9832dd0e1039e0da743840e58329d0e1038e0ba743840e18365d0e1037e0c9743840dd82e5d0e1036e0a9743840d983a1d0e1035e0d8743840d58321d0e1034e0b8743840d182a1d0e1000a0af826190e1000001bd0dc821d90e1035e0dc543840d5836d50e1034e0cb543840d1836950e1033e0ca543840cd82e950e1032e0d9543840c9832550e1031e0b9543840c582a550e1030e0d8543840c1832150e102fe0b8543840bd82a150e102ee0b8835d50e102e60b6831d50e102de0b482dd50e102d60b2829d50e1000e00a8002802e00160048025d945000e07980028226000a069800181aa000206b80aa829e087543840a882d950e1029a0a654384077836618a101d60c98628407382e618a101c60a98628409f82a1d8a101b60986328409882560754328406983261861019e0b98618406582a61861018e09863184091821d8c61023208981d50c6101760986218405b82618c21021a08381d50c21015e09861084078803661c501da00c98734074803261c501ca00b98754070802e61cd01ba00b9871406c802a61d501aa00a98734068802a61c5010e00d986440418036618900fe00c9864403d8032618900ee00c98604039802e619100de00b98624035802e618100ce00a98644031802a618900be00a9860400880325d81001a00b97604004802a5d91000a00a97624000002f402a5d81014a00d8760405080321d81013a00b8762404c802e1d81012a00a87624048802a1d8100e60098755403780261d4d010a0087654403380261d1d00c60098745402f80261d0d00d200875404032801d950d00a60098737402780261cd5000a00986364000003f402618d100b60087634402b8021d8c9005e00875304015801d94cd0056008743440138021d0c1007a00c5432401c803150c1006a00b54304018802950c9005a00954324014802550c1004a00854324010802150c1003a00b801d50d10032009801d50c90000007d0098727400a8021d889000a00754264000005f401d50890000013d00543264000000f4021d849
def block1 : Nat := 0x1a9c986a42aeaeb25da90b46a9b986a4251a1fb71690912a7ed85a424da1f72d69090ab6dca5a423ab1f6a56908eab7dc85a423aa9f7216908d2c7db85a4241a1f2e96908d2a7cb95a42e8aeb550e90b9ab8d543a42e4aa3550e90b8ac7d543a42e0adf550e90b7ac6d543a42dcadb550e90b6aa6d543a42d8a1b550e90b5abac543a42d4ae3150e90b4aa8c543a42d0a63150e90b3ab7c543a42cca9f150e90b2a87c543a42c8adb150e90b1aa6c543a42c4a5b150e90b0a86c543a42c0aa2d50e90afa98b543a42bca9ed50e90aea87b543a42b8a9ad50e90ada96b543a42b4a1ad50e90aca98a543a42b0a5e950e90aba87a543a42aca5a950e90aaa86a543a42a89da950e90a9a29ca1e550e90a6a879542a429f98dd50a9084e43b921a421190ea48690a66637541a4297989d50690a56327541a41e68c9950690a46637540a428f8c9d50290a36617540a428b8c5d50290a26217540a41da8c9950290762316540a41d688595029072afedc75941cabfb6dd650722edcb75941c8bfb69d65071aedca75941c4bb6e9d65070adcba75941c9bfb65d65071eedc975941c5bb6e5d65070edcb975941c1bb6a5d6506fedca975941bdb6ea5d6506eecba975941bbbfb61d6506e6edc875941b7bf6e1d6506d6edb875941b3bf2e1d6506c6ecb875941afb72e1d6506b6eda875941abb72a1d6506a6eba875941a7b6ea1d650696cba875941a38912fe9875941a1890afd98759419f8902ed98759419d88fafc98759419b88f2ec98759419988eadc98759419788e2fb98759419588daeb98759419388d2db98759419188cacb98759418f88c2fa98759418d88baea98759418b88b2da98759418988aaca98759418788a2ba98759417db72e996505f2edc9659417ab72e5965053edba7649414db2e9d92505eeed875294179b6e1d4a505decb875294175aea1d4a505ce214b261d4a505c6212ae61d4a50842f987429420eba61d0a50832d987429420ab261d0a50822b9874294206aa61d0a50582f985429415eba6150a50572d985429415ab26150a50562b9854294156aa6150a507e2f98732941f6ba61cca507d2d98732941f2b261cca507c2b98732941eeaa61cca50522e9853294146b6614ca50512c9853294142ae614ca50502a9853294141b2e1d46504fe1e0b661d46504f61deb261d46504ee1dcae61d46504e61daaa61d4650762e98741941d6b661d0650752c98741941d2ae61d0650742a987419412abe61506504a2e9854194126b66150650492c9854194122ae6150650482a98541941c2ba61cc650702d98731941beb261cc6506f2b98731941baaa61cc650452e9852194112b26148650442a98521941b2a61d08650432985421941aea61cc86504229853219411bbf90c8650466fd432194117bb50c8650456fc432194113bb10c8650446dc43219410fbed0c8650436eb43219410bb6d0c8650426cb432194107be90c8650416ea432194103b690c8650406ca4321940ffae90c86503f6f94321940fbba50c86503e6d94321940f7b250c86503d6b94321940f3aa50c86503c6984321940ddb721d425036ecb8750940d9aea1d425035e178b261d425
def block2 : Nat := 0x13758d0633f891623f88f63f78c8e3218c4e30f80063908e3238ab72a54a501a8072011803880e603b80f203d80160028d26ba8c95b43b72ea1021808a335808e024200f83b6a1a1feda929403e83fb6ea1ba8d95b4d06099802a0dca8687b72a4a5089222680720fdb868407203bbb6e54a500fdb954dfafd95429400201b807201d807e0808d8a008e21d8d7e233807a3e58c4e01f83fb72a1ca8d95b4cd6093a1d2a4ad0cba868772ea4a502d8c4210c631084002022801a0dce3718dbe0038d6a0dc8892edc9529772e54a52f680a6fed95294212885200a802e02abfb6e56500f8019801e3548c8231e887a21c8f1a2f28bba01a804601c8076b6c943a407600dcb6243b72da10fedb687fb72165fedc9294c4a874c92b4078882202083b6e1a100db862403b6e5500f800efedcb997fb6e4a50edc86840060628d1200161ff8d06006a1d2e4ad003bb72e4a50037250d01080460fedc6843fb61a1c6d873a47e2021cc4210b73108487621b85d62d98b56dc954197b65506500954137fa550a50098c0e301b2e3656ddb8e95b4372dda10edb7686df250e9b7d943a7b725065fed941943fb72e1016687b943a4372e1a1dcb9419435f9002987fe5b4350b2dfb56d0d42ca7ed5b4357b25fb56d0d56b97ed5b4355b21fb56d0d4eb87ed5b4351aa1fb56d0d3e3f0a61fb56d0d0ada7ec5b4349b65fb16d0d26d87ec5b4347b61fad6d0d16c87eb5b43438f92987eb5b4334b6dfa96d0cfed87ea5b4330b6dfa56d0cc2da7e95b4339b61fa56d0cb2ba7dc5b4335ae1f716d0ccea87dc5b43318f4a987dc5b4324b29f6d6d0cb6c87db5b432baa1f6d6d0ca63caa61f6d6d0c6acb7da5b4325b21f696d0c8eb87da5b43218f0a987da5b4312b2df656d0c4aca7d95b4310ae9f656d0c66c87d95b4317ae1f656d0c56a87d95b4313aa1f2d6d0c463b2a61f2d6d0c3eb87ca5b430d8eba987ca5b4300ae9f256d0c26b87c95b4307aa1f256d0c163a6a61ee96d0c0ea87b95b43a2a61fad2d0e82987e94b439ea61f952d0e72987dc4b439aa61f6d2d0e62987da4b4396a61f652d0e52987d54b42bfae1b552d0afeb76d54b438ea61f2d2d0e32987ca4b438aa61f152d0ad6b86c54b42b3aa1b152d0aceb76c54b42b1a9db152d0e02987ba4b437ea61ee52d0df2987b54b42a7aa1ad52d0a9ea76b54b4376a61ea52d0dd2987a54b4372a61fd0ed0dc2987e43b436ea61f50ed0db2987c43b436aa61ed0ed0da2987a43b4366a61f90ad0d92987d42b4362a61f14ad0d82987c42b435ea61ed4ad0a26864b52b435aa61ed0ad0a16864a52b4356a61e90ad0d52874952b4352a1d250ad0d42873942b42aaa14e50ad0b26c43d21b42c7ad0f486d0b16a43d21b42c3a50f486d0ad6432c91b42bfad0f086d0af6a43c21b42bba50f086d0ab6432b91b4267a192d46d0ad6a43b21b42b3a50ec86d0a4e875a91b42a390caa46d0976864a51b42aba50e886d0cb2874951b432aa1ca546d0ca2873941b4326a1ca506d0a02852941b427ea152486d0c82873921b427aa14e486d0a7e943a20b431aa1d2542d09d2854920b429390c6482d09c2854910b428390ca442d0c4298edb7a430ea6372de90c3298dca7a430aa636e9e90c2298cba7a42e3b6fa61a90b86cbd986a42dfb2b661a90b76bad986a42dbb27661a90b66bac986a42d7ae7261a90b56
def block3 : Nat := 0x10088a722988a6a13c83b72e610e080372e510fecb984ed6004bb7f2e69fedca594ebe115812a03980eab74c52b40d62468fe2013829626e8afa03e83b6ea6103e8a76003a28e830e03a833a03983ea036812641780e1812a04d8032005909200484c6052bfb72d65015817200f862a2b883b72a61295815605682ae00fb2ebb56dfedba5941420bd814611fa3aa8ea2010807a011830604d84424158016029801a04f81820e8843a8026151d00b9845403a00b9541412612891ea3a68e92edcfb9b42f211f842e058bf6d50a5059bb3f6e690e1816603fb6e6127f82d20bf83b60068a6e12383fb7261043bb72e96500681361cb82a610e117a898a2a6836ea1a10feda984116282836a10e111ba39a832610e1984b52b40eeedb5219500a0fdbfad5065050b73fae690a5a46c8e6239682e58c2102d89de11d845ecb8732952c20b98438408240a90224048036e55501282620a284020eeb6e1d0a53ef8fae0028a26012805600edc9443b725a1389881e003807e03280860cd808a118238c8e2afedc959403b255507689e2017801638689f2984d52b40ba00eda5543220c6807603e808600f887221a83aea1a10eda9687aebf66d28d8e4e093200ed9554f4efed5419409e00da5434036d48da84d52b4fc221380b606d80bafeda9594e5a02b200b8f763d7800637d89d6984c52b404a0028f8e003725552448046edc52194f2e00ca5434032948db84c52b482a025836e10e138f894eedca95941960678982a84c52b42ea10e10a6e1518dc607580938032550d36f899e2658a663c98016edbfc9b42020ccbf71506500dc5437aff726902083fae1a10aa8098bb7150650ca831a438817a086b6ffb2690b1bfb15065025e0ecb86843f2e1a100cb98048c202690da3b6923a3e3832e10e10128f6a3d88032e555065bb72e565cb9da5b72e7b56ddcb5219772d506513b8eee3b7800a063bfb5486506cae1354ad014e240832a10e1a84b52b400eeda5429402e950dcbfedaa46960f0e1e6802e948d04fa5d294addcba9594dae01ce081801a0638196005bb6550a50468036550d348bb2ff66dfed542949ca0fec8684e9608780c4830a05a8e9205e818632ffb66923a81aa41681920038e8a3a083020a083f721a1fe95419772ffa6d09c205b908a350817203d80fa374aa1ee52d03e80fe0408262898241a8d1a344905234090d60008e7a36a8da226e899212089a2266908234e8d3234a8cf233890e6020807a066818e0648efe152804a00980b600881aa370802a00b8e2200c82d200d8e3a00e832202c803e010804636283d38086259896e051814a071814e20b8e4e0038f02034847e399821d04212568025d04d05b811606b8ed2002803655150536020807a00be034846a04f8e5a05182d201d4842125a89624128cfa33c903233890b601e80663968d8a360899a25c8462260897a4188d1a3448d0a3348cc2431806205b817205e802afed92197b6fe62d0238182366add364adedaf98b4df20eda768429ea74d92b4e020a7410842e601dbfb72465edcf98b61d3246d3508006815a05cbb72486500ca9236dd324ad0278dc235c8202dcae98b406a0dca7684282a74c92b4dd60026dcbe98b408209b8dc6a74b92b432e9da1cbad98b4086356807e36e150a53a18e7600a83988e523928022023809601a83b28ebe00b875548e604fb72e4865873b92b6152e4ad39b8e5e00f806a00280060eaa12b8e6a3988e5a03984b601998e1486900985234032
def block4 : Nat := 0x1edcf95b550b246d4b88edaf95b7fb6a4654bb813205f2016931a4c4930a00884fa00dcba24012480800644c874a1f6814e06f8832ba9dc5b5166033edc9ea5b41b2008aa1f152d2dc882213b91520d38ba8dc5b41a61f0aea3152d44589f6061815e047811a36e3a96ddb8ec5b7b6e5465ea54219407204289222d688021ea843a44e9102edba959436e9da1ba7c54b4372e8e10fdcba868ee10a9dc9fe5b76e3952dfe5421944c3932215b80f202e80be02780325d5502f80c215d911e517913e126858a12791a6a87c94b449edcae95b7b72a4654a180c20562cb8da5b41b6028809a32a92a64a792961f090ba06690fa03283820048072fd5421972e3b56dec9fd5b43fb2ea1072ecb8d54b496a63b842a432d8c2100aa087420854a600485621b08032e155b87c54b40aa029811eec54219526a1db860642784d6db9ec5b430582f20bd802200084b2800a436909a03e876203f811afb54219524a189bb67ed6d41a831f908600092520bf849600984be00a8014be55086519784b6fedb9197b6fe56d00d920a12aa00290ba41e80da1a6874203780e201d80fa042924648d876219a9092418b2a76d6ddc9eb5b4446033a3099396133803b6155ed542196e1f552dcb9d54b448e006833e443800648882c610c890e01083298c21001ee954219442a109bb72e465dcbe95b550ae46d4768001920e48182aeda542194a761c9841e41782e6125649ab6550865a954219402a595500a9755539a420840a066bb6ea465cbad95b550aa46d47284cc90ca41a83f2ca8d54b42c663a842a51de842951b404e0dfa45c91624568002006212d890618585fecb5421972550865ca5421951c646f91a64658a320048bea2f881020dcb96849fe01b93563038372ea612e4816200081521088ac215490ea00380120ae6edba519510a02484cb8fde05f8a1600a83ee1058546016801a06c8bee0028ab6fedc51950da742c51b40dc8b7a005802ea1990edca6842e98c2126582acbfb69465435806e0fe23f68b02dca951950fe01e8117800e3fab25d086543d90ee2b383622bb8fd62f18372a5a12a8bb72946543180560abaedc951950d601884748b1a07d81fa0168fe23e8802e5d552e185beb9542196e95086545489ce00d83762cb80220048b6616180372d4d00dcb55403adc54219413a25682a58c214b98b9e0298a5e003908600e84ae92b23da801a04e83c6140b6d5086526183b6e5a1294bfb6d46541d802a00d22b483a60f4848aeb542195102078801a974b52b40ce0cf90aa2ce8a9a4a68f820c963084b7e265832ea5a10a5edcba519507a742a51b428cbb72d4654159d0ad46d0b362998f3e068907e49f9d0a546d07bb72e546544080742108419084210842108422e00492ea003922e4238fbe3ed8f6e2ef8bce2e986962ed8bae4a58f4e3d18f3e3c18efe3bd92fa0018f160a582fa08083a20a391121d7825e08d82ca3f58242091824a41385360b18256098884e854c92b400dcb95431e43982ee07d8282136910640a8752094822a08b82320ec8455828e008849a892a1988b0a2c08afa2bc8be22ec93b241c906a005881aecb54197f2d506500cb543401efec5429441a0008012053847a122e3b78366006805e84f2000804200f90be005e01e8086105848e0d7922612b60238efa2b88ada2b4851a2f08b924e49062414904a
def block5 : Nat := 0x100d853d819508210098002143a00393b24ea93a24e69392576901a3b88eda5708f3a3ae8eb223a8e9a23288ba216883a1f0801217380060e583320b1833e09889b25cc821600f82d60f48e6a002804aba6c54b402a0b5842636582e24ef82e600520b383ca39884c20ba863844c628585be98dd4429637420a4d424008ffa3fc8fea1658b1a58692ca4b096024ac92aa4a6928a16d949e52580023f880061d8850614283820da8503933e4cd8a163cb861649d860e0fda13e855996e601280ea03b80f203997365cb80254c9500080f2426948e521947602b81025ce80d9836a0db858216883820df93fe3cf96064af92b64ab966a00d82ca836e98e1ba7c43b4029d8c113fa0cd832a0fb83ba2c88e12258832a18e100a7632402a190d253832e98e1ba6d54b43b6ea2135282fa4dc83260de6138832e18e126c80cb83320cd854a15a834a588834655993c64bd92ee4a98ede3bb8ee63bd923e48d922e493bb654ca5fe9532945be0cd86d25108a8e163856617e930615c857615e937e15f886617d8582161858a4b385428010c84541780a641396f6510943a50a8062555954e4ed92e64b792960fd81a6094804200c98c9d46d01182d8c8213138372e9a1000800080de50093fa03288d6301922e19783fe06e6053940e4ff8c8a00b873442e0c8210008000921e20d88c608e82aa063891e044925617880ee003b7255005842a03a8de628da0ca546d0a795ee550854ab6d983a527e0458642044810e145200975134f5e3d5920647d800602dbfb654654f381ae812209b93d2069604dbb72e16504b81d60738298c82100693d64f38c5231288f2a6b873a42c64898a0e12b852615783b2e9a104b819a2daae9f552d19683b6e9a1fedb85940118318c8210018002078869e04e87fe04f814207b81ea09881464ec88b61d391e6187814a153a2fe8dda07982f61f691d20d5e00084ff8012000933a04b81d654e95322fc803a37281de09187d24e7825e00064e480022fb825e051876e05291b6042e04f84fc823a067802e1e3955654b83b2dda104d8000931e04681c22f7824e097875e1b994f618b800193964e3938600091ca1fa889208c81c6092825a22c87ba47891b20548156167836d842e54586221068b2e10d815e13de4fc8226062801a088879a546920217c816a05f92721fa8063210841cc84210a32108427600542114fa6591939a4e49382003800213c603c950253e8bba00b965547c6068822608d810e082820e1e587364dc93624d694d6463917e08f81320448bd615e802ea58904a8dba46e852794964bf922e489921e47791d60cf8f8e02f804e00d936a4d69352008882e461835614d8a6607398e9d0a9022801a002815afa542194746ed9fa5b516a0bce2f188760eba76851aa466aea7b56d0dc811e149aa1f552d149648d91ce003807bbf1508651b9bb67f16d4528141ae3b716907787fa00e8a3206681562cc815a06581aa13824e5816604b8132037807604d813a46594d646b800a141874648784fa13f848a
def block6 : Nat := 0x113d845253890e22ec802a00881898922014800629589265fb811387061938e8a194812e1b594da4368baa017805a31b6d4e9247bad4c865273824b892600e86020edc7684016010b6e95065fba5419400200c8016006801e17185fe1a092f642f87662ed94be261802600880ce0a32009947a552bb7eea692ad90b60edca8854b210885ac96c6119846a3699806539bb6bee6d20c8016007bf6d506500db5434036d515caedb9a45da19792d21d080aa2e48962a6c873a42828a02514952a24688f221488d212980ea16a6175bb6d5065280944a23a80365d55006890a037800e00a95437ae95065dceba9a507a5f2947a001881603380de29e85f2051950a17b800a167a5a3842e10c97ce52bb72bae6d20380c60358a7217a813e54085e6da8eb5b45a088ae209809ec6d973a72a36d6d026ae5cc86553d841a087320854922d4a1ea50e94dbb2a76d2d17865a5943650b868a1a38512009960257e8e7e1a8869a1a786a61ab800220f861221983d206fe2238feac6d983a60e550a90a832084320c82138080321cd1001bb6950651ab86b2352886a542a4afa1fc94321ae8222b2e5506522f80422118002001a00dcba3400a20c89aa0e7801e17788a2171b2ebb66dcbeda9a541a4008edbfa9b7fb6ea653f9940e0032ea513ff974e1f18a0e52580122058382b87d94b45be49e8882ca8ed5b40e24ed8032e9893e283fb29a11a38202834e21c884a2e6882a1ea83fe010805249680372d0dedbf94b41a48f7e20f96ee267882600db864402227a800a207b72faa6d3ef97264f7879eedcba99457495e6c6d953a6a54c865005837e0e088fe5c79406204878e216b72ea4654908b9acbad94b61ee90e9144e51187761dc834e20e8b660048082da8e95b466ee953219466e60983f729a1a6c943a400dba6040372989021a9b2d0e9483b72fa52d12d66039562556954a02781c6002967659b94d650193fe4ed85160b1816201a8152000816a04981ba35d812e04a8074811e06f8081881209e8007817e0d7881a25e89620aeb2550825ca54209405654b95265438d9a00080008f4e28983660208d6600f85a8935213c8d8a00294de0ab94c2191807e053810a3568d1a043876e1dc8efa13280061dd851211c83764e283a6974c51b4f6652593763a5839a823a0d9948a4ea805e03c20a988ae0aa877e0ec2000855c804658d802e61553ca8962b9542096e95082554194f653b802a524948a189800e06f8d12002805e006812e35a8d0200084f2119932224a81de836222d802e34f83ba0ef846e00780372e8551c83ce3988f4a4d280c883aa34f891e0088122801652f94b634e803b6d550c6bb5508250118258c821044812e3538c9632183fb69a11dd83ca120a5d2d46d0ec94563cb8e3e4c98002800e228882a58e8772012e27d89d64c9b2d50825db542097ad5082523c828a4ba86d60a3859392fe4bd855a12782f2387963650d801e03c810e006946651585ea17b87b2003873a09c87425e194ca530889ea6b943a4702da5420940fa5288d2e3a386d6167839a4d3a5d2946d012652c8916d95420942ae23083fb6e210116041808f98e1d0a9158601f811e0e697665d78032
def block7 : Nat := 0x128a826a5b494aa17a85ee30c998a59a89ce14db72ba52d381adb290e906ea47795ee00e855e2a485320ff8886013900e00a8416104800e5f697d241586ce0f38e160f4892e078adb260e9001802ea1cd00f81ee22b87e600396261f8920e14c800a014867196ba00983fe256852e10087de0a7229d88b201095d61f691ae14a804a0fe80225ad8c16002961e4818ce6ecfda9a7f6950650032ea4d481bb2bf66d65483b2a1a1003fb71100197aa40981aa009b72ea16522081c257e81be478874e0a4a00485ed802ea14d4dda152a46d00cba8455e608681448a46139883a28eb654c8653ef888ab6c953a43f2e9a10fecb6841b257491ba32681b60658279803b6e1528880d628b978e17de5f48916018800263d801a29597922ed80c64cf8a1a563862491922f086ae16a86aa5628faa2e4869200cb54546861a287e24fd86ae2c38cae1fa95761a5815a2a986b22ab8156a6d973a56ea09fb6bb2e6956991ae31f83b2ea61cba54194636958255e8a3a2e68b82136b254c86500699de5bb88720508016004974a739542a498a26c8ae200195b20008f521e186721cc8fb23e0869a1678336173822a46496c256890c207ae1ec87b61d687ba2998452873255689923ceadb25ce91ea8a461d48279879a55691321e789a22b487a21e987aa1d387ae296800387963cb8772197973a260971a3e98f6e2628322086910e1b7812f800a001913a27787661c898a25528fb21e789821c98746b6c873a47b22918826154a448878e2648ac213f87921cf879a292879e0a021e8875a2af9546263891e44987a61e787aa00eca5544b6dbeca9a61ee54e9458a9b61ce962d956e08cb6ebb26dda8ec5b46b657b8b6e10ba017972e01c999a5aa969a20b803660c913244a91224468b6200c96fe005800219b86fa2cc952a00064438b2e1bb87b600cb9624f42186e545897a2ad80063cf8f1e1f285baa6c983a4f6219a85ba15781fe08685ce59c914a418954a00a2027870a1a18a0e1fb81a2908a002869241e80065448b1a37087a217690223ca87be0848036e9893d5966608285c2413913e54d843c84ae40c985a59487f208286b217486ae5ad8015897a3c1b1b6e0e9098320860ed50a9173a194865619693b61e18afe61194f653b98ba0168616976a54295021d9875e1d885e640a984259087fa26f802266496d65b3802e550108287721db8776cb9fe5b400224286de0c186e242696ae03b88e21ea85a6556820e095a1f28e6642d803b550d032803f951503293060338ed600188a2000804a0388f0e23595161e785a78e22035878a36db90ed05881ce033969603581961968036811e248892a2ad895e1e694be1b09096271879e1e985c38026150d49f926e854b91b582a53694d260094b212289522ac890a115893624eb1b614e9ed85419402597be42d90ae4298aee2e58b8e1d193762af980652d94ae61e801a5a6968a3c586ca00289120018002016803e01086261aa878e26b804e03d804a53990e62ed85ee00882968a4a528804a
def block8 : Nat := 0x10cba8384369d8e183a742a769f952d198a228803e46d9b9e60f98362298d4e22a89d6199201899466128fc247a80019a5669398b65f9979660d818200c9b962f6991a637410a4bca52c972a19fe4b1801613d95560028006644802a5d3949635b84966e384be6719826632a51b4d3a1fb843e3f8913a0bc20028000842213c855266e819a11960089b760be8655996a0fe83d2113801a164879a00c864a33c854a66c9aba6a4977a69e976a115856600d8bee6248252057a15f801a00598fa004973651f93a6355847e28e83fa6dd982612998da6d8981e60398065ff84ca087934e4d193063498cc63298c2e11c842a10488024498fce12a8da63f1889e226886e0edb8384faa83b742a4da6cb7d54b432dd8e119524c487e260085026d8846a194e64e8b9a0f783b610c800a15d877e0058cd66a79a765d79756697854a006869227287e611726d6848a5fe97f273a542a4d3634189aa263864f994264baa5508250f383a6108802a6155158876a00c96554cbe5fb9a865d19a460fcb7684bb627287ca109853e19be6cf8002192664c838245483da13b84aa142853e5409b9a0549aae67e99f2616978a5e0977a5ce973265696ea00f802a1d5563882ea14e16ad979a084948a520947a51c8021504d2da9a265b59a165b196b62d88b66270802600680122808b8e28180062848a16854c91b500a0afe2caadb214e9c85d94b42ce8af6081adb614e90b5adbae98b69ae14e916d847e33482888a16dcb84194a1aa6b843a4c8613089ca0438b1a079862f98e602a8b4600cb755404a00181d6620987a61c90fe6268abe09c84ae12e8132000969e32d8d4600688fa309856e5a396d64b18d9e002800e08ae04d863782a200896de5a585be49b8cae5118d3e04988da624805a12c801223c8c1e15e96865d98b26323800a4af8d96edfca9a7f2950651a0a5ac8a42edafc9b414b88ca23483fae9a1baedc9a56b24a88d7a1f0b7295065125a2bf99c268d800e26bbb73ea6db54c91b527a42099ea5a68436fedca994a1228c973632586258a922848abe07280be28382ca02e97321928f8a3128c9231699ea04481de286bfb6a525148823639994fe018bb6be52d00dca4346258b0e004818a60d982642c984e10a846210b841e08f8002594923231a8cfa22b8bda1108a8615188b622c801a047968a49e8d52044801e123621886be149805a22a8e6e29e80322618a8215580060178036ea1115296824988d4a00c80361a225c5854aedba85946218ad2092800e5a1963e159921e31593ee33980ce60e889aa6b953a4bc258a8aca00d8a6e14b889e22683f6e9a1040966e4978d3603dbb29506504162ae8ae22af8002000260980724fa80765be99aa596855e31689f6185a61b8036e155006903a0fb89ce5bc8c520008a56293801e292828a532860a18399aa5a289ee155802238a80260abe143890a0a7807a0fdcb68400a5949232346b73faa69fea5419400d923edcafe9b598a275860e984e1c381aa2188a3a2728a32b6d953a44e6
def block9 : Nat := 0x139b8d162d4987629e944e35f8b562d786b29ac62d994526f08cfa0009a6669792e22c18afe2568b022c4867a0188c6e026806602480a201a94220e9806e2cb927a4b492ba31e98f22d083448d0a1228d0e34f800e01f80965799bfe62d800621184da874b91b4c7267e8eba0cd23188e5e31999e664fa1d2a46d3ac84de31a802380263958dd62d58b5a2d785f89a666958016004800e1ab26bd9966326510a55ca007651346c89cb200285ba186893a24f894256e86ba2dc895661c986a17186cb859600186da99ca63e98aa33b857e68b92b224a804e41c805213de00086a3801e14795aa3a0852201885266879a164aa805a01a8361cca10087322529200680061b7923200089862848e4a61083268dd6153923e49980062aa946626193de00a923630d89c6262898e14c8c86467814f923a0a9832843260ca1514941a26f89ae4f289b20da83284c26489869b9b92610983a2a58a9a4d880061ed9a062408ab2312800a1478c72003918a0cb8328469a9a662c193f26d88c9a1f385161f68ce60049a0667f83322a988fa2a885421868026144d302926e00d8ca1442900a82e5cca14ed924e0ca832858824828ad23028e954209465e35c99721a4215385526b7854619b9616680800a6c7997e62b985e32887e6678926623782e1cca14088c9d04291a3e6a4938a18a8c020076311400a132955638b95d621c800e21d99da007432142a1cca148f87523b38eee20088866078dee1e38bba1a326d498022978a561fd9b3a1d3862218f99c649288c229a8a721788c461e68c9d4429c87d54b4321cca11a1a06532084002051603a808e0008010800a00080009c226349c0e63298c262e98b20b293fa6b693d24f28e023788d521fb88ea4e0825228985220128e8200a802200588fa39e89420069342052648d952e5498036174858e17b862269197de5f597ce6e4993e61b98666178122173a66f80026b4993a61898ba70680861489552550953a16d9b425fc97ea5f097b2228852a194600b851e70598c670098be62d98ae62998960af93ee51193c64ef8df63758dc6351905632387e22b688dedc542094e7a01293721439c3a0db7638450e226854e39b850614c80120dcb8384e620db8638532624992961f888de62fae3729e90dca83847de39b805600286ae002ea0c900189164a187d223398ae40f87d6399804e0ba763846a236df952d1ee807a14ee5359af63158012859600080009a9e6a5982e5f7987e072807a6f78c2265891f612c84c4803a65780765e694e25028dba1388a9e6f6988a6f1988261c986a618985a14b82824ec93aa4e8936a3668d8a34a8d0a3248c521358a122198a2e003828683a542a400623089722318e064c7806214388ce399836ea0e1090223c930e23d801a0078e5e0466fe5420944fa37d800e22c88b64c384fe39580020e088be0148ffe0158dfe016805e101a0048e5a0068329d8e1ca7d54b423a88da4bd88de0da8638500a3908e4a
def block10 : Nat := 0x171c803261551c6a0cc870b803b5d551c2e00ec755470980371d551c2600eb75547078036dd551c160d6870f859e1c3a246870d8a661c32275870d80361d551c2e359870a82fa1c0a0b9870189ba1b561d987038b261c0a13f87018d621c0a007652346fc801950911e6e0075322470f80350c951c3600c4325470b802d0c951c2600a4325470780250c951c160084325470381821bb605486ed87661e2a0075312470a87221ba6009750346e98021d40d1b9a0076503470980250c151c1e004310146e19bce32f81a605381421e59e1a314803a37f8f5e52d94be3d1889e0f1801254f95362968a56297997e64d9c360018a6229999263af8b4e2e4907e2288b524bb8021cc816ac938203e8cfe55892e2255802e53a82a994a635e8da600092fe4b580ea009800cb5474b8a5e58e4e41380de193a64c992a00283c66c19afe4e08d4204c81420378d6a0038ee23a6800264883ba4b685418aee71b99163338af2535801a0008b3a2c58b822c48bf638584da934a2be995265087aa2c78b0e33492820dd20059afa4dd812603380d20b98328400264494f24b28b6a14362c88325cca12d98b264ac935a4d0836e0ca165b947e2cc8cca33494b64ad82ea0ca10b3e362850a63f83c253780b62d5871893225408a1e0fdcb9858f63bf89f627e89fe0db8a1e2cf97662d68e7e4078a0602b8e1e1b366d0800e0849af673399c210a96aa5a696925a291723198d86716990a63893a23188dbe7318d82040a9ee50e93af8db20ca7328432dcca166399863af8c4e3348d9e3028d96363803680764d4873e0009472004804e19096421caa6fd9a5666199360c88d7a27483360008d6e2ea8d6a00198ce2b4962e20880f61c880da00296ae35986ad933a26c80d643e80da0d6635898c62ee962607a80eeb7c953a40ce35696a2145e00e9bd658b94ce53194be3c180e600480066a8932e03780ee02280a60008ed62d78a124b392f62de80962ce931e53d8a1651b80ba4b18cc62958a1a2878ac2345922e1c1a63298c20258a9a4b28d260ec8e621b0a2888d5a2898a2a2d5801e3b3975e70598c662f8a2e348800203983ae39785a88ff23fa80ca71098ea5ca8298c421110844e31d845a0a320039a9e6a3931a03280da01d80025288ec228d8b4a28e92ba2d980824c294da32c8a464ac9452022870198b60208aca4ad8b461168eb63938032a1990fedc8843a221a8bb210086bb8a0634f8a0a2838b3a113802e951d3ab8e4e5cf9bf66299be66258d1e34d800e3568002031805e3a38dd62e38a4a29385a08fd20a731085c1e633a9f250e971f84562fd833c8c8238b8c8602d995e3f18fbe11b98c65f784721ad66fe98aa6288b062bf8b024f289866f8800e3398cee0009a6e25a8b1a32c80722a18cda01d91f201a83488d1a353800667f80ae0238012db87419481e3348
def block11 : Nat := 0x1752939e6598e9e30d8000846a03e822f8466036e4f482e27e88002008a06580e6000801682467c5900a3f9814600d9e5a72e9be20cf9c926e495a23f58026000971a64692623618fca6648fea3fc91a23fe9b321e8e6cf9b367c08fca0008ff20309bc639f8f766359d320eea1a8941a456808e001802a5d151c39ede7019bf63b89d3a63798ce6c98e623fb8e6602080028fea6c898da640924a46c91a274b8fba65a996234999ba3f7805229d926200fecb45b6612baea7b52d008ec7d943a5b4a0c7310859060fd60029b1a63291c246e923a7479d1635d99aa65a9962428924a00ec5455b066d38a0a3e98eda3b7aea7712d6f886ea08f60238f9e04c9d127ba9bd662b9aee0178dfa11325a29692446800e0019cee739956a0c6832a0b082c659a80025c4970a30a8c1a08f8c3a4248d6634994c255682d23b5973a52e8b2e08196c21b166c381f23c98f4e431907e079859e6c194be0d42000970a3088c2e3579af242286c39b0616883ed8006737955a0c2831a0ac82b607a9afa5b680025c096fa30881ca1b060788d4e52b83e18f7e34c9b3a6bc8d4e77c96d241a8f3a0009b0207096fa3068351bb6e50650a88fae00227ac9dfe7179b8e6e182e26cf820a2f68f7a5b38fb26b7800e0009cea623987e6b58e0a3dd8f9e3e390b63e581fe05262928f7e2878d723dc8dae6b48cd6004985a62c91fa289996a38682ea0908f6a6448926484822253a8f8eec9fd4b5b161fe938628a84f2dcba94946b20002734851a61f987603e9ac638f9eb26e98f663b08e4a42b8e4607a81e60a3a3db8a0e3588f623679ac200da547589e655822e47f94d67939b067acaebfb6690fba768459480020399cc60b480fa61e8f863d59ada3e3807b822a207981e01c60609e867749dca70c9b5a6d48f5e6c49b0a6b080be000800380da72e9e926df9b7603b9866617985661393363d29ab66a99a965598f423d18da20ac80063788f6e3798f26a7d943a40360019b3a4348df239883da8f623818f5a382803608490060ba73284e6e4228008801224182a25418f3a0009aa661f82ae0798eaa10385a28f2e77c9e660008f560099b2a3b68de2725983a0e4e10e8e4a00b76315b6a3c88672620986a6b09a8a00da9434f4e15420a482aa4c4981260292b26089c866a49a827849aba2238037254d0009b5e38e8e3e3b18dca6c58dd2128a420894e39081cb87ee2d983cf8012238827e5388f160009a82616828a0708e8611082198f0a3cc8f0e3caa1f250e93c0836dcca16bf985e60f9df66a99a56358b723a56d3f29c6638d84be38e89a66d08e3e4288547826e0a192ee5fb97e64a397fe5f79c6a69b9a5e77b9a9e6938ade710bb6550253558f0a38b8e326ce926a426899e38d8728819508611c9e06532184724879e1c9209e8722819504211c8606531084720803a61551c7a00d98554
def block12 : Nat := 0x102080360da732855961102407958a48e802e06b803206a27949e4a43d81e24069cde407803674990de4a1adf290e940786521a6e1b786a623382767f7801a0358f7243d80063ff801249b827279481a274380723de82663df9cc6a7d843a407600ee3e1bb73e52d5009cca87dc43a401e72d90c601a80660fea1758fe60679d0a4309232873a91b4fee2be843b80da00b800e0959e3673e855e3e2adf214e93e281b6461955e3fcb723a52d482a9f210e905e819b9e1e78590c206b8fe672a94f2873c91b42e98ca110885da4078105842e669999666399867e59c4670f9c167019bf67fe90a24298f02002809e0629ce6735800678699ae3d08f46a74d91b5d4a48c8fc202e8f523d59c9a0fba3ef80b63d4800a725865a0669e0210c602cadd3246d00ca9135d1a0e3915a7328fc63d691e23d79d3aa74c91b42958a5a59a83fa104998a65e997265a9f7a70c9c2a7089bfa6fa9bda7f790864228ee6025811982be103819602c9aae0bea09600c954550ba48680089fba7c19d667259c8e74f9c467fe8ce20c497d641e87fa7cf801e29380aa6af9a9e6a59a8e6ad802a3beb2e3652d00e9845403e611502a9bd246c907e3d282fa7e29dde189820672c8f563d4a9ee10e90bc91b63f28f020199086854d91b6df610e907bbb63e52d71280f383e665799467d39c066ff9bf66ef9fb2417804a01ea5d6801e07f8022086816a0219a8269e9a7269a9a8a6a48032611500d98454ece00e95454d1e00a98455f0a7be91aa7c89bd27ce9bf27df90022038e2600e87c61bd939a76f8006403880640587220ccb1f6d0e90f58096008840a834200783ba0bc80023ea91f271e9c723e8882e3e788ae20f8206881e4ed8822204a0789dae0c580ea6428a0a0f08076903a0009bbe6418d060ef8a06699806217aa32580372e4500787aa41a9f0638486da3828e0e7bb9da20c2a0460008ff23fe831674383220e789fe0ef87ae00282de0e9839f8e7a5da902a31e9eda404800227d960a23589ee081643f9cfe0c683960c9a1cee46d0e682d23e687e2013a00e800200027f89c927229c8271e9c7271a81ae5ee97b27a698125e4978a4709772468919244c911242683ba3a981322378c6e3088b3a305926a8028aee2458bae32a974223881ba23689062ec8d0259c8bbe7268bc2044a239962e08598ee63998de6359f066ef9bb66eb9eee6e79ed66e19ec66dd9f6a7d6801a406811a1e4901200083f64139cfe70998f66d9801e372e44254539c9e0039cf67099c1e63b901a3b99d7a17099160689c4e3bc8eeea74b91b5caa4548f66fed91094e9ab74d91b501a018e0bc86aa73b9d7246780e24db8f3a0bd8aa21d4e74f9d362f08bda2598f5600fa3fc8e52000839a575818a75a897224b89c270d98fe66184aa128901e125800e3a98eaa6fb800180d6708800275798fa4ea99723a38e823108e923a59c9a4608f120028ea23a99bea00d63b69d621016edc91094e9a6f780e2
def block13 : Nat := 0x148b8f7a3f28e5a7c38f8e3738dd2edc510957be8399ebe00c998e627802638b8efa0fedb385e9a640acf660a961b993644c83fb64e1a82c51b64f6a0a9193e8299d4e3ca807600791763c9919e0edcb3851026309312b3c982a562e64187163e0800a3f88f423d19f125e7b6e94425982a51b5d7e75b98963d29e9e43f8e1a3d18e2e123248e9e924068fa6fec51094f5a00ca513578a2978f1a76a8bca11f23cf8da238786ac955274a805211f60edcb8860925d499326ac9e925908e2a38b8e323948f863e392b24948e3a18b600883c26d18002000675e9d3a6a0992264699124d69aaa2b99e922868b2e2d285f620a8da27bd976a0009d224ca8da636a8fb236b974a5d0973a5c28dbe3ba989a01e8e663a889762888dd626c9e7a6548a1e7529862190601ba06e45e87fe4ad8e964648a0e5a78cce1922383817a614a0823e39e6a3e18f8a81a9022479800a0019efe7bd9eee20a8df23e78f9a3cb83aa54e8ade7a68b262d085ee5cc8da633c8b6a5be9ed65da913a3578b36dca510958c628e910e7618fd6091e001800a21fa377829b8a462c585de17681229a9669f847a333a08674f9cf64539196326848e0b5e2d88b660c32108576e017a19e7b69ed20169d56745998663f98f663b93366a1901a79f9e6e7998a3a0069cfe4c18d823e38f8a5c98faa5d3800664b80023708db639e90f600598ae38d83778de238e87499d1639e80372a553a38dda36d8e6e00b8036002913a618803aeafdb9a402e0fea86851f20d865f58db277f8632a032736bb25442500b913a49d92960059d0e64398fe0008e321f18dc63e28d965cb90d66238e1635f97ce36a9df60e5239983fb70e100b803b6d4d61a88ce399b0f6a0a95c78db6a82b51b4d8243080048e1a1eb8dae5bb8d9a7879e0e60391ae0edca387fb54425a3cb82a6e0b546d43f8d565e98d82773838a800607a26058441909649097f2edb51095dfe269862a8d960408d7a80294c23c38f122778d723ee8f0a36281558a023e68fba00098a636480fe8018f123c28f0e7fb8f621cf272c82aa626989262292d26888d167869e0a7808d7e3608d963768003a19a7d19f3e7cd9fbe67f98be7e99f9e625988e4b382664a782ba002842e12ba0ee2bd89f6000a1366d380a200020e5915a06186078f1e0f4969e5ad8f3a374844a3be96de375846660b847a5a190863858dda3778e8243595ee04ae03e804e80f6107a0de0008024808a8139f9a77e9d2a74891267749cda823800200025b7847a11f9a0e67f99f65279cae71f9c6e044801f9b4a018847604d9b426cc9b2a6c89b1a02f814200c974552ee4b180927fd9ca6727a01e72f9c660208f8202d800a03f8f9a447802e409929607280027519d364088fa279e8fa6026802a0a380a273b849a902a2cd861651e803ab7da43a50f61126044806651c80120a39e6e74e9d321658fc23f1800edb8e94b51be16b81ee2daadf210e9
def block14 : Nat := 0x12f1880b90fe264931205e946a7fc8460867e1418f5e002b72e552543d90fe81798da442869aa87b54b46922668e264488a76204e4c192fe4c086024cf933224d96fa0b582f21fee7cd800619f991e19b813a17ca04200cb95342ea05896ea81b863192fa4bc92f64c992565bba06a0b989a2040e0c38002000e8ad9f668a89f5e7d59f4e7d19f3e7cd895e6a39a8669fa16e6b99a666979496691947651994064f9936e4cb917a2ec8f4200196f63a08f7e68590ba03b8bb68b78f66547848e54586a62eb8bda00086aa54386ae6758fd66518f8e7db86b61ac8e96549870e1b08d66095e1ad8d7a19e64398c0254d91020008f9a4128f9e2f894de67d8dba2f986e254f895a1b5873a1b68fa60fce1b68f161b486f235c8637210a470e63c805e015a28e8369f4a7d09f3a7cc9f2a7c8894a62ea1726ec9a7a69c9a6a6b49a52692948268c94625149a1a4fc93d24d6931a30391662e780b63cb8ee23998ed637e8d6a628802a5b88e6e3da8372e4e167f80d62e7adcb146d11c94fa2e480061a394f21a499ba3ee992a3dc9f52467869a39e800a1bca4ee9ca935181a6800a6488f6a7d2919639ca9cb146d1b9a0ee9ca934e83e980ca93db72a46922eaa4f6e8a9006ae8b146d19ae2f294a60078f6205780963d999be2eb844e54180165ab87023d5adcb546d2eea4f2dca91c086fe3b3a4f2e8a92ebae8b546d63a210a4057811e3d596ae1a2800a1ada4f29ca91a783dd8f7a3e2809a1a181563df8ec245b86aea72b51b46ae93da72a4638210a401a21b6840a0fa7d89e927a29e827909e3a77c9b7a6da9b626d680b685a9e227869e1277a9dda7729fbe873927a43580124a383ee000840e7fb86a67aa9b82077911609c911a0759f22502919a0a4912a44b9e72000a0a19fe220b9656854a92b4f6adba920946128be62e88c361e18742127244f93a67f4881a7bd9b6e59583fa0959ea645291460969f064eb91c243e825e49f826203f20048002000202793f6026a23e87aa2467f4801200028a0800e7f39b822419de209286bf961e853b92b5dda453819e963e89b8002009218a808a68a93e2650993a4f28d2243598dd48290209f367c99f1e00699be66d93ee3758ed63b780167d48fd23af94660118fce60197d6862ae0b146d00cb5234aa64948b722ba8c123b89ec600098963b7989e7af917a3798e963d28fde3cc8fe2677995e3b983c88ee66488e92a3db82a4dce0feda384f2a208995a7728dc667483fe90024c992c63ab88409daa7688f5200084362d7882a2a48ba62d88842209829a36b8db67dd97b25f88a6246e8bb67cd97724728f6a3b2802a7788dfe29699c27bc9dd263a82fc824c84210b3210857fe2b28fca7dc9f6a00d9dd6763996e00691ae475934e4c188263ea9f525f7800261d801e3e99e9e3e68dc639d844e83b724e164f8f0e3d9803adba5209470677c9dba2a999aa984a52b5ece3b18e6649b991e37280be93ca82a5132a82d51b4
def block15 : Nat := 0x13fa91f642a998e484912e47499b62909986003a2de6e59b8e42b9b0648180624eb909e6c5935e42c82a645680a663180ce1cf88aca2aa7d89f5a43e83258ca143193ba53d808e2918ffa65f843480066d0956243591ea40890da6569206602807666a9a6a6ca90e201b995201c997a0a9632862ce6dd90e26bb90e61c980c202f88a89f5243a808283d94fa53aa29248e93ca43e948201f802285ea139824a497a15200c2000800f8002000e6d29b4273e90663d890628fc9f8a7d0a242556954a0029aca6b0906a000906e41c9f827cca23253281a20748eae457904a8309992658930e3f498f28ae9b722719afa45d863e00b80aa10b66ad80021cf9cc6829819e83698e6073802e0d9a182863e13fe0818736365863a229a8a49f427ce93fa438955a55080164398732003a3aa01f843243aa0b2828a116843842a4d4809a4de94f252a80026c6801227281c264690fa227e7cb9f2643f91024b7980e6b98d4a45881ea09b9122a84d51b512283b997a07792e2984a51b512a7d384f7800a7c89b02734a3d24369ca2822917a10aa0be02281b2984c51b435e85f626a844a93a268f9172069854e83ea05e3a0913262f81da8f1a096486996630e9f7e45092e263180066a392da6b1914a184aa13146d01e844d8606b84c51b40721a9604fa3be45f80427d79f1e6c19afe6bd953e72fa10a00480066bb950e3e2919641295e664b91b2433a08645c995627899263e5a27e6cd9b2e4139aa646980024d3903e6ad92fe414824643e8046619806e1b783e8905242298fa01b86ee01a8893a2468679efe7bd90963eba402419905e4d68006000a06e52589e600b991e3e685769c8246286fa53e8d5a1919dba3ad8632837995a291871a278881d9c7e1bd8d561c19db6655862e106a00080059eee41a94f641b917e3ed95ce63b919a81b993e4b998e60029abe0fed9684036e5896418f768979b0641c9a7e41d86b6014804e036610e10d98328400e01086afa22641b903600399861b59c5e811a03e001a07a51f946e88591be4d3907e501bfad50250a7208998ce984b51b469600c8349860a76186b299fa3eda22a85aa13a7b49136804912e44ca3c688480164c5931e00284e6001800e80c863a827914a4b8820242d930ab84d51b581e009869611be1ae8d1a00286da1b5863242ba096450880d8e326498d1200086b61b19916001862682e973e27c833606361898e464be864393422ae861e4de8abe5cd85ee0cb86b60c684639a7a87aa2664c883fb5da1120801a132800200024488afa5389aba8889eda4a68afe12fa4a2801e68f91a644f936a0068f2244b800e803948651589c24cb8032e945451a07e06098ea2ef9f0a45692926929892497868607c8ca10429a84b51b4707861a461a20e7b18afa4a18802801a49d910a39489c6183a08e1a28016041e
def block16 : Nat := 0x11f792826999c3e4579bb64ad88020449a0e517940e65d916248285bc9d9a4a888d65868112011a2349ab6765a18e85fa17602c87049b4243fa3728aca01a49fa15a1fc927649ea50e8d6a40e90d80168e2a042003a47a862a17a4c387c61f8800651995a20008782879929250a91fe514996a12ea00680062ea84a08c5e59093fa145a4fa95e656d9b9e5238b221faa1e233099f64618000944e0519456050813e18784b69bc68cd946e00187049c0a68884363038c4a7ae8bee51395aa49d881287394b652194be236e8098012000800a001927e1cf817631293e60d1a4eb95da6e6947a4f8a1ce4aa8000927667d816e201916e5738ee651da1ca218e4978b8686f962200db957547251a93d61db949e10b9e8e016a1fa93c668e803b72d54958f9eedcb94954626d28b0e5ec9496309a1d67a09e7a1078412225e833a0c682fa0b6326410a62f26fea2da6f49602578957255480026d68d765ec8322440827e6de97da34883fa90e66df8256347828a5f589068002003e8e2a2d68b3a136819a05e815a10e805a00e899a2367f1a3ca930a49a0008004a1b617c9d7a75a9d627569d52238944e8ce9fea7f89fba7ea9f9a8e7944651292a6001945e16f80020089a6a1ee801a005936a4bd92fa4bfa042002a69987b660d83aa09f64c6890656085d682093264c8800638486ca7a09dd20f486c6562939e4b5946a5169462b7d853a58360f484361a5a1ea81d20f0e008944a005800e69587a674d9d267479d1609c97c68c99fce7e99f967e1a17a8e28da24a4800600093564b892ea80b92e614c9d3e866857080068368565872a4d58e62206a81693468679d3260692c610892ca0e180038df61e49e6667d942a0009f967519d6e866879e1b5939a23f86dea2e2114a43a6069e5a7909e3a78c83d6116960a57883ae8c49fc27eea33a7e08342144a0009a3e1e39d1e7439d0673f825a8c39fbe7e39f7e7dba1628dc941e49e942e0e093526038e5a864933a81795be1c6935a3b0800763214de61e09e5676999e6506846a90b980e7939e3e78d9e2e2778c060f2844e0c395fe5759fb68cb9fce0d4850786a641d921243994124a39b6a7dc9f7a74a9cfa8618782378877e78c84ae12781678002002e062883e6888002000e1f9803e6f9959e6bf9af65618ede4a481be090a3e683da0e6837a3ee0019b7e6dd8f96425909e00d81d669790a6844919241fa086081918e6719996071934264980024178fae32c801e8bb9ba627e9b2e46a867201880de110e46890f64699ba26ca89f622d68b39f7e7dd91260128a12075a1528528d32119938e0b9632840d24ec952a538803a6d4804a28081fa65491321af6067a41e47780167df9cc66d99b5e6d5959e7479cee85aa0e6835a0ce0988d2a00280026d3956e
def block17 : Nat := 0x115ae3c6904e466b655042502380868bca2ea6db980e280952202aa146623a106542d4f291ea2d68b1a874800a3c58f323d98f1a6ba8f1e453904e025910a6a28caa106955e832e8ca15489a5a3c786db9036002e25a8002000294ea3ce87da1ee879a1de8738bf6395a41e7499d7e73f9cf65cb970e5bf967e66395c644694124858042013806e39297b672b97f695d91da24f8e4e1c997ae3918e720a689425e9894671b926e6f7922644aa206253912e25d905a24d89528e5200895ba758971a5c0905a503b2550425ca5410940428b3a2c66d2a29e32f8002840910a5f29b0a3789b5a38990f647391d2478873ba0f6003a2824149a8e8998ec20028ef23ab8f426af8b7601a95162e3bfb714256f29d07142d87b86d28e1644292864708013bb1504255929046546890d9af6735802647c96d683387168006948800a1d4801d8c8d3268f264698ed23bba5363038efe3c48941a39a870a1ba86ca1aa868a19a2f0a3ea78a9cf273a9ce27529cca5be9caa5b696ca59a964a574959238893de385826a46989458002002e844a0d21b29e1a7509cba72c9caa5bc9dcab9541094e164f4ae9504258a5a2866c0801a36a8ebe3b68f0e1d3801688ca22288680060009c9a5ae800a47d9ad249e8b8e20ae1f8921600c8b8e1222708800a2e58ba200b8baa6aab2d50425eb5410956aa411a0a20ec2362886200882f8800a1b06001a216881a1fe37480024288eba6af8d9a35f845d917a0e5918e1d3e45b8eb236587249bc245fa3f282692fe490a1da4bd92fa8f680223a58eb23b98726007a20a87ea1f287a801253794e666496225908802dc5410976d50425da5410962628969a5e6a5801a52790c23a6801e7079c2e328741a48661d78b7a135a711a3b653b9022577bb550425e95410959ee89294e24bb82ec8d9e1ad6003a5068909ac6256b72e54250039d06542d36698e1d06944a945a44f91424dd9152090e4c6913636e8d8e09463f2913251997d205fe0ed800201e601ea4a2021a5421a685ea1789aba0008009a4128d7a35686fa0ee8398842865a09e8bba4526a9a54a7c594da00594ea004800253b936a3999dde890800185027c29ef27b8934e000848623be819a4220f2a10e83f80061e125d684725309e8a7bc969a53aa02a53c880d84f653098be7b99ed65ab84520fba0264d893e612f936659593e2162a23a0fa845a118864e82b814598ba7be9eea7b89eda11d84fa10f83ba4cf84725a0a3b2818a3da81e83c6000a88a8a727759dce7718956194a01e4e58982902a0fe52f93a257f939e1d1844e1d0960650690724d494e631a94d6537898611598b67b383a98ca112c845600ea764444a64d83e2809e063e000800080e21c796423e0850e92e9ed210986e9800a81ba02e7059c0e701964e773a4c68868006000a486865a1861f480b21fb961e42692a64569a1668f92c2
def block18 : Nat := 0x151ca552000a3828dca36a015a6a28f9a3de51f9486067948a06081a206381a646e89425828f1e0629622592901e79a9b6276c951e276948e06194b64178f3e000a8f692d6584947e5218d12223997e06280de4b79b9646c9646587967214996766dfb61f952d4089c6a3cc8fbe0eb84fa688b0f61ca90002718819a0ffa405904a37d801f8982990801a96da50293ea3628a4a28a8a0a33a890a23a924a46287c93a2454a6ee9b180165a380b2000967e05e80065a2883a5a489e606d81a61c4627889fe21d9f4e7cf9f36885a1e6875867a004a03c80d205c804e014880e1fd87ee5a0a56a892a24288a800a09289fa1d5a2b25639592425bfb724258de9507242d1692092959a19f89ee56785d28a999d6166e030a3ae70c92aa273886227a8000889603f881e1db96965fd913603786c299b87568002001e98da3468cda32e005a21e87787d67c997fe04389de044a3aa8e68982705801276b97ce047924e6f1813e2639dee779800e4c2938e4c39bae7598258c42126b81666ee95ba736b72e94258bd9d06942d13324cd95ae6eb89864d09d4e21b225f9bb26f8810a04b810e87897b2455915234b876d9ce6945a1be508a2fe506941e93f80028e29286052943620e814e04e8992054898656d9b0e04d95f65738026813a5e4802a581896ea5b20008000a1fa86e87b27c09da262080ea26e80fa04780fe8dd9c02270895e25697aa5d288d65b4a4e258687699292941a44686b9412502940e9a8a4ee00b80028de9bfe49d941e509882e57e812a26d89ba26f858baa5504250378086049be550425541910b565a1ee87a21e587565df860e945a1fe873a4ce5758de265bbb6504250028006fedb909511e003a32a05ce55b899a55c800e8928452bb72e4258c99506e42d146a65c956a37783f28fce04181c58002006a91fa4768b7a20e881a1fe86fa1b6897a16e4c790ce96f80be014802e200802a3dc8f2e6df8f3200580128d2a3428ce9bc634e8f3e2fe8f4235480025618aca3e0a1665df980e01e80de61990368678587801a2dc8b16000800097766018072035985e40ba196215a2d99032561ba9504255629856415a18e0aba5838b120df68cca3228c680023fa97f66c9a14e55f931e16060008b5a4078afe85297625fc805e030984a406a1822476885a20687da1b6869801e0349ad66b38e4255e8c16eda9509504201b80366b8902a0dba32840361baa3bf8f2e0f923e69ba600792163778f2a8c6a30a8c09b963a580063f497de84d93063f3802ea1c53ee910a3ec96fa3eda12215ea0008b3e4008ae284b97465f58042029982e3ffa166245a87ea1da866aa3fb56902c97a6000a1265f3809e0148ff640694ea13363c89c4a026912a001916a68699f240b9032539903640e903efe5410943ca911e3b990021dbe76d9dce845a106925a14684f8e7e
def block19 : Nat := 0x132081a615680cab3d872a446291ca473968247491d6476819e05665ba966a5dd916608c996272a9c928ac9b9a5c590821769d2a41f81a214a939a0008186450929244e988244fa2aa2386453846a6b7acf21ca92b3823e009aea3b56deb9fd5b4c2a010e06d819623488ba22c88ae98ba30e8c1a2ee8b9874674590b241b910205485cf90aa477939606482227a2a48691fa47674099a273ea29a4de96b608fa2da24c9a2206595624e08cf258492aa32ca35200696c2004992247da292001906642b90b242faea3552d6fd8196066843d90fe74291ae0edba3840372e816d8928e40b8086bf55042554491d247585be85ae057821270799064769c065bf9b46a7b842a50aa0a7210850424759aa615f83f2d8e10208d8e01f815a002e2b980267b9989e77f9df662191de564818606281ce916a452735a43a90a8e4a0008000a6b68dca36a8d8a35a8d48d729669ea265c9e7a79c97fa5e092964e4842a07a8fc6140948a07f9e2a648935666e8fca2b0805264a9dea30993ea75693a2063a3822b29b124aa81922c8843a07d908a137843226c60679cbe001a2864a3938e4e59e6e6539c8e8fba3d602a8f66133821273790323eaa40a43484fe0009d56062a37e06384e984be4d484b649d847a1e6e05fa27689b941e11d84ae063a4024749c0e8f9a3d68f390420029c3e5a4969613d947e001a2ae89994724d380025a69d4e060a3764a781863e881ea4308764915a8ec93363c88f9e07990be000650b8597902207f901e13085c4851eedc95095d7a3e3a39a42b81f207585c585222a6a5b605f9ed67959e4e621a692949a4de8d3a33e8cda32655a819a353a57679f98666159e1e5f59ae65c7927206981c63e884de519990e04b9e069b393326658fa600b887e1028f9e0008a960fc8fca100e72884b61038775800200029a1a51a934a3428cea3328caa3228c68d4295a9faa79c9e6a7989eca7929e4261e9e2a616984a78497ea5f297525c4955e063819a5338f960738122666932600883ea4019c9a12b8422269600ea296895884e7e79ec678f9e3678b9876061955a062a422904a40a72380328efa3ae8e9800a000a23e61181964b092c6532938271981b65019c263cd9cae3de81a640085424bd855611390a258d854677b9e6e4dd8788940a96293d2021969600a97d28f994c64f593220008ffe06f8f324118d1a109242685367298f72067854e11192d21549c56076807213aa0008005a22e4ea9836749bb72d425edcb529417e8d1997e7099d06d42d08721084d1e068801d084141d92de3d5877fa5664eb8062001a3c28ee94a23c193b206892fe0009b965a285664b6819a3d49072161a40e81b67208f4e05e8fd61089076144852e018a05a97a646c966a18ea64281620618166fb54109623660397ae469a20687d91aa46295f21e0a74e92f695aa21251d93ba8d4946e
def block20 : Nat := 0x12a79d2e7c797da11fe480860e18482e0c86100590da0b0813e16b85528f9a39e0609f7e4f5862a92b9e8617ca5d2985600edcb45d6e7d3888e44e979a4f58b52192833a003915a1de842a75d9dde4f6800693b9ede8f19fb655e9e96feda50964ba075842c832e8fdb72a542511e20aa859617385ee1f12000800aa7c2995a60e91fa47691ba466917a45644aa6a68399fae7e99f9e8019f867df99b67d999966619f4e6499906623984e5a682ca0b5960a434830a0979ad65189a06057802214980260098324426084210009e6e53d814a52ea4967098bfe54081526999d6e308801230a801614ba53b9f12196910230f89a2696800a3e19e8a06c94c292a9c020edb82841b267fa0add0693168c56032ea0a170490fe69491022fe91062ff802682a741a44479db21718260c86114d89ea803e934a4c292ea4b200ea53694ba52600ba3aa8daa0b27f69f527d29f42662966e0a79da20009c5a00382ca53594ea11c9f827ce98fa54694ce74e818e0bd80165229f025d29e6a064a48a065879194ce91b800646a80020a98122753812a006893d99520a9a34a4bb876d90820ac940a4ec994e8d1871282ba74c979e63682be93b9d6a75095ce56b94de50a801600491060008f567968182523949291e82ce5e2818672882c62c685cd9eee00280024f694767579f6e0f9a6b61e2afedb509644e04480b582b605b8afa75e9f624f984629192767906a4f986464ce97264f2853e7b79d4e519816a7d782d218d800614a2529979e4069f120ada67272a97320b386768d69f5a00090ee0f29d724f79e4205aa46205b8460918a1899d96418933219085361f2a796959e56982be9a2a33291c827a0a882c256395929399d720b195aa298972a0ab9d3a0aa97425da913e7209ed22be971a328740a55de057a38e974a50b405f825e0898206250892a249893e63fa69e8e1a36e99b97720c489c7800200028d9a3262479946095825a93ca4e293681021f1299ca31a55d957a005a4ee939958656393e25c782a6562959238782620a2899a6a281fe0a581ea6829d5a4fa9ca266292be4b0a3425d495ca5ca97025bd977e18c97825809bd2722810e8f497124c2801243383298ca100632165d1a62a841a432e98a1115217d9d6640b80fe12a9b1e015a08e81e20a0815e2478906638817299ea3625ce80025ba99328ee96e25b7928a05aa49605e84b8b72ea42592b9506a42d088e0008019a5f697ba4568e1a37e8dda3368cba3d68b99496491a73608d803a00da4c292ea4b292a9d3e42d90ba0008000896a80c85fa8b48006950e4ed800242690e24279cee42881863b081725bd94a643ca2d663b997e07a824e67591a68c3844b91361509d4200098ea65e81e609281fe45b99d2471a30a5a591a222ce53890b6527933e46882467a7819e4b5a39e983848206c97466bd800e6eb83ee98e1412aea3f96d
def block21 : Nat := 0x1da7e43b71b69ca90902422a41a257632f989e3dcb657f92dd95e43b64260a4e41d8f66532941b4ef665a988e43fa5666b78908a94a9a7a6969a3a68600080aa800201ae0008023a7a69e7a60694da52e949a4e6937a58692596464fda8e60f9806e010803e4ba8002000a001a65e995965a9229b32100bf150425683932a91d80e482ee2a39336932a61e0a882a600060e483260659a964dba47e62c9356767a652edca90942e292a8a5226327b19b7692ba4a6001800299696a200498424d480e084026a893a260f894fa536edca8594016993a64698f9eca00280066c4935291a9d4a085884e0d79e4a0c8837298a161a816605880f6838e4cc935660984ca922a4db982249b935202c8b9e0e283520569b0691793760cf9ab64de9d16012836d8ca10dcb6285e2e03420f8981a63c98161ebe0cd952e0c490f698ca6229869eae05e81bd987a5fe99064bd83c26bc9e3a788a44274aa80e629984e3ec800e0e583cafa54109415e00ba8555a0a944a4324b1a60e68e82aa29b9d6a9f2bfb6a4255fd897b9e8a6ce9e9291ca46a91880162b582fe2078136786947e00183064b18002987963e4b297f20f192ce03260a89a2e4bd97ee250293c97de4c6bfb6a1650cf86fa98498e9d06902793320c792b604a817a0eda62843b276d849f86927a4830a54090ca981a5fe97d874205a82ee4aa862e92264d695120c3839e801a60297ea5f26c79e7690594f660c83ba9158aae6e783125b794fe39b818e5e3942638b9db66a79372939a40e737819a0679c46005983e06091e20cb63285da20edb62858ae10690a6210869ae10a9489816a75883020c185fc987a1cb987e5019cce761980e00091ca04080fe0419e1e0428497870279c935a08281860818f164c8801e8c6e0008009a83e9b4a68a93ea4f293aa4e2936a4d29c8a02a820a0027fe9a326849a027f29982724990a632941e5c5951a16c83460d48372453868a5849aba0e182da7ec802ea4c9a1d94da1ae9b3e45381d62899aae16c91460039d9e6a98c467db956e7b7952600ba5063128c4e005942e6af85be00291ba932a51b4c56009832652f601d808e065601285aa32692f20372e0a130b800a30a915e161806601a800655695120069c820dca8285aa601f8c4247d83119eea002806e944821e119a062807e282a0c0989a81099fa7d69f52678933a5bb82e20b9832a96da5ae9679e32965a586788800e7f69fd207193f253c94fa954a53a77c8632083a56e0dd8662002954a001919611ea74a80093f67e2955a7b8bb6e94259418212122648b9e3a441815e1eae0b8a4d60b989c8a3da8f4a3ca55e82ea957932e75aa54294ca52a009865200edc5546820d2801a460845278180027a988b60b6a4ce0d082de0012002977e4a19f6a4fe879e75290b6001a5127c4a3f27f8941e7b0bb72942593981fa10d60d4a41209b87b7bb6e542593e834a034a0ca97aa
def block22 : Nat := 0x1004806a923800289b977652ca08603780ca044802200990c264597ae010a636711800b801200c80ba03d8a63a98680991128879c3e013988281580625ae8046921804a01ba1d600aa2665db94aa81f80d603090ba7b9806a019a56e00f25c6978aa0197868869c3a5fe80f6443a0521d0e8b79d0673f970e03ba09e522a0c693ba4c6023808a6ac8e4e058803aa7c9a8a4659bc63929be6306804200dc54756c691e800682e8052086800a01580e602a80028969d2a5d8949e02d80fe00380ca42b8012640979a00ba62270c8995801a85b9c2659a8036017a20e9878022016802a957807263f807600b807e01e8abfa8a2a24a2527489c2a5d680ae4299ed2015a272956803e01083260046083804a00580128939d1e5d5949202a80f2fdba54940ba427800263c978a007a61270886c3b23b69e9016a54a010a9db50ed65f8a62a63a40e919e1c36701a1a6005964a00fa1ee97f803b2e51c95ed4b7fb2d52594c8046634804ac8edb7a404e0128a52a9427f890ce8769bfa59d967afdcb5497fb6d52545d8037151590d800a81daac2a19a216739971e01c9e9641aa2360068029d88994682e6ba6d43b4096210841c696b732a400a237a6028809cd25c2944601780727a09056ba7d43b72d7b52d90085c39142582a1eea86c43b65e2eafdc9a48d26b1aa3b6de900ed54564eefed410972df50edb72d41b69b2dca91cca011a4f2447901a6e88a5ea65e36b816e731a37e633a4068fd8cfe7018aea963bb67ed2d170e5c499823399a0a85f9f16a37a8065cbaa725bda0260c9621843188421000a9fe9bf9a126c9972e00e9ce65ca80060db9676002804e7ff93ea8098d4a0038d5a8359f8e96fa1be86b9fbe5c680121c6a88e9c5a59a804a7fe93e6808a44a908803200b9a0e36a80be6c88036edb410965ced06d0a9732860c696ba1ae867970a0009c7e3b6e9525dcba5497236e9e90fdba98561ea72b41b76d7f92d96a732a40a68e180a21c8244c9c8a8f0a58a44d89878d664489c7e00db54763ba06d20119b8e009916696fa5862d8a16e43e916a008866f982e7b2a11a00d95474a76a21a52e0ee99be8699862003a72a9c89ce550695ef8d2a5f39fda4e79fb249f80150855dcb542956225f581ae97fe0229b76a889fa60038021d0914e3a04a5f883127f2a35a2a18046346804a01d805201e804e01ca5a229581ac80320059b6e00499766bb9b1e0098006451a59e9599f66853bfb695254518455991e855a8a600372e950a2844e913e5a8a12aa268979802ea1c13488f4e001a2e270a9b8a31ca34a8f08c22cb9ed4b493ea4f2fed954940566bd954a6539142a6c732a5496fedb9495cde48689468e7914a0aa64338fbe3d4805a3e29aea66e99428e6948e4519cda259894227688659c765f4a4e6643819d804e0109b32000967e5e8a11263aa872001aa039be68ed801265c8d0e0089ad66a98042287a46eeda4109765f90ed972a41b71b65ca91c0a667a432cb9da4b4a14a50a63289f6cbafe9b5fe6288801a6548cee321801cc8456acb61fa52d006bfa504259109caa5069
def block23 : Nat := 0x13398a23a86e47e86966cb820697d9ed607ba7ae3c786327fb8702a38a18ba7a27fa830e3c6a5e20c4a9ee54e945b9b264e38cda0272624a46a9149f329f8a7a26cc9a7a2b169ef99f26fd9d26fedc54943e2794a1621cb8e962b0ea27a7b6657abfe67aa2166fb8266747988e66f99b218c665ca3aa772ab0a71a80019d2681181b68fda6de03695220dba628400606daa6a88a8a7f98a686a732a5cbad8eca7a4c769759512a76c43b568e2b06a81a7aeb18a21606b837606c80128c79d06a8dcb7a547e0668066012a5aab72c41b76df90eda6db72a40feda8843f6a1a147ab6bfb26905a887aa1d2003859e0889bae86098426f6986a904986ea329c8a1c263ea800aaeda866ae8a85ea11925e8e39ce65e094b265dbb714ca58c4983eaf88fba0868fda00781e2535a002009a3b20d2a0e9d8a98798876a1c2a82821285e9832ecb54297f2d50a561480ee8fe987273ca8b2615985a71c8aaba9bea0fa756703ac22ae7a3b675b9d56875a1ce698816e0cd807a6d2806a86d95a2877804a51d9b7a00fedb45b0672e9b6e832960e656803b714d845811200c5420667aedc41096e9b10ad01a90b26ed8f424c18eee8b6826638780329dea732972c41b630eb6d972a40029d8801a8a081aa234e8d1a15662cbb7295250fdca984f725e0b717f92da72c41b41b694fadb69ca90958aa3a7460fba8684c3ebafec9a421eec5fe4b668222260018df206e889ca22a6b48ee2ac9801aedc95497b6e55252bfa6f296aa2d2654800a3c09d32001a31a84891b2feca5494a9aa72261c91b6001e6eaa52edb9ec4b484f819a6d8806697ba5f09912a1080068949c526c3bb7150a56c0a0ae18fa6aa9b1e63d9b4a63a9bfaa1b98e65f7a6d264ca2b21afe69f9b8a0cd97ee268a2d673da256737aa36a51a7c69b59b16aeaab267239c4672fa15e85580f60b621084e0a6b3a0a2038991600ea13a549a162946ae1f10edba6c43b5b463b48e7e53781f689e8dae003a2aa002a2ea8b8a0f26028196fdca54958a2643815e6449bbeb8eda7a410297c8106005800e0048a8da6ee625903a26b29aa80123a681323699ba288080fa9baa5ea03fa2da8b4a0e25fe8186c9eda7a5892a72d41b414ab6ca72a729f50ed015a065809e9b7a5d603ab25f50ed972d41b6db25ca93f7150a56579b8a6378b5a636979689c985e9a086b697ca9a79c8e89da6865fb8ab6a0f2537a11a9508006abca7f29fa9b0687a8002a0ba08264b84560d3845e001e721a9ce99f9966519a1a6609a24e35ca9be03e9af60029bae00187569d4a006a512720a9ca99e9462868a24a35ba9ba6bc800a6bf8e9a38c80f68789baa658803ad515607bfad04251d96372a4cedc9eb4b404997468c5a7d69f3a1ce000a81263c843a76f8442111844a3b72d525edb54295c62700a9aa996a99a6509ad26009b8afeb5429401e82420048a69a99e44a9c565b48062001a0de628541a68ca89e978252fa09203590ce7be807e8a6a582019806a0d3801b82360038818a0424478e0e602a22a005247296da
def block24 : Nat := 0x10d9800edcb64002a39a8a68ef9ec6097acfeb2aaa0ea7fa9ee0d6904a865866e092823e0a89cea7898924a3c265f8ceaafcab026bf907272a836eb59abda06a9eca8c6ac4ea82847a4fc835a1a0271c8fd673ea46e881aaf6b58a3160bd8002000a67e95b29209e4279cabeaa268db20ce9af28ee9b6641aa45200ed94546f2067abbea19a6b673dae1f50ed0e1908a0d088fb8002a33a88e8e99eae0b7891ea3aa334abda00db98069be4159cbe6b79cbaa15818e739837ab37a9eea77a9d673c9e56789832216c65b28ad6005800ab30a972b2ba96aa58a95a144a49a924a4f291a9ea29149e726689b866788ae29069612006994e0ca801e0bd9b164bba11a444829e92e8112fed421955fa8bd9602115ae9b50ad22e68b3ab161a69c660c7993e6518006000a876939a45e913a50e6dea9ce08a8918abc26b19ca29309e1a7929a1a6bc9b76a769aee0c29ae2a8d86748fa6673958690fa4566f4aac6aefa86e0829ac68e382c6a698016000ab2aa952a52a942a4ea47a9369e8a90e9e5a77e9b6e2b299ce09995fa00ca9325afa64ca4e950a90c288b3a2b6abf868271383066498002a27a85e8dda4ce90d9e7e93d9b62a6d82ae0848912a37a64dabaaaaea8526ada9926acad1e724ab928b49c9e0ac80027189b1ea879b0a1cb20019cc272e8002a6fa9ae7899df60bc87f080860019b2e2ca67f18082dcb94295b262bfaad1ab3ea69a8d6a33a8c6a5fa886a1fa926679ac868ad8f6e70c9c36019804e012a29e5a2a2c640aa28e00980127358006a1da82e2ed9ed67d3a6069b9808299b9cb676d9cdea07bb67f12d160e46dbfb725250c6a43200daba2a12804ea3c9bea58f953e3b6a6c200941014c3a2f587139bde71196e687c8002a18a81a2e89eba7cea6d29aaa66a7d28232a1496fe341a8ea4fc80479bc2a399e460019f46316a6969b7b727a92d70e8ae3a83e6f69742edca94960124f8920e9ac920a1ca65bd96fa0448c469ab8006000a8067ab9f2633ba64e010a0039bae28ce46ca23e4f5bb6ea52500ea545682e99d9f2615be5c091b6543bfa54c6500cb94367cadc9fe4b5ef698380a89b5e630a9d6686a48a926a47aa6da7e2ad8a8129f09c7a00b9c8235b9ba2a1a9c1e70887039b8e72684465a2a1b672181f668a8012893963a89da62e3f6811a88f9efe57eab2e9f5aba24d1800ea2b80067c38c22999a6569a98cb6793bb67e92d9f28ad5a80e9ff99b6000828e0b3a6869f193ae7bb8caa98387728b5e6e2a67245c93aa1b7a6e581ce0b1a7069ef9ee6028a62aa472920a7ca82aab4a9fc80165799b7e6e4a89a1c62573970262ea3ae9ef801288d96228978fc2889894a0009ad20af9a9299da7b633d9ede965a64e97fa5f67139ef6083a7fe5c2960a71c8ce65c4920233aa8964e7870da14209e8cf299ca64a7bcab429feaba60019b86000868e4e69b32
def block25 : Nat := 0x1016a14ae46d1e2edb9fe4b619e12fa78601382a14ca1d85e43b43bc97ae2e2a3c298ca6227339ce6b2ea96aa58ac927669dba76a9dc67729492ed8542940118f6aad19392b45ac62b16aac2a7ca9ea3e0aa1a4e692feaa6a9a2a66abc2a909b02b89ada28f6a3d20ee9d4e754801a77b800e8ee97a68f8914600280020019df204b802220769cba03e9f5a7c6773a80e7f99df2a5181322cc2a5e814664c951a8528d0a9fea7ea772986e33b9d0e4d0877e85a6779801681ba72680da7c69ed9dc6a019fae77ba92e05880fea6129888b56686a93ab2ea972a5aa962dc954294182edba9295cf273982ac9a22945ac7eb3c80263dda39e022978a8f1912a0009586562a546a59852480061039dd2000a05a808a7b29e8a7f23809f9a053a91a2ca6a53814e0549bf21d960009d9ab188eea7ba815e0006a55a04e9c7a79e003b617a92d0e3a56094ee852a91b67bac6d852a7617a52d25ee2c8a93e74080348002003608b8002001e8e6a392ae2ad528e0873640e800a770a48291e9f0a61880020002054a8f6933814693f9916688a316a3999fe79f814a01aa93ea4f27ca99123fe9a1a0bb9a6a8c499fa4daa7628069d7644090aa109816a94899165d9a4aa8ce837a0809a7a0548b17ac568c5a4f693b9f266848ff6a3ba4ce9319f067bd99f64d9a75e8059d7243f90aa429842200081429139e7679b99fe28492628c7a51e00299121a62058a51a643975e928a33200ba862436efcba5497b2e952504f9a0607b839e97362d18006952a4629169eea6109bf60008136a36a4b204ca4e263e8a92681a8ca7989af204b85128089f826789af61aea2fa1af87160e6887e023a9da138a50a018e937a4d67c398f62a399fe693a44e05cad2ea77ad1aa75a9be449857e9419e5e7e198fa1379aee05e81fe923ad5e022819a0d7a17e456965294b817e068a3661318766911eb0ea55a936a4d27c29bee67da8d27ba9eda0009a4a00da8c27969aea0498b228a299da80c857a4f599b60e4805b817a8e7ad26a75ad12a73a9b615da4fe79d9e56588bb6d502566b93ce0e289159b3e000800688ea8ee823aa788012396800e8d8a35aad48006a46a8da00b974764b67bd9a3e08e862088e6544a09a934ac3aa3cac9e22da982432844e3499d7e705901a9d8a9f2d0e955485c3a322b42a9bab3da9b2a6aa9a2a62855a9349eea9269eba76082526d78a5e036e6638002a31a5369299bca0918667806e540aa2a930ac2aa3888a6003a3d0a3468cf8366acd8f2e3bbacfe0652108632a1b78fe272a801a00080028006a2da49e7b5993a00edb94426a8aea88ab42acb6a86aa0a0d99e627909e22747867a09282468ca824eac6ab0a9329ea25c399d28b883264c7a14a0b3a4ea9f482b60ae859e249e8f3998a33dabfeac39b0a41f9b02737ad72af981b67959e868c9ac5a0d184864ffaa16
def block26 : Nat := 0x17a49e121b2a43ab6c732a4002a2ba0be11daa4e4129c22571a336b7b885e8396b6aaa5aa949876b879eb65708006aa6aa4a00d9745616ea41a88ea219e7e3dd80ae74ba29602c80b6054a3f0a03252b8fa6001910aa40a8f208c938a39b8eda02c9d7e852d91b5d7e4198e02ab18e7a1e723c980a2072a28a16aa98202a80eec85d43b47bf801e7ae8022000982a0018aa1aa3e371a61ea0da15ea05a8f6a21919e008803a79c950a0d6994245389888342b62800e7649d960029e6e799949600cadb250a9797bb65082543aa8da74f82120498dd63b6802e009800193765fe99328138390a81a9fca13aa349eb2a149ed6090940e744808a00b84df806636fa816899aa061588b58a3ba7eaa13a198a85a11a8001aa1ea05a0c684fa8663c1b617b12d6438016793897f831eb598032e5450049eba7919e3eb6c843a546a0019e36431a8b607b81023788eb6002a33e852c91b47aea246159adb614a901880a600180aa73aa82a08687a78e3ea29820a80799024d1a7ee9f1a10e7a1a8267aa82164f89ce6017bb72152504b69b3a6c69afa6b600f9ad6b51a9f6b4da9e6a75adba02f82427a380060009e3274d9e36a9f879a9d3a028a24a4cc933678987879eaa555a3c600e8fdac54d92b531a742a2420b6a6b6a5ceb4da9de00e80020d79d4e5908a1237fa6ae7558f7e04ca47ea2391e243da7ae4518009902a914813e60fa47a4778012002800696ca05a83ea7b2a24a81aa04914279a800257e98267a3803a3c0a22272e944600f80421d4e43b81f21338efe64a8a72800e5fd93320068dee886884e3fb6e12557c9e224ca95e663584ca5838df268590e67ea876e9e42501a34e0019d92000a59e8399cb23c0a8064b88f06105a4e67a9991a29ba74f9d3a7ea9cd600b850c9e169659d3a74da4d6000a8767348dda7e78de643680138836009a20287c9626a6b852a511e4e190ce016811ea68a9a0a67a009542342026a5acf6a699d2a7499f960019cdafed942957ce371930a1e227899d12017a20653b87499e460158ff271d9cb69108106a1691a6003a99a830a77a9f8a7da78c83f263b97ee795b72504253b1a1e671f940ac85ed4b6db214a9256a203a982743a1ca13b9d0a43ea7c207884f20fb6120802ea15d00082c20258947a4a600e902a909844e4678fd603a80069218306aab8002a79a9a6005a5860c2865489b685a8df679390eaa0c9fda5899ce20349ce6000a000a9dea67800e95da0ae9d9a846542a7ee9f790e672d9fee3b4a9760fa8962aceaa649bf66fbacd2b5194ea0009dca56d8106a0ca7ba7918472047e6449e428578deaa078e5e5728dc61af677ba2fa003a9d2a64802e5d15827a8369f7a7d6c6d943a5fdab2ca96277a87e6d85eb4b61ae017895c8dca2bbacd250b9bda713a53ab2aad267788ac23d183b29e880ee750800678b9022a04814a0178dea
def block27 : Nat := 0x18e3a4961c9a1b629c91e64ad8772999a71e1dd9c266c4a69e47aa49e7ae870e94f878eb6999f600f93521fb2286ada2af4abca316520a606e7fdbb71482529ba22a00288c226deb91ae3eaf59fa6bcda10683b98a227b89f22dcaf7eb30acbab28ac929498fd22819efe3f592f6b1e8a621c59e8e9a598826c78d923b0a4be6c8874eb0da636ac5a6fe730a5de1d2ac0624887e58006aba9c529b8a112936a65271e97ca6be8a2630fa232299a4fa22e8002998a65a7008d3a920a18a474932a297af3294a989e2e0ae529c29afe9a49c621c2a5ea247ac121f9e281adaeb59abd6aefabae49ba7069a9a05e8db9fa63599afa293a19626d8c929a3af5607b910686398261bb89b4ae3ab8cabca7229f9abcaa0fa838989627889e62d9af72b2dacae948a51a3f189fa4baac6e91e8d620019e969a080029bea5026cd91be976871a295ac022458ac1aafe0019cfa91f9e9a26421c691c2293854591c29878866292ac1eac397860006ab480372e59867aabe285a0c626bab889f828389a2627289e2b2589918002bc3abbebbead46aedabaeae9ab9eae5ab8e4939862423a6de9b5a0ee421a69e833a0be41fa05e7f19f862808a0e2908c5e26588aa84f873a1cf874296b842e70d888aaf5801a710a366224a19e86987524d887564da8006ab0aab290c2a6aa8129aca0ea27e98c5d42d27eac92b20ac7a943ad66228a4feb0bac1eb03800a109a3b6289a49e7c2a04628aa4ae9359d1a0019ef66d2a4ce0a963186e229b69be29969ea297088ea6fdabe228d88ee00786fd876a70b8a2a927929249ba6469b39bee00068ea9c1e286a68a924adea23b83258c614968a2293992b637aaace9b39b5296d88deaf588e225921d3abba27c886e926887628788e6498a6829ae88e2269e973adfeaa99c4eaf987a2740ac7ab1c9d1a26f9b6e28c9d127459d1e2859b9e4498a362628a226169a4e0029ede0899eb67a09f0a8d7a4161e380318c9192a8502000ac12285a63245f927e930a48aab2856a7548863aac675385661e49d861e3ab566a3868fa3ea2839262103e000828c85e60008002af36bcbaef68b5ae9a42daeceba2a506a53802610cda7a91ba79f9e8240698d6636af22a96a7b29ee98329eaa7a293aa76ab78aa92b7eaab2aaaaaa2a9eaa6a14eae4eb9782c66d68002ac8ab1a7709e2e7669d9ead29f220209da2812ab9a109670a81227cf80499096b1dae4eb68ad9ab3eabf2adeab42aceab3242aabcaab8aadaab4ab726fda50293e86620e984e246c9e7679e80dab8fad8aac6ab12ab2aac20229f1641d807a42e901a93881ce633a50a49b802e003940a7738002aaeaa7237ea64a846a192a12a92a72d82c6a2c9efa7c69ffa7c8aa6209189958376092adbe0a080420019f160009126a43824e3a28e26178647398363efa08a188600d8
def block28 : Nat := 0x115b857670da9ea98a857a2e1eb1793a6989a2be1e1aae6a7fa9ee88ba1fe5c9aee6ae19762bd685fa6f696fe41c86922efab82abaaae89e0677fb06e345aee2988af561e096fa0258002000287386727f5a14e85f863e2c5a4e695c619fa2a2880a9c2a8e867a81380058bae9bf8002b58ad5a9799e064e5ab9e9dfa1be899a256149aa1e863a186bb5ab860019b2a9cb850e5cea9e69ed8026aed9f525d08003a77a86ea262896a252148ab12a86a18abb4adf2ae0b05e122a6121dc8086002a1b2000a72a5cda7b2bc0abb27d3973e003a00f973289fa2aefeba549539a748a6e27988b0fac364e1870a8a7a9d613f850a5cd97fe61c980a2edab7aab8aae083025f1b04e33d97ca6ce8b9e7f0ab5a980a78a8d48762bbcabaa01d8b6eb0c93821b0a0365ffaa1a61b8fb25fb873a9f5a4af9fe2569a756bafadde791b04a97f859617780da93b8006bb5ab8600c9dda777a6a6b52a5d677d96827949356253968a5a39ca55069a64868a1a08b9ba7669d7a19e891a23e88d860e737aaf6a7fa706182938600ca0fe8278946184a9ce177a5cad06d1a0801aa86b43b43f2a1a1000ab8a9e2a77a8969ce617789a7b2bfb669cafeb9a45ceeb5fe4b4662a5c800ba987402ea6019d7a23e73285c22ea2ad49daa99c8cbe78793229c2ae7aac89fb21a2a17a184a65277a908e000abaaadc9002a80865e4d68006848a0f2246868e41aa9621938652195865a066641686824d58021cc914baa11a244866a1a1866ea56867219d867a2ab6665afdeb4cad2a00fae46b8faca6af5abceaf1ab86ba3ac26acd9ce66a5af862a1803627c8bc2005800200021a9acfeb3d9cfaacaa1d22a886a282c99ceac687d59ed66748a9e873a50e93fa406bad801e3c2968e116a5066da800ab42ad02b3c800654d8002ad7a2262a986de83b99aaac589d4aea2ad29d0274999b27b68aae66d8b93abeeaf7ab8668186ee1e48a1220786f692b8aaa224886e21c949e098228a8a0a451a4427b1aea2afa86e2844acce7b488321b687f4800a5499566001acfab3a8002ad3a21628a89be84b99eeac589d0953a1abae9274f99ee7b7825d8a1e44e912284fae96add9eda1a68692b3288262e3aaf6abd2aeeab7a1ad869e278aceeb37a56a2a586a6862a1b2ac288b627f80067b39f3e21aa3da9248eee00b632464e610e869e2018680800292899ea27089fa18ca683990e68580298c9127686ea8549a161b9a3b21a8869e93487e498fe68c9bea2798a769b7acdab34acca87daaee6f38a92acb91866bf89ea76d98ba5518866692a1766aba3b61b6a47e00099161b786e21b986ea644885691389ee27c87b79f668eea4721fa805e9428562018800d935e00aac6eb17ac569018a46b248012993800eabf802ea79a7769bda12693baaee44b9c0e28e8c52707800299da66e7059bfe353a076
def block29 : Nat := 0x1b11854e0002123ac32a02a2da8b28482121aaa2a0ea26a8d6a1ba510ac2286c9d5e569a8628cc9c560d388179fde2259d4e3c0a836895a23ebe5aea6b0da076c42a1ee8879be200da6bea9f8656158856650f944e03ea7e6283800ab8480c21668006a15a84e8cb9d761c0856e78486ce000ac26a059e7e7a0a12e15c8676ad9867a16285821618844857a19cab6219d858615f85822fa6b17856e781a77e6ad86a619b858aad781c6ac62002a84aa10a32275a86f61589e061b08002a029e7279da122159866aad6866e15f857615e8bdbac16187803b2a51ad4866614a85767bc8572181856e2c4e157a76e9ff8696b038616ad3866215e857e16088338026836a23a9e6a792888ae1f252d6de9b76ab192e6a9f8002a05a80e891a2ee8cd9c2e4c59d361829d8650780da4f1a78627b9fe6121a83e8c39c3217c851e9f19d96019846e2e82b06b0e69a686321fe853e040800eb7ba66a99c941a4f189ea4bd809e000993a7f3a03e86080126b5a7ba80d84de13284d215d84e29ccac42b02a7629fa868a13e89dfa7367f78056674a7be001a82e8c196c6138851600dca945e62b00a7e22f7eb0d9d866bf8140ac42afea7da002940a4ed80c64b989da001992a7efa02e85cae1f712d6b0a7a612d84be13184ce132ac2e139a74e19d89da84fe7f2a2327948506a06a2f25ac850203d21418bd6af52984a7f29faa22274392f2758abea9f2a20287ca2928a0aa5a8c493fa02d93a22728462a06a2ea70386729e8830a0c19d72744804211284fa2776007920ab7aafc2bc5ae6eb2baca64fd921eb13ac4699da5f61f5865603a8152004855e000a7d68afa30e5daab76acdaa4ea8f9f1689fa24e5ddabe6af5864a815913261b92fa70aa1762f4aafeabf27959e4ebcca03e000a02a6058366aa4aa1a82986d205f21b79b722ffa0a209da3beaa3aa7e5458ffa60aa9b214a97c19c1e7c2a1b2a7db43a52ea02562fe85729d2a1daaf480069f2a2aa8be978ead8aa32a8a9f2e8868566aec985a4cdba57ed2d6188f6e632a12e2f32af8981e6e48bf68eaa08ea9c900a88698667c89f2661583126318f6a84a800f853e00691feb6aada2989a62eb6e93d64f989a601680129f3a7c687fa2a6002a776000857ab91ae2e9fda16e73f85da05ea1ec80c6173a01e85693de00dc85545d21649c5a73daa0e17aa7ee16ca1be9d785ce70085f69e9abb616e85c217c9e96abd860a171860e1848616007a8ae86467ec83b2ea2100385c2804a14e85b93d2172868a164995a991859aba184221679e8e74985baaeba1be2f1ab8aabcaaf09e1e159a6ea78d9fd21e8a9ae5ca9672a75e1a197ae79b8682af997ca9f38005a7b29eaa1e28a2a28289eab3aa90801218193ca01d898a003802a18cd0ca631840a600ca864478e9cfa62e739b07a9f1ae1e05a6bd79ff65c0a13285493b646185ae
def block30 : Nat := 0x1c5a8c5e001829e81093e6003210041f21f8a7aa039b0eec0eb032b72adc2b6cad7ab5caf9ac7fa7b224486561e48226086828e01a8b3dace6b35acc6911a436909b086b4bad0ec3c8816ed9f43b62ea50c8016b6ea03e870a1cafed94094c86502d00954036df64ca99f4832dc86121c6121880285288d78716b3b92ea7b09866975b08e241aa87c43b704661cb0ba6178002aefaba6ae5913a012b076b47a0ae6ee969a93f969e5be863291ce000a422c1c80067b48addab668d78512b378c1aad22b4491be5a2ac22828a4028b8acda1f880af80020002ae6ab8a43ba3320ac8000a8be8ff801a00397aaac9996e6f885fa67693ee87d907e2cda00685e2ab282aa2da65a292fa12e8002ae7ab8eadf911a7009116c15ad0e88ba0a2731925e5b5a4de420862a84d2135a21ab42925a900a17ead8ab528dc84beb348ab1a3ee0b2ab160ac8c06acca0b085d25c988599bba441ab6e0008006aada506b298802236a8f891aaac28c03acbe171a2de6f09606a1fa3ceab980025ac84d680684d209485a79fa20c682be1daaa27b006b2bb07a009981e00b92a200698ca9f398d6482a15e003aeb200096de96d8006c19ad86b5d96f280aa886a1fa3ce8cba316633aae6ad9ab06005971a47596e250680122d22b3a917a8f8ab7aaceab2a8c8aca21ea84d68a0a1624f28a3791d2646b02e621a4b6ad7ab4e7eeaa1f652d89ea0624f0964e40e88509f727ec879e19e804ead5ac96abdb082bf5ad76b59a86e8efad16b4396e2ab598bebaa80065c291c65b4940a0eca7684090823e18ca966b04a0b0a00a00180026ab98d66ad9cde89e802a7d98792ad2ac8aa18a3b27daaad2ab298da1b882ba85e93ae02d657ba4d642aa162ad199b2212e7d79f9e1e2ab42b20a3aaab2aac21b69bd66f79aa646c99ae12986a5a7867fd98e632eae8a00cb870684aa9ea2daa28ad127deab32c02acc20a3b06e63980ae7fe990e4e6a7924e7881ca0fa5afa60600992aac18afb6b55acf60079bd27fd801a005800a812a266000a8562be8006bf1ac6e281a0fe1f6a4beaab80460108b1c9f668e69596aaea15a1b282bc83fe00caab600d802e16e6094a0ca9e2a84a590afba00fdb85703237392521afaaae0098aea00a802e27da4ae00d8032d87fe4b6a9a1f7a420a246423938221067dd8006277e7f6919ea0d919a1bae7f49ba61aaaa9a004a37abe8ac52b12a0da2b587b6005aa8a006801e27880229268002966e5ab803eea11000ae560cea0d2be6a82a8b2918eab8ac928e2883c9b927d89186ac1aade60ba38645eac8e302eb48ad1ab40968e8108b2a7f09f5e1a6aa8acb8d43b6366be3ac3eb0da0c62b087a2832941b6a72a7b832a761f90ed270b1b61ca991d84968002004e000a0f2008804a496a0fe51180266e89b9e15baaee4c3aa86aa9803e8d79966
def block31 : Nat := 0x1a4eb15227c95ea897a3ea8ee88b2bf9afde0a5a2220949c1ea6c88da830ae72b8ea83aa8888d66878b93ae0ea4da43601185627a6adee8f18016b0d8006891a82666287d2211ac4e8bd8002a6b9f36a8bb07e1fc87b28ffa99e20989ee203883220a88361fea9e6b7d86e78006144a402a12800e1f78a59a756228883eb17a2fe8bb800a8ff8002a6982967cb910aa899106b858000a842142a1ea8179f3e087a82682362088c4eade28309f5a000688ba80e65c87bab0d8002a659f1ea85b15ec1987da3a3879a8f9a98620389d61e787f678a88122078836a73883eb7787e21fa881a82f88321fb883a1b8613ea83221b87c60048a53a73e222ac46000a98e09f9f16a83b05eb7f87d21e490eea5f880627390f2788880a8b9882220b882620d882a20c80a5978e713800a219a82a96a542a42ea18a11fe878621c60088226c27b03e1fba85e99f8ad2a8787ea2d82b5c803a01a80062cb6b27b116888855f959a000add2001acba8fe9f4651ca9f2016b052c86800a0039efa34f8d0ea5ca7eaa04a1ba80ba20a7c3a7220048a6fb126b75a03280ab10e886a3a68dd886ebe6a1de811a206003a71e2dcab2ca3f27c6946a014b04ac84801abe3800200194ee34c8d36341a7729f8a80a560a026880a9ea9c69ef2351a96a7c1a1b207ca818a7b6a01830e0516793ada28de800e807a1faa48a712002a9e27baa9620009efe86a8006a00b082018a892002e00c807600d803a00f8868a7fa185887e1e487da996b0fab68a0827c68c47805e393a7c627ca64b805aa749edaa5484ba9fc882e1e1805221da882c1c860e1e287d2994b0f2b66a07a7c482a19f021ec992a1409e3ab6380568d99376a73994a7b5882a1e0804e21ca94ea1fa196c1b860a1e187ce993b0eeb65a0767c38c6bb1a6ae8ac6ac9f8072001831282d945a01d826aa0ea832216b02a565b1f20008056a81e2d4ab4e8010840d001a98eb698002b8d958aa09802eb45942ebe28d2a88aaf6a31f8a4680264f0af660018b65ac7e009959656980560068a60a1a2c3aad9a7fba1ca8029d36fed54097b57d0ed01088615029b8d532a432e08612d7ab18a3a2912941a1df98f63398c85942d1329e02bfdad56007b1be8cba996919800e7a7874a00069fe8c85d42db39ac56bd8b0c6b5dad6e29a855a957a290a7fabfab1b200a8006a34a8ca8c6a34a7438002a56b0c2b5c9fc62028b599df28e3a436003a9869159e8e1f8800620aa906a0da14ec0985c21cf8786981b0a6b53a02e7b18009ad628e2a4321d998de12da19a77bad428c6800aa60a4527a287de1cdb6e950252088036ea15a0a8462c0685b61cc877a97eb09ab50a0227ae8c2fafc61ceb2228d1a7d6cb5d43b772d50250a962184c85502d96b532a476ca2c68cda18ac1f8a4ab092b50a1723ab880e8da8c5db15a9e1ab3e
def block32 : Nat := 0x1076851e8a3e06b80422a728e9803a01b8f0e07381d28b3a9ee4ca9a69a4b60ca72184a5b8176b979576b73b0dac34b23ebbbaee639cb0b22f88a82bdd800ca873561a000844687a958e06a839ea5ba966263a95e2f196ee04d8abe200893ecc0a92eca6b1e6c77af76bdbaf5e0f1843abc9af1e0858ba8ae9aba4813a00b96ea546a96205aadcab70adb2c92af02bbeaee2268836e8628bda0dd806a6488003b2a2c7db1eec53afcebe5af36bf1825e000843e87895860688396a59a95e261a9565b5812e2ad87fa24db2faa49b292c77b1d6bdbaf66bd583ca0ef8432bc7af160838ba6ae8aba0ae7204c8002ca3b1da08daf1a924a9ba58498fa03e96de78381625b4a92208f90462869456007818a2a4e00096cea47a5e68e0a5de005aed6c83a4a63baa31a2952056ae42556adb2b6a80f2c2fb222bb4aecabae8bc6319b08e14da000842e87495760648386a55a94e25db146cc3811ec71af5ebd5af465ac822a631b12e61ab2eaa45a8f6919a9aece4899282ba32aa5182562498ba2ae82b9eae6ab988122005801253aae3aa54a94ac5096ae59b837ea908002a868026021aeca202a57f817eaa5a496001aaaeb75a026a5d817601c8021c84901c8076320ebafa11640aa18a27f943a0b95328416a309a003aa2e729969a035813e28fa69ca5ca970aed2bac93be40789729368cc1b2b2c05b00ec01b09aa8980020062b9aae4ab9080020006a7d8002ba9ad8654f812604bb11e59280621ae2aa8b20abb08e86200289c95d605580bea9baa2691ba43e54d8126c73b0f604796423c9b3625949672621750b4042aa0b1eaba6a0f2a6eb2e750ed8589666a938996275a73e0cb6218401a004aa2aa8b943a686e88eb72e5025169815e03eaa2e4ca90ca8218424fa116849b69790edba6800a001a296ccc8736304200293f20498a22800e0058122000e04780de0a9532842e60861093a6294ca913daeda54097026a1c82422e4e7ed929e1feb6d790ed15b8102030a62d4ca90c9821840e994ee04282fea33a8c6c2f95ea0beb2863038012395a996a698002b9182ba82bb00a2a229189faa002a9d2000b1aa944aa5a1f299de90cae2a0002a83a42e1f1a82631b95eea918b8895ee675a822a9487c2b94a422677a1ee02da885a86e83287be909b16eb87a1066749fc60a887e5a20655aa28e61480eaa80a9ba900a3d2c5ab08a579a0f21f3a3128d4884222283869e688c6234934a64dac82000aa1ac60ae32822a95283f9602a7a8c8eb8088e2bfd82ae64b893a64e8932b108b99ae267e3aa0e913a81622382b224d80020ad82ba0afae46a91aa36a119fa222680b382d2a8ca8427e788960786000801bb27ac89af8abe0af7abdab282a6680da9c48042000800e837e53180e20b5a8a6a2788c6c2595c20b4b25e5778be60008000aa02c5ab07ab86a07681b87b6
def block33 : Nat := 0x1bebaf9e8c5b392dc9e43b48c2edc94096312916914a0a882a6033a9f24ca9b7c932a6a7609d836dc8610ba72184102961ba57d0ed8d9a4fa0026145965e09e846ea8faa36297b22e58995e6cfd86fa000b3b2cea8206cabb03e0c499ae5e6b216a7fb47a0b1aa2e12588d2340acedb112c408a665d5a8b235e800eae8ab9a974a0be7ee96a284490febe6ab12ade9692002a462ac8ab1aa50a0c2000abca5d88812a6687ee9e0aad39fd64de8002a7981be07089be252828688a284687f229b68258806aef9fb2ad186a6a7783e61ab86aa285a0b61fb889e32f2c80afa2be69676914893e96ca59a26c8b7a22f800ac5b841e000afd2be2ab6aa50800eac0aaba8d883da87a9d56ad0889eaeca9ba692889a2aae00cb97348ee0f4a3ae753a3b6ace8382aeaa9b20df885e21be221afc6bdfab5e000aaf6222a35696fa1de224aba6a6b9a3e223872aa33e8eba4f2aca883a26488422128852213afb221aaaca27e8bd3af46bcdaf26bc781e6004800209f9b4e9a9b2f6be9a3421da8007843e5ca976ea2284aea84b202cf2800aadeab7296aa6528259f9259ea0ea435a07abdcaaeaad4800290ea3beabea3ea826a49a00d803aa8e823a031803e010800795a6ba5802aa8d8236ae780c2cbbaf960a9821847f604ca50a04b8cb3af7690b800629fa0808452580ae52c4d8d0ebd88126a586ab9a56ea7d971a10a964a0019596219af5eacfae7e0daaa260899c8e02ca4d6043803698c532a4010803ec4eb132cb5af8ebe1a112860a32200aab0e437ab067a8a31aab39eca1a2801a08781de0088026336ec32b0baa1a8012b92ab5aad4a58a58081f281d9f72596a0ca42d81ea5c3af52ab2b1e2acc964acea8002906a39eab6a8fa8f2a07a91e8016006821a076801e008839fa9768158002adf9f72ac18666a6783a619b866a275a0761eb885e32cacb0b1cabdc87d623fa4ca93a820efdc5409410a08382122fb27d99556abe9aee196866219789ca0e687a281a885232a6bd3a406959aac6b87a54e07796fa58a802ac48b11a009b2bebddaf6e85aa30a004aaf6abb9e8a8c0aab611c9eb2a39bb17d0edfec540941fe06fae314ca90db82184589a0b277eb71790eda35bb71502507a81aaa8c532a42ea08612b3ea51800e1fcaaf60c4af16081abc4aaf2002b292bd28002954aac2207a2d60822200a09670f9442dba954964fa29880aa2b2eac9a93682480029319c368b799c68598816009e02f80a606280b200ee0008018b30ecc1ad02b72b3de000800bb1eec91b166bf9b3d2cd38002001ecb3b222bf0af620a2a262000846a88395b207383c2a64a98a26ca9825c0815a2b88826258b326a54b2bec82b202be6af92be083f60fa845ebd2af4208e8bb1aeb6ba9ae9e05780165bfb322a53a616981a5fe98321096f02bb6806a41b8006be4829a89482a28b5800293095fe00395faa6c8076
def block34 : Nat := 0x1866934e59fac82cf8b2f2c5cb082930b55600385f25ce8356152ab1aac48b3aac296c22a88c6a26b87d615f8572186aa52001b4eaab6b48ed2184460deaf4abb289b69e69e96c1c8002d15b14ac4e88aac9f83da1a860de8620989260b853e61bac2a5d78e529a6a68298ca5ea998a2be000b25614189de112ac9ab24aaa286e8b4626ca2562c48446c1aac5a8b0a2c695c89b62aeafaa2af89ce27189ca0b66c2b8456b25ac8eaa7a1b62d089ae8948b0e113ac568afa2c295b89b22adafa62ae89ca27089c63042c0eb02ac08b0120b68006ac0830abfc9712bdaaf5a0a8b26ec28b3bac76b2ea1425d0ab1366f38542152b24a000aab0a7929e0a77a9dab3e2a50b052d119e7e2d6834699095b67bb8006c48a38e8e495ae0d2834e0d4a9f64ca9ac980b61c320db861998766048522614ac0e5d09752552a67eaf7a66699180065a38b4ec11ac1ebdbab1e0c781aa081802a0b6a556951a2aa00b9526000abf62a4a19e88dac7e88fb08e1a766f3b0c200b80320012cf3b086c1d899688baba6b0d8ace003b23225ba2527b7a4060b4a9b60b383160b58c65502907e812e0093215401aa8d932a70320c982cdb02eb01800a2c62a9aa182005b72950250bf82be07a81e63382c0aa206ec954096af60bd82b6077811298d532a42ae946a5220b9721862fe03a81066929ba2c25b29750ed97a532a49358002002ecc5b30ec61b09ec57b05ecd9b286c41b422b87a13a77fb4f2d1baee6d3ea8feaf9b3aecd5a4ba923961a006858e8cc96d60bc84e6aadaaae2b5aaa660d827e301894ad12aa76c2d851a143891e0cf91aa689b3f2cd1b07e004800e00daebe002ae3e00fe9456ff2b8083560d4882a777a4bea6b732a49c6802ebfa83be2d1890e87ea90c85f60ce93da90baeae3206c7fb1f68eb87e667784425639dce7c4aa1a671a10a72088e6a6b532a6e260708bf4afaabe8826a020803ecf5b0cac308002aa4829abe085365a6b1fec7db09a3698ba6c738601aa569c188febf5a34e462a3520438006000a5d68eea54e55fa4a200f82e20b98046aaf804a15465d5803a0b782e200faaba0128012bfa5502505182b22b4e011b3c2cc5b30ec9bb166c3bb0b6c2bb13ec15b04ec39b3f2b7baeb6d328022157a3025a982c212daa86a9f8aa6a9d97f60938bd6246b41aa9185c2cbfb08613a84de917b03ec0d8016000a7060c8941e0c5ae2eba7a41a2409eda74082fe76c8cccafe28b288ea0028002ba2956618e87fa0e5ae0a0018507a62e91f85ae26ea00385aa004831276980fedb7864061eda9028ff83068feae7aa1686c651e85ce1718c74b1ca1eca46e7b0940e0c2ae76cc7afce554a2b623586261f9a37a0e0adf6766b6e390eda6b832a4be6af8abe0af7abdcaf6a08c80025f4aa5a098af4a13f9662bacb1c6c6fb062bf08b6e35bb1962a1e9b995429b7a6d69b3b326bf5afbe
def block35 : Nat := 0x1996a7122da930e1a580a6b2a80c2008802a76a806634feb83adfea37a95601ba36a76997e6000aca65dc839ac73a7a6000a12a8c6a321890e005ac9200d801e019802606921a5b246b7da8d6a5380668d89d9e5f78002b27976a0e4b1c69e780c98321c8610e6849e0088c7a002800b8c56c80a8ca35e2ccd84969bf8c7223eb6d08425c42ac8ab1e844a973b42b432584210e19d82006800eb5a865a312865e0058046001adeac7aad0219a86660a97218466a00e809631ea8998c46b74a5a9c869312a33a00d808e066619aa5a2b72801286a721a633230b8c3630ea9ced0ad30f802e020802a0032ea55309b1d298a542a403280ceb66acca57c9316d3ea7d23a7a40231a8c5291da442b2aac02b588318c861d33b17675da60a981a6de9bd95ce022800a860a77677cb3527619f462658320c86132e8092983a42b71be3657a92d5c48cd2021ac460178156075b65f90adda7e42b5d3ec6da73a65ce90ad73a942a71da5a38028809e0073212429cc8610873218431cc861d71abb6ab1b56ad58a61084255f4803ed4bb482c88b21a0a8721871be139a09a92f800e4b48996002b1f6137b65084255f0a8e2616a9ee14e930da5e20049efaa21b1361762b34800a0076c55804eb4fa866b9da8a6cd0a2b6c218042eb4210967a21f2b47a96c801bad3e4aeb49e25fa3a67aaa41ab419eead1da526d3ca5aecce928e5c48b7eed4210972e750ad4da8032208802a87b942a42b6cb9fe4b5486502dfe4210942a14861d85e42b4012973600892969d48bea007b1bac6882e1c86112c800ec5196329429642739a1ea50a9853a92b6cd6d6bba508425001b4427ada57a96787f6cbf800dad1ea0bae3ea1da28ac15b1f614e9ea421096766589b43680ca56ecbc87da2c820068009b146c418776b3ba8169efae508425898b57a5d4b032ba42109575eedb53297ed084259d1974e611b657ed2dc308b37925ad0fa7168d18bae8eea386001b10e57e8dea72b9086a42dc0e97427509d460bf29f19746a94210940009666175e000806f8002009e000800dab9ec71802218b97760e48586ad5ab4e2ddb3465bf8812007b526ac5b4c2120af86d20b3cecf1b156c43b106ccbb592ad18ca616e8016d24b3e6c61b176c47b116693a412002b0fec2d80325d1db22a7d2bdaa2f668aaf02bbca3e29c4b0a22ea888600db94355fa77296027b2a68e227a7a4a3e6221803fb6552e7a86622eac6618e863ebd1a54e53094628f494668f5b11ea7dc43a54ce57d94ca9a080927af8000b09eb1d83da9cf895ebcba61e9f39a12226a68aa6cab2ab41ac32a46668c862998526139892afd88f2c25ac6e9ab88e68718012b27a6ce23aa61e985a1a646e9a0ab31aac682e87b2306ac14b03a0c080060008001ab260cb8c0a5cbaf7ec988e3ac2389eaa792c22a3ca219b1125838625984260f9882af988e2c21af76b17a69e5cd88d686d831eb23a6becc58002236a60e981a19646a99fab2daab682a87a22a3a8a7984aab4acb2913a0a6a8cac3a5df892b83b72de190a8ce2
def block36 : Nat := 0x1dcdad26db68016b6f8002d6fa8ce18e8c66b358006b2c282a8bcaba4800a36886bebbaabb2d90b6729a3a61e98ca8f205c8002cc6b2da252aa2a075818664e8c56689800592ea45099ce421b90b593264881b62809f56000eb6f83da000b2ce10a92e2da4b386cdfa62a983a626a41803e06c8002aeaaa609e6e072b2e2648a9e2000690aa69a0fedc785ce2ba48142d7e8078881e0032102414381360008004b70ab3eafaabecaf9aa8a8021cc95da8b2aed85b2c60528025084dc8c813ed9da59e987b7248425a19a61e97783b2ccda1cea4ad5a7b35a401a5fe97e8070b6fedb9a41e04c804ad98b5b6d01b356cd3b33600a873472f2cba809a186a1ce97c8016d66b2da001b466d178ef6942992200683fe000acf288ca90288ea282ad2a286008a01e009806e800e03ba08eaff9cde022a56279aae4e799806d8006d1fb08ab3a800a03aa08a9bd9dba736a55eb92b5bac98a6f236c803205dad4205a803a0568dce054a852a7b942a439a01ae998a232b388298c861037a07e9ba9cce954ae3e600b5aec95ad369b98dc2057814e00b8b7e8012628b44ed11b46e8828ede450990a421950b43e2000b27eb99a9468f79df20058067ae6ab66a4de939b5ca934a54675dae3201dab2a03483298861b33a20e885a25aa6b942a5ff60192002b2aec9b9866b95a9368b4a3ceb3180c6af59d96001a7fe788b59678fb45a9b3a60ed0ad23881160cfa260808ab45a9b603f8061ae52d6ca4ba94bae1ad62b2329b08006d13b05ab2e80ba9b19d8a360bb615025050ad0e03d811a001811e049805fa63282597d6365acb2b42812202c80f29afb61f90ad185eb7680020172008b54ecebb2c68039c46ca385da3a58d0e000b41ad04a4f692eb26eb95a9368f0a20e0fcac9eb3f8126016e003b26a5d59766b80b5729aa8002028aca233ca2123d089aa8d6604a812283a942a411ac6da83a6ceea0797ba015e5feae42a48a2068ebac92024a69e000a99a0268112782acea9fa83de36908425048a88ad87ea4b75569a38b688002014a00ab3f2cfa801ec99b226c41ae0eb81a846421750b6382b60800ea3aa8da00f8122002adbab6c8002d62b23a1abad521ae86b686a95362eb893e1afac7a727acd203a807a0149dd20238050ae36a41a97e0feba986282b1c807299fab82009acca24d932e9eaa732d50a67a013a1afa8fea5da27eb1b806eadf802ab3189329e9a7967799df677a807201367cd8258c861019ab7673cb550842500a9cf62eb804aadf6b49964e91aa4728b1b556ccfa3aa8b0a45a917a4769349d02b6f8002017ac5e7caa19e871a286868a8ee4dd9f1e17b8049a03aada9dd271f9d067759db274282a0c861031806a06facae129abde32fa4a6925b21e0e8ac16011e013b23ac7e97f2b78addaa06a342897a35a8d1ac5264e805203ea65ead8801a005800ab648002d58b2121a1ad2a1a4868eb6cb522
def block37 : Nat := 0x100f2a60a9529a998ca093817e6849a0a13f80b480eee01b50ed41b80e08eaf2619985cea5fa94e94b818a8348126067801ecfbb3aebe5a9ce93d801a004b57a003af460028daa417a642a9f80a6b77a44abf1b3c6cefaede966b4ee9d3808e024856214a8096a8db42a402eedbf54b435fa4c2bee8037a77eb758e5a98ca57e366a12a35a8636166ae4ea1f8d720778dcecaf825235d80069bd8036a4e69938d9635d995abec9f2e92e8e56bcc8d6618ca77a165ae4aa1e8d6e0768dcacae824e35cae9f50ad9bb87e381de381a4cab70a41687b8033af7ebab97d6db7b4c69788e26d56b5524c4a5f29e5810e9ef800698d8e4ebc9a192a6b973a6d8a781a38600c6cf7b3a6be39f8a3908fda421a50b504e019851a17e81d2b8d942a7d508425ed9f54b7b6bd52dcd2a63690a9028e02a808a021ae4ad1c805e38c8e2e001b64ac90af3aa56ac02baeac9a051a44633c9126a90b3aacdaad5297f8062a8c8ffad348002d14806abdc9bda2fe9bd21338066d88806e01c80a280a6b67a08a9c680de055ad66b659e3e8eca04abddaee6cddae8ed29804601283e2014804e015806201a80a180a2da6b43acd2b7a2b9ca1321d1b492bc6af72b0eb68adb2b6fa9f0a7169d0a6a600f803ad028012ce8b362b268a8abd0b05aa8a825e0318cea6708162000b51e3ffa2ee382adbab6c9f3603681fa78bae127f3947693c80a0809e8f0adb6035800278a9fce03c8cda08280269fd67f1a03e93a8002b82b26a51bb5467c0802581eeaa98202097a986334b31ea7c942a476a008a89a008e4d8a79e96d91bad44807a000b02e9b1a69ecf7809b808a001b3ba98686a6461a6226548df2b6880c2000adfa0d1800aa26b53677e9fae80b802181de080822a5db9fca399801277d801680aa88e0082ba4800ab7c8006854b90b7236651a68ecf38097b526d45a2e21d898aeb6483fe0cd80b2b40a6127e980968076073800a637919ea21a686377b3c6b6381f202b821a7799fba806a9f2d0a9a1e8369c861006a093a2d65d4ad8208380a20799eaacee9f9699ea602bb48525a90e32b80918062d22847ea4ea90acd8b3228dd8caa437a046b42801a974b50b409677a8861d0297e584ce7ffa62d50a9ba580120da82184016a8cb42a408b804ab7e8016d7ab1e2bb6a90aa3eae5a039a3e657f8bce32490c6cc2b35acc8b4b6b489086d42da73b61ebc7af0e91b8f968e8ab9eb4da9de03d9b86b57a02ae542109437218e16dbb72f952d2e2a1b2d0a9116b5ae0032cf2b2da830aeaa0028002dadb60aceab3a2cd0a64e39ba6327a5a64ad37a92ac7aaed2075ada2cbc83fe4c18062002e112b2eebb3a90ea699e9291581eecc1aa4ebc1a9d67a2ae7eeba540944b2b66ae3a0408d13b43e110ae36cb9aec6a419e8a913b2fe12baefeb9d9e820022911a6b60079a1a9cf9d02bacb61ad84b56ad4eb3ba968b7cede9b72200a80808162059816a
def block38 : Nat := 0x10c8abda0ab8392ab6a002d18aa023b58596a7d942a407083a6c1cafa2632b7d2012801ed93b646d8daeca437a88a71e9b0a080acd2179800ebcc9c86542d000aae609c86e6bb59efa9bb81f603ca27a01bad14ad2abe0a65208086e222ca27e89eaeb65ca9001800e01b20c2aec209980f6ab6a412d12ad2207880fa07e857e07f9cf689d8869d029bad942a432e88610386068800ecfaaf120b981b21ce85d600182fe028a756ab09866a0eaa2ab44b64ecf4aed222980029db92c2b628122288e898aa3689580df9aba2a2aeb20749fda857a256000a832a88b646897b34a9d992bab60811a270a3cd86bed0bb006cd5a70ed90a07e81d806482ea00380020bb80929d19856a84a766157a76a46d984ed38aa2aa2092b2821817e00480dc8a7eaf1aea60719fce000aa0ea85855a06f8f36a1fa252a89a246018a9bf8f2ad08affaadc82fe39e8002bf0a2428918f229c081ba81c8556a448d35a69a0c08f1e036606082ca00182de020a7361ee9846a80b4d29d5854ea86a75aa1c92a281d816ea7db42a40d69a9aaee800e6cc82dad048f223c6a86aa2faa12d3280d68176a819c3a08a8ed6ba382d206b9a96000b5fab9fae8670b82ce7acaee602a869e88ca6a601723c4b40abf880020b2aee21c2869a169a91284da6f288ba6ea016ead582e20028e5e00380d3816a0ab82b20ad82c2acaab52cd2800628c80d1834a059af26792a782d84afdebf5b0deaa3aa86c4db326809ae7e0b0aed600b82be119ab4e0b6bf5084253948002d228a6674f9e6e78d992a1d980ce21f250a9a3e99229b680559a22be78066003b416bffafeea8daadeab382320c58002c0b80061b3a9b6384807694dafae377ad088dee7df8e0e9eca99a014ec09aaf6adb8226baf86a6fba540940667da8e06cf8a99a032abfdb036bc9984edd5b7860008ec6be7aa2e55d957299aa80e900ae4e882ae5e0a4817e7a0807a1ffe802a832a2499e600e8002032204f8002d72b5c2b91a6a699ab41ec01aae69778eba8ef9916800ae56072a652001af7600ba1be41180c788c63a8ae520b632184022005b486000ac9e7a3b0de0132003b75ad0490ee63f8306001aea2854a90b75d28c4a8723b38e86cf19e3abe79dfa012a08082c60a1802a9b78726a68a78a1b29d76b7da42a4048afeaab2aac20bf8006ba4b2fad71a306a19801639e9de678b8bd5a986a6da63239d804681f2ace81a6008aa32cec8eba2f9a992b7d942a46b602f6044a9a2a5c9bd63aca6c639a98eacea826e989819ebe0b0babd2a1924068002cfc98de77782ae9a482aaa2cae8218e8043afd6aadab2e08b82a6770ae7e786bf69502577380ba810609282520b732186e0ab488e560799a1200381da001b72acf890be63382d60a79a1a097be5084255cd86fa752a75e00faaa6ab1a0b58186fa421095a16a83a84ece38bc2
def block39 : Nat := 0x1005a6e6ac8a496e26b6029f2a9d2cbfea9a6502fea54297553a8adaa7bfa88425a71ad6241b8acbaafe001a7b6c35b5d6000b57ea01b72a23a9a7aa038c58ac429b3a7ea28229fba8069f9b722b0fa7fed5d8dacb6aa087421870c6ac7aaee9e9a81a9f9a7fe9f7b71adbea7f6dcba52975a29fb80a1879e00080758ea2000809f806a401a66e828a56ac53a162e29b89edf5b7a6d89b546e42a91ee8aba02e5fa89600fb856da9b67ee4c83d26e98002027a001b10aacaabba985b2d08425d4dac86aff83ce1f7afe6045609cb86ad46b512a5d8006d5cb532e0c8ba2c2a842e8d49b92be282aa7ffa1a2a6280020d5843aae08f7ed4281149b7e0b0ac3e0cb8292026a113b11ac129972e1e80f20028c82a4c90124e2b6ee0959b7a00182a2be0b322923a4d6dc3b5bacb8e95b4098a2268689b8285481628558110825ea53800e0a5af76cc58312068b702ae1a4bad3dadc6d6b81a6916a9a2917bfb654250edb6385b9e0a5867ab6d942a467e024e793a08ebd58006d67990a0eaac86000810b80ce0e4810a8246db87329611e0e2839e0318108823eac58616ab99ef6ac9b3ce1eda56ec1d82da002b0ce9d6a5da9aba6aa7f0b4d6000ab7eaf1ab668c7b4361e98ef63beaf56b03afaebe78f2609d838a00197fa005a9ee3ca8f2e0ec8012007801a041e08eb952887838609caec2bbea72e1e88ef23bdafaabe68f220a9610857f2003a9e63c88f260ea800a00580120232105b82ae08b4dad34a936692aa92005b4f23b5b0da000a3b6aeea3126ec879a3bb8ede3c3af4ad0aafa2be4a5769ec83a609aac020c78ee20df800a00180120038104822ee51a2120de8266bbb87963ba8eda3c2af9ebe3a5729eb83a20c68edeb73d42b65adc869a6cb73a72df50ad03febfe9646bc88366000a2fabcc9f56094814e03fa051a1fa093808483f600fb7b2ceab0a2ab4aac21e282ae96ba68299f97c6d44b4d27e5b4fad48b4eadf4b0baabcb7aa6b0b7eac3ab0dac12b01a6b7b05a00c8012e44b77ae3fb59ad64a2668929162a72a98a5988f7a003ad6a7cf800a1de8ece3bbaf92be0a5f20e18260c421c198136757a0e9c8692b969d69d5674b8080a0be7b98f3697ea0ae74ab77a742af8a763872aacc807faf168d082b2050b72950a53d9aefa000ab4a87780f681f6e38a24a0ed8638622a450ab22ae08006b529d423509d4a185a2b2dda810e458810a06aa1b6d0a901ea82992d2cbad54b65de048a0ee90a975b80f081de085828eba9810a1d18e9ab4d9f0abd3a5bec358ebac0db3be0d4a87e3a981060cba61842da00a76127766bcd807483b6df2b71adbab56ad1eb472e0fa8d6e55b8d27f8807ae15b7aad7eb54ad50b53ad74b4ead38b4dae2183266be806a9fa800ed34b492de48b02c1eb06aad6b00a0e39ffe8aca7aabba820a001b41abd08316078b3a2d9fa0463a3bf6d5025800a00a1a2a5e61bda0b6a5ba00e01ca
def block40 : Nat := 0x1c06813a04d8001aa02006aa22bc18002003aee6dcf80220028018ab0ec54aa9a03e60028006dcd80020068122bb7aa9604bb00e04a86aa9d9a6a7b5f205be729aa1a002ab4abbf9c3eaa398be87180ff801205bac1db086147800600eac56a9bb7ae002b882a7a9d12d818d2edcb92096a06c40aeeabb4b13a86eaa8201022b4b08e859a372001b0d6cdb8036d95ac4eac38329cc61af4810613faa7a03c6eb3803e040aa76010a1aebfba2563478016e1c801ea978046a4da9ee35e28d7b86e99aaa5a0a84218692e842950b783e57f88e3aa22b0f801a0a74218400e039a47244780355095000a846acba93a7da80eaa346ed5210940061c4ea319f5ee09a92ea448160b03ec138012139800a0018cb8adc2d8ca9c2a428c27b33ea88b626000a90480ce0b831085d76a8fb04e825a91ac81a8fe887a9b60038c70a7f2c10a8a20a873186912030b1fea3daa360a8310869aa884a0e548691c460008155803e591b1161e4b73ed9db636e4db216b15b356c6bb1969e7bad60008001acfa3eeac22b06b61a000b99ad92a9e68758c91ad168728046036ade0b77a036b17a3eb802dd095deeb00ea2e93e64f8a8c69ae9d0ad42d4f99c86d42ddd7b74ec4bb606bada9d2d4addca8012e2eb702db6a3aec88aad2b58a78e7a28c590829051a0e94869051bf948425da7e52b41f3b016564afe68908006d85a7720a98318712a9e1a2e6019a27a74ab0023216c81a69a9dcb02ec5f94229dd836a0c61a21805e0516146a75aa729d2ea94a016c71b17ee4bb926db39d2aa2dba36887804600bb636d7d9beec99b1dec75ac16cc5b2be9d5ba96df2a7769cf801eca3acbeb2b806a3e0ab86addb91ea95a58a002b95ed838a822a3a57e3e1b7c2ac38c268adbb2a50a5000844aa78951201bb2ea01a80cbaf56a94800e86b8012b738143b202b34bae950a58aa83ca3ddaafe000843ea759506018b2de01780c8af4aa91b553acadb3dbfac8425b6c8e8bb72e021888eabd8f62befa86a00d801a0008b1ebf7b0065b5a6725b4b1eec63b5ee869b106a71b716007a66a0088c1098dd4869638421a674631b6c399a0e421b916dbfb15e7efabeec89b9b2a5cb13e9da9732552a83247fa81e3d4ba4ede4b00e5cdafa62ccb71e01d95520ca83185d0a542d2808021cc49beea0928a7b13a0dea9aa317520a401aedb5209683621aac2b9fd2323b6cee91b792de0a72e005b5aec65abce2958032e955dba542943c24f3805a414afbe0159d0a942d4f3980a0c98318552a318420a4ae2a62afa285a969ac54969604bac61b1c6c2db8e6e45b6ce010803600583ee52d8006e3fb5b639c9ab2a0fa97a4a4b762a5c82f2a11800a003a572a61b742004950aa42d1b4ec8b8032ca398dd08699fd8321cc61a5db74a317420a5e72049e0afaee6002b8e6d678e5a6a6a826a589a8ac4db74ae29a82ea77ab36872aa029449e7ad83b553a4ad424a31afe921096ac6bf7a9da84da1d2d31a1ce02b2c5eb172667ac5a
def block41 : Nat := 0x1b3bba96dd1ba86ec28056aef8a0dabaaa7095c6ce0a52a01cb91eeb4b312e51b93eea0961a952abbadfaaba6073808e019806a01b807e01d8a2eab2aaeca1769a280020002dd4b33ad06ae1aa2cb93e437a306333ecdf9b96ea7bace035ab86cc1ba76ebcabae6239d12032800207080f2ac9ad0ee4eb866bdfaaa2ab08122ab3ac2c81ce000ab22e4db4d2bdeb7120748a7d80eac6380aa1d4e000811f8002edfbb6ae09b81ee05b80edff826ecd1ad5ecc3ad2eb3babf6a2ca8a253f90c653e81e2c87a8a6a779fae07bb846bf5812a045ae1604b811e7f4813209c8196847a004974ac868896e10b77adce9d32ceab31ab56b45aa28bbda002b892e2281eaa89b28a04490bee33b122a7394fa53d8d0e09ab17ab9e811a885aa92047b84a001816a638721a781edfdb33eafba8aa7e9812609a812a39d279680062df642dad1eb45b71603fba96dd1aae28b48e20b87a076b27a42b88f2e2fa9bec42b12acb094ea539a2029ef8106903b86a04ab252dce8191a88aabe9e5eae0a146cbdb2aee97ba56dff9e5aa79a34e0028002dd9b726ce5b30ecc1ad46d11b3eea21bbc6e3ea8a6053a86ecefadeeb77819a42cab16b2d89dee93ab869ae813aea3b73e2eca6ae2efb8f242d8d56b0f813204d8cc49b6a478ba72caea11ab52b382854b29aa6191ce624b10207480020558152a5c8791ab0ec4784de87db29e9008116a31684f8dfaeecb8fee3ba89a060b71aa0ab38acc0b2fab4e8bc2a1eb2e950a514ca84a0728036e95500edba57126e199a22ca3816e04eaafe133b07603e809e0298033bacee88b872dfeb7c2deeb7b2de8b84add8b75aebf8a8aa98804e5c68042a938012c10b74adc28d7acbab3d2ce8add2e3d817e4249096572acfab26ba42dbcba32eadab6a0008000b8c2c53a692a4080be425a4024058182a259e2e8dcb0ce06261108d328f0bb7250a5000b3f6161801ec2b9e4a403aede734802aa23908e048a2a6047a3e2c1d802c8176788802aadeb6c2b08908aa22a366a72a27ac9289f4ab46a579562cc7a4c6e2eba6ecabba1eea6ab5660d9cba00cb16600a802d508d542b90b7b72d0a5000b8ce001a4da003b77aacd8ce5aa62a8d9ceeddd81818422e33b8c6934b772a96856a00a7631708e3838feec4f9cb2002a9b6ad781668d081628f0b0561ed202481567808002720800aa8ab8c6ddaaa567388ad58016a6b8fe60fdc7685ca62c1e8cca17e8ec817bb85ec2ea73a99f85523f6800a1242a81b8b2cdd854a963a1e9aacfb686a65b39eccfa32a01db08604e9de6281eaa3ab16836a5ee0008000b29ecdfad7ea05b8a2410a26a03f2e80b6b2daaba6e00eb1aaabab26ae76af62e95ab125fc9c7600b801a457903ea45a266b0ab876e27b7ca338b622352b362399b12272cb67a000bb52d8c9c52aa8aef2
def block42 : Nat := 0x1028aafa783809e263a918aaf69198fd54209654ae7eb9f2aa9a7669da8895ab8ee87b4ea1e3a00080138002000a001b826d25b40ecffae46bbb92d2b85ae0ee3f8412f19b43ebc38032fba542969428e0921edfeadb212deb91998eaa092ca055af1cb97ae5cb9620b2bc7ace48ad228eb14ac42aa7a00db85ae06b48ad008002f16bac2f11b902e3cb8e296bb42ab82b0b2b44a94a4b1aef2ab5b3a2965a09a964a59e78caeea968a0aa969b2f200794c6532b91aaaeaf6257981f6080834a081834e06c802200220058006ca182465deb9aabb9aa8a000b42ed09a936a5194c2ce797a29638e3ea97e091a996000acb9801248294be939b90ea28b1f6c7baaa207aaacae53aa4200096327cdb23ec75a8aaa0eb426ccfb8260002ce4a93ad06a976081a98e09b8aa38242aa4826a2886a48845ed06adeaed892ae34fb20a2bde823a58a329bfb6d4a552991f6934b40a571b1e2aa3a92ac8eb232ad4babaea681de68a8d32e44808a0cab29f54ad0ca8ce2824aaf4bc72782b22a0cba4387aaeea3b8b6687ace601faaaaba4d52b657263a421a656a33d2cc0a8be70a92a2eccb8c2e46b37ab82aa36a91abde5d9abeaa94928e781976a088ac12979aa9e5dbb1e2c4a9f0a01b8c614829090806ea9788f5b2da4a8b3fa87f8ebae3eb362f1cb9be00081458002f05ba7ef00b8b6e27a516eb3b3c6b7daccecd385f257f828aa43aa9295a828608c9602bcbb04eb9195a206fae4e828830682ba01e01681c2015816e003e00482460008000b7ce17aadee050aceeb3faa299c12ec6bb4ace6a3d2afebb02deabb76003abb6000bb32dfaa992a9cb9960fab85ab13a6eea9f926a498ab96aa1a1d6aa28026885acaa765b18a898802a1d58022bda8cf3aeae00baa82000b856004a6ea9bcb596006a1caaa1a212b29a25e333ab5aaa1649fa3c6345eae6b7deae881b784fa000b3caec8b7daa60aa62ae7b9860f6b84ab0fa6dea9b925a494ab86933a5e68718236005800a76185161d183f6bd6b162004801a3806df39db2cefae9e007aa720068232000b32eb57aa0a49ca3ba06d613cb8420b8731866da9b4b4aebb1a5dafda54295cc20f9af4286bb152fed210943fb1da1c54ed2b5d6a24a2822aa06e5789cca976e09a6ba04d2efab8f2e3a8242cc289b200a742569ee008b78ecffb376b6b81e20fe807656da8c648ebbb2c7381ea56e9c86942d00ba7606c160038cbe5c482b6e91b84e94699b6b1f8016a90add354adb7cb88a813b2df54ad83b721a4e85959ac61a9caae9a8aaa8cb0be0cb831841b607581baa7cbfb54825335aca2a8466ecbabae28a372a6fab9a0e2ad12e4daa12df0b78aa83b372feda529636a00567829cfa0008006bb22e9db8c6e13b816e03b806dfdb89ededb7aeed48adeaad80065db8096aa88002de7b75ec258dceccfb426cfdae26e5281d243990ea587ad4e
def block43 : Nat := 0x1062a000bd2af45b9d2e70b9b2106b4fabb6b182b78aa1a4e5afc2ae9b472999a16a998a66e7c0afba99ca17a99db3c203b959ae7aab8a0b082d60b2828210780f2062603c80060358316000b3be4b880ea565b9e6bedb02603482bed3d82c6a8581aed1ba65e2a0214fb4fabb280cead58187a16e99a8d86ced92da038958e96db4eee77b2c6adcab7ea8382b6103b31e0af82ca104ac3609d82c2039b9f6061a935b3dad3ea2fe151832e07097020e3aa12e7ebcfe5bf814a102814e000bd1ae68a66eb74b152ae5af52bd2a1b2869a12205782c6056827233160c1814ead2ad66c05819eee5b99e99a9b06b738166ae48152bd1b9de86881560568d30b3f2a6b9d1af08b9b2e82b4a2f44bc0ab45800202ca4ce4e6a2f63ec8112d16bab60d181023cd2e8bba260dfabbaeacb446ba7ae6eaecabbeac89366b60bd56ea4acd6acfab8aaabba7a00080da9b4a5d27fd82fe0c0ab1e24c605781fa8606025bc8aef7ba2ee6db97ee5db96ee59ba06e45b90ef2e8092b078022e41b8c67af8f36d2bb49ed63b55ebe3a432eac833a4dcabdea8edc5a6eb2efeb8a2f1b800e7fa800a4afae522dea476e26a8eeca2a442c54db2b7306d6dbb6c84253ba8742c268eee77b817da432014aa0a90ba42a2acaa0eadcad96044a4de7a0b27e90d8116bf1810ec1181f5b82a00292aeb90b88a000832e09ab2fad6a8ee21ce8ee67798fb54209656aa05ba5e07ca179a4220108bea967a9fa9078322a7f825e040b59ebed9e721cbb036c9580fe0418d24b4d2cf0a97e73abbf2f08b472ef6b882f13ace68fc9e76007ba8e7b0b812d56b54ae008ed2cc4b87a4158ed64e0ae5ab9ab9aa004a6a6b34ad32b019e86000b8220028016aec800e00db34ac3e81779e3e7f1b29e874ad5364adc36801e38160c4800a0cb73184b33ab9ab02b1b607aeb2ead1ab98ad22e46b0ea079801e1c4adcf64ad22b250eab9a00e80024dc8226e44ad0607a216f82f20039fa6002ac86b2fa686b2dba42e41935eb15ae4ea2aa4a28ffb246c9fabf639e818a1c1bb648425fedb4294c86cb5899daca2003b272139801e8f997d64c79312acb917a797a492a92ac3e9a78bb6e12ab2a00bab32926ad528fc81e4800e4c6aad29efba32e3f8e9e4088006b2b96ce49aaca605fa4220baabb2089abe6b4686f6c33b21efed92094e662c96a8edb5a400e91fa7fe9569342b0bab1e0b7b83a920821a2e9801e0782e7ab24e1b98006b19a6669f7ba22e39be550825c9482d608481dea65ab21b2561738006ac4800207f801a08382d22cd6b8ab8e22eb69fab826c3db8de0cb63186cce9e181f20cba78a08081ce0b18afd81ea07482ba991ab024b9a466a878b8ae07b3f6002800600081fe0b09f6e98fb3beaa6aafeac1a46eb49a3c60766160b28ad4a8e721b28ff6c8cb1f27ce92eebf89e2e026a66e
def block44 : Nat := 0x1aab836dcc61bb0adcf10ad79f80120092233bcfaf3cbc3aea2b9a2f59ae5afa5bdeab8db40216c8722001a85e9d78372ea21b54afced2f929a186b3ee908883208c61b8b542014bd9ef65802a002b98ad5aafa2c0cb02a4a7802ed6eb5b2c229ffac408056912b0bad26a446eca5409529620a9e6ed13b446af9bb10842521c8062b56807a08ba1b5b4a6006ba1e8cc8006cf79286beb8002d69bcfee6dad4a460904a002a5561bc88aa7fd85d27fb887a74aa37e08b61b4b9e2e6a9e42c2ab69222b9fea1739ff2220ae26459822c86ce01d881a077b436002b59ef3db9ae35d917aedba9097b56166927aedbafa2b84ad3e2619db2d1ea36621ba356201adb29ce906c201ab9d2e66b582c1ab89aed9a85a45cbfa9502521ba34e1fda34a9018be2af7249abb46358b58ac188d5e48f801786b69a3ad22b64ad8acb9b3360049f2ed4faf76bff9d96ca42109725084257f19fce001b9e633e8002c21b07694bb98ee259e42088e06ea72a003b41256c8a2ebb6bc929d0adca1f2ae7ae628a1a49282228d56008b88e1fcb06e08861a8bc9ae52b4729cca3ead46bc8af41adc26a89f264e488167e8800e002b572f32b982000b3aa494af7ab45ad1a533913e1af8876948859e7ee9fc273d88468d2822087ea06ba3f6b6d873a40368f5b402d2aaeaabdc8956b0aa332069621eb9a6e5b9e0621c9fb6b59912a211b0b61f3882e1f6821daf6242f802e1f7821c868ef69baae1f6b4bebd7af46002b466d2bba86b438006e4db516ae5924af15b566d578036ea518fc9242ebd879a5588ae2585862e068648d8022ec4a39234bbc4ed55a3ee34a923e55d87965848ade18a800a8682996ad5eba8ad56cacb3024bf8a06dc4210973eecf7b3e60b96108401a0ba731842aaba7c42b74221dc876aa5f920ed50b952d1c9e4ee9c8762d3ab902003b962973c42b6db65ce91e5b65ff92d1fb8d0c92128eaa39e2206a73c42b51de85580f39e96000806b927200080119fb67a98002064a004bccef08bc1ae9cb9fae70b9bae6cb9aae92b962e56b952f1c80d6b188002e52b90a3deb4f2d74b5a2bf4baf60df93b6011a032bbebc42e3cb8eaf2d80524c18bc292fa936cb4a48a012b352013ad86c3aa48e34f6d4da9e2753bc56f21b4d6f0fb8e6f2cad4a9159eda000837ad63b586d5fb06e4fdb8dee35b8cee65b98ea77880a8002ebb9f22afeb692da0b8da01c93e2b64aeca7b9a706018818fa32e52d80b6b058002415ad06b4fa87ab4da706eb0b98681793deb35a92a948b2c691fb2fe3be9d5208280828118086cd78d0e26fe025ad2acbea46e02993a6aed939a7b9ab5e946aad29c9babe30fb8d2816acc602dabb291ea5221f020008204801ee4cb8f2efcb562d36b4cabc4b612d1abd92000afba1c3939ebb8aedae7284def4cb50abf680fe033aa1291492eee32ae823a46e8d839e2e9b1de0048002
def block45 : Nat := 0x1238b61e4b2b5d6bef92ba9ce8b1a5159322d41b4f6045891e15780a615ba9b6dce901c8d5993421b0935601321e2b5ea004bd42d8eb632c1a8ef23bbab56a94abaa1279b96a29ba32d6a8002c40b0dac4c894a52e807e453b1aa8adb4fa01c800a022b4a2fa2be76ec6857acb6857e045825a812e1e1bb96001a76af9cbb1689fa7865b58576bf5afb6000a27ac37b5ae2c28086d43b4f6f3fa63252da2b2cb5857a04481e0a52e8a2ab32457a2aa510b4f252c810215db2d20438258877ef2d87b620bbe7ed11b46eacb94ae01c9146450807eaebb4eead3a0864cd936201d8002d9f810a169887ed37bd0e32caa49ab324a59292011e2568776f61bd7ef31bb16e8bbdf2bb9bf22f9daec2d23863e008b54eedbbe22001ba1ed7fb0364ccbd3ed93b64603aa4de000b0bec4780c24cb8096c65ac7ed39890eb7db5960772ee4b592b7cac7a4cabbde220964a2f296fe1c581db8116d4f801600480b2eada3ca002bd96e93ba46385921a028bbfa250931ec11ade2000b4de18f8d06f048a5ebad9e5628a8912902a08e8feae3e076a24089062439e52904af6ab7ca42a4a620762d8c9e4ec42809e24fb4d223eb182244921247daf52b7c942a4a5a3b7ad62b02ac0480d2093a1d5889a2288652f9bb45e020809a4c1b626ea788eec0bbd7ee8da3b2b72920202288f224a88fa81ba3fe76a803e89361d4a72ab6fae2eb89b382cf48026e90b9fa801b5dac048032551d00ca547409a025a06a8188012003889602b800aea0a7ca3659652001ba2a7c992ead70bd32b9aaf1ad87ec4b4ab601ab4b6c4f88de0742c588862236a7dad2caf722b181cfaf5e37b92a62b080bed2bb49e03780ce030800a01d80d2d3b800ef59ba1e4b6b53e7c692de20b92e221a88c63102c44a5bae48ba1a7b382468736f93bb56220af564a78aba4fdb4a6d2580b602e80d6031adb69ce901a80c6d388002f56ba124b3b5327c392d220892d621788ba072ed7fb5f6a8e92b6ad888264ae885e22d81ca890ed3ea7baec6a472d68bd12f639b2a7eb941a657889e4bca02a4b68096c008092d7ebd52b67b4da55591c601888fe810a3d68f488ce812886696a88760726033890a00ebcded75b5cec01aaf2a7ba0d6ad1b9ced51b5aebf9afd6004b43ef1787d6cfba126911aad623984ae80fa036002b0f600fa9f221c8e6ed7faa5ad0edf1eb9f2fb39256bd292462a993e24abb492d22b48202888aa13a803213e802edb7e42b41c688fed5e88263a0a836d02800ed22b13a0d8721870ee001886208f602ebe12f1ebdfeea8a20ad249662bd8af4243b8a9692fb06a881823c870ed0987461efb3d6cffaabe50fb2e9502543490ceaceb47ad1caada4b0800a80492ee0dba6184002002b606024852e201b466f25802ab242b93aaba08e921a48781bf807e00893be7a3af2ebb3aab606fac928036e9d1
def block46 : Nat := 0x1933a4d2cf3836d88614368372d8e163b942a489ad48a8d6bac942a6a0e02186ae0a3e080aec6bcdb3d2d2282e988611c7a9b250a9677837298e1084a3f8bcd6f33bcc65e9ab06007800e002b9e2db4b10a239ab0ef2d8002c7c9c7a501828a81ee211bc66a0ab666fccbbeeef5a33e5e5b71ec1dab12adeb6a6c67a33a8d3a39ea7db396dbae54b571a197877e3bd6eb980160a1e078883af5c870221c88eaa43b4fad40afaaa2bab02da6b6ea3b8baf2f80b712dc2b612a9581aef0caa52d2ea4c6000bae2c3eb18aabfbc5af29b52ad969712ad187765f1800600287de2ec820da9b23b6bc56dcaf54b70ead9497221db97beb8ca42a47d22e980748a0e20aac4aa00ae96bc1b6d2a67b45aef286f2000bad2e70b0ea231aaeea03b1d23efbb0a29a2acea80a0822feda06234e8002081e0718a0201fbea2f7dbc46ef3bb96ee3bb86f07bb36ecbbed2d4d89721b98856851804a008a892a75b4de9078006f328002005bb0eeb19e4ec5bb15ee79816e169b58e004897609fa206a0e2903bb62c969e5a26f806f881627ea506a8dcb5a6532af0859a002bb02eae9e42058800625ab5822558b96ecb540977bec0faa02f7d8b7ebcba586bf7a7b295f8c868026eb0806babd23fbb6b6d77be161ceaf76000b50e950a2be09e220093b64eca46ec34bb4a790af4a269a54f90ad84789869f092be4ae827687fa241b6aaeac800af29a0da000a9a6c30ace24ea9eaeea8814adf4b9c2004b56a1e28952c7c8016047a3ee7e2a592beea79e09d61fd819ed6ba3e695ab65edefb9aec3bb67ed59899af7bba9e2538af6c75897e000a482b61a3d2428892392b2b7d875e07ee913a4deb90a452003badeea59e1ed9db13e04fa10e0028946d5780024f4a7b283d93b20448960a45a9e3acf29588b5a07e605c881604293aa07e2c7681067dc93a6a5f895eeca81f7b5ae4e3ac9a60cb4eecbb8936d53861e2d8aeb25ca9a62836e8861189805e89b21f489b6afc8aa6b8faeaed9ea946ba9bde2d14906af93802ef1fa0b2003bdcae9ebe3e004a8624e0add6d92b09a935bdba9fba82ebbc80022b4ba1ad5089161f8883204da09207ce004800681883ba00689721f895ae792adc204cbafe873c92b41f1801e25a9162790801ace7826887c2de6b98a8eab532246b1ba05080e6c32904ef6aaee2099eb6fb626de1a45a8e6ad4e41a81ee899a002a04e0e9800625787ce7819156b6ba14f24ad8e7826487b2c7c871e8e68aa249c893624e893e25081eb80062549dfa4528037214509861e9b1e61c4a38e8e08a96414892ab4d89324cc893624b81e8a92eb7d8b26518b51204888fac66b4b2e929352206a01d8002079a050897e003a90e00dcba4680a02baa62a53ae02c1fb66ef6fbdb6f3bbb3ee99ae0afd0be96c0fb4ae1f3b456665a4b6ad1851e8298006e938f7ed91b166e8faa5e
def block47 : Nat := 0x1000805eb80bd2e18ab70e44cbbeed7fb7e6aff8b7c90f6188863a8c6853fb15ec55bf1651ab04e51bb0feb3882c38b0a0b48242539bef286ab802dfe801ef48b702ef8b7dac82abf2134aa46006bd80b61a61e8016c5eb15ad1a957651d94fa005b004beaafa2bcaa908a92ac28b282880a41ea48a432002836e90e1a52a94e78583fe43aae9314ad091edb5803a5fdbcfe764b33618e8452171870e1728462b7785ceb3eb6df94adf3680af8005f60ed79ad46c21b6ce5fbb746d59bcf618cace6009861a00a99fad91860a181acfa3ef2f289cda0d963187606180ad3e78d802a0032b9b80020033f53adce433bd760088026878b602a40be8af26a92e77e8535b136fbbbc96c09b0d6b2e807a01fbd72d7f801e02aafbebc9aeeabf6e0003b3390eadb4b7b2f3cbf12febb0720038002086b1ea74cad6655380a9b75e090bc469568002533aa82d5fa58a001bbde3e9a59649cbd8ac0f9dc2c11bda2218eb6d84e6f5db1d2000bbda964926ec0e9dbec10bd9e37b6e21b29e961bd9a192aa8e029a000bf4486620013e02b1c2c6ab712528a10ab6b9946b70af72f5f9bba53085f2b41b542b6d836e0c61f56b5e617c8006dd3a962d6b80028b5b61e17885deb67817c860e42badb60f8eb45beaeedba5296e4602862b08abeb3fa8b6bd2afbade1aa52dcdafb2fbbbee6f1fb04eff7804a83a87da005bbceee1a192e01b19ee2db88e003fb4f8002c8bb82e52b8612c3faf8a0fb861aa0da83af5ab286a95bbbe3cfa192b0fa52ab53ab678042177800e974c52b6d8a17282e58c61bdfb5c217d8002f34abdedb4b7a2eec8d9f97bef2985ea2d8a42385ba174af763696a55bcb6fdc801a0029496a92aada000b796fbbaf3ab66af3e5bcbd52bd888e217e83d6bdc86028d885f2aa7bd2a3b9a004b26ae08b882f4f85f60f4aa42bdb85feea542094098b0dab5d8037255df4cb18e001b786fb7af1ebca85eabcb96e200dca556f5e233bd160f085de17b8eefbb8685ab80ee1ba45e17883bebd685ea0252ff0bcca186bfcadf0b142c5eb162c32ad86b8698febd8947af4d85aa863ad6ef45b5a2002ad7ebc7b5020ba831845aa000af52d75859a165ad5605aa1719066b5e8eebbb763d0ae02d5d9dc2dca521942e60c610dd8586bd08d30b512518a126c30b0b2f9ebe52f2cbbcafbdafb2f22bf463b79c9284585d617ab553b0ad004b716c53b1d67db800a50bbb6edd7b2360feca987b2950a50882b0dbfb08425c13b2fecbd81e2050821ebe72ec8bee6b4d8466f3db15245a843abd28002dd2bea2ed6aeee944aef2170ba82d68a522949821dbb86ed39fe6dcdb33694185d20a56086887236295dae4a892620b87b6ff2bd1ef458026f92be42f68bc9aefabbe2ef6bb8ab279056c66b17211a805e271be32eeeab2eedc96c6f3fbceed5e96b6c70bb1adc9e54b58c24caa1b622bb37e3248012
def block48 : Nat := 0x13c796e6dd9b7563c98b6a0de8e4e0088b062bb9772ba0800889f2966976e576aeeabbbb19a57796e20068b663c8e9a88012e2f8005fcceb9db7ee000ae86c65bc86bbab85eb9f827a801aed5fe4b4f0e5b58b6edd58b5a2b5b25f90ad9caa71e973d42b577ef31800289daf3abcb2b728b12e28b6b29c89756312b16a574ae66dd2b73a5b2835e2d38ad2a73d42b729f50ad0c280ddb132000806980020152000801c8011ff9af7abd72f4ebd32f4abd1af36bcd2f32801dc5babf1804e00aa23ae12b272e50b312cc0b912828a736f9b95921bdab6e6d0b1f2feab0e2001b872cd28ace546a976aeda6eab5da966c64800218ea7321bfa3aa0ba226fb976ce38b06d0b859e04fb5f604b82e7bfcaf1c800dc00e8e88006000b6c2e5a92aa2c0801a0028a9bb7d6c0daebeb5aa72ec61a95a9c98988a74abaea956b59a72a09aed97a36657eb42e8948012badad6204ba726047a952d798001be2edacabc6188bb1508251b882e189a2a3e92921b7bb6e50a5185b94e2b9857ed93a35657ab41e89083f6dda1ba8ad4e046a712042a93ed7480cfbc3eb58917ea89b846d49b80efe9bfd6fdfb106c38a242004be4289d802ee41bbb64c19286bc1bc1e961b266155b0d6ad0bcdec65b25ebeebd56a828006be1af92d21803adb1b4ae000a1f68df924ac108dbeb4b20a7b0e6033626386c2001a1ee0eba376f76a57ab54c92b748a26882dabbc61b085fe0a49fcac36802eee3b4a6f2d9fc600aa04e06e8ace032a99ca5e2002a9f6ace800654ca19ab8f99d6b98ab42da29c4a55486b617e95ceae5b642f32a36a1afa4ba171ab460b8421842d7bdf6c92bcc297fb0c2571a416c2eb63ad8abc022b0b8bae4686ae17ca3621ad8bf2ae32b959546170ab26031ab648c46bf7b04ee06aae6c11bf82f0cbfeec3880020002f05b8eecafbe1a54faafa0b4ea7eb7e2fd4bfcec229d6a87b8016f85a24a008542378d6ee192be4b59256bb5bbee889b22e149b0a6f51800685c8862000af56bdbb456002b696d1fb012db3b4860bba3720696c03bba21a785da0ba9fe28db800ad20bc920018196095ed63a5460b0b02e1a886a6d17b45686f82e6ee7b47e7f7bb724825edc84296cead4b8ab7afc2be9952216daec2669b5d2ab88686d968592bff85ca165868e221a00080bc8b2e01a8006f38bbf20118012ed1644cb71a855b7faf4e8846fd6bff6c2e8056000b23275eadae56580a2bc8e020a5a2e05bc263fb92baf74afe2782896219ebdea115aff2c2386828f882c8b86adf4b7cac80b1f2e46bc3200a300080b98006ca3950ec598002de7b22675bac0a562b816b68bf66f03bbf651cb7ee02e209494f6e02b2e213880b2c86a6a2efc80b78013fd56f5186a6dd5ae06002b796a6aac02e03bf5efd5bcdef01800dc006f5eace6d65b5f6d8185f2c29863a
def block49 : Nat := 0x1dedaf46007b03a004bd9ef65bd8ee2faf6afafb11edb382161f0800af558006c5a82e98c61002b7421eeada667582ad87aa1e9af361c3803888561ec8002c5787a6df887a2bd1803787b61f485febd582aa801cf972de087ca001bd42000af36de681d61e7879abca870200d6e1399ba17fbe761f09fce1e687cac548034b86a00dbe8a17eb0063236bc8abd6fa5bdb6f5fb002e599fc2bca9f8ede3aef60c7e032a586be3b15368ad4d4b012c8bb226c85be8e00dbeb6702800a8a88992000800616986fee958ab2ccd802ffd66c3eb0f600c2e7c802efd6af5886f6c3b81f087cac4e831ba7d2009a7e2398b792ddc937a000b88a005bd6a261ba4a00b62a18035c033c013fd9ef63abba00b73348002f5bbd1e4b5b8f6d39a75216785a2169a3120a8202c982213184d6cc8b57ad68b0e2007310270e20c8710861ea486900a229cb872878bd52e4eb44a000bd0acb8b38a161b4ca9cd858a16385928bf8027936200eda9471c2feda209756e32c2cbcb202bbeafe2f3eae16e34aedeccea72ef5ebd42dd0b92a15da726008eccb96760c3e296808a1008f725f0bb122c3899e01b3fc1aebaaec8baefb9becedd8ab9eda8b6da69a8922002923ece0bcf226887feae1a3a22a6ab8239fb402dd4bd2abc1b0baae5b5d2080bdd2a6d942a5be20eda6384293be6ea8cbbd62ba830b8a4a8a6a28add88018c8492438a7e0b9621876c200b8031c006fe6af6ebdaaf56bd4a00f73fa8b960f0a36a8d29626ac18002e34b43ababa66e2e6bcda99ab7b2c9caf3a368828f806e0037f39bcde00abc50a84e8b4af3200db746545beea002b476e79b9d6293838e294893ef35b012f21a0f2c01b016cc1a1cf64ad34ebd5aa7d842a610a0c1628c83da0188c122dd8b7a24b8b8aa97a10234c800e001b00a0008b8e2918932cd4a60a841bccaf54affa8bc80120c0ed1b886698294564ccbcc6f5588be005a28aaffe00eda9560ea5138926c5fa3460a220f28052300bc022e5b3e2f2e97c288ea726a8f80062df8a36248a5fabfaa0f6853d92b7d3e8b782fe804a286a33ad16b17297d8faac85d42b4b9a2e882fd8042284b872a9780163ee83928c68002e28b2d2d02b3dab9f96022d7bcaae38b8daceeb282cceae0232095fa5e3b782ddcaf0aba78baa0e5af0e0078b0ac6e834a00f97022e182fc803e2838001fcae9b0801ef112a07a2a2bc0800ae37800dfceef37ae96e038006dc58c5a8dba32e00942014b662429ed24018a26c1a890699598728108bde8c882fa8a062d4a75eca597660068b62c65ae9ec69a3269d3bceebe1b0d6009a1ce22882f98032f368002e7095e22d188fe2e6890609fe2f88b4a9d5b25e8758a8a0088b1ecad9906a9f82f789fa011300bff868b46cacb262c86b2920abaeee0d1800ae2295eae32b8c2b7a80060cc8002b9fb1a2ba1aef63b2aef2578827d8026
def block50 : Nat := 0x7f0a01ef0263c4eb87a2e6b822000be52f828d56d0484b2bc4a482597ab26ce4bdfa55bba0a356805cd5dec948026ce0a46ab06b52a05062d7818e0128d42bcaafd65989c26c9095e2ff6ac1600c961a90ea466ac8a47e297a222870b146358be8e32983920502062804634f80020113e82ba02d0e965eb888c66559886e7d9be02f9cbdf2bcc804cf38ae6e9656bc2b01ed2ab7bae089aaa302a682acfa65aad6b4ba0d3a01081862d58059c057fef6f838074f2460257ca9b86e0438b8e0448012fe69d1a421c50b400af90bdfad04a63150a9d27af26c048fa64078af2b96a5d3142de86bf4af8ab94a0b4605d8032befabd670395ca354bfc2d038d4601cbfafbeb6faba422e6bb19ac51bff2c528022391b8b6f3d801ec4bb71e002e2d0817258fb372cd8bddafd88d4201f7e6a8012e70b402d22a2221238492918800a016bf84a75e01cf9d8b36ac46beba000ac065c9ab069128d3a00195be002a2cf816e0e6b356ffabd06e2b8cd638fb53625dbf10842556d80598b36e81b4ded55a74a333bf295025e2882cb815e006bdd6dadafa66fd95b234eabf2cfd9087242d01affa8be9afa48386c4abfd6c4b800638ab89af36a153242dc43b6fe0b2200381522a38a22879a186c3da9f710a9c3d8000bed20002051b8a604ba33cb1ea34fb16a688aeda823b9c20123011b00630033facbdc2018fc8080afc0a5c084f2628ed80c602d80168e2ba3ae68b3d2ebaaf7ebe0809cfdaabdcb382cd08002dd6b462bfeafd6de89b22fce8882fe7bf7ee02823ee5caf9a01680720cf204f8b0e97eb0025f3972ac22b006ca383fadda102aa3a6fcaba5a20f800a0133f7a8065e7369ccac3e001babad348c52d54b7ba188ad53b4ad0612aee883e93a8e73b4a6bbb8902003cfda2f66b6820167c7fabbea42a38e00080498cda007805ec033ff1ef9bbe5ef81806ac00edd7b776b2189f21cd80061dbb2261d7b52eea7ba8ecdfbd8ec32847e4fab0cea73d92b62e6151b61200021d4882201780321ccaac2dddbf7ab769a0a011acdcb15afb2bf96e94bd0ac2f805a001b0c2c3183328116974afda4e8b06200280068bc89e2000875ec85874ed47ba8ee9fb36ef5fb0ba11b93da14eb0be8b6b6060ae20448052e8a8746f5eb1521498536fe3b5d2d7eb812e12b18e0486043a836df9944e4f395b6ce9bf8ae95ba46f5db0b24e593d214cb0b6906a33ed7fa2d21198cdab27abdcb05af5cae8ee94af56fe1b12e0cba041b93600eb73edd589d2005acea010800201185e61cfba962bcb37600fff69b13ac4d80408006c13800200fbf6cbda2bd6ac0afd7aaa6cdcb13264eaf561ffbf2e3476001aa96f59b33e00facfcac06f58800200f3f66b12a64caf761fdbf56fc9852eb0c803da346d1ba676fa542097f36afb803b8075fede20b8077f9d6ce3b376cc9b356bc7af9abe9af82fd2bf2a
def block51 : Nat := 0x4002804ad6f80018032c068000802ac053801e00e803e00b829200a80e25d7b492d22befa008bff08096eec8002c53bf1aec4b5eac0d97be000e000803a390828e016800a03780320528c5e59a86baec1809bf34ed1f804ee59bc0e5538da6554b90e914808adb7808e00320088c5a00a8076036828a38f8036019af1abc58cf600cfe46ad9e324b5aab0f8002806ac2080028056c8a8003803ec00380eac004804e09da866000e0158272a17800680beeef80058e1af048004b4e6000eeac8002bdc6000a0438e1e00069368001beca0002fc38170801637f809a0928106c24971e738b2fe0097028f003bcd9a4c60a3b8ca35880120038006002950b242d19e8016ed72024203fbb4acbeb1fafd08003802a250810a00f608e843eee8bf3ac7c8301808603c8236447996e68a80018022c86800280bfc00280a1c002bec60006fe680008085c000bac20006163aeb20002162ac56005e370858608380ca000b97601cbf9efa1ba5ec32be96ea3b4be33aafd61e1bef6fafb8b601b76cbba3ec03a70ae35bf6ed03b71edcb96da007afbab63a7360bda031805a0828dbe36e80be010803efb2be829238dcee96b49aeecbb5abec80cec021c01601b30003fe2bf52fcebef2d4abb2a18d8ce65b5890eea2b40ab59807afe72b2783b6e9e10253cb1b326cfd800a034b8deee194c63478ad2532b886ccbad5370add94bb708425004a07eab22fc54209400eed1200ae0298bc207cba22c27801e5af9d86fedc529750ee07b082c21b5ae24b8031d0950b89d0b142d721c50b7fb2fe6b9b2e5ebe92f92ba82dbeaebea74c52b789efe3ae9f14ad0008042ebaad42b5c29aa8852267899a389e1cbb21a722b7fec1f82fe23280748022cf4b3caf8ea7be56bba72e92a7b601b3fca5429728ed51b3befef8150801a0728086c04969ec9f8da6020ffc4b2eac7b8011fb02bcbb182ddc801e808200581c614f8d7a2e590ae63f8ada66ebb73d52d000f0007c029aeeb35be82f8e9d92ff5b4e2dfc8d86f4aba12d149d56feebfa26b884e230baf6ab95803ee7cb99a001ba42e8eae5a567b85af8a8c42db6ab76d40ab92267b4f286dc42a668e01075b78fb20d6e2e281bafcaab6e30eb87aba5ba5af9aa7a6e62bf8a00f8b2e3f88f1698dc42a6a3650a9f868aca00c4e3be00082de81aa01785220198d5e0048006afbae46e94bf22027be248bb2e0e9836cf2be12e50bf620227333a4a29de944e0d7bec259fbe6af888d6ee7eb42a132b0669e5a89abcabe32cf08902e8a836ebd38cd2fcb540978e601a23558006f86b9f2c17be2ae88b45231faf6afa28052f9d2be8a69e000b3c260bb81ac319ac29a68067801ffe06a86af4254c814480560669352bf88d76a8cb43201efb4582d98196014804a352850e002acdaaf6ae3200edba47a3a018b
def block52 : Nat := 0x40018002006a682000a00e80a22628002800600089b6000a05c80160358003806600cb13e00120268942001200989f20012026b93e001205982aa02e800381620a99e3a000e013b8d2

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) block0 (cond (Nat.blt j 2) block1 block2)) (cond (Nat.blt j 4) block3 (cond (Nat.blt j 5) block4 block5))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) block6 (cond (Nat.blt j 8) block7 block8)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) block9 block10) (cond (Nat.blt j 12) block11 block12)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) block13 (cond (Nat.blt j 15) block14 block15)) (cond (Nat.blt j 17) block16 (cond (Nat.blt j 18) block17 block18))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) block19 (cond (Nat.blt j 21) block20 block21)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) block22 block23) (cond (Nat.blt j 25) block24 block25))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) block26 (cond (Nat.blt j 28) block27 block28)) (cond (Nat.blt j 30) block29 (cond (Nat.blt j 31) block30 block31))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) block32 (cond (Nat.blt j 34) block33 block34)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) block35 block36) (cond (Nat.blt j 38) block37 block38)))) (cond (Nat.blt j 46) (cond (Nat.blt j 42) (cond (Nat.blt j 40) block39 (cond (Nat.blt j 41) block40 block41)) (cond (Nat.blt j 44) (cond (Nat.blt j 43) block42 block43) (cond (Nat.blt j 45) block44 block45))) (cond (Nat.blt j 49) (cond (Nat.blt j 47) block46 (cond (Nat.blt j 48) block47 block48)) (cond (Nat.blt j 51) (cond (Nat.blt j 50) block49 block50) (cond (Nat.blt j 52) block51 block52))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem certificate_checks :
    empty (outer pins blk 53 601 54 0 start).last = true := by
  decide +kernel

end CC8

open CC8 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro g hp h
  obtain ⟨h678, h789, h679, h689, h345, h457, h346⟩ := h
  apply from_certificate pins blk _ _ _ certificate_checks g hp
  intro c hc
  simp only [pins, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact single_sat g _ _ _ _ h678
  · exact single_sat g _ _ _ _ h789
  · exact single_sat g _ _ _ _ h679
  · exact single_sat g _ _ _ _ h689
  · exact single_sat g _ _ _ _ h345
  · exact single_sat g _ _ _ _ h457
  · exact single_sat g _ _ _ _ h346
