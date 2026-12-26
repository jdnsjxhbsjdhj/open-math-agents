/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
import Mathlib

namespace M1Dag

/-- 2 ^ 441. -/
def half : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
/-- First row of the non-edges and of the edges. -/
def rowM : ℕ := 0x3ffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffff
/-- First column of the non-edges. -/
def colE : ℕ := 0x1000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001
/-- First column of everything (non-edges, edges, colours). -/
def colM : ℕ := 0x200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001

/-- Evaluate a number before passing it on. -/
def force (N : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) N
/-- If `b` then `x` else `y`. -/
def cas {α : Type} (b : Bool) (x y : α) : α := Bool.rec y x b
/-- Read one digit in base `b` from the code. -/
def read (b c : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  force (Nat.mod c b) fun d => force (Nat.div c b) fun c => k d c

/-- The pair `a b` as a non-edge and as an edge. -/
def no (a b : ℕ) : ℕ :=
  Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 21 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 21 b) a))
def ed (a b : ℕ) : ℕ := Nat.shiftLeft (no a b) 441
/-- Remove the bits of `d`. -/
def clr (J d : ℕ) : ℕ := Nat.xor J (Nat.land J d)

/-- Resolve on the pair `a b`. -/
def res (t u a b : ℕ) : ℕ := Nat.lor (clr t (no a b)) (clr u (ed a b))
/-- Triangle rule: replace the non-edge `y z` by the edges `x y`, `x z`. -/
def conv (J x y z : ℕ) : ℕ := Nat.lor (Nat.lor (clr J (no y z)) (ed x y)) (ed x z)
/-- Triangle rule for the edge `x y` and all `z` for which `x z` is an edge and `y z` a non-edge. -/
def auto (x y J : ℕ) : ℕ :=
  Nat.lor (clr J (Nat.lor
    (Nat.shiftLeft (Nat.mod (Nat.land (Nat.shiftRight J (Nat.add 441 (Nat.mul 21 x)))
      (Nat.shiftRight J (Nat.mul 21 y))) 2097152) (Nat.mul 21 y))
    (Nat.shiftLeft (Nat.land (Nat.land (Nat.shiftRight J (Nat.add 441 x)) (Nat.shiftRight J y)) colE) y)))
    (ed x y)

/-- Exchange the blocks selected by the mask `m` at the offsets `a` and `b`. -/
def dsw (m a b J : ℕ) : ℕ :=
  (fun d => Nat.xor J (Nat.xor (Nat.shiftLeft d a) (Nat.shiftLeft d b)))
    (Nat.land (Nat.xor (Nat.shiftRight J a) (Nat.shiftRight J b)) m)
/-- Exchange the labels `a` and `b`. -/
def swp (a b J : ℕ) : ℕ :=
  cas (Nat.beq a b) J (dsw colM a b (dsw rowM (Nat.mul 21 a) (Nat.mul 21 b) J))
/-- For `i = m - 1, …, 0`: exchange `i` with a label `≥ i` read from the code. If `r = 2`, one bit says whether to. -/
def relab (r m : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun c J k => k c J) (fun i ih c J k => read r c fun g c =>
    cas (Nat.beq g 0) (read (Nat.sub 21 i) c fun d c => force (swp i (Nat.add i d) J) fun J => ih c J k) (ih c J k)) m

/-- The store: a binary tree, read and written along the binary digits of the index. -/
def get (t : BinaryTree ℕ) : ℕ → (ℕ → Bool) → Bool :=
  BinaryTree.rec (fun _ _ => false) (fun s _ _ l r i k => cas (Nat.beq i 0) (k s) <|
    cas (Nat.beq (Nat.mod i 2) 0) (r (Nat.pred (Nat.div i 2)) k) (l (Nat.div i 2) k)) t
def put (J : ℕ) (t : BinaryTree ℕ) : ℕ → (BinaryTree ℕ → Bool) → Bool :=
  BinaryTree.rec (fun _ k => k (.node J .nil .nil)) (fun s a b l r i k => cas (Nat.beq i 0) (k (.node J a b)) <|
    cas (Nat.beq (Nat.mod i 2) 0) (r (Nat.pred (Nat.div i 2)) fun b => k (.node s a b)) <|
      l (Nat.div i 2) fun a => k (.node s a b)) t
def pop (st : List ℕ) (k : ℕ → List ℕ → Bool) : Bool := List.rec false (fun J st _ => k J st) st

/-- Triangle rule for the edge `x y` and `f` vertices from the code. -/
def expl (x y f : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun c J k => k c J) (fun _ ih c J k => read 21 c fun z c =>
    force (conv J x y z) fun J => ih c J k) f
/-- Both directions of `auto`. -/
def pre (x y J : ℕ) (k : ℕ → Bool) : Bool := force (auto x y J) fun J => force (auto y x J) k
/-- A small number `f`, or a base `b` digit of the code if `f = e`. -/
def cnt (e b f c : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  cas (Nat.beq f e) (read b c k) (k f c)

/-- Resolve `t` with the copy of `u` in which `x y` has become `a b`. -/
def copy (u x y a b t : ℕ) (k : ℕ → Bool) : Bool :=
  force (swp x a u) fun v => force (swp (cas (Nat.beq y a) x y) b v) fun v =>
    force (res t v a b) k
/-- Resolve `t` with `f` copies of `u`, at pairs read from the code. -/
def targ (u x y f : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun c t k => k c t) (fun _ ih c t k => read 43 c fun d c =>
    cas (Nat.blt d 21) (copy u x y d y t fun t => ih c t k) <|
    cas (Nat.blt d 42) (copy u x y x (Nat.sub d 21) t fun t => ih c t k) <|
    read 21 c fun a c => read 21 c fun b c => copy u x y a b t fun t => ih c t k) f
/-- Position `d` of the highest bit of `J < 2 ^ 2 ^ i` (much faster in the kernel than `Nat.log2`). -/
def top (i : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (fun _ d k => k d) (fun i ih J d k => force (Nat.shiftRight J (Nat.shiftLeft 1 i)) fun H =>
    cas (Nat.beq H 0) (ih J d k) (force (Nat.add d (Nat.shiftLeft 1 i)) fun d => ih H d k)) i
/-- The pair to resolve on: listed, or the last edge of `u` that is a non-edge of `t`. -/
def pair (g c u t : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  cas (Nat.beq g 1) (force (Nat.land (Nat.shiftRight u 441) (Nat.mod t half)) fun J => top 9 J 0 fun d =>
      read 21 d fun y d => read 21 d fun x _ => k x y c) (read 21 c fun x c => read 21 c fun y c => k x y c)

/-- Nothing is known about the vertex `z`. -/
def clean (J z : ℕ) : Bool :=
  and (Nat.beq (Nat.land (Nat.shiftRight J (Nat.mul 21 z)) rowM) 0)
    (Nat.beq (Nat.land (Nat.shiftRight J z) colM) 0)
/-- For each vertex `z < i` a base-4 digit: a non-neighbour of `a` (0) or of `b` (1), a vertex about which `J` says
nothing (2), or one of `a`, `b` (3). -/
def cover (a b J i : ℕ) : ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun c R k => k c R) (fun z ih c R k => read 4 c fun d c =>
    cas (Nat.beq d 0) (force (Nat.lor R (no a z)) fun R => ih c R k) <|
    cas (Nat.beq d 1) (force (Nat.lor R (no b z)) fun R => ih c R k) <|
    cas (Nat.beq d 2) (cas (clean J z) (ih c R k) false) <|
    cas (or (Nat.beq z a) (Nat.beq z b)) (ih c R k) false) i

/-! The instructions. `k` is what happens next; it receives code, stack, store and store size. -/

/-- Push stored state number `i`, relabelled. This is also how a forbidden pattern is used. -/
def place (r m i c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  get tr i fun J => relab r m c J fun c J => k c (List.cons J st) tr ix
/-- Resolve the second state on the stack with copies of the first one. -/
def opC (c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  pop st fun u st => pop st fun t st => read 56 c fun h c =>
  pair (Nat.mod (Nat.div h 4) 2) c u t fun x y c => pre x y u fun u =>
  cnt 1 21 (Nat.mod h 2) c fun f c => expl x y f c u fun c u =>
  cnt 1 21 (Nat.mod (Nat.div h 2) 2) c fun f c => expl y x f c u fun c u =>
  force (res t u x y) fun t => cnt 6 441 (Nat.div h 8) c fun f c =>
  targ u x y f c t fun c t => k c (List.cons t st) tr ix
/-- Common-neighbour rule: the top state refutes the edges `a w`, `b w` for a vertex `w` about which it says nothing
else. -/
def opM (c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  pop st fun u st => read 21 c fun a c => read 21 c fun b c => read 21 c fun w c =>
  pre a w u fun u => pre b w u fun u =>
  read 21 c fun f c => expl a w f c u fun c u => read 21 c fun f c => expl b w f c u fun c u =>
  force (clr (clr u (ed a w)) (ed b w)) fun J =>
  cas (and (clean J w) (and (not (Nat.beq a b)) (and (not (Nat.beq a w)) (not (Nat.beq b w)))))
    (cover a b J 21 c (Nat.lor J (no a b)) fun c R => k c (List.cons R st) tr ix) false
/-- Store, triangle rule, common-neighbour rule, drop. -/
def opX (c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  read 4 c fun o c => cas (Nat.beq o 0)
      (pop st fun J _ => put J tr ix fun tr => force (Nat.succ ix) fun ix => k c st tr ix) <|
    cas (Nat.beq o 1) (pop st fun J st => read 21 c fun x c => read 21 c fun y c => read 21 c fun z c =>
      force (conv J x y z) fun J => k c (List.cons J st) tr ix) <|
    cas (Nat.beq o 2) (opM c st tr ix k) (pop st fun _ st => k c st tr ix)
/-- One instruction. The first `P` stored states can be placed by listing `m` vertices. -/
def step (P m c : ℕ) (st : List ℕ) (tr : BinaryTree ℕ) (ix : ℕ)
    (k : ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) : Bool :=
  read 4 c fun o c => cas (Nat.beq o 0) (read P c fun i c => place 1 m i c st tr ix k) <|
    cas (Nat.beq o 1) (opC c st tr ix k) <|
    cas (Nat.beq o 2) (read ix c fun i c => place 2 20 i c st tr ix k) (opX c st tr ix k)
/-- Run one number of the certificate (at most `f` instructions, then the value 1). -/
def run (P m f : ℕ) : ℕ → List ℕ → BinaryTree ℕ → ℕ → (ℕ → List ℕ → BinaryTree ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun _ _ _ _ _ => false) (fun _ ih c st tr ix k => cas (Nat.beq c 1) (k c st tr ix) <|
    step P m c st tr ix fun c st tr ix => ih c st tr ix k) f
def runs (P m : ℕ) (cs : List ℕ) : List ℕ → BinaryTree ℕ → ℕ → (List ℕ → Bool) → Bool :=
  List.rec (fun st _ _ k => k st) (fun c _ ih st tr ix k =>
    run P m 400 c st tr ix fun _ st tr ix => ih st tr ix k) cs
/-- Put the states known to be impossible into the store. -/
def load (l : List ℕ) : BinaryTree ℕ → ℕ → (BinaryTree ℕ → ℕ → Bool) → Bool :=
  List.rec (fun tr ix k => k tr ix) (fun J _ ih tr ix k => force J fun J => put J tr ix fun tr =>
    force (Nat.succ ix) fun ix => ih tr ix k) l
/-- The states `S` are known to be impossible; the certificate `cs` ends with a stack that refutes the states `rs`. -/
def check (P m : ℕ) (S cs rs : List ℕ) : Bool :=
  load S .nil 0 fun tr ix => runs P m cs [] tr ix fun st =>
    List.isEqv st rs fun s r => Nat.beq (Nat.lor s r) r

/-! ### Soundness, from the lemmas of the reduction -/

/-- No labelling of the vertices makes everything in the state `J` true. -/
def Imp (C : SimpleGraph (Fin 21)) (F : ℕ → Prop) (J : ℕ) : Prop := ¬ ∃ f : Fin 21 ≃ Fin 21,
  (∀ x y : Fin 21, J.testBit (21 * x + y) = true → ¬ C.Adj (f x) (f y)) ∧
  (∀ x y : Fin 21, J.testBit (441 + (21 * x + y)) = true → C.Adj (f x) (f y)) ∧
  (∀ p < 0, ∀ y : Fin 21, J.testBit (2 * 441 + (21 * p + y)) = true → True) ∧
  ∀ p, J.testBit (2 * 441 + 21 * 0 + p) = true → F p

theorem check_sound {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3)
    (hM : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) {F : ℕ → Prop} {S cs rs : List ℕ}
    (hS : ∀ J ∈ S, Imp C F J) (h : check 1 11 S cs rs = true) : ∀ J ∈ rs, Imp C F J :=
  M1DagSound.sound (n := 21) (q := 441) (r := 0) (w := 2097152) (half := half) (v := 43) (s := 9) (h₀ := 56) (fuel := 400) (rowM := rowM) (colE := colE) (colM := colM) (by norm_num) (by norm_num) (by norm_num)
    C hC hM (fun _ _ => True) F (Imp C F) (fun _ => Iff.rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (force := force) (fun _ => rfl) (fun _ _ => rfl) (cas := cas) (fun _ _ => rfl) (fun _ _ => rfl)
    (read := read) (fun _ _ _ => rfl)
    (no := no) (ed := ed) (clr := clr) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (res := res) (conv := conv) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (auto := auto) (fun _ _ _ => rfl)
    (dsw := dsw) (fun _ _ _ _ => rfl) (swp := swp) (fun _ _ _ => rfl)
    (relab := relab) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (get := get) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (put := put) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (pop := pop) (fun _ => rfl) (fun _ _ _ => rfl)
    (expl := expl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (pre := pre) (fun _ _ _ _ => rfl)
    (cnt := cnt) (fun _ _ _ _ _ => rfl) (copy := copy) (fun _ _ _ _ _ _ _ => rfl)
    (targ := targ) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
    (top := top) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (pair := pair) (fun _ _ _ _ _ => rfl)
    (clean := clean) (fun _ _ => rfl) (cover := cover) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
    (place := place) (fun _ _ _ _ _ _ _ _ => rfl) (opC := opC) (opM := opM) (opX := opX)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (l := 20) (by norm_num)
    (step := step) (fun _ _ _ _ _ _ _ => rfl) (run := run) (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => rfl) (runs := runs) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
    (load := load) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (check := check) (fun _ _ _ _ _ => rfl)
    (by norm_num) hS h


/-! ### States and certificate for m1 alpha = 8 -/

def patS (k : ℕ) (T : List (ℕ × ℕ)) : ℕ := (List.range k).foldl (fun m j => (List.range j).foldl
  (fun m i => cas (T.any fun t => and (Nat.beq t.1 i) (Nat.beq t.2 j)) m (Nat.lor m (no i j))) m) 0
def cfg (t : ℕ × ℕ × ℕ) : List (ℕ × ℕ) := (List.range t.1).map (·, 8) ++
  (List.range t.2.2 ++ List.range' t.1 (t.2.1 - t.2.2)).map (·, 9)
def keyNo (t : ℕ × ℕ × ℕ) : ℕ := t.1 * (1000 - 10 * t.1) + t.2.1 * (1000 - 10 * t.2.1) + 2 * t.2.2
def keys : List (ℕ × ℕ × ℕ) := [(0, 1, 0), (0, 2, 0), (1, 1, 0), (1, 1, 1), (0, 3, 0), (1, 2, 0), (1, 2, 1), (0, 4, 0), (1, 3, 0), (1, 3, 1), (2, 2, 0), (2, 2, 1), (2, 2, 2), (1, 4, 0), (1, 4, 1), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 4, 0), (2, 4, 1), (2, 4, 2), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3), (3, 4, 0), (3, 4, 1), (3, 4, 2), (3, 4, 3), (4, 4, 0), (4, 4, 1), (4, 4, 2), (4, 4, 3), (4, 4, 4)]
def key (i : ℕ) : ℕ × ℕ × ℕ := keys.getD i (0, 0, 0)
def keyS (i : ℕ) : ℕ := Nat.lor (patS 10 (cfg (key i))) (Nat.shiftLeft 1 (882 + i))
def tmpl : ℕ := patS 11 [(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)]
def pats : List ℕ := tmpl :: patS 9 [] :: (List.range 34).map keyS


def start331 : ℕ :=
  Nat.lor (patS 10 (cfg (3, 3, 1)))
    (Nat.lor ((cfg (3, 3, 1)).foldl (fun m e => Nat.lor m (ed e.1 e.2)) 0)
      (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (keys.countP fun s => Nat.blt (keyNo s) (keyNo (3, 3, 1)))) 1) 882))

def addEN (J : ℕ) (es ns : List (ℕ × ℕ)) : ℕ :=
  ns.foldl (fun m e => Nat.lor m (no e.1 e.2))
    (es.foldl (fun m e => Nat.lor m (ed e.1 e.2)) J)

open SimpleGraph

lemma hT_bits : ∀ i j : Fin 11, i < j → (i.val, j.val) ∉ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ)) →
    tmpl.testBit (21 * i + j) = true := by decide +kernel

lemma hN_bits : ∀ i j : Fin 9, i < j → (patS 9 []).testBit (21 * i + j) = true := by decide +kernel

lemma hP_bits : ∀ i < 34, ((key i).1 ≤ 4 ∧ (key i).2.1 ≤ 4 ∧ (key i).2.2 ≤ (key i).2.1) ∧
    (keyS i).testBit (2 * 441 + 21 * 0 + i) = true ∧
    ∀ a b : Fin 10, a < b → ¬ ((b.val = 8 ∧ a.val < (key i).1) ∨
      (b.val = 9 ∧ (a.val < (key i).2.2 ∨ ((key i).1 ≤ a.val ∧ a.val < (key i).1 + (key i).2.1 - (key i).2.2)))) →
    (keyS i).testBit (21 * a + b) = true := by decide +kernel

lemma tri_not_adj {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3) {a b c : Fin 21}
    (hab : C.Adj a b) (hac : C.Adj a c) : ¬ C.Adj b c := by
  intro hbc
  have h1 : a ≠ b := hab.ne
  have h2 : a ≠ c := hac.ne
  have h3 : b ≠ c := hbc.ne
  refine hC {a, b, c} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact absurd rfl hxy | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  · rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

open scoped Classical in
lemma base_pats_imp {C : SimpleGraph (Fin 21)}
    (hE : ¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ)))
    (hmax : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8)
    (hK : ∀ J : Finset (Fin 21), ∀ u v : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      5822 ≤ (J.filter (C.Adj u)).card * (1000 - 10 * (J.filter (C.Adj u)).card) +
        (J.filter (C.Adj v)).card * (1000 - 10 * (J.filter (C.Adj v)).card) +
        2 * (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card) :
    ∀ J ∈ pats, Imp C (fun i => keyNo (key i) < 5822) J := by
  have hT := hT_bits
  have hN := hN_bits
  have hP := hP_bits
  refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, fun J hJ => ?_⟩⟩
  · exact M1DagSound.template_imp (n := 21) (q := 441) (r := 0) (C := C) (U := fun _ _ => True)
      (by norm_num) (fun _ => Iff.rfl) hE hT
  · exact M1DagSound.indep_imp (n := 21) (q := 441) (r := 0) (C := C) (U := fun _ _ => True)
      (by norm_num) (fun _ => Iff.rfl) (fun J hJ => Nat.lt_succ_of_le (hmax J hJ)) hN
  · obtain ⟨i, hin, rfl⟩ := List.mem_map.mp hJ
    obtain ⟨⟨k1, k2, k3⟩, k4, k5⟩ := hP i (List.mem_range.mp hin)
    exact M1DagSound.pattern_imp (n := 21) (q := 441) (r := 0) (C := C) (U := fun _ _ => True)
      (by norm_num) (fun _ => Iff.rfl) (M1Size8.key_imp hK k1 k2 k3 k5 k4 id)

open scoped Classical in
lemma emb_of_nodup_list (L₀ : List (Fin 21)) (hnod : L₀.Nodup) :
    ∃ f : Fin 21 ≃ Fin 21, ∀ i : Fin 21, (hi : i.val < L₀.length) → f i = L₀[i.val] := by
  set R : Finset (Fin 21) := Finset.univ \ L₀.toFinset
  set L : List (Fin 21) := L₀ ++ R.toList
  have hto_card : L₀.toFinset.card = L₀.length := List.toFinset_card_of_nodup hnod
  have hRcard : R.card = 21 - L₀.length := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hto_card]
  have hle21 : L₀.length ≤ 21 := by
    have := Finset.card_le_univ L₀.toFinset
    rw [Fintype.card_fin, hto_card] at this; exact this
  have hlen : L.length = 21 := by
    simp only [L, List.length_append, Finset.length_toList, hRcard]; omega
  have hall : ∀ z : Fin 21, z ∈ L := by
    intro z
    simp only [L, R, List.mem_append, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and]
    exact em (z ∈ L₀)
  have hLnod : L.Nodup := by
    have h1 : L.toFinset = Finset.univ := Finset.eq_univ_of_forall fun z => by simp [hall z]
    have h2 : L.toFinset.card = L.length := by rw [h1, hlen]; simp
    exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp h2)
  have hinj : Function.Injective (fun i : Fin 21 => L[i.val]'(by omega)) := by
    intro i j h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hLnod).mp h)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), fun i hi => ?_⟩
  change L[i.val]'(by omega) = L₀[i.val]
  simp only [L, List.getElem_append_left hi]

lemma adj09_of_list {C : SimpleGraph (Fin 21)} {I : Finset (Fin 21)} (hi : C.IsIndepSet (I : Set (Fin 21)))
    {v0 v1 v2 v3 v4 v5 v6 v7 x y : Fin 21} {f : Fin 21 ≃ Fin 21}
    (hf0 : f 0 = v0) (hf1 : f 1 = v1) (hf2 : f 2 = v2) (hf3 : f 3 = v3)
    (hf4 : f 4 = v4) (hf5 : f 5 = v5) (hf6 : f 6 = v6) (hf7 : f 7 = v7)
    (hf8 : f 8 = x) (hf9 : f 9 = y)
    (hI_mem : v0 ∈ I ∧ v1 ∈ I ∧ v2 ∈ I ∧ v3 ∈ I ∧ v4 ∈ I ∧ v5 ∈ I ∧ v6 ∈ I ∧ v7 ∈ I)
    (hx_adj : C.Adj x v0 ∧ C.Adj x v1 ∧ C.Adj x v2 ∧ ¬ C.Adj x v3 ∧ ¬ C.Adj x v4 ∧ ¬ C.Adj x v5 ∧ ¬ C.Adj x v6 ∧ ¬ C.Adj x v7)
    (hy_adj : C.Adj y v0 ∧ ¬ C.Adj y v1 ∧ ¬ C.Adj y v2 ∧ C.Adj y v3 ∧ C.Adj y v4 ∧ ¬ C.Adj y v5 ∧ ¬ C.Adj y v6 ∧ ¬ C.Adj y v7)
    (nxy : ¬ C.Adj x y) :
    ∀ a b : Fin 21, a ≠ b → max a.val b.val < 10 →
      (C.Adj (f a) (f b) ↔
        ((max a.val b.val = 8 ∧ min a.val b.val < 3) ∨
         (max a.val b.val = 9 ∧ (min a.val b.val < 1 ∨ (3 ≤ min a.val b.val ∧ min a.val b.val < 5))))) := by
  have hlt_case : ∀ a b : Fin 21, a.val < b.val → b.val < 10 →
      (C.Adj (f a) (f b) ↔
        ((b.val = 8 ∧ a.val < 3) ∨ (b.val = 9 ∧ (a.val < 1 ∨ (3 ≤ a.val ∧ a.val < 5))))) := by
    intro a b hab hb10
    have hmem : ∀ k : Fin 21, k.val < 8 → f k ∈ I := by
      intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hf0 ▸ hI_mem.1
      · exact hf1 ▸ hI_mem.2.1
      · exact hf2 ▸ hI_mem.2.2.1
      · exact hf3 ▸ hI_mem.2.2.2.1
      · exact hf4 ▸ hI_mem.2.2.2.2.1
      · exact hf5 ▸ hI_mem.2.2.2.2.2.1
      · exact hf6 ▸ hI_mem.2.2.2.2.2.2.1
      · exact hf7 ▸ hI_mem.2.2.2.2.2.2.2
    by_cases hb8 : b.val < 8
    · exact iff_of_false (hi (Finset.mem_coe.mpr (hmem a (by omega))) (Finset.mem_coe.mpr (hmem b hb8)) (fun h => by have := congrArg Fin.val (f.injective h); omega)) (by omega)
    · have hb89 : b = 8 ∨ b = 9 := by omega
      rcases hb89 with rfl | rfl
      · rw [SimpleGraph.adj_comm]
        have ha8 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
        rcases ha8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
        · exact iff_of_true hx_adj.1 (by decide)
        · exact iff_of_true hx_adj.2.1 (by decide)
        · exact iff_of_true hx_adj.2.2.1 (by decide)
        · exact iff_of_false hx_adj.2.2.2.1 (by decide)
        · exact iff_of_false hx_adj.2.2.2.2.1 (by decide)
        · exact iff_of_false hx_adj.2.2.2.2.2.1 (by decide)
        · exact iff_of_false hx_adj.2.2.2.2.2.2.1 (by decide)
        · exact iff_of_false hx_adj.2.2.2.2.2.2.2 (by decide)
      · rw [SimpleGraph.adj_comm]
        have ha9 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
        rcases ha9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9]
        · exact iff_of_true hy_adj.1 (by decide)
        · exact iff_of_false hy_adj.2.1 (by decide)
        · exact iff_of_false hy_adj.2.2.1 (by decide)
        · exact iff_of_true hy_adj.2.2.2.1 (by decide)
        · exact iff_of_true hy_adj.2.2.2.2.1 (by decide)
        · exact iff_of_false hy_adj.2.2.2.2.2.1 (by decide)
        · exact iff_of_false hy_adj.2.2.2.2.2.2.1 (by decide)
        · exact iff_of_false hy_adj.2.2.2.2.2.2.2 (by decide)
        · exact iff_of_false (fun h => nxy h.symm) (by decide)
  intro a b hab hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · rw [max_eq_right h.le, min_eq_left h.le]; exact hlt_case a b h (by omega)
  · rw [max_eq_left h.le, min_eq_right h.le, SimpleGraph.adj_comm]; exact hlt_case b a h (by omega)

open scoped Classical in
lemma extract331 {C : SimpleGraph (Fin 21)} (g : Fin 21 ≃ Fin 21)
    (hN : ∀ a b : Fin 10, a < b →
      ¬ ((b.val = 8 ∧ a.val < 3) ∨ (b.val = 9 ∧ (a.val < 1 ∨ (3 ≤ a.val ∧ a.val < 5)))) →
      ¬ C.Adj (g ⟨a.val, by omega⟩) (g ⟨b.val, by omega⟩))
    (hE : ∀ a b : Fin 10, a < b →
      ((b.val = 8 ∧ a.val < 3) ∨ (b.val = 9 ∧ (a.val < 1 ∨ (3 ≤ a.val ∧ a.val < 5)))) →
      C.Adj (g ⟨a.val, by omega⟩) (g ⟨b.val, by omega⟩)) :
    let I : Finset (Fin 21) := {g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7}
    I.card = 8 ∧ C.IsIndepSet (I : Set (Fin 21)) ∧ g 8 ∉ I ∧ g 9 ∉ I ∧ g 8 ≠ g 9 ∧ ¬ C.Adj (g 8) (g 9) ∧
    (I.filter (C.Adj (g 8))).card = 3 ∧ (I.filter (C.Adj (g 9))).card = 3 ∧
    (I.filter (C.Adj (g 8)) ∩ I.filter (C.Adj (g 9))).card = 1 ∧
    (∀ P : Fin 21 → Prop, (I.filter fun z => C.Adj (g 8) z ∧ ¬ C.Adj (g 9) z ∧ P z) =
      ({g 1, g 2} : Finset (Fin 21)).filter P) ∧
    (∀ P : Fin 21 → Prop, (I.filter fun z => C.Adj (g 9) z ∧ ¬ C.Adj (g 8) z ∧ P z) =
      ({g 3, g 4} : Finset (Fin 21)).filter P) ∧
    (∀ P : Fin 21 → Prop, (I.filter fun z => ¬ C.Adj (g 8) z ∧ ¬ C.Adj (g 9) z ∧ P z) =
      ({g 5, g 6, g 7} : Finset (Fin 21)).filter P) ∧
    (∀ z ∈ I, C.Adj (g 8) z → C.Adj (g 9) z → z = g 0) := by
  intro I
  have hne : ∀ a b : Fin 21, a ≠ b → g a ≠ g b := fun a b h e => h (g.injective e)
  have hI_eq : I = Finset.univ.image (fun i : Fin 8 => g ⟨i.val, by omega⟩) := by
    ext z; simp only [I, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero]
    tauto
  have hIcard : I.card = 8 := by
    rw [hI_eq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val (g.injective h); simpa using this)), Finset.card_univ, Fintype.card_fin]
  have hIind : C.IsIndepSet (I : Set (Fin 21)) := by
    intro u hu v hv huv hadj
    rw [Finset.mem_coe, hI_eq, Finset.mem_image] at hu hv
    obtain ⟨a, -, rfl⟩ := hu; obtain ⟨b, -, rfl⟩ := hv
    rcases lt_trichotomy a b with h | rfl | h
    · exact hN ⟨a, by omega⟩ ⟨b, by omega⟩ h (by dsimp; omega) hadj
    · exact huv rfl
    · exact hN ⟨b, by omega⟩ ⟨a, by omega⟩ h (by dsimp; omega) hadj.symm
  have h8o : g 8 ∉ I := by
    rw [hI_eq, Finset.mem_image]; rintro ⟨a, -, h⟩
    have := congrArg Fin.val (g.injective h); dsimp at this; omega
  have h9o : g 9 ∉ I := by
    rw [hI_eq, Finset.mem_image]; rintro ⟨a, -, h⟩
    have := congrArg Fin.val (g.injective h); dsimp at this; omega
  have h89n : ¬ C.Adj (g 8) (g 9) := hN 8 9 (by decide) (by decide)
  have e80 : C.Adj (g 8) (g 0) := (hE 0 8 (by decide) (by decide)).symm
  have e81 : C.Adj (g 8) (g 1) := (hE 1 8 (by decide) (by decide)).symm
  have e82 : C.Adj (g 8) (g 2) := (hE 2 8 (by decide) (by decide)).symm
  have n83 : ¬ C.Adj (g 8) (g 3) := fun h => hN 3 8 (by decide) (by decide) h.symm
  have n84 : ¬ C.Adj (g 8) (g 4) := fun h => hN 4 8 (by decide) (by decide) h.symm
  have n85 : ¬ C.Adj (g 8) (g 5) := fun h => hN 5 8 (by decide) (by decide) h.symm
  have n86 : ¬ C.Adj (g 8) (g 6) := fun h => hN 6 8 (by decide) (by decide) h.symm
  have n87 : ¬ C.Adj (g 8) (g 7) := fun h => hN 7 8 (by decide) (by decide) h.symm
  have e90 : C.Adj (g 9) (g 0) := (hE 0 9 (by decide) (by decide)).symm
  have n91 : ¬ C.Adj (g 9) (g 1) := fun h => hN 1 9 (by decide) (by decide) h.symm
  have n92 : ¬ C.Adj (g 9) (g 2) := fun h => hN 2 9 (by decide) (by decide) h.symm
  have e93 : C.Adj (g 9) (g 3) := (hE 3 9 (by decide) (by decide)).symm
  have e94 : C.Adj (g 9) (g 4) := (hE 4 9 (by decide) (by decide)).symm
  have n95 : ¬ C.Adj (g 9) (g 5) := fun h => hN 5 9 (by decide) (by decide) h.symm
  have n96 : ¬ C.Adj (g 9) (g 6) := fun h => hN 6 9 (by decide) (by decide) h.symm
  have n97 : ¬ C.Adj (g 9) (g 7) := fun h => hN 7 9 (by decide) (by decide) h.symm
  have hP8 : I.filter (C.Adj (g 8)) = {g 0, g 1, g 2} := by
    ext z; simp only [I, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hz⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hz n83
      · exact absurd hz n84
      · exact absurd hz n85
      · exact absurd hz n86
      · exact absurd hz n87
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simp, e80⟩
      · exact ⟨by simp, e81⟩
      · exact ⟨by simp, e82⟩
  have hP9 : I.filter (C.Adj (g 9)) = {g 0, g 3, g 4} := by
    ext z; simp only [I, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hz⟩
      · exact Or.inl rfl
      · exact absurd hz n91
      · exact absurd hz n92
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hz n95
      · exact absurd hz n96
      · exact absurd hz n97
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simp, e90⟩
      · exact ⟨by simp, e93⟩
      · exact ⟨by simp, e94⟩
  have hP89 : I.filter (C.Adj (g 8)) ∩ I.filter (C.Adj (g 9)) = {g 0} := by
    rw [hP8, hP9]; ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      · rfl
      · rcases h with h | h | h <;> exact absurd (g.injective h) (by decide)
      · rcases h with h | h | h <;> exact absurd (g.injective h) (by decide)
    · rintro rfl; simp
  have hP8c : (I.filter (C.Adj (g 8))).card = 3 := by
    rw [hP8, Finset.card_insert_of_notMem (by simp [hne 0 1 (by decide), hne 0 2 (by decide)]),
      Finset.card_pair (hne 1 2 (by decide))]
  have hP9c : (I.filter (C.Adj (g 9))).card = 3 := by
    rw [hP9, Finset.card_insert_of_notMem (by simp [hne 0 3 (by decide), hne 0 4 (by decide)]),
      Finset.card_pair (hne 3 4 (by decide))]
  have hP89c : (I.filter (C.Adj (g 8)) ∩ I.filter (C.Adj (g 9))).card = 1 := by rw [hP89]; simp
  refine ⟨hIcard, hIind, h8o, h9o, hne 8 9 (by decide), h89n, hP8c, hP9c, hP89c, ?_, ?_, ?_, ?_⟩
  · intro P; ext z; simp only [I, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2, h3⟩
      · exact absurd e90 h2
      · exact ⟨Or.inl rfl, h3⟩
      · exact ⟨Or.inr rfl, h3⟩
      · exact absurd h1 n83
      · exact absurd h1 n84
      · exact absurd h1 n85
      · exact absurd h1 n86
      · exact absurd h1 n87
    · rintro ⟨rfl | rfl, h3⟩
      · exact ⟨by simp, e81, n91, h3⟩
      · exact ⟨by simp, e82, n92, h3⟩
  · intro P; ext z; simp only [I, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2, h3⟩
      · exact absurd e80 h2
      · exact absurd h1 n91
      · exact absurd h1 n92
      · exact ⟨Or.inl rfl, h3⟩
      · exact ⟨Or.inr rfl, h3⟩
      · exact absurd h1 n95
      · exact absurd h1 n96
      · exact absurd h1 n97
    · rintro ⟨rfl | rfl, h3⟩
      · exact ⟨by simp, e93, n83, h3⟩
      · exact ⟨by simp, e94, n84, h3⟩
  · intro P; ext z; simp only [I, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2, h3⟩
      · exact absurd e80 h1
      · exact absurd e81 h1
      · exact absurd e82 h1
      · exact absurd e93 h2
      · exact absurd e94 h2
      · exact ⟨Or.inl rfl, h3⟩
      · exact ⟨Or.inr (Or.inl rfl), h3⟩
      · exact ⟨Or.inr (Or.inr rfl), h3⟩
    · rintro ⟨rfl | rfl | rfl, h3⟩
      · exact ⟨by simp, n85, n95, h3⟩
      · exact ⟨by simp, n86, n96, h3⟩
      · exact ⟨by simp, n87, n97, h3⟩
  · intro z hz h8z h9z
    have : z ∈ I.filter (C.Adj (g 8)) ∩ I.filter (C.Adj (g 9)) :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hz, h8z⟩, Finset.mem_filter.mpr ⟨hz, h9z⟩⟩
    rw [hP89, Finset.mem_singleton] at this; exact this

def axT1 : ℕ := addEN start331 [(1, 10), (9, 10)] [(2, 10)]

lemma hb_axT1 :
    (∀ a b : Fin 10, a < b → ¬ ((b.val = 8 ∧ a.val < 3) ∨ (b.val = 9 ∧ (a.val < 1 ∨ (3 ≤ a.val ∧ a.val < 5)))) → axT1.testBit (21 * a + b) = true) ∧
      (∀ a b : Fin 10, a < b → ((b.val = 8 ∧ a.val < 3) ∨ (b.val = 9 ∧ (a.val < 1 ∨ (3 ≤ a.val ∧ a.val < 5)))) → axT1.testBit (441 + (21 * a + b)) = true) ∧
      axT1.testBit (441 + (21 * 1 + 10)) = true ∧ axT1.testBit (441 + (21 * 9 + 10)) = true ∧
      axT1.testBit (21 * 2 + 10) = true := by decide +kernel

open scoped Classical in
lemma imp_axT1 {C : SimpleGraph (Fin 21)} {F : ℕ → Prop}
    (hno1 : ∀ J : Finset (Fin 21), ∀ u v w' : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card ≠ 1) :
    Imp C F axT1 := by
  have hb := hb_axT1
  rintro ⟨g, hN, hE, -, -⟩
  obtain ⟨hIc, hIi, h8o, h9o, h89, h89n, hp, hq, hc, hA, -, -, -⟩ := extract331 g
    (fun a b hab h => hN ⟨a, by omega⟩ ⟨b, by omega⟩ (hb.1 a b hab h))
    (fun a b hab h => hE ⟨a, by omega⟩ ⟨b, by omega⟩ (hb.2.1 a b hab h))
  have e1 : C.Adj (g 10) (g 1) := (hE 1 10 hb.2.2.1).symm
  have e9 : C.Adj (g 9) (g 10) := hE 9 10 hb.2.2.2.1
  have n2 : ¬ C.Adj (g 10) (g 2) := fun h => hN 2 10 hb.2.2.2.2 h.symm
  have hflt : (({g 1, g 2} : Finset (Fin 21)).filter (C.Adj (g 10))) = {g 1} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor; rintro ⟨rfl | rfl, hz⟩; rfl; exact absurd hz n2; rintro rfl; exact ⟨Or.inl rfl, e1⟩
  have h1c : (({g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7} : Finset (Fin 21)).filter
      fun z => C.Adj (g 8) z ∧ ¬ C.Adj (g 9) z ∧ C.Adj (g 10) z).card = 1 := by
    rw [hA (C.Adj (g 10)), hflt]; simp
  exact hno1 _ (g 8) (g 9) (g 10) hIc hIi h8o h9o h89 h89n hp hq hc e9 h1c

def axT2 : ℕ := addEN start331 [(1, 10), (2, 10), (9, 10)] [(5, 10), (6, 10)]

lemma hb_axT2 :
    (∀ a b : Fin 10, a < b → ¬ ((b.val = 8 ∧ a.val < 3) ∨ (b.val = 9 ∧ (a.val < 1 ∨ (3 ≤ a.val ∧ a.val < 5)))) → axT2.testBit (21 * a + b) = true) ∧
      (∀ a b : Fin 10, a < b → ((b.val = 8 ∧ a.val < 3) ∨ (b.val = 9 ∧ (a.val < 1 ∨ (3 ≤ a.val ∧ a.val < 5)))) → axT2.testBit (441 + (21 * a + b)) = true) ∧
      axT2.testBit (441 + (21 * 1 + 10)) = true ∧ axT2.testBit (441 + (21 * 9 + 10)) = true ∧
      axT2.testBit (21 * 5 + 10) = true ∧ axT2.testBit (21 * 6 + 10) = true := by decide +kernel

open scoped Classical in
lemma imp_axT2 {C : SimpleGraph (Fin 21)} {F : ℕ → Prop}
    (hno12 : ∀ J : Finset (Fin 21), ∀ u v w' : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
      1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 2 ∧
      2 ≤ (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card) :
    Imp C F axT2 := by
  have hb := hb_axT2
  rintro ⟨g, hN, hE, -, -⟩
  obtain ⟨hIc, hIi, h8o, h9o, h89, h89n, hp, hq, hc, hA, -, hD, -⟩ := extract331 g
    (fun a b hab h => hN ⟨a, by omega⟩ ⟨b, by omega⟩ (hb.1 a b hab h))
    (fun a b hab h => hE ⟨a, by omega⟩ ⟨b, by omega⟩ (hb.2.1 a b hab h))
  have e1 : C.Adj (g 10) (g 1) := (hE 1 10 hb.2.2.1).symm
  have e9 : C.Adj (g 9) (g 10) := hE 9 10 hb.2.2.2.1
  have n5 : ¬ C.Adj (g 10) (g 5) := fun h => hN 5 10 hb.2.2.2.2.1 h.symm
  have n6 : ¬ C.Adj (g 10) (g 6) := fun h => hN 6 10 hb.2.2.2.2.2 h.symm
  have hge1 : 1 ≤ (({g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7} : Finset (Fin 21)).filter
      fun z => C.Adj (g 8) z ∧ ¬ C.Adj (g 9) z ∧ C.Adj (g 10) z).card := by
    rw [hA (C.Adj (g 10))]
    exact Finset.card_pos.mpr ⟨g 1, Finset.mem_filter.mpr ⟨by simp, e1⟩⟩
  have hDge := (hno12 _ (g 8) (g 9) (g 10) hIc hIi h8o h9o h89 h89n hp hq hc e9 hge1).2
  rw [hD (C.Adj (g 10))] at hDge
  have hsub : (({g 5, g 6, g 7} : Finset (Fin 21)).filter (C.Adj (g 10))) ⊆ {g 7} := by
    intro z hz; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz.1 with rfl | rfl | rfl; exact absurd hz.2 n5; exact absurd hz.2 n6; rfl
  have hle1 : (({g 5, g 6, g 7} : Finset (Fin 21)).filter (C.Adj (g 10))).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  omega

def axT3 : ℕ := addEN start331 [(1, 10), (2, 10), (9, 10)] [(5, 10)]

lemma hb_axT3 :
    (∀ a b : Fin 10, a < b → ¬ ((b.val = 8 ∧ a.val < 3) ∨ (b.val = 9 ∧ (a.val < 1 ∨ (3 ≤ a.val ∧ a.val < 5)))) → axT3.testBit (21 * a + b) = true) ∧
      (∀ a b : Fin 10, a < b → ((b.val = 8 ∧ a.val < 3) ∨ (b.val = 9 ∧ (a.val < 1 ∨ (3 ≤ a.val ∧ a.val < 5)))) → axT3.testBit (441 + (21 * a + b)) = true) ∧
      axT3.testBit (441 + (21 * 1 + 10)) = true ∧ axT3.testBit (441 + (21 * 9 + 10)) = true ∧
      axT3.testBit (21 * 5 + 10) = true := by decide +kernel

open scoped Classical in
lemma imp_axT3 {C : SimpleGraph (Fin 21)} {F : ℕ → Prop}
    (hno123 : ∀ J : Finset (Fin 21), ∀ u v w' : Fin 21, J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
      1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 2 ∧
      (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 3) :
    Imp C F axT3 := by
  have hb := hb_axT3
  rintro ⟨g, hN, hE, -, -⟩
  obtain ⟨hIc, hIi, h8o, h9o, h89, h89n, hp, hq, hc, hA, -, hD, -⟩ := extract331 g
    (fun a b hab h => hN ⟨a, by omega⟩ ⟨b, by omega⟩ (hb.1 a b hab h))
    (fun a b hab h => hE ⟨a, by omega⟩ ⟨b, by omega⟩ (hb.2.1 a b hab h))
  have e1 : C.Adj (g 10) (g 1) := (hE 1 10 hb.2.2.1).symm
  have e9 : C.Adj (g 9) (g 10) := hE 9 10 hb.2.2.2.1
  have n5 : ¬ C.Adj (g 10) (g 5) := fun h => hN 5 10 hb.2.2.2.2 h.symm
  have hge1 : 1 ≤ (({g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7} : Finset (Fin 21)).filter
      fun z => C.Adj (g 8) z ∧ ¬ C.Adj (g 9) z ∧ C.Adj (g 10) z).card := by
    rw [hA (C.Adj (g 10))]
    exact Finset.card_pos.mpr ⟨g 1, Finset.mem_filter.mpr ⟨by simp, e1⟩⟩
  have hD3 := (hno123 _ (g 8) (g 9) (g 10) hIc hIi h8o h9o h89 h89n hp hq hc e9 hge1).2
  rw [hD (C.Adj (g 10))] at hD3
  have hsub : (({g 5, g 6, g 7} : Finset (Fin 21)).filter (C.Adj (g 10))) ⊆ {g 6, g 7} := by
    intro z hz; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz.1 with rfl | rfl | rfl; exact absurd hz.2 n5; exact Or.inl rfl; exact Or.inr rfl
  have hle2 : (({g 5, g 6, g 7} : Finset (Fin 21)).filter (C.Adj (g 10))).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_le_two)
  omega

def axT4a0 : ℕ := addEN start331 [(1, 10), (2, 10), (5, 10), (6, 10), (7, 10), (9, 10), (0, 11), (5, 11)] [(1, 11), (2, 11)]

lemma hb_axT4a0 :
    (∀ a b : Fin 10, a < b → ¬ ((b.val = 8 ∧ a.val < 3) ∨ (b.val = 9 ∧ (a.val < 1 ∨ (3 ≤ a.val ∧ a.val < 5)))) → axT4a0.testBit (21 * a + b) = true) ∧
      (∀ a b : Fin 10, a < b → ((b.val = 8 ∧ a.val < 3) ∨ (b.val = 9 ∧ (a.val < 1 ∨ (3 ≤ a.val ∧ a.val < 5)))) → axT4a0.testBit (441 + (21 * a + b)) = true) ∧
      axT4a0.testBit (441 + (21 * 1 + 10)) = true ∧ axT4a0.testBit (441 + (21 * 9 + 10)) = true ∧
      axT4a0.testBit (441 + (21 * 0 + 11)) = true ∧ axT4a0.testBit (441 + (21 * 5 + 11)) = true ∧
      axT4a0.testBit (21 * 1 + 11) = true ∧ axT4a0.testBit (21 * 2 + 11) = true := by decide +kernel

open scoped Classical in
lemma imp_axT4a0 {C : SimpleGraph (Fin 21)} {F : ℕ → Prop}
    (hforb0 : ∀ (J : Finset (Fin 21)) u v w', J.card = 8 → C.IsIndepSet (J : Set (Fin 21)) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v → (J.filter (C.Adj u)).card = 3 → (J.filter (C.Adj v)).card = 3 →
      (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1 → C.Adj v w' →
      1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card →
      (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 2 ∧
      (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w' z).card = 3 ∧
      ∀ w₂, (∀ z ∈ J, C.Adj u z → C.Adj v z → C.Adj w₂ z) →
      1 ≤ (J.filter fun z => ¬ C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z).card →
      1 ≤ (J.filter fun z => C.Adj u z ∧ ¬ C.Adj v z ∧ C.Adj w₂ z).card) :
    Imp C F axT4a0 := by
  have hb := hb_axT4a0
  rintro ⟨g, hN, hE, -, -⟩
  obtain ⟨hIc, hIi, h8o, h9o, h89, h89n, hp, hq, hc, hA, -, hD, h0u⟩ := extract331 g
    (fun a b hab h => hN ⟨a, by omega⟩ ⟨b, by omega⟩ (hb.1 a b hab h))
    (fun a b hab h => hE ⟨a, by omega⟩ ⟨b, by omega⟩ (hb.2.1 a b hab h))
  have e1 : C.Adj (g 10) (g 1) := (hE 1 10 hb.2.2.1).symm
  have e9 : C.Adj (g 9) (g 10) := hE 9 10 hb.2.2.2.1
  have e011 : C.Adj (g 11) (g 0) := (hE 0 11 hb.2.2.2.2.1).symm
  have e511 : C.Adj (g 11) (g 5) := (hE 5 11 hb.2.2.2.2.2.1).symm
  have n111 : ¬ C.Adj (g 11) (g 1) := fun h => hN 1 11 hb.2.2.2.2.2.2.1 h.symm
  have n211 : ¬ C.Adj (g 11) (g 2) := fun h => hN 2 11 hb.2.2.2.2.2.2.2 h.symm
  have hge1 : 1 ≤ (({g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7} : Finset (Fin 21)).filter
      fun z => C.Adj (g 8) z ∧ ¬ C.Adj (g 9) z ∧ C.Adj (g 10) z).card := by
    rw [hA (C.Adj (g 10))]; exact Finset.card_pos.mpr ⟨g 1, Finset.mem_filter.mpr ⟨by simp, e1⟩⟩
  have hD1 : 1 ≤ (({g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7} : Finset (Fin 21)).filter
      fun z => ¬ C.Adj (g 8) z ∧ ¬ C.Adj (g 9) z ∧ C.Adj (g 11) z).card := by
    rw [hD (C.Adj (g 11))]; exact Finset.card_pos.mpr ⟨g 5, Finset.mem_filter.mpr ⟨by simp, e511⟩⟩
  have hgeA := (hforb0 _ (g 8) (g 9) (g 10) hIc hIi h8o h9o h89 h89n hp hq hc e9 hge1).2.2 (g 11)
    (fun z hz h8z h9z => (h0u z hz h8z h9z) ▸ e011) hD1
  rw [hA (C.Adj (g 11))] at hgeA
  have hemp : (({g 1, g 2} : Finset (Fin 21)).filter (C.Adj (g 11))) = ∅ := by
    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl | rfl, hz⟩; exact n111 hz; exact n211 hz
  rw [hemp] at hgeA; simp at hgeA

def target : ℕ := addEN start331 [(0, 11), (1, 10), (1, 11), (2, 10), (5, 10), (5, 11), (6, 10), (7, 10), (9, 10)] [(0, 10), (2, 11), (3, 10), (4, 10), (8, 10), (8, 11), (9, 11), (10, 11)]

def allPats : List ℕ := pats ++ [axT1, axT2, axT3, axT4a0]

def cert : List ℕ := [
0x2bb4a27fb456d898ac52f1f1bee597f2beaab90b8a36bddce870422c694c966e3d3010fce118a4831dc42179b2d31fecfcb3fcbef44957a4c2ac2270cc62bb90163671a60f219b61f763704efc2e1d0839c0e37a92be01d5eedadf44de582d00d4c30a160761add6f52d78ef9a069b68a812f0848031ffd0fcdbe06bc99876f05b931708fc028f742cc3fd2cb3985c26369f1b3e5b9aeb1e5857f38e2409fe9e255fc65f20e471f87f83c80c1ec5e4922cbd225beb1b73c5c29a970e811a2af284a04ea253f977adbbbc2458d643b85cb9dee5de9d0120a36891ffd74cea880e579735851b0c86d1ec9e8b76d68180b8e3280b5c13da832075ef9f0c45fab57541868d8553bf0fd9183bd1b88f4b632ba51720a76fdfdcdf4cfb9075aaa71453ddb34a42592b05523caa67054544e8e59cfbb3d3f52388edf0b8e6047475bf84ce3035f274bba90887e658603ffcf0e2f46a8bd96713f3a7459eca814b355b3d7c73cc8d0142727856a49eb1e55019eed166645f4069692deec731a2ce8c16bcc1ee1d2b71317dc94e574b97c429f58575468c2a91fc0b93055290184ce4c3a0961702c4119ca48437c3273cbe69a89cdfe254bd11da905db88ef97326bf92bff988c06326ec506305055e1467fa8eea6923f798f6d25bfd4b0a1206f1f6be1499736ef3ab2950134b7c68d3c90233292809f0aa25fc654314c1d4c332a3b8e50eed5de1c2776e591c7458d50b43d333317cd6fab77b2c4a395c7698cb218c12c427e9a71b2fc57d7d663b924efba6ad6d90dbf2288b031122c70da47d6b962ead10a8ae226bcfce619c20f7941912320128683e41eadd934126ba414f67037fdb7b2603c3bd39ea595176ed80a9cc453c5755a457fe8d6027ff61fb156a70f242feb28cab897b22d525c93e106a76123d0914d85d4e7e2208fc6c4fccf8649fd07a9490cad0e71c5999860d8bc1e048e277270f6a233be41d3740b8a1743e379c1a4e614a8daff59bac4c5056e47b875a1f864ad9621b670d92c18114b5338c270f20baef1d247677ac0fcbbf775f9ca2fd27a768ad47048237a3f3b3dbabe4871f61113b6a9ad073ebffc0d099283be85e7402167258cb81d1ccd04d3ffad8d9da811eefb44ffba2ef6d8f166877ef998fb6bb3285af0c07b5f49df976fc4b59bcb56d7f090d46649365a3f38b4ab343f7661bb7bbc43e4399989de94e2a7ee8354da0292d51c7e61c851f887e02a66992c7ada7e752d5df25035c1aa8e4e6f0855f251a626d4b4016574206a1c6b947a5cfd5cd6a1849c5840efbf2b398047a55eebbb8d16440a8066148f668abdf1f8ac42a64141061c0b61acec704164c0c3bf38ee8bb8e70aaa8286d223055594d9fa4816ff0d603bbbc619a97f35ea115f658d3f5d93e17c410a14e7ec925de6bbe8f7d4a222682e1fc1cad5da67b69571427936d5a6abc2aa3684097ae3b25d340c70087681e801689322a21472f63d7b00d2f29cf651ed6abf43024e65e8da19a7cb29ee82ca1115ef14ec35cd04c75d7963a867f629eee36421a7833cb904be324316b2f2ad7e27ac45f785dbe46d4c9ad615d5eb4603a4d4eed06d8bbca88868fb4937c114a4476ed14ad35fbb5b8a5dae778398e78fb60c9a9a0891bb90a98bfda2c40e756df68f90dfc58daa9615585f4b4c987bde931aa6e3489b021cb9322b356c365647793c2ff9ee91f634d18433556e55cfc949db93cfea786cdb4c3c2c00463c36871e316151a0322ffa566ba29ec3f0454dc56c20ca1c51a075df4889723fff45301e244fcd34b5cefc73e4b216e7f9c1ef48ec384d7556e198cccd79642a479926eb69f326fe31aaf7ab5bab8e0ffb5ef71919a40885560354147cb6d3abe47eae90459af5fb2eae0192d4f445be0edfe0566274a75ab02684aaf48f8cad2c162a4939518a6ead38f4d9a8830340bc58c539bdee25844b54848303896daa7adff307c6e2788a5a446c411069f6a2112ca3272345f8f0fd530fa043e3867b3906aa3b03d2545a0f96c92dbf07d32048b54362df86246ebb7fe8ea18709c3423bd575940f5b0db711d3a6423d48a5c539e9469460782a12b74b7fa97ab0ddc0ba8586355e385c97491f01054a7d1da73ee8bfb4b38e6ecfedbcef17412a433d3cb90f9da08d5e505dbdbacb7c017f304bfb5761eefe132b796513f69d617a6b9fbad75f627cd2ebb83d3aa4fb642371ab5ab914786af7e639ad007ff3b191c57fef7e2a05339d1d3915cadbab82b6a4561e0b2d4e8d58195b71579eba067a70ee1dca8d489a8ce5916fe06dabc00db2caa7b40aa9b34fa3cd1133ded882c5df530943fde088e23dafbd139890b235f14e15cf6d571310e33d5dcd2febc3ff2,
0x183746f800979126e74eb7b336dced7e8194f88a73e038ccb09cfff532545396a473e0a1381f31fb1b455c21274cdd74f850afea72565bcbb19fe2f59e6990e54341086d6f0cff31af99071a3a17d08f38f9f03e2fb815a8f974d8b736a57e2dff8b30e4b6d843720e8552f61145c5d8b6515c0701d76c6e4814b2f985e931f2216e9ea36f87afefd2a9150469b589d8b627f6939316c25d0a867e68760f3381532773b3e8d9db765a46e17224640b0f1ab705ea59f8cb8d9d83c5d0774c0d73721daff439c344c35ba35ead197ee5f1f66c4cc481a4ffc38828812029abacd827ae7cf944162f604b6347355ae2f761c3f3edcff32c5e3174ec74f28e7e5cdefc4676d00889801301150e2ba9b51861a0a495866cf808a4c00c9c7ef21617ad188f0efecd7d1603ded7f3314c5cae58dabd797a43f9788dbb0c7a777ef819588091942905191ece97d40d17c74144dc54e837f3c26d9e8716a7ec033c8b77c11163e4d633f7a6dda4f2afa7a8365a3cd0b0d68f1b4cc4022a392e066261035a9baf2962f5f714526ed41b9dbf027a4499754079fe536a932cde24249221f9ea9f9f2f65921061455becd347146f33b8e0b032fe12303d61f80c6bbc05e7075c7e1847a902f7bd51f012e5c446219f7ff8b7f4e6ce62df3178bae0a9a1263730d3980867195351de41af719036ceeb412796bce6c5953c4fe3d912b395c77070607d944db1aad745fa47032d3eb63706ae3df10229a7cef0bdae13921e9a43748fd6d9bb49fe00997b0ade51c588625f167a53808dae5f452b3f8fcc4c5225cb62a08a2a2167a678800facfce54d24f8e40033b205044f37d4c4c0bfc3229622b5bf8b21e81750299bcd54aebf7debd697f2c7164e81fb834b4020dd41cb8183bf4cb6ebf5143113f2991066716418019800410d8cf248fb7fe3b802aa0a61cbc42788b155703bcaf06f69c6e37e4fb46118a36b9b1d45788d85b813567c45496c58261ce3a26608e72a39b89738e8e679346a34e88369d1984fc0b9e5e681268354520dacbe5e06202bc04091323541b9a31ce6d4f854b54e5637931f9065c746089b49a74d4dccb313ac13d3ce47e35c8a6990a6b2c3cff76c4790970a7baecba7a2791bc8f2dab435205b64b220fcda0590fb1fc6a59732dd6bf91f9d9bb97b5cbe65e56a305056b839b16ff965e3fd65b1b1d1cd4d9c02197f73392e19d8ad1db5487210b2a572f7105816c787cbf09ceba1aa6f6b57195884906d2f812a97185810296d75b8db42569162c6ffb84c840211c038018555680855623771eb7602233fbbc1f7ef2bb992f76f686e7e3cdc74c0eafa81606a5c399e354c4382f4d8e22b188a6531d9d47c7b7ff63ae8c5920fe3192eb6bce5812caf785b1e83065db7b35a0ca34fbda7a189d338552180bcf204637154f810b331bedc69de0f329159b83f9a66a9133dab1b447b0e82f0da4295d075b6edc86759c1b1ce6d03cb00db3cd6d74829446a7c6cfad34b0d108ec9032802c4ab4e879c8d4105f62c49707101873751e8a2405cd771696abbb10b772ed4aa1ee735f1ee4b2eb64b22f4fa1c64fe534aa9b60e82557baeb6cbcf99717da67b2791614c07f0dbcf7b755c6cdd70c9756450be3d7199884acbe5ca144d2e424e21421f0b5445227a1a661f3cc612e6ee0bc2a2f42c3c61443b3b3519d84481cb9efeed89d9deb8912d6424a436c4a00beb9b032cc7a3b7a0b634845f3ef832b0cb1f2d8d50d00e6ee4059f236ae229fcd5d82977bc2d4031ccded6a86e6067e208044d70944a8f5ca49dd3ea70c111b627575b44a95ef9e5e9378a46c083f7c61315a71f77075ccfe168eeb40af0af832f85754d896b81f557eb890d8946883843b01f5621595ce32b78a3e5c99f9f9e6d2375bff32524811010779bfd3926b1064d66d7cba598869a6459a1ac87bbdfd7d5fdb36619a745aee8db55257a1818dc73f9fd238920b32453a0d004c71451e74ba2b7f21bfc559a6bc45409158aa1a6b0ed7af96b56e3aa0695a409ce0839f7ab32b4452f59580c0dd0137ce28f1c6de4cdb4ef8fa93213858316f1b24287dabc4e24a1a1d65a2da0ad388a589b880eb2c228448f7171474e227bafd6d14375f9ec62535b3bbcc09280855b5c909778adf547699ad43ef39a11f754ee754fef9eab6ed6cb1d216b0a9cdadb3f28ec0b028531346385ce91af63f238b32c83ab704465097cea70c3d095cbcea289f635706e39d1dca9eb8452358180432889ec62da0b6db565c53a5e9d92bd08491e8187d24ad141c8d7f26bb77c494decd4b8a73eb66d14da832bf37ecc346de4cefc8ea8db,
0x727d6de18b82bb46a38edd3d61da8626cff81578ca04c795119d586a5a838b551b7a9c6f9f614f8448b28d4a052ba8b715adcc2ae41e54ab238e155602519965f220a3486a2defe0b66e38e1e717a800b14645c66e8986dea7475863575c0a69bbc6d657571d223669621c01dba550edaf2624e8a7402244a9e62e51cefe1555605fbaec2d03518651198ff66972f3dcb7b78821ba182f856e5caf74fbcf0ceb6139a5ab117e8c89bd6cdab1d128b1265a1f1a4e4cc1371b2b4d8393201ebc1c3b4ab9d581a30f3d1de53ca3e418ed1f8cbe4284ab80bdc4fc28218c7200e1edcfec44d1d2093bd500d423934c188206b4937774eb597be485665f900b4bccdf1b27a867c4a30335a808abf6bf202c1621b6ebeee8dacea76ac2e7a10ff81a57e4b2646c63da75fb697aeec85c908ea37253e30611d1c5c2e50c4d8aa33e5a09e9aec8f9e484a62684616ef9f9b6bc641534883bdba53f8618d6dcaa02e19df066db50091b49be0d94b70403984e8f7c5be5ba90c949ef86d7b982729b80d6c7d015ea537ba4f909ddfafba8d171a326145160a6f8f8aab595d6e44c0a635a3fef26ae26b9f17849abeb1d9df23d484a988fe5c36541d93d72f38a36540e8a112c3e482da50cb1e2e987d764cfc9a775d55a81e3f5981c6f7af4939d296cd06061164266a2aa8fe12574154fbeca14c43ef1ae5fbeb01e43c38c3069f4c2c42217d6bc17569256ad32b7a96e5ffe114f8295e04d0a0d404aed3fa2ca60a46ce1ad269cd84a3c1efffe700fd1823ee5fa61d10f999f56000323a1aade37d0f7cc6d83bb599d48a99843b52021b3c0481be43a64b9675c0692fc506c42a714153b630a5108b59624ff21b33baa8e94fa0266687fa21246cedb6e5079ccc8c7a6c21318cb868a89dc8d453e5e7449627ad9c1b0f5b14a46d3f9833070bfc8ffb58a7c435eb4eefab59420837e96ab1623f430506fdb6747672a9287b3297fc05accbcc3c54c912cb20c1e54af089c2b2a8bd523eaa1f07e457629eb429afba5f69a7f05be13a606c00cc5154d375778c5e2572bfa8099976364f85a594064e86389f68de2d97d58009e43e55ef0db5e106d9c37e53ac8ce3d5161c32cbe2b0dc2f345839536cffdd42be895228f9b236da5e4f918407d9904fc9b1b88f27c626733bf5bcefe09f3e9bd6163d88eb33a71c2609e9ed14e72d61c923e37b0e6b9b145b9e760e135559839adacbbe993d4c5e03bc6a24b328238ae3ddaf82ee2fe033b527a9ee8d5aa4187b2d585c4ca263a04c567ca3315fb5644484a7f445b52470f20841ae55c7ba73a16f8fd8461f9be976da89a75ca7a7c5f95952683dcde912cb6fe17c42e2d1fedd04f19dc0c313f305b40b11c1d06fde17c3181476b0e5ac4d1034bf721088d7e84ec21eb0cfa7be5023abe6da694d09b9225d124179c5c9ee58b31fd476033f85608b42ff1a0f25f4a7890500e8d1f75612b80b089552dd54726bd7b751e70a34661a21322938fe869f21fbdf4b968c4be1ffdbad6de7e80ff0ef24d3858cc1987060c41e66646eea276a862138aa8c1334d13f08fe6b639d0010c2808d5983cb0ee707884e277b51e1791b8ab1bf94c021b1da64260d518277e94d3d18f2f8c059f842b557c99fda6d60f3c23cbc2df88e55d04e11b19f963998f6588f8ba1e43ea9b565e440e96c450a81ce6938afd1607a357d0f22ec6841caba26e4e544d05ffc10ae4e9c4d4008eb6615763b16d0a0ad057f59b700ba330356e107828fa71bad22047c2cc8b8a9701e6e0d7cc759fba4d0a7a0095c8a7aa78dd2dad02ba996e12b336eec3f5084a7048be24f010da06aa6c0ad141bba65f97b4872571e5c56b142b7dc8bd41b31ae5431b1d21075fa30038fb56bfec3e069ff36ba0a8c8086fa8f0f871b29d8d05c62ea59910731336a5872cd4a7affd6388fd67d46bfe7decdb0816586db330282fd75a4681f3860b65084b60df5b5469c7529e54f88c26b5ac54c7a014e0da613a40cb84efacb6d3988faaee42cbae88bb7d5eb0eeba070b12efe5ef2ff126be13df7d179b3a9881ca00252fecd8fe75bc9d4d2fadf076138e7d36231c82e6e0c0c7b6592fdb864670211a91ef73a666138f2207264004027a13efb7f93b80c77cf9d24eb6d10f7959ea33f9acf353e91b2e76e9b5669f1aa84f5916fff7b380bb84c9868892f41c95cc5eec5bcff660cffaf8a637263c97d29985e9,
0xaa2ee0e9d2913ea7d7d7bd2f58b448c2a96749d66ff653d7765d889cd7ceb5ebbf4219bd90878fdf881b431b2e667b0a09bdb804d05b1a81d2e069c430d0298e2dc751a03df3fa4d99058482df511fce366b30fce6647b1ca85a3e77ba73ea2112adb59b3bbdee5e0f051fcbfda3ffc10f429d8a80b1f3e68fcc8a535701d3d447f9c6008ac30e0ab41b63b96f8143b880db15b994fbe3600e022f426edad54aefbbeed249c185810a154b6f335acbb1194c2c19112328344c86c48ad0d762f3a02691bea7ab699a6bf88a6884a6225d91fbc8722b31f76fa7f3405952cdb3fbeaf11845988ea91b06112324fb5460196b922455018bc4bb1f62503488dd295a2d4911ec40a1cfb6ce2019a0d22035d3988de3c51e087ff65754e68017d9ab9d7a628ed72ae53cee39af11038ee9b6d431d8716d2446a1e270085fcf9f65fb7ba5c01da3db85df3045c4308cab36bcc615482b7b662b37cd57664a2b8c2daaab48fd0795faa67ce481fe6a831fbc29269170b72b9f26b8694c919c0c8a4cecf5d9229649fce0cdd50825e3b98245dbf2ec74f081152323524c614fbd1e847079bada8a68a9b087bd1d8a5d5fb0eb53c020d5dbc9177d0b100e746e84398798332a2a683c999f761a3ce785a5f244c5eea4787a275fa7609aeab030ef546aed039973026bfe5aff8b071605800585ce6f72d60041ed38015adc76f5ab9686d5597f403af7979d07b5f94ca9bad29879bfd09badd311c484abe95491b4fbb537433a719dea6feb0bb1b671f9d1c5be0ceaba9f58793aa99de6e1a3c0b3d98fb87a9102f833206676f29ff8f71c0d54a27d85f7f1d1ec0e789afa2a53ebf08f99dc38dc7f93324d512e1860054ebf6a29d88cc0116a641974ea20a8e9d450b367d683e27f2ca1be5f0efd8898a5c270a05fd3ea5e8ac5755bc57fd626b65d7dfd6e8b9948efeb00718802868ec5e6ee6dca6530fdec1e5f0bcb9172b95d8a14a7ef760c8e4a5360336e57ac7e1cd9f90fe13ffaf8e65c4143c04a15e126132b1e34c5d77c23efcceef749e9ea36208042d43f85cb081714d1724c7d8aa05738571cbcf4f83f9d81ee2f9ddf5670adb2eb5bed37ef1e57a0dd040deb12876629926a7a1ec10625b36bf0c63d6a5f3ad79b65e5686cc98e0921e5d0759b0c70df11e3fd51ced1f1ef6aedf85647d60a1a94353dad741caea201dff8ce16f89a11c26d418f2e8c323df3d9643d69a87866fc6b41a7b5c8aea2ab310fd76e9ef9e624359e295db2ea3c15fa5806f24f25bda067ec29409f847cb5df1ab1e1357c750ba39712387fe522c7876ba055b33c4a5f827ea04ac105ac5524caca21b84e602a106aa2a1166b7e5ab41584abf5dd084ddb651b388b145024fc8554ffa33093ab643686b1aa9d2ebd9fa55554061b2e59442c425665702925947cac7fc45d095ffa1058c3ba5851dd972560b399fa78deaedff235d257fdd5e9eb95b74ce0fd2433900d074c8dd7f9aa0d106807a31e21073bc6891a597336a6a751733ed4ae334ce8ca4e880a2427c721cc35239424380248259847631a49b0511c34645fc0f950c778c6e374b16a49ad7eaba4e5870ff4acc4c0edc3b3d0f77f9ce912a4cf816cefb1b8d4dcd5513f0705c21a59c8679db0006ae7a068aa95cc628d7f0b28e0736d45df809d0d798da45d56420afd9cbcfd68641bd322f860e294d21bfd2a061d7e7d51ab0f0eef38d14b0e8cbca7ccca6bc32fe626a0ace29cabb5cd12791ee504b9002a91da0946c15a1b0d395403782883aeea67449cbb98a9e02694522eadf8199a5b34b7d8b2458f49962be5b7730800169116d0fb8c5c117edc0b0cafc1cee2098d23d3b7f61fb440fa0a85dbc44f23b8d0cde0058ff1aeddfa4034e989ba7c9a67d3e733f932a176f78c7306acb543ac819e9e97c2cf80b12543c8b1ecac876e75f8420c85101905bf7ebee22d55b1609021fa49a34c171ab60c747f0cdc4e89ab934680d2aafebfbfc517dd285278fc12ef7597970229280a5ca6144aa564acf5217de0a83918c830e01b3850662d78495ce7ef8cbc3040a54e248a9410a95dfa44422c02b580835525e68049ab11f04e6b01a2649e0c3e9fc6b077ba3dbcc6826bd689b7c74589fc1e8d87a2f5ab1b5248abea4a79ff8c8c982f435366726714ac6781d14bad455df0ac8862a965866ad33bb645d46a3eaeffd077ce6bb81d1e9271a9e3c451b6cfc64cadea928a351aa0028c247281829b87fe492aaeaaf1596f40810ed481cb51465b1abea1a3089818d7743b67f811c025f23b5ae24bc29449a6589cc7b26f5ddc9e1447fa62eb51d0125183b06b57d61fe044bbf4465d920b4fa0491f64a537e844998e335f87d4fa84c05696c63615cda612289cfac2fb83b0933fe68c8fffe,
0x26d38bd70a8943b83d0dcb5e574578aeb010fdd5c861dbb82eaabfe0924fc632522a80de7998d3cabceedf051c7f311f3d04dc2de72b426481130f87a53b5954c9712c65a4321501e152d8e8d872c7617555df885412a74fd86e0c63d19fb963b0f3234115b4ea6e2665dd6b9c482287b5f91ccc06def9cad91606c3d84f1407a713c5026e47fa81cfacb8d7add31648f0a751378e14bac549a5dffb1d40ae5f5c6f920ef9cfa7724a038173a6a818a4fa2b87900c2a0e1b34f3d9629e2c8b18e082a6aee620ea20f4fa9e33a99ad5d6f6d2a274cbb0c58612759571fa1e784f1b546236fd2b6e42a06ce82129a6478547cced115426e67adfb936e72d78ed06262a633382a94547f2fbe48966de5c42ca4a942565ec8d219fcaf67d48f05258e968ba2f25f5d833f577a556d0b57d38551d86560e57babefaff1fc139e14245b78d5c4f32ec56b804977d62ad1a28197a69cf88407cd8ece993d1fd492961a32fa49c1140026ca17604f7e00994ca07a74b49f677356dac7f97c317844f983ee37c81a41a933e789f6198fc7602a52e05072dadb08dc399b1145d16a8f61d10ec265e9bf385433f77bae71c6cd590d15bfe2ca76bd6cfd6b93d1702d8d96cb741abf66a0fd1fca52fb3970aeb138c6c8735ef86ec5be202e35d3c9ddf800cb409f8bf2c4a92ef557a6111099b086d0a0d7c169636ed0fe8a19055bce095e6eb433f39affb9019fdc8a6bdc078b23e18318359d0082d8a35722bdcbf1de88e6715274366901c169134a4a1c5bd614763ca74c3250c6d7770d02606215b0c24e1d3285a6e3fc9c638e0ebc499ff878a5304b9d3ee3bcd8847a50873bb3c60386319e02959bd90ec91585123071d730f5acd5af7dd1ca98f61bec7b1b969115cf588e23ebff48d8c50c4b87a9eb49e5b14942ddb45e812024bf4c03afa39ae1e0f8279c5a51f50b015be9df8a0112b93d24d7f64c6b3f2c980d53a0bba12fc1969fb5f064d108988a376c98e84d3727effb538116adf10365f45deba9dd335c5f4bb15a6e40131c2a42b72854aaa69821317940662bb07e6e9be578de0a5c13edf1f3ca333d053519bb02274f45582759bbbf980c5152311ff1bb60e3b9c54ce29bf425ceb1556621d0b348ca28483999eaed3d48064656261336944b330cf027eeeb741d98b25c20d9a903c9238a3a94c75914c8d7829c5d8774c45676e246aa9d2fbedd9b7112d6382dc2dd7e7873bd93979d3f41ad64e6dc83c90ce09aa3809e070b58f2b83af781dcb34aa1503564436d26055cc4b182a33f59a00e602401e7fbe3b00b4ec27804bfd78392cbf34d4b51c5f108981c977559b701d312ce6a243ddfe65db298a32a598ecef2ce8f2bf53f1e6983a158f2b19ed4fd364568b049a02fbf1cb162c849cb09bd8c0a9e44859806e3fe56e2a6d6b3bde5706d6f060ec644c34e67b2379a82cc057463af903b267e35213bb24103154e4947c235ccff1668a597c8aafdeecc02ecf38445ec80455fe486150d7e773fb40769367542f9897558818bebf6dbe9b738d47894a7bdbc09a1a1b2e7e0ef68b248c25bc58ecfa057536cbf0aef068781f4b6ff0327fd0f7c99f294c3d65bfbc92aa7134a471880184ce4dc364164757e7c853365f8548b3aa271f310b04f01452c6c8b7c028a9e5cbf5e5dbc306a0b3dde38ca277b8c0356f19507459c07b05aca29fa40a210f2e3df54cfba18c0e7825e6f82f28d59dc17ccb7cd1528f855c87033ec490fbc06e98f1ca3cbf7874bb577658c38be956458c0c31ad856d7401b9fdbf23514ec538fd97a3597bcffad53e049d3598f4c8825c0b752c784a34a13f03198ce01439576b89d13a7b1779de098d7e104e0768b9ee032c497b17b1e53f910fab1d89508a445a023c1509839b9ac6b774748e58047c4f6b463bfbe9cca94b071a00afe219dda18b14c88fa77a352fe6f15eff2504d00ad28607a61612de1fe684f0df787773ec2d228d9b2904a1593a09569c0ff3bc671138993815d46ea6193c94c947ab0ba3fddca56514ec2d536bb3a4c53b16abade8a486077b776160c9fdb72fdea444d4a1ad1933db786651c94a4feb11ecbc70f9baaf691aea848cffd79726c667171561adef769e0e9b86a30cba457d1c309f7bb422376fdc41c8ec139691019e2575e490891a831aff075d8036f0ca5e5cbb18c503eef922ee5493ad569093ee17becea9badd1accf1da881a09546172729f21e672bfb2f48a9045ea7ace650f5db419bc27c8a2dc31177866a5792356c6c56233b1055cece7b1477a44255b1b1677215f5ea30c067c9a04b08772cc2cffcd44ffffe,
0x1026a3c7ee1b7a9ee0bff8d05c181080275b7915d158ddeea1c280bbbf6c4b34abb45961a78dfcc188ba6849e242b4fc1fd122cb3b85e2227cae3a7f6a8943011d423638e8efa24b25e12f5871e6450f8645afa813e135c6e8aaa9e02074ed6fd796cccdcb5ab09d3f1b288a886d8e728f8c9df8d3fca2fad34389a473302717d8b65020da4e0931de10ed987fc433602917d67fc8e8f263ac678ca9046c3f49e74a7428a1eec8c6346d8dc2631ceb444de58a46e0ae1f790b7e6aa6a665a42b3ddc62171deef3ad99767c0da534a09e8ac8b0a46678849114e465e28740fc26b58a1955076a4d078da13c64aa36688e9da57f1b5a8a3d829b4118628e82d0713602a1f876bd96d5f1d338c53512188100a82e5c664fe469d73fa8233bf1bc2d1e0c7096d31d41de48d41a8418f9ae52a629e94f611ce3ea41c5c1f5023a95fa7d89b2d1fcc3400822385e51e8094c823f8ee2d526a29340b42db4adcd08f92b2788c5bcbe434c3ae7b41c0b71f47c1ff9a31ddc1c0b0545879655702c1110dd3796012b9461c6be972dc77de74047a0096703319ab03553ab5a0aca513f66ae5f7e61a7ce3f0e56e274d28a6309ae05ef050d6db2ef636093af4b2fcead9c6e6a76e4ebc4ee69da561501ee28d926c43c1d99f0d0c9c6d04201ecca378e96b431bfb1e3c2d6edaa322e066a7be90758c1859b2cbb9179b27285e2905ee2eac55ed490fbd3f2af7604d9e8a6a7d8aedfaf50e91cbbdc578dacf16c0634db35b8b8866917e1c5c16f4a8c77d7c3cb47f24e0ef1e8c50fe5f06f4852402cc0b5d88f0a436afb5ae4f20496ad1af97b3bad626c493171dcc619f49b1f7368775a194022880b56796d396d9be21564c395331f36c85274d1d5691cc66bd165bb98f69cdd0030a9664d288c9ae6aea06258548f439a6c0286402bbac2f83466e0a9ef6baf2f6effc598f12bdc5129b448322a6f15135336c85ca3f38c39fa50438ba1c877cfae14211b0c6ee53381638bcce7fd48d8dd579fc984bf26f6b171a2196d0754cff848045629ef1992e9963085598be56eb29cae99b9efdabf5957d986eea91eef9868a1ba78d325c88e114b2c0078bd1c5b372953838271538685ff7093126190b06f56d5a2b2931f3233a6a4875074b5c5b689a8d656fe593f721e5897187d710dde796d2ced8b1a1de82bf2414208583932e0fe7cccfbd6d106ad5ba53146444526ab5d9c853b5d20be7072f90dce3f3da03585ba0bb633516cc9086d9a317fabab5d3af66788748d5f629d658760c7a997e4de8892c1667cd403f8150a3c37d7443e81bd09a34735013db3753226fe7a0d17d8d32b570f25bd64328dcb8af829d250be990c48a63f077156dd4c3e3e1e5d2a566cfbc67512976362647f97b5b55fabe8ad7b06c67814194b0fcc1e1cf6691d988ced581b3e465ede0a72a60ae0cfb1f687a0bda14436e6f48a370404fda107b9cc7e0bfadb6481f5caa74b9084fdd7dcd29446618c498f4325a7e21f86e6b3025c07c6942a6e05873e0aab2c1c06d4888fb9db945804d06a13f52a9097f40590bd3b90353a2a74fc3f6fc5fa7a9c09c4b82c0b88d50f50816c892e240270cabd080f8066654180f014750e8dfbd717941353f88ef38393f7f09dafed2e56d95b49d56f98a0a89ee47ad3498c3fc17e69b7d77931315819b4c3cf8c61583f6a87bbb0e91772e602f5d3f777a19e0920b5066864c2195bfa52b2ae152ea66caeeb96bc75b89b7dd6c7c45735c6f4f5af5fbfee0e18f0ebcfd839ea66d9044f5ec499b5ab7964557286c4a456da41d2986fa6b24bcf7ddeb35073d4ffe5c2c24a6a21aa6a41ac5a38b606edb0e50abb78585fabde96dd43ded742d8e3edcf59a4c13eb874af1979e126173af486ef7a32d986f948b9b5e22ba7e6712bbdc2896afe80a3e76ba39f8d716469189572323f962357cd640deb3bc46dcacaec06e9e70fdfaf41739608828894434cf20b65e2ba68905c5474b03f6ee14c8c083684d25ff656e2ab78aaf2bc4248eb243153f9706c104c9de7b05a8a3951deac1240e512ee4ad8c0c8ca360ad52a810ca651ea58ad91265e847c540fac1e8ae11d3894e63b030cbd63e4db42a897efa64934701f656ee32750060a4908f08972642ac0b45243ba3c4a072cf789f18b03088542097aea654e5de7d7321121da298182a4b536ea2f1327e9cf47f94b448ad61befaed83754acc4b056a71b5925da6986638aa11c8d586db7bd4a50af3fc584a43074365b61dc9376069cf0622ec289cbe2e9ffabc3d9ca0e4bec7f015e86607468e48d60c273c6c9b089c8294352d275a7d68f4cb5c6e7745e91b36d24f7d4a766983c6be3fb8d66bb387bb504e4df7f99abaa00bacb486ae2cc62f13431694be6806851,
0x13ca6aa0744b7e5e5974b65ad53f0a345ad59946aab198ea04f264bfb41e593f0efc068bc953161bff6b5353cde218fb8e477cf360e2431c71adf9b9d3a10f81460622660fb860b29c65521df99f8fe71095bad50ca239c2463146b3790b0d7929b6936b54172484c60c8ad437bfd0869041bf47577543bd9c2e146b25bba7100698fe952fc2316a3388ac293746939252fea0b216678e72f05715191c74ffe8bf87a1b5764534a2b266b98197c31091ebd889d8936124e0bf6033f9175a18e87a6a2f28583675104c7ef1d8e60116fcc23f3d16bad855876629193fe0d8ac723ca846dd06808193666e60e35e3010099f5adeebb5a9d5d358f32004d2244dc7d8a66d972fb03066e63dd19efced1c1b0eeb013fc8ba8cb22abbb31cc1219a3cb93c043533dee89d5117bccbdf298d605b9d4faeea6ef61f68de5883be02e014a52d7c95bd72f1aa0a32f5682f15b40ac3448f7daeb7e95175414a5a578d8109fedff1d013e78cb3fb41c9794f1cc3dfd71732d91e1ece68464012b626bf027f397a4f153bc6b30884684fa4350ef20871cdfc99fa5422b5b6556fcb04f44ad8f8df6660f1362f8598a532baa4b8e0e37e3401d3dc916b163f5c37e085d4d6fc19f84fd141365e673ef836b2432f91b7c2408854ffa702d05e4e10cae750d1667513c43774d2aa8a06f522e11bf9f061e5cc808e7f16bdd9b296d53f35cec2e7ee59714a2ee98bd2befdeb037a2b19fe8041a82906216c3f888108a2d821f5c2efb28e6f9f03a98233468602c3889f78e7773b412a7905fde1554a4050f430d1d016c879feee0ba0e5448cfc1d1f9c485d4885a1cb2b97e5a4e55ddf041d605e6e48136643b106e6c9b7be85a6325cc634e8b2962f643a154084b146b4e11a0c7ed34a32276c7b4ea53b84be0241448bbe7ebec0239f2cdfb6157921f8b54db34bb4c47a36928547eb6372f6964e44e38142ad7f0881786ee6623f48b8e495c9469ce36f594dc3e61046e43d3945471800e98d96bd7d04356785049aaa7d372b5aaa36fa76252c89a2afdd0f2d7aac12e5947a605f2669c4317060bfb3797eb8ae785e4fad7d385e5630933b26cfa0adc52b54b25761a96d9f15046b919d98b9f2777c9b51c8de28b984a6848dd4565773e53121f68286018568a9e76fbaff8a205ae7071fbb10d4ded7e1b857b40bf177aceac95f29a9e16019c0951e0c09ea30d389b38762d400670ea152ceb0554da76e49ddab994f167c27b42fc5e8a4f38d6ab35af2daeb79634e1554bc0245eb6cfb550fb1a50687c4d7a2e01bea23a5337d7b9ad2d0bfb48156b0320b93a6684485d2e19792c22c4e3f137bff45b042e418926622e1e52b820e7c64be45f53713a67dda6c702f2907dd15d3ed593f3f22c66bab87fa27332bd8ce5232bec829d540ba24caded3208396749dde2950d13bced9f119fa158b52c45076fc9db5c02d3864eac99da15b40f2625a0c636cbe7bb3ab93d5b3b44bef373c6e7ce916921c8d431dcd78c52b4f3395a924d5536a47b9136d020f644f75c05dd74951e46c15559294adab73294407d63d564a780f88f9db187dad842d80a01d585f7075c21d547b23996fcdcd0148de78d0b869fe78ac679e77a9401f1cdba627dc3dd2468e9ecfc8230c4bcf564012243a76a5eda59de7a1322413a5b0c8d3185f0a38b27f3fa17ed0a7f7961fee9a2ed5bf5d6a76fed34401cd6a01bbb5029fe6e22d39b315926709898b3030dec2bf169801956ffb92c843b891cc758460c2222bcef3bc2c693b69a325197371fcee49f904ead7983e913a18c6fc6b2dfa67d6f8e5a80658f77b49cdd675d9e6c77c6b2409ced44c4cfd7e73bd3fefe6dc99bbf1ca71f5c5087f364bc9136ecb340b394660f9be5c4f9c35619dd95e7cdf8bee498393f67aefd8872700d1b9a7e625d5dbad36e7d2acbc74df7e2227a2198d14843a0711bd6400f2f06b6def0837341357d855217c5a5951f7c6f9e174ea223345ee39cb1d28d88a69b43e6d10580e9a5e74b7fd63760d384ace35692cfb61c263e5272534f9d41e95a9716d48ea2cab5e71179f31573113302a8eac8d76cbd3b96c86da4efb647b28e005014853b2b9a2fa0284b3f64f1d4bf8f41edc866b3c141619d8f57ea1bd400a36898947359441d3f474ef9cef2452b5c19863a6e1a5996d462645571a23c52ef0cbaed7cc12ad6cdc37fd8d75e83fcaf85ea710ab51ceda36948ba0287442fca9721bbd256e6112698e4f4b475ff6169e53c708dc398cab896c60f884380513c74a1dc80375979d4e4c551dd8812beadf08009730dba7384d5a8,
0x1056ffead3b769b0ca27093da82abfffd71edc602166654a91c9ad12f16870672a3b8cfe43f30e6927ff761d277b83af87dcb7b6c8a94275f44db7849af25b218767f7c68342b0811bdc5ec9cb6740013730ac84e7f585aa0b715a0e4bc4ae16979f34f130f296d88c8c3a13746d5a1dd064c682fa32a2e96d408f7dad7d32c96622c8707f9beb7d1a9de06cba356c65c70b9f95d3d06e296469d2cc35f0c29fc760524bb2664763e43342c65ac4d657faa4af0ef1a1152ff60deb726eae03677b19a52b7a7c94e9e8589eb70e776d1c8477bfdf0ebbb305d49567b2cfc4ba5ba4d987af69087c56f8d9960635831a899d3026851eea1a8c5bd761bbfb4eb0ec98aaa23d0fc177a5808c7df503b1dfd83aef490044488cf49d0c2880273ad354c1e2cd39f4c5715cf3997389d76d3be764d91041489fbe7407c896a892f8701338a141b62341734e927045ab1dbddd45f56500c2868eb9877a192cab743524741378db12a2ac425df3c49b71cbb505817cf34b3249a3ecde3c797624ab58e74e9e24cebe2eb79dbcdc5eac39381d113b65c8b8ce04526cfd89c38d80e461fed36dca6f15d1b63e477c8d038f6ac0aee0a19d50c6fc4a33abfc1c6d440167b609bf5e5c10c4919af6083c685fb4b3ab9b7378ac7fdd3d303bcea00e2d18cc1378be3978f9e378523145767a7233357cf279a1f8ca1569d62341d4b8cbc2aa9c7789cbf009896b45f2a0c321c77ee5fe2925f621cb580353210f78ee874c6252b00a1f4158038778c502f7227d2404b214a0caa033b73cd8ecb50b4860032581d6caa17ebded13b6f3ed91913dd25cc1eae365a8993f8d62fa9f01102672472969e4a420c877be7eb0067147c9f84b84c62b46fd24fb7dd6f40b336f7b72275152f484c91d88208101162a8ecec84c452433730353e2964f83bb71ec5fe8ea69deca512f07fa6cc207faac4564a440e7568655ec9754657d6b7ba5cd0070125e90c2a1402b74efc79afab0ac03a160b3c29cabff59991151c19fa9efc2aad2d980e7e7434f586dc9d935bc3d98a7d4065442762449ec4cdebd8c0cf0148cf1d61e02804ed5fbcab02727771aa379dfb6b762782f02ee3c7ef221577e4c2ce4cabe1fdd720c17f6d97b2c42bb5049a821f63fc915ed375ebcc74f2293032b59dbdfa3a0748f5a4b3c572080ff090e663d66f6c986e5dc6692d610a3c4d3cb3ef1bd6e53b0c52c4e017eeb8b1da637630bd86b10a5546b263312167d49fc508e342737b264ebc73237293c8e1e433001748f983f6e410ee3abb0a90257a716f1f41fc62df687e7f4f46e5809ffdd8ad164beb0383a0e09336898562a69d50aecae0975eeea0da2b5e97ef38af835e645de851de2fdc89c66c5d1aecd07887c9e9c85406f5af38d5310b6a41e2dd068e1e897e5c19407bc9dfb97f95d8d69dee8990e2ae29af5d9c0b58af5f6769599e9e6dcfc1f77abb2477df898da54c4780123afe79bf5dd696c79411beac622a104a45bd63a54a1132a22818ca25d64338d3e58049be7309b77895088c0400113b2a5631baea1b8042534512e6f39178c22905531dce4e86ab3872ab559ce5b9c24d5af2b3e918e1f4ad5e5cd25a4cd93370792b42117a48e3d1283d9b391bf9361e1b7615370ba5a49015970519c57d692041ffea082443616fa461855223793bba4e302d8309a7f3971d5d5140763f5dcdd185653d941093d7934da8afa0b02acf8c78e2ad584434aac278bf5d4c0f5d557e3de8f45679e01571abb5fe188195cb3b40120d648c884444ed60d42b551933d2c3d1a37e569cd05bc4b97ed93a3c63d615b94a383cebe8ddf9c5f17005edae509fb349cc3611db4b40cf91f91a5fba57f4b60a6f0c615096189d9308107e6e523bb09dd93bb83e84fcbc78e58b84e08f2b56186efd65bef390492d05faab164222a1797454e0cce179145f024e4f972ddf4b0f9402663c77310c56fdaeb5fb556fbd280f6faf211746f3b3c05de3ab86a2b0fd6a52908957302897c447da49f25f5329b683e534fa199d2f110b74a9b77f74c9f31a6f8ae5b2af8c93eede2430927f1de8425a401cffac55e32e3c6c3c1a378ab753527b67408f1a2167b38a1aa5d6e27c19c232f40df08905531f01b5d1ea02b520ef10f6488d74c3ba486f5535879129746735d7bdd34b3ab83feca0cedf37c10c1ffad70a4821bbf51e2cc49,
0x2138c5282821e457ed62278e731c2c36522f48f780fd5f9aef06513432662d4ee75e699eb6fecd4c35c7948e31b316b868b5bf506a9dd10755d433447136ff5f8429270a123dbbcbe280b0a26108516a4af1d9c7f4facdc6b62ac1c463660705a5b360e07aca8afc24246b85935d9d4c1e42873a49c658a89f4aff3c87acc3b46b6ff8d1a484fb9032bed60a8153594e20a38c31fb3c5055b0c0743a9316493562d56e5b3ac557ad5454aec014734eeff648cbbc6a0318e8e40be50e4f8a9b332e864f40ae8dccef481cb937ef0a2aeeb8695af0b124eceeb945e5e4b24c5829a297212bb6945b4bfa128ddb76b0a45bd5e0924bc7d39821e743198b8e1bf9db17dcdc8ef65663bdc85353a1bb29855a18fb31e79787c095007a4eb00f6b4369ca21ea253fe8fdfcf5f130a7acca9f201a8fa2daa13fc3ae660d0f59d91979d3f4270bda294c9b3eb5be2e780e77264c9290133b0f868230022ac27921a1a7a245e00987651ef32eb87666486fe55dad2d5891d09093b7b561498becbad3e2b08f1b821d6ec920f259acde05f237849df349d07b03268149443229a51351ad28909b10e0c8db796190e7490e2d240689e74e6ea669f3b5e7e0aa55decf9e746667a594b92b2075af6752ed5e9b8a1d51526bf3d3f30e29b32cba79f17cf843c25f4111a4baf6b821694f6671c040a3017cff3a957831f95e1d29446e2a4b05fc01abad3131f744c29a4a947f64aea8c4a280ce71eebb8adbf7de38eb12cf211cd64e54ff328af8baf6bd0f0fa745080417fa9236698ba5e07ceedef6dbefdf18bb7aef1eb637034963216d296b6811bb7f66cda0e3dcb7b7cda6e4648b9f5bb1b7971c01bd3f5c985c70801c40080ad0a7dc38b1f129b03aa8f0228b56d5eadd096ba67e0eb646681f6f39296e2d7999d9db99b6057cc183df32eca558a605a93ea89c08d4526c46efb57add5df2096e7728e639a3cfafd5d7859dabb079857401292bd939b5feb3162721c3aa01b42a2f533c33e43af169c8360dfad490cbbf84bcd7612b1d50c73f4ae07de32b355b17f7b8a31383f112ef090506d4979766b2375ab09201077795da3d0e975766be3a43da36123e112338ddbb0b22abf7d45425d54e4b8e2d3d8ee7db3ff020fc31d6478fc6de635a86f9d85773a202eb317c431f89267709541f6af028d5e62cf5a5ffa780b9b26e0e1a790ba73e8bf55a8f5ef0765d934193ff453da44d4243ccfe8e8599c10c4a4cb39b7f0c99c96a2ebec211f00ca059e119862d86968e5717738be7262ccabfa23dc103496c8ec8b757895d654fd9fc369fd3790caec5a4add8dd3e34bbaff88eab8d4f31f4e2429cdc217826110d88b0ef89f7b07f9add2f5e0a41a460d88a4f5b2028f86211d935dc171040c1ebd095133b750fc183063a1be5acf51832fcd3d0b95cf4b28c74f571df0fbd80bdbc7ca22e36b21333932c2e7ed0003c04fc7708020df49a5c30f8ef2f22403436cff8c0aaed7b7c386c042aa0770831152abd96dc8aaedeb6469fb190fc245f161ee5801c90929e30bc1632bb80c2756796b04aa4d2e234b0196834142546f651cfdcf9ba19175bd9c6a00b3f57db83f2d850d40f718a8775fad72b3ac10e2cfd3900a8dd32c222b8df0ed13abe3268dcfbc8c6ff5307f614e95ec1de87d15de402563dee1b77c9a59549d55f56ddb0854fcd3e641f60a829386195c4aaff5a03800a1adefd5b7a11361141182445168a35d21ed65589e812bbdeaa2431ba2beb685f4683abeae6117221a06bf807dc6d89f41829901fe50710c7724da6cf6b000d87c2fb270ec4e93646b8e24e14b2e1226eda9f3bf8cbd080f1fb4464de55afa378d435500d0beafc2c51d83398467c865f5231ae1fe6abba2daac1199383bb78f3dd4a0d5967c38f3734ac819e984d36fee7adb5797ccd75abba4eb9a37f45655f8593196ddc30ec5e3f7b585d200f55b3657dad10332de991d95a1f2648cea7eebf3129fa77716fbf321466655a8c162a6cbe8b141e4356a9b712b7c254d292f69cb466c509ac89420613326210e893f255123a2d23362e2e40fb81e96ae53ae320bd1c210b6afa7f0c2776840c54da5dcd6c2650bec90afcc312ffee5e,
0x306ab83dd5148baf49c5927cc05b5c52b5c2e113209bed70e88c3a9b51e5f1c66fabf3b8cbc72d07e71db18e8f6ab2c8e4d28454b5e33e52e2b66f621c44e74dfbe9b396944764dde3d403caacccfe322dcca298dfa2eaf6f87780b35f9d385d570fc31431f53f473d73e406cc26f8d5cd053bc82bd6c273a9dc499ea80fb80676c5daab1735b64734a4ab42309a2a126274107e9be035d41f67b2feec082847f4c00c656ba0f070d444ddaca000963feb6e49a648945d1640f9b84d3d90065c8a0a7b03ddb9cdf268fd974ce7b8e55e164cb705edfd7f44c3e60b7cce8862f54598152c53cb2f6afc92fe829f4aff60eb0f309d29510e2d47f8e8ede373f02c17daf6e25e40c26eb4a1bc10fb2484bdce0b71872b61e09db18c7b4e72eea21679173e0f66fa6bc6d2390b251fee27efc3fb27e708467ee81f003216b27a82400ab93fe09545cac8108f7d7055d34e8f279311310e3d0e70f29b6a6929da772f6316c95ee7ac2d813f0ad837aad3a8daf16c4003eee5b9233249558520b3c9b4ae34e2c585294d3b017f85fc1250db5f26f9deeb4794a723e272d194dfa01acea1f1be5a55f95901c1a68178b521d13a44ef54d971c662271256e379da96aa98481e9b03b7dbca63c7e93d4425f6f98c7c0a61972d06d24a7a9c93222b04ee23effb3c7f0fdf8e50717a8831fedc9c01ff6d96dbde75db9b3cd118b96cce330e5be91ca6fb5cd0a12cf0a654484f8d989eb2907f869bb3aefa8bd22ea8e16759b153f66610fdaf9c2b87ab00706e0bbaf4351042c224f5d32470ef1447239118353b00620e4b0b1739eaff912f564879fdbbaa013ae8644f05c5b1424d8671f84c85462fecefea9bcb012b7e9e11baadf94ffc63ec2e46330e9e5841aa2cd379938fc035b1a528bd4e72f33787323a4e455e44ef32d23c01af8894536edbe071309165301ee629c827deb3b4b515f2c25984ca13c84fcecf72a425d967ff254f67e89108c5c63f24d21bcd7e498ea74acfa24ff57b6ff1332510b2ed00949b3d741ded0df21e60df8b74fe512f0813cbc96b908ff3de55de4d9faf3ef12a204862d839a0608669bb3d51c130bfff2cfdff8c3e547512b56065825aac13497d4bd193d2108032ffc9c8576bc15b9e405788b899119209c7540bb057f3a845d7a77e9ed9f76b45497433b65b2d5ad477ca090f8f04dd3b7cba6df8ba1c5aeca606df8eaabcea21009b70d11d51c985118ba1b0dd09d19f499aa6620a951a9003b7766ca9e25001188e03c765fd85544da0a5aa3a8f2832d84b9b059f8805715a58cc8a2682cc21f81451923c9ce2d13ad79515f269436588d986ccf709d461096273386f8dce149faeae5bfc10b97de41dd259186447a6a76607c06e90661bf470ea7ffc684754c15e01d3ae6957b4eaecc03e04f565ab1e0072eb3caae0207a2901b681c09760cc1856f1632a9e51bb0d04be99a68aea36e7c845f1eff099bc50ee15207e276a1eaa2e387a996b9a340a3cd75f9d5ef9c61c7f73249e9502c1b28dd324215cbbb676e3d08324b33459cf9a4bddb9b7b1f44a97ccd023a20779d34c9f40b4aeef9a2fc1f15b4116f6e0b5d436f851f0efa7bb9ad9bcadfffcb142a875d79898d0f84d495062e86dede4e2cea3927aaad986d0bd8e2ec342a306ef17335d26a6da226a8eb14ddf94e783d1e18e26d52b463e0fc3bd9e57b7c0c284665132ab809275fcfa8933c50201fdd0e01576235cc846db4530e1c9242069e770a8fa9b47632fcfae75a8d5da27f7bf9fbe9d332bb2c3cca0fbc92aab93b9efcfff763b9a52d223dd05488215887bf224085956ecbc878da6aa3d4a67cdde2534d060f71f12c85a028baacc2477a1b38d7eaa2777f38169593dfa6addfb9ab98143cff05291b20e43845656d7377c16a9229885d39a56b72a1c0cbf1f7896a6b2c5aeaa7763d0c722949accad0bf229cc02e7ebd9480da8fd05151dde9c56668742c40d769750e5c706fe99483b9e8059b41aaa3fd250883981c99f2191c68679dfe3921437b739e2c14ddcd7956e7f66cdc6e9b33cc22d23ed56917b92aed3c56e4,
0xd8e7be13c117437a7334e3bdca0f646caf92437e1ff85b2cb38975dff187282fa4a0650a975da5b01fc758454e03adbde8721ce1ca94ddb5ab7db756b92144b1ee88a658662777c1e658b447edac94f6a72344b14734973ab83dc31ec18b60a16e2a7cf31d7929e0fc6d83d2d02c2e5cdf2b69acb521467feff26e7f6a253383de7b4c2ac7858cf3294c4285ba3920ffb8a40a3cde9ebd0fbf1c322eb1c60cc1994e78d7edaeb3f28dc956898e4bac9c7f03affb68638f33900cc5d94f31dfaf1ebbbd638a0d2a2b0e0cb610768c0c6fcd827fd9a23ad1e30e7de6fe6668b0e1f9cb8c3f47a73ed1beac2b946c419e6923d1ad22739a71944720678c900ede2f638c4a04835a38f324f746f2fd9bc1450b5846a159adbb2b8ee91d3376babb729f368e464becaff9130616d57112f66824c0a6bc265329f5b1fa07bdbfcb09d2a029b8ab5c93e929b380f77b90936289c6b00e062dff057294d850b54929673f2a387e296272d46d504d615698d7176790ae08b1dffa45c305bc58acf1a63f0914694b9e833677a08a42eb26ee91d47f3269f39e5ba5abaebeaceea2bee7e82624e0657ea4d1d9abf14b7e2457aca52ca40dd7dbf94abaafe8d1b45371cd6be28037010fd3d4513c7e35890d056aa52b1f849de21dc30c7e85b6ac2e389b6b679590a6d8c8105b785109d4be51fb2373ac5c93607c5defec939c3d7bc77921c6fc79ab618a8f5d13944771cb580e1771e50ffff1f3903d150383f638d1fa9ba311ef6e92c23c8748a5f0a2ef34ce5efd0d1495a2177b5bd1e9a99599cbb591a4412988832f950ad4c6170301be4fc725c28d29d865fab4240d1a0a06f1f118353a17235c59505afde1ad0b697189d5359f6df9264b99ef96d61da255d4ee10d2b93e8da69af70720c9e80b6ee7399038f7c491d09b39510098708ffc52c105f2a62a129d032f039edf858c44485f9cdb1e3d0e756499c16ade29717581bdc89c249def1358bfceb122c616615d72129858c96c62c5d9664c7fea503adaa1b110bfdc1b76692ae252a08e823416a2be6f0622c818044742c49a51e6a093210390199deffb938ad18cdbbb128760a67935c7a9dfb58e0396a67f7bf1a9677cf56a607cbfefa8eccd7582abd5ddb84f14b7483149b7394c98b29ea377d8241212f567fbc86b1cbbe6f548f4e9577f70e4308e9a186601614c8ed890a89c7018a9dc0f8137839e649064b01dfdf3a4af4b1359f5c8981e6016a375cbedfec8acb4fd68927b7b43ee49a60ba3c8a4f02fdda24d5a4e7a967be37fddda1d617aaa5298c3a693a5102e7fb11097e61eb35ccf3da2ba5cd530f8bc3a474c3b6d419f597d144551b8110b3da53fd7dd88425aef66aa71c79c3d6b96d1318a1fbc8caeac3b1551b2b8a5a706d426592e97103c0fba59619f3d4dd2410bbf4a1951c2ed798b5aa2941186a590c4987ceae1003ed62a812ee5fd0807d5a39ae3f04dcc5d16cfcc806d5053e7b61ea5e1ee5296e66189f6b7668726f4bfdb44a9ef9f7efaed684a760586e543235ab481435d6682d67c1c14aae357727bed07d5a2ff9bcb51dcdad0ef04fc63b483bdf6556a32f3ffb5610e82d881f9de3cae459a23b7add093f6d88002aa590ab32614fd8116e7033e8fb246f1604fe30c7240a8038b760e4adb3b2f95bc278193b92787f5049e313b16ad7979726b29c080fb29957e6c0b81a88131cc7a79c2cbf9cb825da4ba2db7d68cdff18ee692506f87a6ac08cbf51eadf5fc1ad689db0274757ffc6aaf8c58279cc1358014492f8ed2c373a900a51dc9f529b70ac23ec01bd91646effeb9f3bb3d06b39aade1a345bfdacf9d4a30026542a3d9f631fe0155696c8e61154b304b518d51fd7d2cf14df4f655487540f9879e260264fa5881204a95b657eb667832bdfa476f7c8feb5f80871d4b984e20d54f76ed6435490fcd7b8cee9aa7fd17956497908308c5d48b1e9eb8fb1bec0f59edcc4508d4acef51661f558f35667f6a34f5d976cd27c2c4a766ac6c2f1c84b4a3a54350771d4da92cd78ecd5377a9a9ff0a6a2e0c78efe42ffcd47430bf1c817cab504e667822d405c7d9a111bc5bd15ae5f80a9e183f4efef563abb8f77f25b1ff4a84c19f173f7cb2bfc0d5636b136dc51d85adc20851d432172054feb5792bebdade2b545ac45f03427e9c67da9100830dc0d3ee9326456fa69b5718d97b4e9c1bb61a135322d70d5b1c65e0db953067b7e1e1733bc95f10dcb1c890c574311fd63f849a7fef,
0x1ad4c8fdf2ecafa65d63b89c3db5c80ddba85914b4c1361d07fa9847af7b71353f890fa087eda69e761375439bf506c063883fc524fd8573423cf6d9cb26819ee74c3d3ac77645afa67bee9a4e6392f95569f5af616568bced3f8a5e42e8e4ebe18b2d0dcecacf38f1bda52afa6b4015c195c405b17199828ef21c313f7d3d274904c795230e5298ca9283ca2725119b57d912941cfe27e20e81d447c0980a9936151e9e7348c4ab55c218cd07d2e9088f7063887fd5d54f8a77ad26eaec32025329a313acce071e70a4dbbb690310b0f50365e1235f7fc80ee4dfc111782d300699a21fed529881ec50b77ba3ce6070784d5e5f22cf527c4ffe370045ab0c836e5d21fe715267bc50d1b4fb285070d524ea1eed60bd9f80adec4446b298e1bc992c21d090e5781e48277291d3b5388202e65b5cb574da2b9d3717adc79885fc392c7dd6ebbb14c5c2545f8fecdc9f61dcd520478938ccb092e0655c7dd6f966bd8f35633eaa850965873b8cbb234e45e281905ec9cca6f6e70cd4fbe5dce0bfdf3d06af730a2fda4ebea1346b4b7e48f6b6f5e7611ce9eb9e099b9c84affc188885455461787499410bd46ea928cf1b33865ffc72da271768004c71a979f8948d73b3b882c2aa8fa913c9366830d48b42bfb07055ee34cd08538de481a324da2edf16f0aa2be565b7df8afaa0bf5c0804b111d91da4263058091a30d278f1a0a103c754ab3211378bb1a4e6a30ea5f38d63dffd8955d55c5076f98cee200240fd5513badf0c9aaa2a96bbc5701b2a5c8e01b68b1c53f580af8b7c24d9e69847d0ccf59b3fe4faf93fdc4469d60fcdd9f5982068d3f9084536b2ccbae5abb34aac4d6aecf48d5b86e6eee33c4d469dd24767fd23a2fe42910636cd719fa38d1bd52c6ffd8dc40c8fa44f76c3667d5e312b99c909d40839dfe85a8414070e2c5946b0dee1f07842d2644de48e4fb253744e4c1527fb4ee2a35da4d075d8bce1cb6b8965df0ad20c39ae6fb93f449262cf8be55121dffa14389a0af7cc75a56c07f4d6659bcf69c0472acb2e1bc7b41553615f0098efdab0f9f9482687d8c8b66ca80dfb2650a2a917c6b72e0081fd83470153f6968fef9692b64372a3f1c600dbdeeef6b4600b0ad5bfb920b00afd175b4a086e1c4e0894028d5d21d5a025214a966aed0dbec6471fd9218a73007f0ca6983d66c394f5c59ffec877e6ab577fe99bf95d67875ef78ecdba004405130dd42f82ed475cb2b72ea8e8aba067bbb734be234268b07f60dba221622b3bbf8b2c6f496bc56d59b39a8b7e1786d2fb150c6f7ba6833f691b68e8a77faf818c35b14e451040cc0788b556fd5bbbc25f802ea578bec4b746190f1ff6a6e17a9a8d49e24b1d27765008f7f4bd237e7ac815e8ea3adca674a9c0f2b4719be9ee4e058e08f14aa81b342520e2e016f72df437bde5e1cc8483d5272637393b5b7ae3df25b29ef2b425edfdfd2f43098e472864585217c8d1921fafaa84b472d3e8b06131c1b70ce36909bd99f82f7b4c704efa502aaeebe0edb6fd264b491f692c1af7a5bd92e6c33c05eba56a4a7ad7c9e397f345a37faf8387df04c67b64e309fa7c2141bb786b7df134fbbd39c2f46b72c84ca989d43eee17f31213c587ee91ec0a7ae86ab2697f4719375b303c4891a074243c6af352e27a91af41a81b368986f4bd83f6491733be3826fc1e20cbd58dab45feacd0b967973f85bdfb989e45e5eddd84fcfb01d84297e3412cbd8432e14d3826645fa1892ae978bf21062048496154d44029511779e3473cf2eea99a5274ec4cd16c230f0e087bb4f572034703a3cb63064dbbebc5c3dc327abe2622e5d333bfde0e7631f8c2a0c4999f14f2683a5951640d4bbaa99e9148c97d5f06e036bee400013d294c225ed4cbb236bf29bd7101794d6ec8510005ef7a956fdf5ac5ee6580c5c56db9d722a7a48c9d48680233fe73ae0294c203b7a880fb424cec7903bd7d5735ad541b7adeb481fc236363ff6fff4755396900814a854942e50e612c940e04c286b06f8032c85d74229e957209f84b69ee8deea119915d79ff5ac9742e2c416306f365497bdfe87e2ba2eece104f658697ae0f65b9ed3a1957649c5232a88eaad98a40e76f905b2b5dabf48536cfc0506c1852fc8cddf9fd274f445ccc32ee08035dfc7d38c8f10de81a0f36993c679261df81482f5aecc9733cc2deff0f2f60820f6a3dedf0f25c0f70c2ae1f656a8def8cce5f3e55f3b98cb858f9a2706dea19d19c295f128ac741aab292c624c3a39364562741b492fcf47d2b0,
0x515982bdfbb74d7ca87ec10b4588cbf5522eb95563cf0b4ab3118cb866d700bea0828ac42002e0d5ab5f480dc4a28423193bd1232796b25051a88368b6eff4b050638d4dfbd19601cb1c4aaf99ffeca1d68fe44de1d1b0c2523574f65c15d97d63477b4ff3041518bdeb57cc86d5cefc146c4b600990cf5c6cf83e0ccf9d3f211b3e2ad691fe8317f3a51715026b321e5a48364276e86d2d01a00fe167f33bb03684a22aeb72fb5501c461582ac71c4ad913f964aa78312bb411a3136baf13139136785c175614494c0db041e78a40cbd7658a3f34cb2e44c5447be7299546fc94a80c593911e703004a577c2f08642dd304733bd35976685a1a2b13677ccdb910517a18429b708128b8fcefe365f5ab3fda2fce495c2714f58d360285253a6aa96ff87e4220271dd9dfbb1d077c69a7d5c3542d82dfa5ba890025050db8278a0c8a10420a6ca0fbfa61fb6f34eebdc1a926f922e3a3f3848ef3354b06a975851016491ed122996dccd1f544e0e12261bb2c8c6afe518d5f35e2f3a717c9902fce4fb65ac61610674f97c22b8f490d007c7f529da271c3c2c9cada7c45f854885c4880db3763acea937c602d3115232cbcc100de096f9f3b74c930b7baf8a87a85b488987717bc863eebc6c045d9a9660e331c27dd8c4e482b38cf75ec05abf10539495a0618292c49a04fa23ca38d9aae5db05bb5b90d40783f47f13426e48c8a2b3568e5d917dc48a048a16cb7d92ca34fe39d17ef0de546bb7eaeb3b8336166ffbb1a2669518a6c93ffea6df39a8743e7c5223bfd13686569f4c0e9587023f09f25e99f1a40fb536ea7633137edf3e1dae368defaa4acf8445eb2b47329d8b25bcc484236143cb19ccb5019eb7b7690e01ff9d3cf7fc8514c7e17cdcfde66629909e0375703c5fd3a50097756107c627bd8c329e8f48d80824f3fd3b47ecf08c5e718372da08f931e4e0203759daed96bcc2dd4e5b0ec755339da14e1908ba5fccb23d5d09c980ebab2337e393943d773d9f8d4b9bc51a45588b9fd95b7e7d5bad752724d50385c044ab24b19045b456393480bc537184176c82d730c860e60fd252dc1038aad37e33d338846342a2b2a0066150bbb7c41b682c155a4d135341d35b66e69a44d64466e9029d0c0bf87bdaf17985d40ac134072c696a768edc2e28929f8287120da23022032b7b104b9013c8da354c2c8236cc35c0b7fb4d2d72730caf21a49ed824fe6c20b03db88e35d99eaa84c96080b36b5828c7cee1ef3ce894f039747edf514cf503aa51265736dddd8c2ec2f80fa0b806ecf9e503188da492efcb280511b8df144a2af1f69641e44b0edf42cfb8e60d87384eb6ed12eb76b6dec6403ff23c3c323c7c1f7aa9b6208c9c5717a557762c589e3708ef665fa000420f7ddbc5e9db278edac228f79d04efa8f268c9bea152ca30ad6c1a0747d72a692e796646d630188161b8885d7203bd1a52aec7c8a5a7ada9b4a42b5d7c0b396eaa11f0cf81f04282312f6413edbd3d57685019203a0b7cc54e8a8e7fe5d6978675055ce32f452a878032f0c167e3147c37f588673632696a0d4011ab0f016d7d01b7419e4ef75b79aa8bb7147288e701bb1f16520f96c6385c05c19b1fefec5f1c6b2adf61c60b1b6f55753e314f4d0789fc850ca64f12a1dc33d6ed8cfd28039e672b0dea42a616abb11b5b1f0b4e52ae47481b4e5b6352cade88d71ff567d5cdfca38678d1e4bd050da150edc480576ec517c1d24b687c8ae95987dda046bd9b0290945655fee7846424a72970129dbbd6823bf54565820994bc666d909e936c6f67f779068ca26a4b568c40633898ab952942b8d73fbf52e50695358cb027da1fa20c1fc129eda031a17c53e132f515fad629552e07fe0ddd5272d25c81068253d18496220f8df17b9163428d0d779b0d058fc6cffdee16fa724e89a6e8b92d988ee9fb3e4ee871ec680500b634b98a679fcd35718773ab9bdb7447d694b2422e2d2636e16800a10eb9596e79011b083f9a03642b1e764d237dde2d4ecc7b9708a024a650972fd345dbbabef113ea3050ba3ad1d63a3c518b4aedfcd08c1a300094b8b3378afde4d57c66447b11af2b3848b714af904f9cb50d55b548bf9fa897d5e2d6e593931afdc7ae88d49259da9ec2c9bc18b27ae7abdc14538c5ff188f5f8cf8354bc004839c0cc5f844b2d6d209e95497804e98f97f8b17d130c08cb08,
0x43c746781a8947fea28c8339721cc3a54746e0e12b0272c041cbd32258af00a228a8a7d8a2988b5867f0b404eab3d8a1966b94d2283b07108c264b083145a16c93f8138df3c802f27c95f0d0b7d6717a59ce3db62aec554bd4b8f55e740471a086c4fd3c755d8b24e389d4a3ed38cc34d976f87be318828fffc0982457532bb155af1a3899106c9d44d71b059f5cd47be37ce06d0d3eb0bb3d0f92f53a72c4e77a2fc12d64700e4643548ce637485d413e49fa5986c4b456b1b50b383beb3cdb2356da7f0986b4191a0075feb0f2c76de2747cc6b52dc996d020e3cf32d7b2d31209d98e2fb1b07f7f5c47d586548feb5f39090777780789caaa3ecd24e57fc735b66bd9c622bc9f3a1d7af99c567e00afb4d69ccdd3c6de4c4a94fa6817b627d9c60cc09e9e15281783f2056dad87483ca18e0ec8bf1d2af03e1bc00b9e9b722d9d25c0497f54bc4375f574fac1c9345cd9b54d88a40d412191a0a66d3fb4eb51c2aff59dbd45ccc19bf67eba710fbb9e7079fb0191f6d96e3cd0ab84de752d9710f2b15f4a18f3db81dabc878d842a76f6ea28b18be8f378c82515147c1fb16d5d9e9a6d5c73c8aa710ad24018e3262f38000c1820987d4c110c320e93b804f1f95a86e1557bfcf6ace0647111413af8f61a1db88edad8b5a552ff6fab42a670c64bcf618dece5186206bfe8c521bf3ae3bda197a6ed63f096f1aabea8f52e6ec70241ce8ff0b3ee7c143eaf12f5f602f124ccaff582b10cbede03ff609db8ee5caa93858479fb96d498ae3953dbdfe82fd83db82553582ecda5d4cda48dacf8f9d858f750bdb88452cb6f6b1b895f8d6b2fdb9fc26564bb0be06fcfc8024c07f02a6facd86918f07b9c3c3725ae4e2e5fe50d897b129360e969de34884eb2a4a6a28b99dbc2eb529a32641398e8c04bea9ac2a55c530b5e2f6acdbc8dcf3f33aac97dd5622ba31421792ed2600560dd16eb5964567abc1ee38ef3f8fa2daed0b3f05a785663d2c1bf736984bac823123aefb4ccc2f7b38d11089031b1c6fa5ea49adebcea34421db663041c96585daf53d6c2123493c236c50f43719c069aa7affcb916a4318e159944578da43bb8c0b4abd959a1c9302a388a65a29319276af69a71934450321d98a7c25dbf00f12f2b8bd96a3beaba612a6e7f6def93b3ff03efd8d9a0bc2bf1d53732a331c85a277c721f09996a98434161cf9c9b6e4673d04341ee6afadd51082103146453473c1ff75ed5b8b9d3b2171c0ae06bddf7d8242aa9c398179be48eebe1d4b3338d729d41e4c231d17d697f2676f30868bbbb528462e86f9f09815f91fdcb6f5cc15a9956beb3034552cce13c6105ef3f92165e3eb3d2c486a633d55251f42e2ae27a5966d4e772057d2faf4407503f57ae64c88ce138f2887df1c2c2272b18e678fcda328ebd8ee4e2a89527caa95d7ea7dfa7b51c5c56959215be68703e620fa6a2469b2b559edd18422c1d6cd880f95775f5c50cd370b56df4a031343f509ba0ef3748d3ce453988a2d08b214bebfa7832707e81d8fa961fdc3eaa9c0f8e5d8d44730560695585bac1b10b664a94e804df629f214366a565a1b421de300fcc417fd2bf60c3c19c205eb0c21795496a88139ebece1096de13d7af914ef9a384466c9678c836ed7ff10ed9a55162eb125bb4fbf207037fbc6235caed524d3b4bf4a95f8d0474a59a853b3bd5eee70757ff9e6d1b38abf800581100dc43cd48fae047479f01d4853e594e0f3db8f171731988c13a85db6b2a17b2d842e8d11030e40f461d197a4f5420d59e07d77bbec36d10742a5d376d0883e9da30fdced8fb285e28d835f37aa961f1ed883682cb9ee7b932a63f9224fe1c218c22c7d26b0561f6dc1778a89b4be6097a45e41a162ef0c970d5e836e2a037283f96cf779931da36ce44b3d0d5616d01e29041fb5e14411fd4ebf0c0c44ed6641873d4f8badae2443af312d812e56d6fa729a195fa8c83d429dd7f2755d8c31fabd796dcb28a24a3d52a3d1b76708cbc356571bea8a4adf82c6e354b71c550b650f1399e51790afd76637934aaa4eb4b3f4f67f8272f98115420b8d6e733dedbedd5860f191e71e997ddf5b5f9f91d6eeb858058a9ac078cea25df2936674c1db725c32ce8e1278ab122b6057feb77806a4a05b1eb87e1bc689a16d6000e526fb8e4a334cd9781e5b5c892e80f54bbc25de18982a61a4ec0a5f1140a12a3488c53a3e7b3089b7773d0a78d0d7806fcdb4b9be46ad8f2fdc662ab0d8c4b937abda726fca25ada6793345ab6a567dfd3d3277e75378d0e7539be4516958953df4deaaca3780cb08def986f1,
0x64c27dd203b3caa34ea135e641c8a5195f73c7ffe70cd59cc1e9a5d3b8738df696bdbb72f74f0921ca4324ccb3837876212bad0c4e519d7ba890b791aa98590350ad67558ddfbe4f0c33c904f2329065e7a4f810b8651ad8a38df00d2fc78dbd9fb5f06e2728c8baba92d8ef4f89a00c227aa2ae61041a8adf6879852a542bf962086f46ffb4d805caf450f46b8ef55dfd955d07010214637c00d1f6ab444664b2be055174559a9ccbd13d8ce664c0e70a22134afaa0189f248cfbe80f5f0e1ab0053b44ac2aee946f899f054b5c7b1ce4aefbdbafd8724a399b88219c787fd586fb536de1d1ea95c66d9a88ac59c7b8c9954da332a19c83e69b92babbe2a75cc565e0f2c7cb3e8c2ccdf7ccf1325ce4b563be0e5302d996e38f78c3e47a4a39e74928823407318f85d6ac68674058e5b5dc913e5044abcda4754645fa4698553c3a7a3dc2e06e62b838eb857ba4def6a5d21f55f85ea91e53d6782983dab280e471f7fdca92398d0716b8db97f2be9f78fd61aca12a17275e56c9136d9061cb5e5ee287f8b1ea6174824b970b195738963b49dfc575eb416a328cddcd041b4254d209c6d35f9caea5b2975a3be67880d611478be2cbf052b50c5ede9f07c6f7b33d793754c3646a0e34d810e3153b02e3b8949e0b814d38d07421c6ca09cdd35afab6eb154c5eb8ce15b0277db479e74b611f02f994e54e42dc520140ccd2722b9a0e6b37590475b5d00953fc9d5621fc0712d0992d3c2c362878296ed963b654116070656dd9fcda62e3fd5f123ec622d92bc10f5a8e34ffd23124f982eea650e5e58a715fbc3274f664ecf3e848da85f324d79e861a3349a1c1050060f910e23dc4b8c8c7f4fa3930ce3707a8d7ed39411cbdebdd0c4ef7a6838880267ba8f6efab26a9ee4dd9bfb8e5d05137b353198d17a2ecc4828e57aee7671178b76275620341f01e2107c11b2432e35087f2b9baabf7538665ab33ab443910958561f1dcf108fff9ae2fd4785a47e47fc0aff8b576c56b27a2dec0574265d38f91b16b23316031477ea4644434ce0679a8048ac331890d129b2d88c6feb08dc29fd0a42cebbe8db1c6e14823583af068b5b9020b22923fa36a4bf788f4a47962585c5cc1f85ee392ef8cc1eda399377dcbbbef1dea44404dbb7cb9ffbdf44cf66c9def9ce5f27ad9600ffe1ec8c52321a3667990ab864229d2d8a87ba216a2791876927df6f25b0be90d8a5ae329bcfb63d19ea56ff159af88963d312386dbe7de1db43a694e6288c4dd1175fee84e66c4bfe097cc6c379cb2d4b479d734a25c8280ed58a8ea27a212e3768657d8745947fafca371bcb1880efee1939234468b0a812dee8cfcc188caa7a2871ec029ada64eec9d6f3862cccead916c8be9fb48b5c4e66d0d7283a0dc17cab0a4b8eeae87b4f8a1c5ce6ea824e623e3811998e3ff29b327a384500c5335191c3694e958052a90344a710858d8fc9cafb9524f58ac28092b84187cccac4bd92e1f33cdb07932d729b6fc44f27a1006952f293ff7bee5f200f06543b2078972c35808f70c460cc0415067e31d50f708cd047f121d0446629e26d3d1ab5ec8e6fd1bc304d5dd9505b1b11472dc3320366543a16c10f9caf68a30274ea4ee249c7e6b5a265ce6bc24197e13cae10b40e52348d351e6d493db367c564925e173630e226c23306dc62a3588c483b87dfeafaa8c9c7ea84d50c15cc127bf8d4423c739613cd87fb9ae5f20d38b562adb1babb2f3180afc3bd9db22beb4f33e07767a93a23d78d5263d498c725e5e4d2cef85a82e1b526a8c3dc781ce263c7df7c27df10ab68b66513c8fd60fb274646cd06cb4bf41002cd23f212174e35854d2805b21cd56c2a25f51771421039be46e153520cf60525ca63d0f7aad368e23899454c71d2d424acf4033917bc069e6c60da9adbb71e4a69cc62432d07f3d243dbb607483447370f1562278884717ee76e00a8921012f2af912cd7ae917c063e9f43f32a77c4b6f4dcc128f15e9960a4e688637aab52ec4caf2969a542e234c11e433ecdbe3cc7e36fed7dad2565ee74df6e366831808ddc8789c2e8444c7e24e5c56e5c89b971cd3aadc1f8bf0f16659efb84aa92b7d52a321f22cd5d00e14369ef51adf197b97a8ca1d61ae558a0f8eaf09a4b9d773bfc6a54d6ec3ffe29,
0x15a8ff5367968660d16709ef2bdf373f80f8850cd4d0d0feb936480d474f9f8a4b247058ebb339966133569fed31b4418cdf60bf1e1b2e480fd40e6fa9251b4a762c81ebcc49007d5cf1f923e25ab22e72f6474e56f78b8f4fd272d251799c303a30b32cb6c1955d99dcd9b2c84ad88cdb91ddd2424b072f7472043936af0eadbc9cac04d25b1c40d676f4e316a6617eaff412953587e4ab24ac968a2056675c2dbf79ea091ede44d47fdd8710365bc29fc5061c14ca2055c7cf1929b704f8364773bc4317e14af968ef0cb076ee26dccf32eff765fa29affeb11c678b6942fa114a180fbcb9a43c98e81fc9479eaf473d2221c10ab66a5722cd572324ba668fd73591ab42084406d28f0ed2ff10bc0276e7dbf5e8c37f95957e0f6e5be43c2b6bbdb96035baad1819c028ea2939c1855cbecc036105ddf4910df939764ca09904d5481a07315f73aee1cfa01ca3b88bd76b4d0ed6c7d630e4fdeac118a33b231015a24748f9ac5fa7c1eba95535b108e417ffc4345499cb473f77a3bfabc8085b5e1a5e2e7a5923e2e07a385072720ff5f39f9a080f5e40acbf88181a672695fdd6a0686e07c2486cce8be5ad2b1cfb9559d94c488ab8c2effd0fb20f4a6feae8c984e699872169a8c102df47d32c96175e8b47abd71ca2489139961ad49debe3dfa3bfede4e4fa291cd3f147febecb1ca993c045c0963818fea9c256fefe1874291881e2e4007e48719a1363c8fdbff7a53a801b0ceb3133895f7ce771ca55094811eb2b9e362a4bed2a9b9416651a7dc248ec896c0664450fbc14e89d0b06b490fe44c540e4d1d7f878f8a84efda803b8d53154f8d645f7b423717a2db1a6ee8be4da3d4c72e6d09c6c616cede3abde74f6dbe42f3231871bcd89223891afdc5c4366580aa8223cb236ce4df2c46edae7b2d3e1626738f884e78d367f1a6844fe1f1b6a8b616d950d1d52e822ec7a7da5b1ade1b41b20af67a37f6df7c524fe884403c472ba1ba2ea2d3576a1af5e89e718469722213304888811ee2a048b8404167beed885467e6dbb5f07942b2aeafdf18370ac6c93907f5f783981ecba8f3e81363809ea30751d7e65ff5ff5236d434ae1780e7d391627ac2eedae6742551a78abe95f9976c2bdc3afe3cb3263563aab7d779387d8b86243d362995e21a6b6f676f306b4609fe2a05ec232217b54fb43cb3ee2f4272b7f010a4f7e8e871a113829c548cfe0b4898a293b18b15d1f21e353d81fa485221ed13e63cc092bd4cf2695e64a5fefb32931257c98a3584ba28de0080a2213c7430dda7007a860d8f56f5dfe9f893d9127d7d7ead9e044fda9a9c65bd11d271356cf7ba4c6fabcf4ef8d11307e33bb620bcd3c7bfbed88fafaa8f9b65f04ab4dcbb4542904e0bb2b3f35083117fb18f089725af22929d80902a8b843874b63eb2936a1fb1e92f078400c61ef1c486cdd425aaca51beed2d94b942fa80756c388160492427bad5ca90ed686c30f7c32dce58f5585c78f49210f7fc3c280939f931fc0317f87477a15fbe5fa4f40a5d941b5df90612753cdd077d9fdd35a56f420f07fa6d17c7bdcf17d8eb7f3ab9442d2eb38f8866e7fe4879b4f8ac8b02d6eec5314499e971df4e2a58fbebc542fc576875f885e657f3fdb74e4911589b3ae546be40dd406963bb2c235e87a5eaa17748a103b658f04002233cbe12ea7a771c706b23a35d4f16fc2a8467772ad242d63f8f86e6e5c4c64ad2e07787d34d39ee5bc94082228445f8c784ca6bed778de07bfbf86cd2b83b754be2308e237a776400541cff9bde0304ef9d0ef62fec7cfd564a09f0d2b7249da7680abc2c4c3db3ce205201da23fc1cbb8884cb841d6e0f21d0705921106f435388d31c272b87d5f9f777586668b86411e3772d711834dd79ef0664dc7bfe5545ff753450913cf59fdbe6426175e83d30f2b8f6039cc467da7c344d10c8e4fbb206b9eb05e78a178667658bcb2f044d496d796904233ccc92c572831de7908364c137400d078639f8fcd03e3bc741a0cfe8ff073f00c2149298f1a272c4974fea2301f5343f5317c7eea46f9bfbcf7755c044a1bb55e759fb2a6382c94a0b0098ae18264942d615359ac48d106ec8e858055a922936f42561c63a11f12cf17b4db4b3589fd67654ec62ac785e531e7626797da83448a17c29d8fda6fe0593297479c8cfc78ac770e30e573babfc1ddbbeabd41e117eb968718b2ed653b2ead7fa0316809b2c5a68c761e4bd063d97fc9374a4a51a864c370c707bcb1b27b456aeb177afb982943f6fe95208dc0a2af60f8de11a4a73ae1e9925d1cbdfc98ca8c2438aff244ce06e75799bad7c78d4f54edf17aee0cb1fe347270cdab82729847575d46236144,
0xa3afa13767ea04b67482375114ca0a769081863bcc435a0047e0ae6797ffc88919f985f7da5ef435043b63b768c7cf99a391746dc61e0b7e646ab30bb337704e295969ae736e0c3b8989c61901ab90e725a616dca89e5fe89d25201eb45db4bcb50f9cb750d22c2c9c383eba6be0ea54bdce093b796a62c4238a78679e62882405e3b0b275bd7094a36af01628f3fbef39b2155f92c84a9cae9e8082aa0a43c5a72f399a4ccf26cd88e991bb62ef08619205ed8972b77dc2b214d8fd56ce2cae8d1e24a9ef61f68ee31ac9b836abe72c6d8cb540ebebab044515767921decc50a9a38e00c8446c596f826f006c2c23f54e36486160602cc4f41ca5594d8c58a19d156f482e96e69115dea70f5e4b4299d761134958b1cef7478018971d88be806d1992b9d658924d21f14c68f7d0727a8a467b5afd4717bf179a564a5570568ed86e976bff6e1912a752eeb822df1862222973a06e9f98ec67e42fb71994516969dcfcafc1a6af09afd53cda8ab509b8aed6ceae0bf7ba3814f6a50ecedba4b07267a655de0fb7a47c3625d4d97ff4f22d768c50ab32b58ba925b2949805fe9cec784c6cf5e168a6f3044b658c63907dd7d2ce14af304005e49d1f8a5021453efce56aa08a70bac5be36e027c6921b746a2c3d199b3af535507487f7d3ebcb1f0b74e0e50a32567e6cb4b10e16e26a4a05258ba2750d483e60ab5352b745b5d32679e19fef28504b535cdaa01ab6865bfaa4ad1c8a78a2857d1ce6f82e00029117ceb15f4aedcce16990ebc4ec8b492ec27a8512cd65a4d256c9af6c538bc7a4c751677ad971797d73eed6a15e31757414e0df69f7faff6c41deb100eb1b36745f8e74be6fd883f25b19094884718c4b72387d34326bcdc256664c8357c58e0dd960c5d32fef756a01991c72727304d950ae630fab07f3a402e1d9958c7e22d74e144bed87bfebb9670e8e054e203dd0ae07f7830433d9b79673fa4b1c24beb9a0b4965a19912ca60571b5c2142b0a3773d3fac12c808514634c01e9b8274f027124397bd8e685924a4b8f67eac1271d2f69a4a38462362616c7dccee9e14bb30525c2889276647ea7f12810975e35549fbe2b836b7661c97df2e133508fea31cfbfcb0e67b9cf72cc904d202d8168dd800461b576903e820a01df378f8555dfca3db02fea8ca0b4537ab9a5ef84e0a51318de85e98b81e07097589cc9f489afa95c195ff39e77bd651925b4dd0a30cfa3adfa34a63bffbebe5f723fa78a2fa8dbc60d3c5f06e42e3facc1f53b5e15a6b3837408bb814c8705f586396142e60f134b2fbac0cd34fe540fbd129c36aa060bbd3c047416f0e1fbc9451c83924e5ffcb0adbd796b91ee9480e497530b4bed41cc4ec70dce06cac2f63c83c56579e7ac93a3e4df25ff4270c471bfcb9798435c6fa663749f6829200c3fbcc5f447852872a1c70d4fe174978e1f33068bfbfefb8a140986f746da981f2f8b8d4807f59ec451e323108042ef584c320fb937452ffc26c56984e0a9a4f1229af315b0d965a93273213e1cb7904ec9d65e7c995e67c1be5f0a07d8f2b180f3d94f61e5c4a33f89406de1393b7f9e6d1d5b5caa14e7b46693d6871df619d6cf56e62155d6a453faa7e07b9e8a4db96e9c436337b6137b40941bab3ac71e7b4242053e9f60c3b3580bbbf7a18f202c5168c2b44c71bb4f74d12fc375fa5ef78c29f9ac25779990172613febedb8a6dc9ea0e3155673f72bd5f2339e30a2d40b5646612ef1e09d196685dda7e91d0b93b4fc184cea617c951081cc7d4f9afbbe89dd02ece7a7f22d8426c244bef7148e4177c1eb31fb4f4b02a4a7d2aa4088a4782d0a317d3c0435d2e2a2aacb42f344a9e48b1298d939a024bbd22cff5827b9dbb47494680aba4956c95d2be6b9444b9203edee1d4102d5558c07029ca5bc8d3df3706a24d32418c17dda70d3c02ccc40dcba89a1b8f55a33c47891ba8288f194cf11459a0137ff525ea98c79154b1866b66bc02d87bf25395138d9e50dd1a11de123e39947213ef7158f6515f1115bf63b06c127e42fe2969c3918702c4ea5b8a0766b11cc0dff16cb31b7a5ed4b126a2c27688016d6ac4f477f2693a2906da811e73ceb0226858747c3a81b5db06ce71282d9d452f6bd1964ba558561e5c9d29640c603a21b90cf296d6bd8af02a040f193457fe542d1132efdb32205b07119a2,
0x1691216d355d405248b98b13d1705443afeb5558f8b948d4f68a149f2088af89c3930ee6ec52ff3628b3da697a8561b51129222e8f8c293c2107711647e6027ae1bf5706d6685dc9f1663da417da1da66d4d2620463d2a600366dafad4377f4775e4281641f03dd8b1d2b164d0e47b20d11b436afb12176254fb232c7d8dc63c4a95f9bd15fb2bd536158fb0035b1007284f78d9a6e81f0f47e42bafcaef86975afed9dfe37450e19dfa7a6c8fd02b06263e7a1664e2e1a9a63b6828617810d70751da587ee410290431b96dc43cbc9cdd6c41b5b3364c394e6837772164895812ea29a0bd7680d625fe2327e4a783dee8946c2de2904ff0a8a3a5afbc714c8135bfc2d0d271e784b308fbd5b8a8b5d56558630639a706bed22ded58eaf95f85ad73cb1666e5de71d8cc68934edf6c5caa540cf6d9cd7ed6396e068cf95e79670281ad737a853828a5b7a18ce66109e7bb51e8eeaa1e546c68240de8b6df480caf29e7ba3f9636ad655173c94066d84afd6313c16007d4567866fc190f55b22bfe7d084a29111c02ec1ad8b68eb97e0f10b7664773e94ab1c9dd7c71dd21fab4868788fd878d4beb149673fb6010e9c193d8b735a0f72edd2f9fae703fef3483f0d2c8378209e4e78076d0ea8aaac28ac7207b17c06f906ec5324b55e4caacc9808956565c6cda089c044b0421c37f761d06948b7ca09c3ea89e2dcea20aa1146d1f1e4a0e5ac2ac7a9a92cef28ca6afd74ded9419ed79dd3dba8c28a9101538f3854ebb4e355afd1f93aea435279556f44ae7f884df412047c1c0ed98551f7e7336313fcad2e93535ce95f59babfb7e46376cb02c1dfdc6fb7213b11bf4298ff1fce2fee8e8f920812c190ad30e076083409a183d36618b1a99c6f9e4cebd477d3fa714202d4915e212e82bc1eb59bd21767922e73ee54a6091533add5ffcf71462077070d0c9590f692cf2d2fd1bd6b28bf7eea69ff43fbdb3015b281d4d03a5c8058524d016f68846d3619b5c28adf1df3008dab298ce53348f0d908a3508106317ead93ad2ce2640bcf42696fbdbb68e0654e0d5867e7dcea980108b7aab176bc51f8acc632a003b83f4896758d67deed134baead3b4569a1e16ffe3bcb729cc994a649fd82bb18c1241388c15ad16738e4230e4c8e0038dafff9506dc2c04e9cad47b273ca2c056498f9134a9dbd53e952f972361c40ef42a6a77bedf2d3d858852252e7043e371d1d520ceca46116698df25b30618e15ddf58801ebb22f9aabdc77d05ec74f327436b9cc7ebc31892ddce0701a9f7de59a66f711eba5eccdfc24788217b25f13c8c55f9ae9952473b04f4091eafaaf9592d90be2d809ecab30323f1fba094aa85e30c3dcd663bcd821a7911387160730ff55e9f2612ba653100fc5ab2f9d858210e24de396a571a51ec7faffcac0b912046355d9cc14b3a29a80868334fb40c7bc527c7186af4b047ce1359441514da156e45a4c134f373fa24de882857eba4324d106a1c3c501de18e51ea0155b91b7e00a4b1b41c5b9c925a6a012b2b0d2b699ed536057eb31271cf00c5072f8639c0739757bfa0fed3f1b9efb05ed78e74a6c42180fa09d1f0b66dc6ae52587990ae4c1b1f678b9a1ff0cd67abae213a3d4660431fa94381d0d256077aa56c2a12f6b62ce585e813f80418c640eac3bca8dceff01ddac8a3a60eb3fa2483c29cc646ce1386498eb22967fb44277b602108522611832de309fe6d7ef0cd35587fd471fccec8e261be3c1c64c55dcd910648c1980d1c11343464101ff382d9f93ba593bbbe35589bb33096965328577e18a2eb1b679d74ad3c58b777297ed5d8957b1cce1f579b4c861de2751ec0a7da0860c45d3be89a33d6c600c9171d1bcb1229154e51115643184dc983db2fc4cbcae8e1132b2535cccff9ed5fa1769797b31ad53fb728a9223056b287e11acac84242f5e500730a50d7d1b4a021046b6da6ebe3a10b7b79bf622b9222c2ca715bf3a0eb0d89e1d0298958a2c95d128d138bda9803fa7a3f0e98a5b3febfcf07cc7cea8be58f3ba77ebb6cfc8cdbecc84a79587c91a64824712a3c30752a00e3aeff2f627d7fee70ae67fb4aa5fe9cb16f9cfadc442ca60f5b69f2a689f47f1fb3b0c0c85ac035d25c8580526b50994c6cf786ea65ada76a99d1412f0af2b35abf1ba7d5f1c0b9f8cd4f053d7807dde5fae3b4be84f3b4ab35f56b494981fd510b7c168aaa8a484872106a582723460f92b80b3ae8174c95e35bd0fffe,
0x14890b7ce3af1d0a3779cbc51ee9a20518f166633132d3f2040565e720cd1d4b93edba82774a57ff7e189c0771c8475a32d1808c5f8bf4d285762db8951e734a46f79eb32b89d591fc17c6aaf02ddd8b90d10c5de1fcbe80dc6402846a9dcac589fe24007ce50e3921bd891c69a6d5be14a967a21291778b0e86b698b57c6476a87b55ec9062dbb09dd11fedc65f885e8a7ce42c0e6bc52426fc708818b127d61550558bd6a23989bc5ee97ca91487d77c78ede6ead03d0c74c60d68d708b35af16a3ca39ffe0a4fa3912bb3ee8c0b29917cfc8b64250279a63e06a5689593d92047e7bdc2fe2530ab7d16d497916d72705c3d6057252e67f925400939e190ed6074c8c2f82263819f8faf7c78b374124d24ca3bd8437a6eb1f5a3f5ff6a60479841098339d1ed2bc7861e403796b5256a8ac081d3d1c73d944f7b42c1eb88774680e6ac979eba3e2c4bc875e0177ab72c9ffcc3a3ffe779295485a11e0cd8340bab93cfb6568a700d43652896b2b63d15d479b82bc77ccb64a9bb947d9e1788e368ded7ca48c637265924dd91b53f05eafab024eb222081f229d5032cf91577a0051955ac2feb663653e11d0957ccafe02da15d77589c77b26c0835286e817650f321c610ff6c04fb924dd061d0cd55470e8a1afff02df3c90cef652930dd236c626b34a69cc42291a6a521a63f70b55eeaf95c8b4ae729b88a1cddf4765097464251c9ea64cee128f5e7dbd3a21aa05a16924c1f0a0b28e16016c721473259d500a519f0f7ddb20fd2dd56b626b44cc9602ba5a9768b12a564e4c0cf69ff6f90ba3503bfd5abd7d93008fd2a93e0284253f70290459d0b0c7ce07ecbbe5472dd2f4914a17654f3d2a5e0219f8e0bd3b770695967cc8e6a7f3515b6dfae6251a941365d154bc0d51f8f3704312b02a9976a489217ecd876f4ab5f403d575f4da6283abf386c4bfe231029d089f543b5c5c8aeb594452bc56607d448b1df68ae4f3b9fe2733d819d161562854df1be3aaec91cc2dcb670da682382ff7251f8ceb8a51adec3728983432734d9b5e2c14a7ca7c7e56eecb1b9d1ea5f9b0926195873ca4419f83f18879cb6b89f4e27485a015eefa05a4b10d10f47d310a1001854b39cc6966a58ec0ca235a225f713a886d050c54cedb2d512bee825178cd8a26e8af3e36390f2bf782dc84446df4c5c46c3c38133a14e277b33521c2f7ffa396a8a6ea677570e1ca9b436505f12290523da92eacd3db0afa60f87aa0db3a9f6e6ab60ad807a90f27144a554f96d93c8de90201177860c7c410228bd19e06c79c9e1c37ca8359f8385556799b283989cf2b5750b7d5992ba2fa38f32c37c60be8403e4c3645a5a2b4930988a396d6ce7f134ce5450c61fc0d994066147cd5c4663ea5c606a7e3ebe922c7ed8322ef7e2f9d459716a78e52a3f08d90570f17ebe5cb16d37dec4beeeda8de934bc8513c6ce18c866405b32fcd4063cf21905836b47b33cdea36e50b7111a601928dc5007739602e5ace5a27a559f5b7c520a5ebfd40ec0c53273a51936d56fb51b68e9a205e7f30a64d99ad0cff5c3caeb7017b96080d5d6e58c055f4f5b32f33e9f843e367a1f475a40e45ff6eeed9b49c924a4fa864b804782ee1c4259f7124955223e0e484a962b6b62a6a9e11f290a70926e5a1deca38f504df6f7ac19edad0bdc4790802f2972a5abc533c59842cd1dda901f63b1f55ace890ecb50efc0bf558638e4b7d3db3cac2fe891394df545058c73b3054a7a6f7867dd9667b73ab6745ceedcdbf1aba91c6d27b360be1ea9f4be94711e84a6cd31419f4114665c54442df5484571ba9027abe3d4d313b20e999d7a5479381fedc74d65942559ca66f069b638538e20565430133a62ca83b87c746cc501b968c4f1e45fec0a1b410053920fd726dea4a34828726531e656f35c56920bf6614663460f2cb20e623dfba2a77a3934224caa06b72dd3b4285ee83a855d1d37989fb67394df80f5a821e69bf62e04006ba8e02ca127304867a73fc5e50e3d0a1bbfaf7e67e956fdafe190868b318328f460571e1c91a2e4e2303690fe778de941bd267da7c65181424ae9b2fea2c83928c9a0536ab107ecdad6ae7fb6f3c55fa518bb471b776d0940d11d2b84c5c8ef6db805722449ca3876e76adb9370fad22a65027ff66f7b2d49f9d93143a53e173bfdcc47b89a41975dfac6b6c234f609547c62cef1e9,
0x17be8eca0e68560b3a81aa8b09ffde684fa538d896b47975f25861dc5ffe91254fa9f6633f0811e3ee716741a285a1b9b9b7194ec80a2077ab98b0c89ad2965948397d66f162076587cc0d6e1b793778f23f3e1ccc723ed6ddd2d90f29dd1fa28eb7ab5f81abffdaf5f5075e5a87c0a01142e3c2c007400dcafcc6f25f0096bc17c42e3a07a13ed60a050e29159ec3f6389a47bbd6e10b815378f8aabb6592b3bf8ec7ca1a811cee43af8fd2492d2311c8f545e962d153fb60f3cc2765f262a815c5ad72d2ad0dbf21fef83a28c0d82f1d94464be1b4594ade49a37232546956898a151d494117b36a4ef419fbc7f469d4ce5188690fb540de076dc97c6784a664ef85e0be62d74ffa7598a54110261bc7d6f0edffa91451b751054d841dfd6abebe0313753c02661ac04ff201a888ac805ee86fa14d0323582ab99db3181f124917a452eea8b84208874065e37b20e66836ea66f66115e84711ccda38b0d19a3f9596458cc89124263a20edc021c2e825953b25880bd368049024cb9aba065434a14e560d26a0f9558e9438be105c7f763a96dba73d27410d8705ea979907c277bc00c472bcba79fc864fa005646121fc7fe679834ed1951959b25d280caff330d069e56b08104027db02a0708cef12603566366084834a179ab2320a6d14f183a948dfde33970a9f50fe50db77d8b54adbca39e757922769e5cd358697f2508a43cc7e0a9c243778dcde4fd001e81929fc34bff08391082a593cfe1f1e4a7e40feb4a96b87c7c7637354f8dad7315e14bcf5052d418f774fcea44e27f4dc0903bf9da68ce0010865bcf754f457a48eb75f9f7d9578f88a4a8511dfa00895411b2c6af1d01d5b69db38c45599dd1f88eb4f7f75ab2de7ccf077a66db70b74efae88c10b7a94d14e2929272ed18fe1819c0f2f88bc78867bb744a15f979e45690ffc27cdf42348207911fad1f36746a229db1af379a441bf015f18778a2f17a592f51b78465b7fbd7eb926869d3d3053b6f1eafb067c6e8625c00b925e283c6fd16dd4a2478e2f66ec80bb09256901e9083b9962c55a131e86e54ac503f91ffa34604e51d66c0d9d6c95b1c3aedb01489622a546b61a31c2065c6b34669c2a50b3f029fc6b3600ffe3708307bb7d0e486e5953a9e4a21e0366f4672a4200329d44b6ee889d02e80a9fb836d731a64d550df9150a10d2c5a6810e0b9a1a87d2cbbd35c1e8a18d82e1649f9fc66f2cb6d7e8f8389da15d213c3dfe2dee3c384110a7c99172a48c7c834b6ad5b78679a12d081b8e24ff20e1abb1776fdbde35f6c6f1112042bc1368c0ca526fdc96df121a9f078edbf5f778bb4a1e9537f62e3b7d1fadcd4a686b8b826106aa31de2b02ab542abe99857fa474b7586d9368c5fe6edcbef91d730ad1e80dabd8867a7cbf39647f0d70aebf9f4af7004282b15a6b3c1d3c49d0ec3d97e3c27afeba542a9c41c8555824dae9430b2de6bf29903cd71e9e6e1449db0300895cda7400a02ae42ff0bf630139c3005f0389ee9ee13875279fa9109ceade7998c4211f1ef00473ad8e5f9a8bbe301bc6e58a4c4a610857e3f8a9afd8be747bbf3b9be9fdb8f81d2d2085cd45ca7f63730696682ef1764ad59b435e5348c79af2c2db517cb167948e823dfb95606942e315a02e1687affe02f9990254b5313cd51e691454b8b78632c93753825649c7d8ec86bbb88791c65046fb031e243332bff1111c0c7aa0d8ea017987bddd2cedb655d6f1bbf8c69c6e5ccd11d7c1ad2d7b78157cad30446bf92dab3d774363aaf473097ec2cf57d70b471d070b4f9680db664de1dee62925fbd54cacedeb1c957b07ff1c431fc667b324cdbdb3ff7df14148f58d8402e1a328ff416c9be4cfb39ef06733beccb33379b54e1774fe15d41d5e6bfc8e64eb68aa608f290fcb14f318cb31829fe3dc70b5fdc8bb8736938d3bbd8ef9829f4ff6b00a4a3100e5dc2f3c5eb6ee0dfbd825f182f541a324ce547c1b66fed86ac024336e713daf2139031368bd5f1ad230dc357591e470e31525c93dc3bb284304c5743e2ebb1fd97c83c05ee84b68a8b7cfa185f3b3569f432f8e02b4b40a786d66254abc3009c3a05d3d6468a5d0568c035ed2ed7efe14a9b7eb9f7387edb09fa81ded6c52c2c0902ef512690608f9a4c8592ac3faba75b35bdb19fb4f7100c620d9ca9c9065ee174ba9343acabb10073fc6bbe05bd9632b27c0ae89b9983607a90a1c83adb7792b77d8a814aa23243931dfbfaa1b4f14f13031ec4c2085741d026cc2f34c12ee8166188e10ae4f5499415e8b7f637d499476c57499341b3476c49ffdf488601,
0x3dc593baaa1e1d9dd368446e742fda4cf477c5aee60775b86de944180dd945759ce36fad63e26791e49b57533aeb289ed356ee04c5452e7d3e4507f519f7b2db9505c3ab9654e1a598bec904a73945c6dbab93cf8bed25c30cd23b2080018d7b8acc6566c8d3094aa587122faad3f6c93a02356db8f13cf06d8d124af336a8da1b8e2b373c06e1f2ba934e300802f635d473043a49dec7624b72c722ae222e122576a406b48e6e8f386a19fdeb10d25e399b94c39e41f659ca942a0e0ed7e1017ccfa931c83b0c820fbfec51d79d494e5169fb40628993ca31a892a0e03c0e318bb34e17c13eb46774ace57fbdcf08cfef23372e940418782b08f1205e69a5c70c3c586a7b84012325a8e5571cf5134ed20cb9e31a3115f08f2307c76110264acfec36be5f176604eb6548e01af1be06d9b3f909537f02e2e615f2155769b1510810246315bd1648b736856c1c950dee7f6ba563f018e28dad3a6ff1ce3c7721097f487c8ad48b0b955220974c8ec6fe07b8b6ef0bcd027bea8b7d2b6e603fd2cf84f04a57a66a2c09c23bbe80bdbf7bd6e413caf612d10511c497d1221e5f6662eff1d99bfbca0e0d4377c36b0ca0d61bc897c02320d88ecc985fea290f563ec21eac131f4f347b192fc7d15f7de4c447b6dd8745559cd9362cddf08451512983edd8b2b45c6a9b79852b3058b1e942f9e61598eed2409a10fd53c2b8012d3fab16bb4e38ba626d005e7b8b39c9d1d27337234b9437671a7498026fb0d7db16a3555de1f255e4656f6d85b8749c7bea5a4a13f06ce053bd52c07e6fb53c84d351b56e2f0a78e131d32baf1951e6930ee13fd6d6c7a498224f018986c569dfa7bb70976a169fe3409887cef4fe2b7fe1dd6b433b62976af83667ef60cb77ef4977116f72fb6d3fce2f927392460b9c788b7b29c31a46e686abf2ba22a9f512eaa59484125bde14ebe6c6e1d64ae9095e84c0f5261be6049cc9016dea3ec6d352631bb89f6217f238f56ea513ad103fac11972f7d753e9274cbd5de4353349ac607862b6fb1ca05555faa4b3e784c83aff20cb39d47905c99838cfa78b417bdcfaba2923d020f17827a5411da62504ecec9f45da233d53ac516977685651f7d90b3a3e015fe671e3d3b82705a9a638a5e9e99bff38cac1d80dfcb269a012e040fab4540a7f3c7e2d0baa11c2b12e70ab5ebf1cc3103b30e3344516002642d988e49570654fa803a8e09fb0077197484b06573280a011fe767734571ffeba1079e856723116201347af2d3b79e2ab060d560c60f29070c2fe0c8403ef2c35fd9a337aa45538d174fcfc09f33a97da57b2fbbacaaed68ffca074b1f8ad97b20db88d16cb4ad96f56c3c76aab5daa4acb80eaff484431167085abce01cc0e0301bef94c6d036f38a0910d096370ca943f64aec09ac52ea1d168e52ee60f92bae783e9c84758bed5d2f830df1177605583a052c41ca9e16d1d82d3cdea004b2afeea64771b3e4fe759359a746294057830d1f3a6dc04b93335f539237b10f255e96683dadab1e1effd4c13e1f5b5d88300171e19c37984e3539391c64fadd64ce178e4c3620b1d363f38a9a0f5cc99939561860c01b5a8f138e09b7ff0ddd0bf246ab88d825a680016364097365ac69a30d2d28dac37e22468432586194c86c7ccb080b86e7d5193be4aa935bf9cc0bde3c20a431a621a9ded59664272e2d9d6a286c2bc64e3b4e8a6dc5820969fa24a43a2c43242df0020215a2a589bebb97f2e2d3c772136500410f8d3411a4aed7ec41f460f2b2677d4bfc01dcb41b39a769b2a84edceb1bf3f273734d232dd9a360415f353e5247b4550d61cf168d9048464d2afbdfa1aaf49373966e3ce6553df62443cbfdad110e5f3b8392d59b2158b176ced4195674531070d78cefde6baad534593cc3642b3224115b59a48053436e7bdff248886c7db734f56b35cb53d31c4b8d02de16116ab50785647cafa5a9e3c69e13d7ab06355c5f2813a0d136d6b69b18c68674fe138c2306beea8baa008fb60f3a88c9ec50bd6f20a9999e7cb206ea9aaa26b9f07e4859945f3b9b1dfb86e63907dc5fe16c143c9b7f6f3773ad833131a850b668fcc1450f86aa655a2af27194d003fcad302a05e495c98ccd58d7f75d16a32f102fd64114c46f1e28276bd142315aef8e808eee027917dd606ae9d149dad31ef13d5f9ca9c7890dce4e031e27ba02abcb01fab4ab52a75132820cd9018f66105ca36a9efa411ce,
0xeb35fa2a5ecd65d25782bd184f39273a4a6c8db4eb5f7b4bf2474ad023b4565047c90351bb0ae6f3f37c53782f3ea4b0c716ee1b0e2146f25cf55098eac7433fd5ac107c2b31ed1e4167749080ef884f1c4c2314063fbd7fe099b2647238db652f9321c2fcd614a66a1fcb88fde17a6bd02e709b3bd9b59b3447621013ac783b6a0794d28001a8f4a30eaf714fe8d424e09c80f7e24c0b54bc4410bd6c50c79b6e59b2c605b4bdaace53927ac76005319829d0337b32b61ea32912f7d89c8649106efc9b8fdbd68be82509fc33620e07bc6154f0fa7050eb8c45171f4b9fe203a39a0a63bba7e77efed3f2267b7e7f0ddd26a6403d3ef13793d777e49a432966f0ee724309929f3e485a75820fee24c768a32173299924c8256359af795c86f901f271f6953a533035e073f5bb995135974dcb151bc20d691cac14c4600bd4fd160f3e7b2be15ed826c3d4891f696a774aae8c634c41a9847fce1a650ebf1c017b5055ca68dbcc2a042c2473288c63c33825382a976421769c738380b986260d5feda32b4f04b66e6c7f07921cbbd7b9333d0923b9165c2aac8123a39db8a90d4f18034b89728e2da2659bcddddc6cec128ea20c0a78af39cd3fa067007c94844431590e822326ab3975084fc57a90dd69313b45509ceb0f3fc007b47ea44dc1da16f916514e77780918a76b702f84896609fb1abfa9b330aaf72c42bf32c8634217bbcc6f0edd96bc08fa2d5a967734542e7c877d1f3d8269fa1dd38b7fe80b8a63621282b82582ffa4dc2d05cf5f5b1c327350582d4fdf11e331c5ac052f77f7836ce38b45824b9c8db0df787771c49a0fa5e6bf3661b60a875cb173b85496fb27ea14c9c82bb7db3d2dd0dd9c3466ef453f41284fe932e0692ee2007dcff3a3083529823dfc759bd41521268043cf7c9a260e7bbf2beacbcdc6cd63a6d06e7b2857617b036723edf9a0d1d5875d41bbd06a1128fef0f395e21a5730c1f8befd3aa25e1915abaf8d69416e3c36b8dacf00d80c34457b8c906f2aeaf9af261590d66edc7598f010e683de6669b8fe3396d9a6e361ccacb9a6bd2eb84aff1fdedfe637c4fd809b0debd1afce910654d456f74cf1472a8d1837999972c905468cead5490ef3127d49409bdf74397071934c7ebd072e2be01c2a8924e700ce6bc4fc0c4ca26d2d0db4bd57adc6f4629fcb9a08f437117eb6fc407e931cf0aa355a7911b83d8651ceebf564ab337e533ed36f046afd6133f28fa113a69b27924dc7dc4c62d2fcb61d9164103607f51287bd0d3f92af45ef87928f6070da1dbd1f410de11daf81f3511eba42ac713eb641828714e02bbc53ea04afc3e25c7323fc3a039fbae95dde7396d281357608e52cbb194bcfbd10c9a3da8d4d01522f82d587daf5c8aae3655d2b04ef364d44a19bf845336618d741316ef0edde193e9ffce9ed9dcb5990df1cfa49b3faabfa5025a474848227dcd3f8c22f8ba748b288295748438cbb054dc1a099e53994e4bb41cfea562555c2f926723b4378c3fff39fee378737bd63c36b5168ed1b85432f0815b324019897b02ea8378d6194553059420d78a25153b5622719e4203e511f1a64238bdbfbf91a6d5b9e44576436c8824a8b1fa83d9147d04374f503944e6ac525af1c7768875664803bb3ed4df26f217c768832e0902c1f568d3dfe7cbb2fe13ea98e07b89c48467b946a1276fa62255f28a79fb3736a3b21c963b3c5df610f1565257d28f0a2ebb6f1fbfe2e576bca9fe62036e0a6a7214da3e2da90df72a1c66cdead8e21853a83eeebf09a2b90a4a6787c6139be02aaf8863281b94bc924efa0e50199d4bba832cdb92c8a5e866638a00178389ccf1a134bd81feaa65e095966980ab1bb24402afb877348aefdb68f8bc8fb6205f5bdd78216ffd7fbb47fdda242790b8de3058fe7708f1ccf0c2d2de3f2c9c8d9808f867f767d012de7dad73ad3c11db1d5600ffab76a657ba2ee3434d23aec353bbd54554178af6558d60d3cb86e7bbd97c36b4a4f47a361aa4e5770a9eec15d8ed56d906335fe445fd44560a56c433620093c8c209f9097f2c3895ba31766735d4ac2defe9c4ede4db0bdf066cf4490b3b611ce14c5d013d706448b259f775b5c62849b7397d7433cf598be5a867ebf211fdb55009c49cea4b787cbb9d2cf79799828ad09e5ef0,
0x19c8248eca2656aa280211d818e8501cd4e41745a5868a093e44deaf7402473e1c1829bf6341583856686692e854f441137470b07bacf236f5bc7116cabdc993956687430fc3b48343d889bcc96e360e5bbd35db03912ad0f595108aa0f5ed621290ceb1ff45958be9f09e057a14359e31168842b681725628db8330ec8d6bd3a60bc08a116c915df2eea383d2b108164564f844bc460d8f2c0a55b3b8ef29e1ef9561802fe4b7c2b3b8558b72f2a4d8aac40422b9afcb7a7da7bbc9af52b4c0e4c0a80e326db2bbc672577466d1b62a68a07d9ba7919b63dbf8ceb5b1c19684b47af66695a2095cc032f7ac43a96ac288940250d006c4345afb1f96f2a7197940d3ef70cf327e35eaf1507bf9864943cc3f169773f3a93ef9647efc95d5a22e64d3fbcaf62f7f2a56f8b9e437b608b68175a19c7e20d7065191b2c020b23aaed632311c07fb585cb4e5d4fedcb9c920466f9748bb10f85ad6c9417037ec0f2c2278e40bfc91c3bdc0925c6bb9f880da0164925dfbaf50792147d475ec65b62c6e486c99f5de7f128b87c4f8224ad0a8b1a8512dedc1353c18ce7dc1aae2cf27585c9c9e34f52a90df42393877692f962515b3d0aee61f32469edf3a18ecda525fb99e2045429d1a804fffb03747ba7f810e29a39ee81b8e5d2e3948de069915be274f4ffc309a6116595f1aa3442cd9da49c93bd521ff6b2aa752892e3dd71a18d4fb71ae945ddf2736403dcdce3f9195da46a8a93611c615c24febc204905b8db01bb6b806eb43690a74f90ea0568c53d0f249e9717a7bc8347042eba133c74736a43a3086831835aef77c1bd46022785bb41897b33ace6aaae4b47551aea9ec168a536bd44cd8c4287413254749fd19bc844e0e611c0aedd94ea17cb4f34698d4bfe411d6abfcc42b3b5a0b27c7bd0e588320c97e4875403bca051207366a168a97103072c8c8039c1d79761dcf8d920f43f74373aa17be326cf6893cd9d9982a1259f8b378768661b4c822def5a514f673c7161f14f2307052f16886de32a57706d4ce47a2c6df0f0827be687e2cad26a6004bddc1fbb92af287e76444dd21ee163b6c5a473d55fda2fce2d54bebc6a6ad507acb1b5e49b85f56a7ec11aa4c1aa4bae8281ab2c16a6e3db933460484762fecbea7696d086a458caf5447333085d102854b0700bcb525d45a932b6fd69b3a690a4f29ec316791ad59292c610d0719fa0f0aef1b8a40d168c2cc9a097ee578e44c89809ada7c3c0ffe7aba28e4829565bb2b3c62f07427c1085dbb2b9de7db30aaf570a44c40dc55f5a7fa03e29ed4e6f1dd7fd9e717ebc97018e865fd84412bbfb873fb9f860f2acdb74b33df7aef4fdc9dfa0594f4de71c5a567e4fc5f6159bc64b8625b2a9e27cf84fcd6ddb7b0955c4a54fb590cbebfe2b4a21e41ea4a3b8fbf5050d3bd5838b83be27c35eee2be231df6c47a8a1d5ba7f2da6770632ea7692f1cc43d4f7f5b1b2586dab8ec49fc2804ed9f4e82c551077fd3a015545793390fb762e7e4544cb0e36b32cf54e4f222fbbc42203cea79ca6c65e30428bfd00d9b42767dbb2a37d965574cc1d46f8913b21b546bd317a7cce7841ac62d1bd7946821d9ea3b4b3b477cfa2a2d3758cd008002172f379718a7007882f315f007b93e3edcdc1889785499ae56c7f37032dab59195217733f6e59e3fe1c5e7e83827a483aa38658df57e1c21adacd652d961046c28693e7f02d5758388b5ccd7ab668537300d1de15b477c385765be984808f84fd4ad0aa7296a822bb764077a1750c5f0db091225023289516c8488be32b2506b3bcbff8f1df79dbbeecbc87e8537ead20ce53bedb4fd80c3846b13455f1d0a79b4d3037e0714fb06ac2f2353ed635f246b65c036ed850fa11365da15a7dbb0fbf6ab3ed29f31455d6d8389042a2e2259d7b5a13e547b949996348784596048e5ed436c4891f884aecc2ff2a746e4e288b9da0c3403b1e133331e28fb55d31e3ec016cb44c49d7465062cce997c88edbd21aaba7d3a1c4408700dffa62e6a332453cdd143f0dd0e8cdcf3bb99e1995feb4a6393885df6efe581f2735ee7f400e50b6b43f77273455f4838d7e1dbcc8c3d218c9c28435f1dd7a717e39bdbc452a8350352be2e2d951e7f53bc3cad029947490f47a6bad672381db4b49f584416c3f720a0ba3147b45e9,
0x2936427df314f9d887073682f8d9ab4eb6bdd7a66d4e93c5d3cfa3302afc0177d1442ccc1632094ccc2444cbcd02e50735d444ca5600e7b11fdb06e573958de61f32f928e27240fb01a359127a32020ecb0d8c0e247ec1020575862bf657c2995d72d219a3fa04b3051afa9c66d5e5923cab4b963a7fed5aefff3f5a1efec229fba417e6e7bdf411dd3e953cdfc42f0f0793170de6ae02d11916458b5a12d6ffdd22af0f4d1a49286a6cb9ef9572ae385aaa022da13f20d46e25804e47229b8abedb7e5f4361a1b05f667263ce9a040186f9447eaca86aed9df3c4802906435da098580791e55aa93e07424de650339ecb662482c2b4f25069725516728a99647f341c974caf6b843de731ab1dbebe21df356393361f457b4b92e3880723efaa30a44a765fd2f5e2d3a4db0ef7fc0499a70d6af076c228026c9550b903c00cb89cd4f89d37f800b55dbc8096e957901632615b577585e23af6798a882e7452b2a6cf1eed26e5f009a4dc20da0047b336240e48f3999a05583896a9b84eb16f6d456679f1a283aef57e3f8b2d11e7be0caa0234d020c6f99f420271ffcbda8c268000635914710c32df697d96ded72ba7bafdb2310656a4edf57433e84d4f91de1bd445d8026184850cb0c1451bc6bc5e2104485e8dc28e1124c6acc1f1db89d21b29ed9f76f1f9013d8955a8060e212f802c0b1176f6ee6643a2225043ef7bafc818899a20190047fdfe6174fc46ee0cca11343a747cfab47d811f790e1a520200e77b9e8e475b8bfef2ab1466b40d0d61b96aea5e1b3edcd131d1d09c0f7e7617dd9761ca577827b4627bf1c809087863dc31210b6691564c582e5f40e7e5843517e0aeacac88b38b364c91ad95ce089dea5cb7cee097e1f6689ed04240d6cec91c8995519b7b4342bd66708b5521ec621f9ff04a9d903396df672d8ac7436b818ec4a8d6c59fad51aa4b07a0cde671dab098437b4a8fae52527f7e5b46fbd022d066232c0df76d9e0b57d545a169427d7b6ca0d1de8a0e4dca511d54b2b479bc451ff0a9b25db8d8d3b97a63e07c55ec151106c4fbfadf170443a0c78518080614e8fa134912f1c6bcf067a36cd32102440e40b7f0d96f7c4943ac6db35b7aab9936a9ba1fe6f907b1c93a947e93c5d6a0d26a1c1899a23c058b3ee7cb3e53785b16a3b616c627ec32232ac1bd6499618a1b7d38eb3ef971e6633ff9ff4e41df0a75447199cb316a30fecb7a22bbc25d99e84e6a8b0f4336170db8e601d07903057b51e50908c358a28b17b3c3ff177af8669711712b9e81b475dcb539be311f4851693511597fd84bd30b441893816ecc6a61840daec263413950afafb9f81901d2cb9c302b025630439c52d020985aa2b41bbd595c32da7f953a6d7be18b2aacc4d0cf354733900b3a6a2de27b627aba962b36dfc347da53c5de781508393ae8bdf62e33cbb8fd127a95b59d2e4cc4c2709c9e0899620ef01bd156d67c4b0e8e95f138917e24b463fa4f90e26b23cae2a622cccb44300bc096d7e6a9f910ddb51f7ecb7603195a155e89c7298e6f5bf19b5daf2081d9cd66a47fdc84fecb2e3576eeb549bffadec6e46e00ed46e992bfa4e59a73ea313f85ae50bd9ab220c6d02b7412142618707a7bd80ea02c7f7d668046594cfaca17acf6c519b5f7544577ac901af26e69c35b22f50f778051e90942920d19904b5bda1ac95f53b4894fd43276b75696f09b5f3dd9ae5317131e064008046fdb887f08b5a2b6e7cba8af18d18ae92d14905041f51b2dbcb162985d2885f86f94d1efee4a42b90b8d24506e82ae0102b87850fceb3f7aab9eba16472256ec45daf4f1ad9e82fe5d5d5f65ab6a996a93ab19c6d4b32a8802e1a8baad43f3f7fcab42dc04616118decb69bacf7accd3917313727eb59ea8960ccad26a59ecedb7fd2b5b0151ce756245b07ced052af432ec7978fb08d5f7aece5fde5ae5752e2ecf97516b277fe7e592fc89e4c7d5db41fc6ec02891e88f012d00adcc3dff0e19c5d74aeb5a8c8b94e86000210274dba12f5e76bf1cb2e8fde1aef6fc3ff39ddadeaa77fd3c28b6e73863cf99e6a092ebe64dc011b024c30c0f9d8adf81dd55ef9000ec398e09adf603d4808a01ff63d36fd9289cc70a7142c2bcf389e8014b57ff945161c8d82aa3840520ccac21111fff010d8d67745f303f05bbc11c9c476d1669114e46da092f1,
0x2125011a32b5c0f1dc34064497e58527175125b78bea4d92ecf23c4d2f667555533bb8602cd647d58621d0476f18897426db0e6671c4d19ddc8dcf1829e6c0a403057231efe1a27ab4d8d68591dc8aa20ca03dd9ab4cfd5adafe38a22852519c41e9dde13e5e004bccd5733781845d82f19cd346e68d317464a70983cceab7e764a47e8f9ecb3f23fe1196892e6ad47485464a85f1dec9a4249a67c3e30d7f8baad9e41f6366fa804fadb672dabbc691b5a019f9266477f66ad8cead8fd89edef56512afc20e7c2b7fa3f88e4f89b0967737e223fc8544522d399cfe56cd31e4c2411728d78b723cbd4b787f71eaac7db614406142ee675450b2c6900ddfa9d23807af4ada7a1cd245452b94735afaa35accfd1581b7dad60cf1c0ec3b6baf7b20e985afd85a087bce88bbe2af69e60917482fe2e11d805a4ddce6afd8a2e958d7dae520218587a9bdeb66826ffecdf149edd4174f850beca880f6345623ef403317c07992ba6e6bf2799f42f014c60adb780cb2058db06856d129860be40b5d8aed2e1fa37074a8107858b866a1471c8faeeac8c0d5593353d10586a53599327d18848f8d3b45130099fecea834e7a3144e0d6bf4540add73e049fde6eb1d5ebaf3f3bd41ffd2223d0952dc2a860fb34181c4972b547b1be4013d4423c1b5b8be418d0f7a60085ab5635546251a9861300b07c7b4ae7dbbadaf81138c231d36e1715570670802ef83c44a9a4c2e8559e7f6c6da493119d1129204b1803163dde1722d693a743551f5dae427e4f5aa2047ca915010511c9ae0e24a25ce814763c8157c0d7cde569f0cb3d6016267707eb7db5a3220f4f5579da2aaab87393b6646b8bd2128228df8e6bad2d18a4a04200d274194184b74a3b431534b99011364b0a21d26b7325f14b742d6b960cbf8455156cf0d3ec8a7da2842757f95a767d4d5acf8646331cb33bf521549f43a75136caab1a09e2288f0c37a5b22591e62c95ed2f31615a07ee73a606191f664ef0b65a1c920f9f06f64ce37112c1a50120f60da7cfacc95ebd4b5e8cdc1f7c7ded90cf70440d5fa53f54c7686e982cca3be2ded5d64d0eb17b01fd25e8777aa4e144ef39baa02bdb7f0c6f2ee0091b26a13881f22a02856ac327162c30c9b296e5de2bde7e780042e95459fa753dd2556e12397d07c13ed01f407f51f819921b14decb0b755d8406a4d473279d40b3c647536ee5534f80f4780bc3e3b81dba8cb7fbe2fb4de3f5f5ba54a0c369f0ba7d7b26e17fb706a1e9c2408592c6034aa9b4de01db2f4b53278009f993c9cf8f0e1aade9de07a53ba1ccbdc3d18ee97ae5ac5938d2c525ad04c5af1ba47f0e408665f685361ce822d2994e0cde2201bce60affab193643fee68d13a78d9333f769039168ff16fa620f718408828557f60c1edea18c5276fedc15bfe859f7d96772c9ceb9eb912677c299b216a66c92792514029f9995dfa0e701970fb1da3d147a2a08caeb72ad7d15ad140cbfa9562e2ae5cdc28527768a4e26db1b19e7218ffdc2d6c6a3cab145ec694b4a47bb0851f089552cd38c9910aa7375f34fed276ef50bc5f068134eaeffc8a41b7fd2a297e47787ddec3510bce29b73396c906937b2760af4043750288000cbc0a116afa3f0e397f40aa5c42ad3463f687e7386bc0c4c63d89ac1a086c28c4328ee5b4677b6c0b50d581b6018313f6694eb198d265ce1550a979a28246052bd28c9d12a123c80b8bd469f2ad68353e675ad1bc92c0ca4753654127ce0e25ce68e0302a65964d3b4bfd404cdfeba592482f13c7d96be407be3056e25da5216b28653fe62544e73e71b71ac09e6d3c1b0b57a60ec99c5681495395f1bf87c9f22b802d400e93f4ab72cf42a98bd202fe244ec6d2d195c206332fd404a4ebe586f001dc5431c1e09ec69388b85fe1b0e686e351cd621ba48c051cd31ba2073218ef4fa22864fb2a66e93911813a84a747b2dd873db6fb095b829bd2fee20ee1c52481fc0db18a6f76f2808d72210fc530e78634a0da6bfc62d087697026e4923b3507e76f7d002b4108754ac5c329964541c3c43061eab8eb5d434e498d7dccdfe681aebd38288a7a7ecf9a9fb1440513c6d7d28a8a41c208fa0b9a39337b70ebde7326012d4eb497b3278e189,
0x9456cdff05345df420c6c141ec4fcd4f04b379cceff36c1b0b72c5abe9854b15e7cd5ac41f7508afbe64c82f4ebee11110d3203e06c0ba337a6bdd0e33afa7b40c7dea455f6f13bb5a0d8c0fd7b9a99ceb4d1df5fd699eb9291f0dbcaf4f2ed7354b8a5f7316acd65eb89b748c95a6ec61ea71cd3d6596bc11faf16e810e8b1799e419b3fa3f7e6c8e7f678b628a459716c862d3d9772614d0e6f59515b62a6d4b5cc54d4994736410eb29be9cd465d94f1bd1debcc0294031f8ca2d39b6fab0c51e2a12cb33f7c2cb4a33055fd4217b6dca046dfbc63e5f28fabbad58cc4893fd94c115d1b6a209e756968dfc11bf3bd564c2e2ce9521a9a0961ed1126a7656d997926ebb828558087f8690026527cd8ddd0add3f6467413f5a8d6c3f8cd779987a6c2918cacd4475a47546c014990f9de6a78d9d734524d174a98b30924918386ff8abf680673e68973280eed6b999446683181803ea402d81b5e535308cd72d55f0be8020d2dda0ed6d44342e3719c2d86881662f25c43261fba8b6db00804825649b77e883fd8d331becff4bb82f08f4c2680a16c55233cd1a197de8c71ec5cf759f28df4bb1cc6a6981623b231712d088752383e738a6fa7bfb75948a2a47434ed0a419985da9c60dbc67843c798161ab2f199e1e429e9e250b9910faed0ca85d7c76f61bd4ac0e4550b8f26570e6187f9bffb3d44f99eb4acc514bc1ae1ea8d3c4b8478ccd88357e1b2d22550f5037f2bdedf85f19af1fb088464afebd4c41815175f3dd83d257daa3bfc269eea1eac53e347521b790235aea4633c5c42c3b697421584f35a80089ce7c3704a3618443120e93242714136ade5f0ac9ba55af9d27c43bbda427ecd1e45bdf9e50d842112ac917ea09f9d525d58b7ed55b2f5d3c1c9beca16a89e6925241898212ef82b7d2e56ddef39f0dd15ba3b9bdbf338dcf63463555dd3fb60393dfee9875b20886cb406199214ef8085cac4d380dede8cbf2b16e5bad517ee4f3da3b1ad46f6535ee1669098fce0ed3c4068821a6c352b50424ca281e2569748d8adfe16959239282ca6443ed96ab8be9cbc84501a6b6e325657a3f0ff1f627ec9767ae0d70139122c6bff4ff6c0cd9f764ccc7ebf8bb7efbff06061edaed36384707c10b91e31199beed006d4ca01e8970ddc5d5b04e96ef03499882bbd49c347b73aefd365700f7b95d745ca0100598b99c0362ab97b08f55d111c6821020a8a24d58f85d39c672ccc5e5be8131ef11ee983d67270b90bba4bd53cff5420cae649912d283869420df139075dcaed12f785ba349d508cbbc24996c685eb3ba6c2d65e623f8c4ca2c405f7fbb9a0b9070109a6e3bb43ecfe675c6baaf44f5d05ae9065952b0ea6b64cfb1e99c4483cd401e1b8bbe2af8287a07e86f6dfb714aabeb715d0adc71874950c1a8414e4f4265363a7324ba2bf2e598c5e4978f51cfcffe9cb64b18cd490af59ab2aa9018853e62c7dcf2422eeca960727fad00b14d65988fbc7cbcf6ad787329eb21cb38b6afa5d52d47ec0e276416a744fb5d04f9671b8db1bd046086a3e0c6b68ef7a234ca193da1876b1cb4275edc3aecd5d3b484679c55f482e3f3d2e8a7d4a0f679d4434af4f121a39ede746ef1461c9d416a6e61477921bc0edce08374f73a2155e83a08de35e79141013c27b75bfc46ebc87e67572350d572bc3c26b14f1e1e0175f24c4b4d50f8ba9f397beba5955f4b80701f05f89d2cad1e3f8ec6288259c5baa5ec61adfe2870056440601ee0933ee76a7101b991dd49ac834ccd9266bf9f8e9aac924b026b19e9d45584fa818bce22a10bce3bf4f3714194577691d8624776f2ccc88c515de993e9453e24ea46822630510cd8f50b46f53f716ddf179ab07ed00bedac0736d96fab2794eb67e749653d7c05dfe7cc3a3e5c2cb28cdd7be0351c0a921518aa84f4576a7ad6c8614ea914b15c312000189259f69695906d9b094af7b786d6086199195e0a280dffffb1e76c7c5a873e6e80860cee703dc7796f8b2b40855a4a7598a16e04027d15a278973b1a9291ac789b1238e84e1,
0x4c905741b44d9ea847107350f7865ef4d077511bc19888b89a479423d0430a82301da7997f2ac6c27e271fb277a278bdbf89c01ad5179e9f75bb29883351c9069e18135c83fe69d6fb57d5e4e694fe48cad98e9ac3f2468a04a33f30f57905c286a452ebc6f3e44b0005f9cdf076a4d214cf28a04269c55ba5142ffdeba06c2c7d1d3e1934730d422161be6f13923290b7ce0517e312d039831d8a7d8867881a1642d5bc5612e2e4588b188eb6edd585156052816be11c8d8df4891dabf640b83b8aa5876862de5fbf549a85866e101d83f439b6d6d0ed08436700ffec7380c45809d0ef39757e93c52e8bc2e0325f153ef0f344f0b6c09ecbe22b5368b8010bf1db4b8ddfc86a0fde870a103c9f398e342d95a86acf5f1bb34497c044621296a20c11bc535ba8cceead1f4b2fe8fae4e4a4e9c7d133efec4ca62f39ae224917dce74cb43a219b8f2840249d5a1249bba5195fee2aced9f63277975ed51ec3d6f597aa22fb1f92499d2e98148bf4525941a6877867ce47e30739a9168f4a42f35229e343a128276b386fc49328465db50d89fe8e169914be53f8e1d6438c3ac228c3a540817f389132c9fc278653766fa9e4fdfc243434c6ead2a27dfcb0a3340346ef80d64108ccef26e57f69053585f04dd9653bb3b85e38ae5d504f163bc1cf43cba3f7009bbdccf135016e6b8d2f5e93f7d51470ef8c722046083fb9e2bf61a94e4233a3b069ca68ab06dd4bffe0e01fb461d6568c479dfb43bf937d10c26d1347c2d64693319a2e39d7338b3f3815106da9e0e2dbbb4af47727449a3c3b9d2c76820bc4bbca4bb20c142684b643556c3d6b2c69793ad82d72671d309f7d9e15e6a4ea18db64dc30eb2f8a53f71753993d2ba49c620ba56b6a1a18cd9010efa08ffbfdbdbe70c89f435706726b6383a26ac7452e361f9874034a901dc31970ef91a361717301014f2631149bb233c6a672695a29a9e075bbd707a2f36a565a8e03fa8f9f5f86a2f7f3efbc6c537fc9a460f7c8854dae80ab55c1f946495acd023ad59db795916953406831c085e35babb58d7041bdd07f1dedd51a79868fe542b2a18b96a24af0c0bd2b99096f345cb8bb0227980777cd2ecab6c5f4dba14411e1418a2b9be4b0a966c728df4acc74ad81c363329517d2b195a91b1ccf7167e3211f96b13b02e4747e1721f097ca4a25b5e99adec0503b1fe869771233fc33f1b8f63d8c2fff90068b75c210958e88415563e0a7664f006e1e9dc753513eb735a7840fec1463abe0e652c2bb678b7daf8293b14b31dab828cf5d662bdec1441b119de9a38b840cbfcfc52c2980b5d795fe74cf67430393bd3a6b0763324febdd0a86339027fce90cff13b00a19bd5b43ca0fccba542a58041df508c990990923996337f684d6db9f107e4e61262d5aaf16d13e59784d9d475f60d5d968c5ad3af6505e20aebf50ec63bff05ac45e3f5f400013439799605ba7079a8243753ffb2430b68dccd0ee8aab28b397d1a7853f00cab14f43fbed6d2a82beb8e4caaa86b0b857558b14317855b7245fda06137724756a702b3a4e466e1519e1296c73f4e64d65915c61eb6b1bb6c25a2fd4423647ec64e48c2a4f8686e18bb3eadc817225c53ba5df24f436002338f51ff18b938246499fc0aef43bbec5c47df1abf0aa393b19c12027f33bb01242c64ad6b6beffc21722e0e534a4856867d8d26b988e28b1c8f474147f2bb128bce735caa3b5eb7a9fafd5d32603b6996a1388680ad0e850fefdff410cea7512424d36d55ebc149629b754631444b67d51d5eb38ddeb2c8e086cac1ead2e7bf07a2acb1e1354289f573d74caf5350ae691518aad11291c93ec643ba3c3d01e318682952e6d319762ce90a501d63dbffa7901c8d9914527cbb60d92971c5244dc359c21df04234a69bae96e70044d7133b1036d032d3ab385999fd76256f914527549f84dfeff61d7ce0d10417415db593648b0068b161999f800e3e2fd649d815eb61409cddf11f7d34a0fec727caa9a6500da361faa50f3457feb64c5b399eb619dd29afaef200f4599aa19fd761b981aee905740eb524c3b24141e20b9b4bf6918e8a4ab7b124e8bd8620a17bb341dc6a85e7b28a7bbcf8d223cc5461aa3928b8e2e7597e04e34bfead22f11e00781fc426c2d722d49d00902c49b3054d8e22003acc86d8590b675e41ddb756bdacec3e093642ad42fb0982302e7131bf25fe2f3d4e4fe67b08a3c0ae4db3d71722178f4c8ae16c4d9638bb2cdad0b94f906ed38e9ab149bd21df48002b7fee815e9b677016ef8b540c578b78bf413207f10927171fa92355f9a736f60e493f14,
0xca16044126c0a25e7d1b09522398c39ef12d156745f1150194e29e6c1ab38fe87c78ddb18eca29b36a5df5b409f53ad1db48debb91678ecbd8b16d9880cc247ee02e59a3a98acd0055f13a3e2c2ec7d3d281f88ccdd383431de98b727392bbbf46dcbb6fe352b569a2f786da91ba81d145ca0560439d7d950c6269a815c7d4cbb2c09e4c5749f9dd9b74e2282d037d5285e5d79351b22d0e40e998efa14f89c5a84e902101a9baad2a1d59da38ed4b28b0351e7d1f743cbe78edf910b22de29bcc5aedaa2f2f833db6fc367741a70b610238b24782e8c56814007440f626254be26260ee8912f37f20ba644254c157f59f0a302b26c7ce42b721c18b63b6edcadfcb933b62ab1533e4f97bd259103266a221d351ce8dd7affe7f2b59182e688f90b768e23a7be33eefeaa68f8f6fba13ef4aea40feca9a5a2e72d19eabc70809171a915753c9d84bd1b9e790917b3bbc25c5ea0b3fbbc4186e2fa462e0ddcedc09560a2e8e31f314cf31cc4f541f91f4ead7dfeb890e01de18a520ea53b9a4284ff7092e0971befc268eed0f9b35da29a8bc1e00456cbc421f24e1e251682a2c797d2db304f7be2fb07a0a8b2cacd3bd5d62b4f38755e9b9a37a0225424150f9dac127f57f75364f6139ec0e0e188bde5c3473a7d9e4c2d2a5e338f995dea81af2c9e2449b7b0608f89150f9437de0db366d109c08fc3cc13baa01933ba1ebe77f41c91fab3b836a3219f93434ff948650a73c739b7a5168463fe28e0e92b84b30ae63ae411fd35e6e73a21611257a80c201a12552a030d85cfebd2346bc262cde645cf58c70f2f3a8164cfd051f846c3b3c7195d29a3e04ed6102c064a2252c4d45da48ae610aac02cc47a46142360b87d2350888754b4522329db222c13a2072a679882ec1d738bd33de0080816466f203294f26d86a87c2594d839ae6c82d39f27bab5b72939fa848b9ca5d92867244efaeb555cd1095bd133cdef22be75b79be7494810483afd89a561d50cf7d1e2717da3b994758244598754786f67afdc1f48027d252f17648e6870ded10bd5fa30d8c80292fcedef6ae2d970a7d641e6c266353ad5dc8f4684e50f6031a0d00d57cae7abf67dbffc065ef5a6a46637eedd6d2dc4bc4836539f98180ca02a8c5d286539debe4d38f0788c8416d736cf5abea7094701a6e57895ada0d89cdaaf341abe253e21d4d83bcc6d589639e03117030654c5f318b034ec1470c956d0949b27e6ed15ec432e5c2e9a5bca057ea243fd4c494bf583633834f63b8966bb309299b4fe3f414bddb3a20383429a999fd5737a6eaa847b2b0b6b34e7fc3915b069de147ad1be6f9c2cf29e088946ca7051a121c55396e82a34bcd054157e98c0c7bfaab828e00479ad3d9b19b2bd4a32dee94b491236a5e54e732f8cd322830b5ccd663fbad7733e9853c702017cdf9748853498fc2054b62080e8f753f0f7832e489ae2e24026df767f740b60f85996f29dbf9a037d1858a28ab7547f33ab0b394ebac60a6a20e55056fbbe3a820f46ecff14910b4b30d8b302dfd7db17dedfc9bc38dc712c2ed6bc3ba6497306a8f274555d95f72a12ceedf1a9a40fffdc512d1577c69d3823d704bba97efd6c24b3014271e486842ad77f7cbdb9ecf30fb798930839f6995fdab008998b168f23fb00962aa7b6b4c9cc8eda9bf29008262858b5d2b0d01f0666bfc64f2eb86284ac01c1ccc35cf153c6a26da84721e442056d992ff0ffbb9770dd159e81ab63983a2b81286c7605962efa907e5e9c0d6eb11d5a2a0bb41535466d60ba55b8218da04beb79bb7cff9320fcbeba8451cadfde993dfa9fa79526d6b9db1717a5437a9c3470d146323ba1177a86e0f824a01cb569e2728b657814ad8c02b8e98fa4462eddd3504ee50d52357b9859c210d91303588b995ac1873a838674cd470a45f36505c6b47a4ec3afcc48fdd7c6885588aad6225872529cf587dd7b64dac135f31ca00663ed3ab139d44f0974b6d1bb6358cfa57b9c62c78a5272e80fb31986763116dd7cf4845958292641d1b141bb1f36affbaf9223fdac9e6f0a68f150910ecf0af7eeb3f6162d496bc0779baa8175ff6a402293c97c5fed96322b903e3d828610d9e999f296a570e7b5bbb7e67ffe3,
0x3476b83aea5aa49eeb526411ae3c203010d148c02a7ba1eb746cce11dd5b9ff34e3469b188e62c6a6dbf6a18ffd90381ec39ed2210bc0d1d00bec0f25b2dcb6510400b798901c5ca9e4444f4eb388e131066f24e52ae3c675ca90732103aa02c7475d11367f2bc0b4b7eb633603f2cd20800043b69e29c4a711ec49ef7d9fd71daf738f6c9b82be42ad73d9ab4fc01880be90b6cf2875851b0b1640c49cfd50b968d67554df8d6d848214822856515f13cc24389d8ba8c147e456c7a39703b1c48292b16b29b0967cc6d8973edca7d4a55826a1487c1b9eb1f67b3de42e4d468b4a26d0cacf324dfdd6c71e2e265ec5c23ac136f06d69fda82f1dbf7c0375cb170044870115cda2adbfbddec697a0b1605107f978a1439232d678619ce9fd2c505cb3cf260e9d5082f976af51519ff24e07dce01ad43dda5600d451486c0946ca0252c515132398ea26c890d73e3edf58fcd203423836d4c6c555d4f858329ce4969cf7d73bacbf9943192a89dc3991f2a4f39aec6d723643fa0db9ac1de19af224f27dfe2903c5fafe349baf3aba3c57ea07c3c4cbae845d8fd2aa8ccdf0a8ca5635a111d47fb4c5e6d1d8666b6c3fd58aa014d45a56193b040bef9fd965837e25d53455268d791c9b266fbb2b8761c73b79902fc98f69b8193d28c27a7ea0c4686ca166283b357b307251a0534720c17ccf6abdd9a7b710727a4e114de5465a3e3bf86077084e207c8687ba004ff4dc38f2103c6046f10fceda00faf10a818b59526865e16d42de246d3e4b679002c103c6a2c701d1187b0de6163df1c04a62d2128b79410c85a3907c545ccb1218d5389943cf70e1473521ea13a75042d379f22639e26190db050a7a41c5fdeaf80859df2dab4439370e11e0edba974481309698cd24e323b88a2cddcb3493eac3d224228e8d6b5555aaa228ab67d7bfd7a97e8c171923dc11c5a9c29f227596653a5196e99448c0b457f9292c08dc0b548146579e75529fb884f38b9049744c26e76dca723698ceda063ff2dfa9bff35e4559e945d260aa8193e8c5df0c0602e0dbad1651305f8cbc84904db8275ef80a09e04fab723ab013d01580543c2e06d719182ba3cc086449d43bb68305f20171df61dc7baa955e2abdb6fd58e7891a6bd5753d258239646afc3217f4e3e039ee85ef62bd7ca192c467f72490844e3db985b1dde5c5e6589a2af392a3bf936acf18676b2f1906c046e13f8f6b6fa54dbfd2b93754defd0f5a7096fd5ff90553c7836425f5f3c1ec7b0565338c42b5c3cf70f2522a574dde6b88c377a8d999cd7092e211027ead159a3aec66bb3d3d0c1a437010f189eebc0a827182f0bb084bbc4cff106cb721a25929d309f91dd11ecb8fb2a6d543b22870c5fb17b26c4478e5358ace1f8cfa05cfa8d3fd9ea49ea4ea9bbab508ee4f37778f55b8d863f9ce74baf705a9e1b71fd18e6c94d691d573c9d4cfb696ad065ae270aae5b08806cef509140fd323c68e2e8ca84fd98f0dbdb87d1aa4b7707793f0d947ff03c041e95402130115d42b3a241d69897309a9188eb5806b80140d476ba194a7658f7bf77afc820aef01549b94f83a6b7d4097e7c567b0afe426696dc9e2ef080621b6f8a8a65112a5a8bb81c60c08058bb494387defa0766d43822129fbaf8f28e559da82d91c3ea509a42b5ed5625ec3256517037a0342b4062ce595ddf1d5ef9307f2ce63ef21de7ba35b5977f0de86ebb92d3ad7f5fde6422d8dd30d66b06bc21c32de8268ac8d7dfd150113549a262a2f312a689caec24448407aad662150b7ff71b9d43bb4ef26dd6c13b659c1e5f7fe986fdfee128e6333887340efff0e3ab3e240fb8a23ca5f42f961247761cf80a65de408158c720cbf934d4d950e000d8211fa5b658e43b70af331d80ac8fafc0a82d24c2442ef49f42856df87658d3003d51e9acc4b57503fb1fd0511ac470b08fedaccfdafbd0cf9305a306e2fdfea67a7e3a17d2de361d304e623a6699a10dc1b90f71beb000c1cafb4b100c2c37e1989146722f0e418fffeae1823304132d69c5f78f23984702cdb2760041bd64d91aa56d576495339fd5db191b6304b569c22880a83328f6afaab01a1a897f805b39be9dfc093bbd4730dd437de67d22b1a54a94adef673a9f39d003e006bc9ef55b3ee5118ecb820402a33a3ea1052384c0a93e8acdb8104403d843fb0924a2660ca24691,
0x18a2268d909c4706a29c5097830a06fef4fc2b73d73e3419451c2f96196352f482fff4faeee0b81ab48039f6975b1d4e512f8a96049a6e0454f2d8448004c74e8437fdebd425b0d42305a201847a8ffc3228e4c84f160a710aae198225e712c55aa5483f60bc3fccf7caab1a7a20bb5d70aa48c018f0b49f1c862767fbf80c2834ab06c7ead48c232e31aed60acd738e8f7de83f0a1a4a5f141e2688da090581a35352b6b1674bcd59883ad721948e8bd06b23b1a877358f52ec4a4339ceb4945b451d8f1cdad89ee4ae9c5f271c790ce3a353aa48676e2dfb5f47c760996ba7f99c24e630384f8c95a94a38c93454c8cf3e17d6885c4e44b905397133887b41cbc8a5d695486c0544a99c82eee3ea85d36cc472222c23581ff6b93531de070cb4b5d6b2426724cc6c1e5bca40df48f2839ae97c6f89723e43612be3892f12cab3eef633f06a1a05ba45d8794fb587616976b15591dca86725a7ad6dd20732734fd54c1d3bdb5a9c89e15a5e8912334c608c1948372d529675282e301ed86ba93bd5a3bc2bfb5720110d05d6d2754a61d01871824ccc13e8df7ebcd99d8798253853cd8725ed733bfffa19b1da8964fd5c95344f4d19fa9ef08fd724db507a78cff87feab24cabc4a4876e2ac721240aa0c90900bdbb853d9094eae5cf19fe8ec7e3c5adf108002d04d266db5e0f864b82eecee04817898dc536120ec2eef15cf37a7d6f965cccb85d9e8acb6fbff2cea57dfa85ebf8cc4362118faf233213afabdafd6c62e45a042db233a08f543367a3cefe41d73e75431385ffc4fab11cc413c545d9516c4d5a8053ca3e380f67bd94d015e9f0e5d9cae33ac66306621825d98cedcf342f66f4782d229781c07ff6c549b50c98b34a560e28c6dbbc3f66751fd7203c92de8f70a74570acb8f3a183964c8512530f9ce732f0f01961f3dc50f1f489431859d621d7bb31b54dbb48073d598cdff7c825e4392ba512a0d156ae7932835a77335c33ba83faf45011800dd27d8c7f5cde6c202d8ec9f312aa8aa1bc69c16e37befa51ea4cd9953e726526811b33c67f26152883364944786aeb12b074c22374b9df9cbd6ede8cc6b09782129b98c99adf2c3dad3d3ef60192b55ced7d59e6adf3ffc0139afbef8b92c1441bfce11b628286632d37835b579000a51448478cfa69a8beb91daef98a1924c24aef614116be51369ef32f88658e5158b9bad976ac8cee1275c6000565a358d8fa273bc7d45486b4f0fe36bca01c316a283b77b1db877374721531ab609ea42e9bc57289d29411a8d59ff53b4826c23cc4b2bcee81d7510510824436dec7960310dc119d665bec11be892b68cd732c651b2e9369dc2421f717fcca6993505bc3defcafdc509a6f26b349effadd4b7bc570df07a04fa03240893a75bc0fcda8595c588e80e640488a2fd13249cc7e6dda59890d10057f7f496e447c44930e06b8a84a973b541696816bf9dd49fa42bff85e3f55e2834ff591ba435637e9b56ea17a728a0f2deff38ed2cf4f6d0a8ec2fd1692c18feb7b27fb76d1dbfb30447c7ea03542adaa3c819a86c5480a96f99ca2d9af30dbd44d0cfba98a71cf1ef57ce7511e025376205795a90c66ec90f392cc8a3216848f98be110961be2289324c4f0acb077ef3b320bf46ef5ef14243e895ff752979bb58c18b3beab089fd9c2ab37719d86627b54b68313d7dbfd4d44d4b7882a6044403f300887d39431521a6d42363b146741e9cc547ecc35cee0b7bb47af3e56b12ebdf2501555ec727e0c612f1870fc8d9156a669f7fd361c9c475834ba8c46f31443fe68c902632090d4937d0e98c18d1428eacc3d4b7143af475697083c5c05d43ca6fea576fc6c32aecceab4459d87740496e313b035433ab0266c861beb45a3d6a668e733753aca26d0a5f12ca641bc60c48dc472393bd00fe46df8d067296b16108776c01d31877a03ddf9e119830390347f307f194161d5a38dd5b3683b724721d494f7ad318f385eb8d29fcd773b238aaa5a185580bb02e056c2ecea16c5f740e7b8ccf4f8ad6946dc61c6c67e0db63cf0ba3da5e3b294f11754339c415e3365ac6a6fc11891c99ae47d531aa3de4c2c4c77e403bce2000b195be56f09da8ebdf05aaa7eacc534017ff190db954ad5a6dba8b99bdd0a5578e1da100b0a4f3bf95e898b8a95e2243874950b46f33503f3e12,
0xa2bab4aaf52e073ab1cc38b5b8c00df0daed125f9ee202ab4028dba2a9fb1147c85665406407bd371b4b2e6969ebeaf4455513a7d23bd15443e6b3fc8f0bdc1e1c6fa733fe8a5d278b90256822c2bb4167b59755d1e239f4c49a82b8f73a516132629570c9b93ac8b01966a8e4324d0840da4cb5a8a1d024161f803aceadbca01c8cd532a0471ecb89a4add6165d74fc67c5b655dc5d4a9d4cece5b3f6b231e1608d8ba6aa5c46faef7efc1d008b34ec57a4a7e4b9eb9763b882f6517439029cff261b3f5e59b7cff5e5a95344e2d8e2b7a1bbf8bc437108cd4c67db1f092fe8890cc08af20b3e4f29cd0ab7c83ce2eb7b4e04d5832a928ed8dd36616a63a66bba7decde3a4b2442960377f4f208faf49850c5b99d2523b54beddf3f6b6f19f76b8788143c6c351e36254ecd5f37f925dfb90b4fcd8af3481f29c37cd1704f261233ded4359f8b91d33b73e8e99801120df121792585d62f578ef22579f953280d6d65bbed68fe21db888f90942da219829abf97d1fa0d57f7381648b5b7e02b4c8ef13c71ef46f0c61c2c5277ea53da09f5c9512dc337c8a663ac34857fb41fa310bf1e1ec506f8bd2e21a1f2339768afb94f48f64684d4dc4daa14cc1830e8bdfad229025bd28e952cd9dfd507362ef60543dad139389f226e1f5441aec94382e70653d4472be677c68833c09c678561c76a7f9b5d1ca78dabe9c50c028547d5b584680ed93b97b6d9867e906cb0f4ffd298e690d716895f342c8b49bc0d13f78e221e0c634face50eba256196587294f7703e70fa07bd8863d0595a047f81016f82a065e73816ec94c2a1212b8b5ad22391c1775c295e4d30479f2bdc26479d009dc57ba0350a1a0c00631155e8caf336095770110b012d74a2292b9cbf42f30e9ece893e544686f100ace998af87dc3f31812dc8b903c8ac894970d4d67702a8904d5603bedfb89ebc1759517cae154092e8c82268da035b64ddc75f5e85b55b2d271fea03b9fbf555e0399f57669055d7fdef9fe38d70aa45bbf1fecd5f0bffc6e7351c14f9f32e87bd7f9ec6d6fcce1ca56947745245a5e195bd7dbc98b5f33e8be986c4ef2173dc03fedbc04ae06f431678a7e2b6a6db3ede2955900a928b3cb4663f665d012361f9125c5e4a140ed084aa825a1e751f1c8400b02eb04f00a192bfe6f8727aa7e467e5031b173275d5a1d79cb1a5bda6cab78b5d54ae12ad224e846125ed2e3146b3833fb170384a38a26e22a07f1697b905024b9842c086b279b0618b777a2ad0e5a305d7eaab88d212214cf6f2a98d84dbe6353a65aa0159a1c7ae62cd17e0df86d6479bf3291817a8ba4eb52730ca944d9e62a467e0081129279b89e4557d269430d1fc0c5ec69f6b4bc180b98a5ad40cdad55ccb54969e3d8393b342c7d2c98d74bf5b410352129ff91cebc356f30a52d02ef81f93eec15fd0768211c85d5aae4fa9cd2e42e6e8802c204fe53b759fe81864337411bacc536558b6868cc044a179a00d1bf1ff93d451136f3eb3da1e5eacc49931ae5c05743997d6637c497ffe7b3031a28f47e78ad260f049e3377e0d8e0d287f061a96bd3e3423707b5896db7a391c58d404471d90c33b9a00e1a79a7702919251abc489da1e6c49be3d98a37b7f59f9aca4eacde411da481d218fe9e0031955336fab5f4cd146d5eeb62598e665ead8d92edfe522fb91e02b0b6d7f75613bb9e7e447a96b7b15062c9685fe8fbb4e61765b79e4e1eba24fad43028482ba4a1e9d85548680c04f7436148170179a6a46dbefe97442e224d4da59464408809694e1767dc7391cca48fdd3f7ca9e3bee6cc3d41552871f1b3a580b57b1d709a6a3b95ca05bc9f326b98c19b7e157b077e5f4a51e881ca240811aeda7cd8b161ead1c634de1a04703df94682be2e1eff9753a0f6c064bf171a3758783ad8c2d420cb1653a0bf5ea6d5f11ae0ee4a40fdfb900b1f4b28f049943865bfd0f1465c05ff06322562001a68cde0a795cfe1c99881f03f6ac87be05eab2e0341b3c8a1ade40c5d1dadc63019410dd55cdb9bccd2a6eca4deb50c92a14624acaa591bb5b817d2658075de8a5cccef81d673cb8f3f9f7e2bd542da4f613e1c0c2b27bf27731c41bf22eae6e11fe85f8d8f2e8fb1c0271a9312a4b561c571f96bc6ffcef8e9826740d746f42cd6056c83c89f1eddd42720e2cc4a632fe399759343942e5a5d8865d5248d53fde7508bffbea3f7f165c449384a527259c267f4dae4c395f4853a68b655468b8a00d1105227628,
0xe0be52afbd6d065bdc88fce343d5d0640c2e210d345b2e64fd51021dda7f05d92df294816ec358957fb745922dfef61b0813a5c4479762d034f34269ee8f5065fd46ad9c812faa64d472cf5258339fe80d9f97e056e9bc1c4da582964a48640410558faa434751eac689e269a7f069d5490803c4d8966306ba0ce2c075c6e77a7cf4862317fa4d2aada4891af7f60ce4a2f91bf990209afa1c6eea47733b967b06015dd8f6bea76352ca8827f20c792e7f4157852fe49a45b0cfe5145c5435868ec30c50896402cd5d3bf5bd9e2d0e84e4351e780602a50c3a66a429797e7cc4ce261895ced22645725d88f2f46d9561c6560c603242ecc6f8ed4cc3e0544f41de6db6578c047bd319bd0112b94479922c4c36697be4591c8bee3ee51c57408b32697926fc9cd6a4c748ab4e6eb17c8e14d6dfd74bb430ed202901df0e448d082045b64fc6b2ce4c53f878a0bfef552baa23ba593c9fcdbbde6fec6dbae3889c3a4b785c3f0947aecf6479e28fafd9b1d20b44c49c791ea734caff303c50ba5552b5d73d84778fd137ef2fe7d8fc5ceccac2fbeb34fdd0b053e3b298f954c1ea19cb3eed6f6be5fdd9944fc74b76bc6218d5bb8f06e4a9263e8039e477679581877279559ff7bfacb6d05d090daff45036c3a424bc49b5ab605caf95be3c744f4e02906b276dfb89eb7a7485f9f8f6313513094e69d8bc3f8d93b7ce6b595aab571cb49023338766875cf480566041fec38487cbea6d6c4c5096ecba4e86c2da8b00c3fbec0a480a85367333d3970ee917be8de0aad519c519f438fcfa1ce715e4b3fd282841d2e63e1565ff1c9c329b6a446c63d2d4a3773a449b9f4b51e2bc0164a02ffc228cfe5a97887f8dce7b0a3bbce0e0a43d009e80010059947f36f68494f38119661e63861f8d0bf8e032a7add2c5e409fbb2c14459502e129fc0dcf26993a596e49ca110de98c2f0d84bf6808d1e065cbe9aef076aa258b35c74c630798e32d2f16449643f98e6661f53f7b49ce905816b0c4b43edb7065ad0d3edfb660764e4e5f1be5d1a3eb54bc5f1c1ad189fb6ad8563434af09500a7df452237c58b575ecd2a1562691671e4d72ee75fe1f5f784b22434521bf175041c641af817b2675b38ae36860d316541524e07783b31e293d0fbfa4834f4df964a985a70c843980e0a207f6516e3865b46cb378030b9fe20a4623561894ad17c44cd3d272a7c4d234c4de9e12c271173bf48cdf4d20ed03f453f68f203efcf3046a89fb820c051e8c19326c2866b53fceff3499f4a52b33c25d8d677604a93d136cf4ae06cef12d29f18e29291fa259965a9c22537cc64cf1bbe00cf6e6965e22f70eb6b227ec15489fbf43d74a2a3786a89f161f26e4d05ccfea121a74e6b969862d0535e25cfb1189d76a6fc0b58256379de9835a2e386039b1926853b761144b075d783251f647a395735d1d1adc0c42033f319c3ae246184dca32c28129a98ffdbecf995fa3389167a7882d78687a6f9961a578398b08d26a3126101f17022d4815105304ab7a0491733cb1b58cb502d4d6cae1c5615b1ead4a216b6c3b8883961652b3b3f795880862d660a6378669c7e78b002d4aedeb22582cdd790aafcf9cf64db8a9bb50c4a1c1b60ca96bcc6332d8709d9fd3180c878a4ccfc18ca01cc6069c8037a9ac0818f89c7d1b165b248c609523abe2c29c4430f8aea4e7ed486cf94a480fd5f7a0c69beca81b01066afb80f77a8650c741525c8f01c2d3767bd14f03e7219e3567384d0078030a817afb827c086e211b4cac66781332ad268c58c2ecf6819aa0d213b13186e6a7a9ba4ea63773a52368566a619852eb8b3d7f7d312cc1bc83bfa0fdc277206102ec2b58001beaf011640916dc76d19d8292729b4d563bb9ba28d1b2b7e0380c979df1c42592983c60e0daff6d14832f419760cc1ac4da2a84b89de34c62aa6f513a9fd06465e22308660339d774782c2814eeecffb502594091413cc62dd9841fdbebc57e0afab51d56fc97c0ad62cb73b8a7b2c5c67440c5442996e7a3fb06a4f5e7bbf7015f3519a47e71a6fa4f8ea4060fbd2839aa056090767b33df3e41b7d945a74ee151fb45c967ef29ba81532aa7a77bd5adf303d4f5a856e8b8d0906a86f0760e08bf41567b570a5b13ae154e8368eb1368e5fa6eb28b5da1b0fd0995cd010bfde77bd588853dc18b1b124cbd6f42ddaa0aeb6893e4a4674ea756627d4b1c1e5952e7cca4a3f7160c55a3aeb886cc613a8a9c50cc6ca8e39b646708dced2c279d773f0545b934fe0e888fab85e19e7c9939592637413f2fbaafc3635bdd1c0c567373c8a62eb90b56049bbe88f6cc60b9445be5165fbaf4cf9c45de,
0x899289e4f606e0c8d8bf5ad0609ea3f8da49c6fba9910f78cd5640504d17670000f6801e2efae0f76813249fbee7e3d429f515b6c5a80ce02cddba95459d2c3b40c9f39fb12648ba4a45580cafc5952c22aa57b3d23f1b22f93831983742ca58dc5f93007ec2d5c6da778ecc1c204402cbc803f43a846f3392389849179f780c01568904a40f114a59d4e9b6f17511ad137db9b2d99c24c9dfd6021d2f46754a5fe5196f5a622c37ed2d35e0ed55f4192961e6c8b37c6314e2154a42af04ab46266c5dca9c03f1753d0fe170416750bb677a4ec8222def43b94fd14b83aabaedd24b3075e7dfb7336abbc68e9ef30eba5acb56b02164db673b0d0cb7625ed8764150013f23caf77ad7356e50eb2e214ad75e225ade92d7c45438322bfdfc1e1cea2b1a761d08ad79b2b751a24d512578fb218250cb71e4c453fe7ddb46a08ed712b1328cff19a370a968492d98b243dbdadb530376ffb766df651b92e58352664b8b9d70f337b697d81c756f854591f0cbb5bd1c2849b1f4dc693baa961ffda789e5d869d311ada952ddb1eef4e35ed8c4f285e441e667e78980ad167fb181e07bcf0ce69ee2c274e5a098ffe4bb1af97cb92709f74fdbd61fd5a57c20946213d91d519297629999f8b77c5322c5a7ac7d772d31704a2e0e54fc1093e603f92b57b1aac240cd340e6394444eef3b8c133818ffa4dd02e82a93f7ed4309a1f91dc3ed75d597d650b88ed74e7ef9819d6b2b19dca3cdf77481f69913258b5e45571b8a9d68e1b20957a9d8e882a2fc2030352feb194d2cc7bd4983be9bf38c7598492cf9260ccfdf93cc6f457ac98401e656a150fcc68624dc0bbb031af28612180d31bb472e6e5229400380b6d98a1ee3691f939c09e21d6377a0607f9ab79b029df22061bdf411f191351f3288f2404bedeca52ca8dc4cd8d864318a1037645e60943f7147bde6a4cf07790659d843c9578fa830bd2f18b7c1e5430a0edeb201aa35809dda6a29a165e9730a0095772fa351a244bd4a04c7256253dde521ba1d1e7e0d1d4c483214df8880566f02b66bdc457c51f0c45d2c73d4f8d30d869ebf08ab4e00e946dff0b8f872f073f56bfa752b583e845791c8694f6757239359fb306ad21c67bc1ee7f9f47f424c751b929acaf5f4c3ce4ce14385140d10a12354b920f4c1b9101a9f6600edde2a01cc788d1b6ffcc4e5cbaa027b714c7beb96743d19a8db3aab4c4eabfb708e667be9ed6e13314d53d4b5209317d515bc7ac416d5a3c9a4eeb850b42e01faa9ba28daedf25ca1ee76c72fe629944fb690f3aa2223319e3f5a1435df137bbd9e23becf0830b154f91a8c20ca28be9a0f57b68b1d1221610c19b0257faeaff77550dc67090c10a3affd23a4e003e80be0fce54beb674df6e237f95c355f133f9a7d694897790c8b9046b06342dcf486c6b3218aa6f6afe2f4d7dfe8852f272b521c1d1f0f91b3cc95635bab818ba033b8209319313b7a502dbf565a383907a67d702845d7bb973d7ddb5a25d0ba6b7d308eb1ead0dd88e0e7a35fad0ae3029d7da1e0ea48d59d4609f9cf4559e363e4fcb41891f92f2de57ccd32a6a64a11fb5bddfc793ddba3b31244f39c6f7baf6ca4486f4251f3b52787561c4f659bebe8594d38b036f6d74c45f54d69a470e762df9b51c2b91730b2d0e7491ec5497696b9d1dacb49e19dcafd0073e18ce04e4c6f3b522ce64aa9772f7c079e3a306bdc9abb868ecf91729842f6a25131c8bc3f1c2b4c701b1366ebb1463d96cd8aefd3e9752fc63ff0cc3625979e74c7b9bda973f00a00615a3da477a61e25f8f41c0b19999fd837ee655ac7f50410456d47b2b95ad39904dbb426e0c4c7a778a54c987bfee615da7a56b6713e56c350c7b95742d842c498e2f1e13dc9b4c37bc89b1b7012f7e874f747d8d652c4a8322970120bcf554a8219e1b8ede26bb91f11b6802d4744874d19004101dc0671eac5884011f80c0e040da990ad5f3673f6825d688c44caa0f5371c22ed96746c062bf2e51b3e8875263c12141aa14cb7d464b7be29ef33e0213ae5ea90972d65d4ea9283ff607fb59a4b382c9b67010dd742aed67ec829955fafd10faded5cdba93abaf6b13ccc81e68b55517f097834595baeca3f57de93a013e75ec59f03f04c3a64b205b2aea02b7dd7e36d7319f23a89c861219b05814cafc98d40fc5bc769ed8e82c65e44e109abb176e93ee948163e91faa0047fd317a6fa2b5810c0d3bf84e5eb256b361223302ee3ea4f089d96579d2eec67ef79f8c7affeca520d93691efd1cf08a2246451fe3aea51,
0x70f67cdea9a6cc7e6f13f6181cd6e766514aaa5c6e997e939c7e1b15e2edac3ae0f699842a05508ab198eee4b86dac02732e1c7c337dd824294a055cde6346b28f7ee03aacdeb1b7e1576e70249f635f8b62b448f07e8fd3fa1f40f30549488bb498f301b5d15cd191a174facfd573b03a2d3d2d52ddcee84bc2116e76bc53d12741eec0d28d7fe368e6061b29bbf1aab056d4f2e396fbff6f3c876c783ee2d0b219c7cdae5cd0d34be599a426864c161f9f74d8f9b5895dc4a0bce1d9972ac0495db4406e4a2266acf5aba1ba7f0610a50ca83c99a6b548b309c1195562ab33099bbcd2d246f33a2ded56518bea98ba3fc4c8e218b95bf77782295ebca09908b665d10e5035083ff437521b725ece291fcc0bf91e2d961ae34a0fa419ed5bb31f76ab2c649085939424770c711c956d5c2b0f41e786fc94d91972d66e8a662e58c25dde3a16c04a0f0c9abf5f2872f4c3d2eaf954f4ec5faa8519d2091699f985226e3fae44f49914a289d6d334577839b49bddbd452b338db11c24e2c18db5583624485cba9a139d9836d80ecdf7268418a69a1883809ab1a3601286b9c8985a23e3d153b8b2073c3975d1fb9f7e340adf1ea56610f39b240ae4972b91c32338603a0310331d84aa14fdbb5f5cf82a8927a1946f039a72ecfed1bb3befe3ffcaa3fd181c6a324313f7e872c658c85adc175006bf5e2ccb9ba01295913bc7f01aaeea6610875585c64e3c4daa8b69959fe2269b9c68e6626eee7de3fa49bd89416d30352cf4cde089052331c5dd85a6d592df5c6747b9eab8f51adb9c9dfbb2f8b921d5b6c6117edda3599af1d1d419fb0a52c98f150ebcf6c441251d31c73f272f0877ee577551d965e93f6598943387b36dcf8c998409cdbbe92e5dcd91660e00edfa9322bd74bf9e5f757df470b86deff7e24761cdcd70ddd5c0150b00cf310f6eac2f45ed5ebf593ce1cc0f7ea865dbcc6046b5d60d18e6ce6257876cd349993c391f8bafcb07a5b102b579e5746a990c72a060f790125521cc0a5159c42cf04899961dad03106ab982706412031c49b51afddd1841688cb46537dd58e4f1bc2920c3899e65356a4942d0007fa8d7b8cb28d3fbc0f64b06e17a20d5846576855593f1ea4401708b787e12a89e7f0aedb27b7d4ec36e7b2a91b6eb56db546c492be325439d9d4b2a085fd93d8498eb9cdb86bf82d50477468f7b1db6ea049bed8c0576c568860c6b060fbc59632adafbf7acf76fa7eb75abe0fdf9868cd103313d6773033f768eff627ca5b64e54cdbeb287d44a6c32e42cb5cd365bd2970f0fb2c6de8f4d05dfc5db7fad7211fc9fb43425046f64e97cf284afcbf5c2b34ef7d0b67ce37507c22ac1999af7c51b268277edec3efb8e7b46363ab38f70f7477df83a1e15d1416256038bfbb21b58049ca2f84707c890148a8fbfd78b57d3f3afb66991fb432503bfae09334b7c22e659b12de4874c275787bfbab1c35fd602adfab238b91f12d66ba271de7da270e92fca8b49643a2faa80e95ade4e3d9ccc519711fbb82aa4c791e45c6aa0f8e5dbf6ff72764abd8df6d77f0307f8c9bb02358d39fc36b903741a634e6edb3f22aa74b3946ce9b5703b72d76a4a8e7b714f1072b70b9a0dfff2ea25f90cf337158cd8a6f5259051af633365cc6ccdd68a8ccc3020fe99a7a262e9337fe7ab4fb9830cef582e68ea6d8296eacaea91533c92e5ab0b4c2e92406b57db050781e5b08eec58a5c5aca9eb52cada7fcd351817ebbac0a9abc8c9763b1bdec8a1f9dbaa4b2d9417a31c71fb22c2a25c7f9cefe336314e4b15daf0ac002bd3003a56229263d3d5a30a3e241242ba047ab7792b8218f7e2a9273fe183b8a4085158b4eb347b12dc24a1926243e79fbb95acf1e9ae0e9bff2e509e291e23d375eaf8e7d73937dd36296916f6dbb0ca2d37f4e1ca21cedb45eb58c4823474d256766462414bc69b85f9035d7704a8414d269ffe81ad691f59896a257c63cb0ee35268a110627087a8c4c6f5cc6767fd3545bdc72fcdf57f9baed1c34698f19f564e505c5eb7512dab331713d0ccffb4b08518b955e4771b5531f5e9b688526ac12fc9c53d14dc1cb5b3f78bae3e993a72b0b54754c430a952795d733b983ce26846d189c0874f526803ec70915ea13e0e2dd2d41d0f96374a9c0ecb7a97883a305c9735898c7d2af9068996dafb663f62cce9cdda7060ef0779936509507f8e504b7b06da78eef976ce372ba9044ea3b9faaf8d27a3fa7dc7437f80c2ed8728d77c575aea0c7b1c284fc6c9491dce3bf2ed866e8c2f11279f6228faf6e2fbdd00aefd1acef1bc74be869422c58310881ac94d6382c6a70c57a43687fab83ec4d986714a8456eb15a54a8715d5ba65388af2db045e2579409,
0x61fb88468defa74bfc23e0f686d01b6fc3aed41b67795156b49e67f2fbef6c6ac72aa6b11a1c8d05aaa0702e95b760b02877a04b8ff3e409b25d99b42d7c5a17ec777e13a7bec8e5a6150e609e8b6177245c83f4bf325e920f34acfae6227fe4e6a1e80b92edb11e6be0ce69e3f23fae4cc734ed8361eb07cc506156c837252dde5cd7be0d24ee3b98eb9f5c0a536695a25dea2735027479e952340729c1cdb3d59a3b1a127d00503c1e7ee4a72cfeddd45c8ede700741b1f9a44f6b5c763316b7e5fbf37f55447c0e1f6d0550d9cb7c2be00cffba8b03e004801507cb5065b24ebb1cd16156803531bb829e9d71b42446d7e2bdd6dbcde9ca75f08308cde6a0568065a5875bd2d2074e1eb6300767a6607ada98f4ce48935079049a61888c2fd055d559eb92ded2179ce05589a63a0edb9e91d94f5dd20ab8694a37727bbd23d4d9b378268ac87da94875ba572e7e98923e3c5a47dfc65b8ef3e3e5e9fb346fbb87084513124234fc80c0869576649d0b9c1ed205410c268714c005857f5381f9d01d86e403b3d2cc777edb46e03b034a854cb45e6fbacb5baff280ad2da0a8f7fc635dc3d8c74410ab808ef336338eeccfd1b2f613da232ab346bb1bc9f6b6895ad3a5a56dc5f00d06d2c2d7b743c5c422603c5f11a1f644d2002b3af7dc705c6c66bb4a10eba0bbc126cd8bb336c2d28a45445ea9eec77dd54304ebf16f2240993b5530d02c9e76d3bc9b2fc1aa450fd91ef18d07a7017e69fe48aebc2b8edbceed59620b5c0be4cd00963669dd34364ff3f752a0b6852bec27a842a8c274fede0b1f1dbf1e34ff3a29db60e596f1fa4cd81edd6ed779d467302b46404eab2dfe2073e8b46ee5346262a2efb05f9f5930d05b74b658f5d479d949ddffbbfbb171a3457f371b950ce8e533ca3bd43f0bb7a6b865b40816f90670729f77fef55381ea327d55400354042555411412db7148536189f2a3a96daba3c7e4d2e21f31c8cceb703f11f71b82d031d7373a9ab2751012429c7da5dfb3791fe26a21bf7b29a6a6fe7bb330e5454bac96e87466b35d1ba759af014f4536a159e598622abf25b5e557fcfa105d6fa28237132d472c817eb86f147afcdb52d783a6ad972a7651d4fbd45719faba95772302068e7a86248d6c8d5a9cff63bc778646c1a2ec0f4806a3ac6bfd719905dabf6989bbf66466caddc18df1b632672c1a87923ebbe0667a70fb0375ba6b56de12d43c7852142574faa4cb93e0f3627c45adac292e92ef3f9259e2736c56cc76392dc495f0ae84a1314f5be9c790bf4c195c3b708764f866b211c51e7258389b64acddd2e5dab0c7b531e1d1b754522c54cc219934a5d834577da8aa18eee9aa49e95797e41aa9d7d93d8755b82fdc8fefd747e656a1efa53faf6ed7835a1f1cbfa73435ffbbd9c10f76f247fcfca64e4b5c47ecc4c293a4aebc240b099682e84a782390cbf61a7f20e58725109f66fa3bd2aaa6741ecfecb0fa1d058d38e2468b0cde139d08bf4a39c594775609256b5735a980fc48678ff1ad3ad62694c53e672a2e2fc03d5c6e45185489a15680e70ae2b64cb3f2affa65d2799e32ba543225708349e226c9f5bdc9fdd69402f8679883d8d9f279a7c929e1cf2ebc27b47a2738da88185c23463660624d7977180a1517f1f2e19ee889e9d446d7a016045334626f83b3bad89d7ad1cfc2f3b65f17a0d119d3c56f29a954498ecdf588997817ae6dc84ff2ea3d413b17e701efe9b9fdd68a94367afe5927b27ceeaca79841bea864c36c257568c0148360742417a5f33f84fdc70d3ca1a61daf184fdec03b98ddbd1fd0de4f780b4b6e5b443b4e6b13b29c8f6c66d1296d2db81a14e4da2c4ed4b884defdf485be1272d9181ee238fd19269e9457717e5b1c04ee5c033a752903368c36368ad5e29a0494156c6a3cf8211fac39226f1ba19a613608dc33fe8264b782a4a436f95afacdd8e94ee67404aa6294fbd2e7f120c8f42a9b4c8a1495d6e8748e4ac2aa6a2e45515d0f29691fd8cfc60b3ac626a66ee1371993799780a5b8dc927949892d3afb982d7365520d4c1a43890f0c32b0ffe0a9408373f4f78fdaea50f4a8d44aaa6d7d62e546118aad6151b2ec5a7e34bec5983cf60feca0e2f77f5a52cc37d268ee4b6f2fa64dcebd0,
0x94d07a8ba42e662ee7de55834750ff43bc7b6dd4dc2494e49e14bc399e86d16193ca58b799bda467ac37e70a42116c8e2af991b310c3586a41f68f69b904106ad366ec2ba0f556596b900f4602a7c6c14a8ec8151385e5a2cfe60d373b8d2a337ec123cc81dc5dd179189f2e57df8443afe60e1313cbdb201ecf2feb6d60326baa969bbd99e70cda5817a88c9143ccd2df754201ed77671fa989c219fc9bf95ee0ace7dbf55bd1f432d35b6f8a85fd5890f407b8bf5f7e8aa0df1fffb035287dfba7614a0eb87804225fb0b7b5343f3099589b4860df62fbea16b8c336f0d68aaf71afb5b8f21404fed7eea36cb748b16fb2d17a0fe81a9f364fc4506f6e9c5a5008b00b9747531206cab4c977f862fa64eba378d72af719853394b345d616503ab190c7e22c2775a9d8656495ab6f716369c69b0ed38d6e4518e38a19aa7a8b062571b4ef115dd61916245cabf85267a183cb9abc41e619f0abd4cfca905fee339ab99b9264fd8ab550110a19d3b96285ae9701cb98201a64db17d7497f01300f1a6e135f0db58f55f104bd123c6192b8fdfb5bccbdcb739bb035cf7e6f11ee86856143b416c828d7561d8bec0d2af57de0cf71f18cb4a076815c5e2c3f427012f36d80349f5061a481878b2f0e99f8f4d36e9630618ed3deefb5e1945551c0f6e32d0f48b0e85edf8ba928534cdfd748ffac93890af23cfd2006289a53bc7a0226625b046788f9a6d0d21f55ae9d5e20fccebf1caee43629858c82979fe6633f7ec88029c1478c66065572699d8e3eb02ed92526c1b88ca625a5555842705e93f37f794f6259eb74efcd064b5e11fa61297431bd13b34a8f18e1c060fc1a761e0272be1b0677398404c04152343c0cba5759c262afe91f03ac92102edd41864ccd20cda6097e8c03ad9a03c67f7b5c87005a990acf717c5d2bacbaf9ea1f0bc195371b8fe483879f503ff3c68e294625599b2ff4d27012a7ad2c01f400e3a064f2244ebd1d4d214e7e5c9e31a40529e2d4c7c790cc4b0a599365426f6756e9fcd5538a35486498b6f40f19885585c1c275f326bf7a7390ff31c0ff25728fe34d487211c1179a18bb374a13cc94474db2905ffbf803bed07d3b9c5e6e1bd0ff900079456b483337a379d6353ea659d93560bcb6444c5b0c6effb0a14d7fbf59de02f2ad443b1b58f5a0f0075592cdaa94b0a0b0631b6dff11e66dbfa421ce372cabf5d6f218f6450d11e2ead5608346ef0d2fdb197801050a80deeb9e5afc1857f5f7ecac4d0357206c4cc4cbca56369720c3ece8efcbc852775802274b7630e85c2e8f0bcdedbbf6a9572b0db68ea7b0102ca6a068cf3630553b556a56c5280d3bf40fd7f8fe4ae4cb9f3fad6b2ef6023b8075f8077ef8d77c9da2a8774fc772c73dd489c5aa0d5bcfc7c5d94e49bca0a73acc11f850aa5c598be7a99ec2b5615e6b8dc98f93294b4c0c603a6114a3cf8b7b02852af2552a1c2ff4557ee29092adebe5ac1d1eeb803ff3eee3b281b85f0f785d1233ecab3cb204659249d2e1de7c11948b9a4cd902d1df545a9dd85301e20fc46ea32925b105c18e9620e890e849e1bfdcb35c202963149b14af3e465e3a037115ec95db0cad78222c0095b59baa7d4aed20c01c372d44500d0897cbf208247c38c9887018b18bde1500d2bc2fdbe9870564e22dbe38b05b2b09805fbbb2aca0ed6b41c4d12fd4d5d2604901766277ff83349af90f7e3e1b177267b00b1a6b3cb9929a6212db2ec80ce32ee8084db769acb4aeb6fc944ba85eb40fe0f3f32f95dbe2eb5d3f04dc84b6f427e6a941c763b4d7a6962a44546436375292bf7fa82cd13fc29a5372feb8b6e86ae27da6382a00ba233cfd376d3397d1f19997def64cc9dacbb0f5c5a6673d1894ae99cfe03c55d8858382a728062dcc7401775ca7f7190668b4e183f5b41709e122a78d9aca9e47e6f80f280a24547d2744832a836505108122462c7eb03256b1117755a3fd291a785ab3a7839552331fb9d1beb5565b433dc892394e01e30c3c8f6e5f3b44bb65d41d95d44e2a10c4d40f4ffebbe64ff44d2b0a050f120ed2108040a89cf21267dcf83bd909,
0xbc702dac314daba6546f6a20795bbc6f56cc63db3b53fd45b14545218dd998fdc3a59516914781fdd95422467760c0d583f61bee6e2129a4e124b93ccf1b58435ba43a95323ec9de50c7f67cfadb2fae31f953f413dbbb3a31327451f1c77adb4e4a02ea11a5160d5e2a5095999b7bc0702735cb6e8a52a59ef82e8420aeac9fffa071dd4064bf56d66be5d9e2f17f3816f2890db35f862536ef3aa02a748ca185baaf20efec57bd789ecbf060df2f76a746588a4f6f0fcd36468931010d41119e5d4354d14e40dbc065a1d446e2a4f0e12afad545fb838fabd17d4e502598b010ca51876fcdd4d89afed92b1f69135c9901b196096d96932a5e27cb91ed4c205adbffab3120f50ba2e503a83be6bbdf6bd5f0d782806fc2c71c00794b4eb5c729af9c0190d6a66ccf8b496b00c6171593c6744b950e033322cf3cd6b8bc0c8f37d74097343ce359095b0e2db5684455976f931474c90f2dffabd744a6365d120b6c675d7fe1a16b6eefd8f5aa2c300f72e27c0be47046ee8ced2506af19d8db696042f3d822b88f9ac75bf5edfe2e6e4445de7785ef4987f5f476fb4113dfa5db1da9e68b159cd2d09329716a81b8d37853f000b06a5a8d28f40965da54288963df1985362a238afe08d6d1ee17078704fd4fdc87a35105711eecc8a9d2593793992a2706b2a96a2a7e68bd001cb20b5d48c9b36afb4eb784328517200e7aa328dfd48824579f70dd1cde7d181d18ae3e3578b4bf84cc37ebd285818fa2329f54764f48f4a34c67d5cdd956b8a3303afa484275c0a98824fb04c1b911236b74956b0a981fac505cd1e82b7eb8703458ee38abb8955989660743bf02c982865e00009ab1ec8e8727704d7288b9ac9837e319a8487bf2290f18ec9bcc9dd7a5d6b627a49dbaf5f99a89d8c7ab87f0d85668741d12f561cef01c41bd4af7bf2c01d0d981607d846a8385eea9a614c1d02f5a374a4dc1bc14c10c194f2f6e677e49f2af4fa9d16d2b8294326cdd6b0964f0dd1e28dfec677dc00d21b4f11c3598b5eff4bc0f60415691a0d2da04a2c18df2290e4046bc8e46cffa07de3fe9eb30d78959639d8debaa6902ff37b03e13db4dbc379d4e63e35c716b191d2255d945c6f75bc041fdf4bbb84579cd510b5277fcc8e40ed52267429b571089295f3369d232876de02cdc5b3b1933072c870f0ca76ba96aab6ae1564ef3bd4ddb2251126587027fbe0be457f0dd47f2f259db4ef6c9fab6898a7ee4727cce929e3525021fed41982447c3099cb418847b684a45f482f62edb2abb885b140ba83cd463b46cd3ab9761e436e5c838069ff409a1cba117c2292d3976100ebe62bc2bb13866694789c71e54280a8bfd66ecbe42fda06cc9969732bc4794b65cc3c33828cdc374af4535250112748692789deed3b80c6cc2e6c26ab9307fea0213972d5c7b441a8334e317048f6374d88746b7b96adcdd57ba23d8c7af27d1fe4cf17b51b401c59a141bc038459a70f2aefc4cbe0e6a07f599e565067b9cc4b29780b9e773e6fe7b14cd85cf52379c68ae3b451df988447d7c000645992edf9a12d79c85836737fcb515e2ed8c4cd41acac7e46438d0e419ce8a72e22a26249071791e14fa24da7cc68b4f4a132aecdb8e425dd823c45c3700aa5ceed18f527b72fee6237b76c304003e10df3253da513ea00aa2bdc59076b49126f760097149d6a7c975245e54443fc1e049ef8473429bf000354505a48421d28233b6dfbbe3ae969205d5be846d93d31c865bcda11cdfc33253f8677f4ceb5274d821a4973dd7701bd62f53dded6d1e3c5e51ea0d54827c7f050d6cd68000796e9409738d9ceb270461e04fa8ea716f901a3d9507e14a1faf9d88225f18bb8a88c19b43eb9ba204ee745a5694e1f4e6e6f4c9b5b40771aee46f636329a246cc3314fa0eaf14abd004094228bb3752dd42e70688958493045733428da72442aaa765da7bbdf978390dfaee15de375aaad1485fc570561b9d1b0373affe7048b393309c8e00fc61eb6377f912aa523ae5a1e351ab8c3bfaf331ca9af6c023eb2745072a2619610ba75f519e5067584a9efc2bf4198f736287177a63f8336c84e46a2a8ca474e196411749c6147c73b8bab19d95f217172b69c31c93a3bcfe298dad47552c4a6895ed4d8a83f285a2b947bdd4e96bfca59307bcd974,
0x69566ce0c9513cc56af9db37d9203aab9f944afc99f5fe4a2b4ad47e72314233cff33cabbbc77f3bfb14fdac6b4d482e657c4acdfd548fd14d092d44e6cd84f79f6da8e201f393699072008cf3fb5f4680a650c97d4b35c38eaff3ae3b090a63d965b2e4b0f83f01de27b303cefd12e9c4dc2a71338bfc77792f2dba6815b606c46cef8d1ad079c918d605d9b6dc485a4e3542a4fbc25c9bcf818d614a35ba03fadb7482d853e2621917e285429d662aa3d13618a9eb4daf8a7fc2f8689fcd0db3ccb071f71e8155a7e46846811cb648cf0d9c3a5e996f422f35d4e18369b6559df0cbe15d5e07f71a34aad2a2ace60c5e39308d438b2d2c1adecf919b1ad9a3159e02aad39e12ac5e57e04e841f4cb57b3a5d7fbfb5db614e44e2376608ad23330a9bfb699205c7d7813da994d1156873d92b19cdcaeba2288913f8a37a7f6a117b818ccfbd7a5452c03439174a640c87266d1daa27534b55291079fc290e5291b7763cf1580d3a1e97080b34792b458bd7cef5ed5999982691b1dee555df81e58696cd782213dd6a3fd61126400b76d1a90430a43265e8276eae19d724bbda4ef7a9ad5a3d0f515ebe0e8bd9a782bfe0561ff999e34949024953c798e8379fe40c29a77b9e341516783ee6def10d96dbd14ddbed8355e9ce09be3a49786df45e842495eafbd9cf940dbbb36976f91d0db3b5e1f033801d46b2da6766e230b3be8b76ad567d50dadb07aaa7ab17c03d14926c05007971146b76868c4b59cef70dca6322f3e44d86f8a188f1f9f847d009bf2425cc3b317d8d6d96038def2a33b7517ad5000a6775455cb2168df728ddfdbd43997c2ae522d1a8900780c108f01cc72e6599ab0704870f2953cdf4547af24ceb260fc51bfdbc7ca7814f89693ebd10f252c7658ba958cf38dc1df51a6a14093938a89a9f391bf36ff48fc0c7e408b704d22015441f454000ca137d3b6d1360dc9d39ccb9c183cbd6ac18acede290507c7e4bc44716c5a848e4250daba63b42859d58daa6ffaeac828c7926871c1d439bec459e79e3c902473b9a4c6cc14ecb0a3d8f6f71c7caaac4427df0b14187a80d42f47947255b5c3ddb7953169184364ba8b790bbe1192fe573fd1002f9dc986eec3edd931aa0dd9761e3aa90a7ca0fdc8e6a594d805725a98c7c1888fa918cd5c0df04f0a47171f3999720368fcbc87e29af2ab8bf7e6f62d5ae6dc80931880c47814ee8234ece8c9272fc3101a177114a01e3d932aa4a99f90d16826e251a0f3601b4aae0e2a52dfae1328fdd7fce7a639e79c4939edf4d63d31af40b2096c4aa683e96982ace9c1720ab0777333cf858d9fca0125e758f84dd69e0b9b9ea406a17731f32b956eb40ed76c61b48c84b9e6b6883ec08b9011d2da3dfc20c91f36b686f91e081de9bd11709ebf69b711dbbb90a4fa975e0bdf2e8a5e47a94c2271cc38a9c49fdc9faebfd6170273b4ed229debf4de4db46b45f4a6d7c3bab03fab0fcb51b8aea6ca775f4a1ca44c3dcb3256d04ebba42c461572db598ef18dd1563c89bd5a292b373192b35ad7e0d32e0464aeb0380ec4d1d721042aaa31d5925755a99f06c0ed31ce883bc6a58531e984aa400ac2ecc950a33e669f83fc342ba18c956b47dff77610bc121d20d35a4a849a0a70a3ab3de9ff3a7d1e696b84ab9f76e57de4d3761d94c20aa923bd00074464322d3f27019dcaa5e6e561090664d0d502265c88a8ae3e955f8473c2457af91058b70c4117ea41864676ddbcc850bdc81cd6712c09aa7aa6f2e3f1453152c34224d402a446820e079fb7d8ee76114cfaea6db8a16be59e4bf9890a016dbe585518eac76623425faddc8e9352b620b4db8f12ad4a12627fc8786a88313328bca11c93a18a6f8558fa37dff65d0f5f467bb2f4245563bc1d291a345029125c0d90d62a3988c0c39da9184974f36b2c6d8c340da84d0e7cf07ffe742ddb0bc7d12bac464462a0f7e6f74942b4b5741a429e1953a8be24463de59eaba24ae3ee26275eb408c7db501a2199a0da4218fa69164ef07edafc42a95f538091d011b03a29d61c834fb5ce745da3b1724ca81df562fd580ea2,
0x1e4ea0e71de8146d13a3588ddcf2b682a32c8df9e53be65c8286604845ffe387fa7f2ad51f481c85127515cd008e3bfab8141c271f645411912213c45f8eeec2eea8daaee506c37b083f0051b92b2b0f1638fc7f8908462e2139dcc727251247c64d66eb7f0bd993e9b78509e5c915af53cfbf321d2ad66040f04dc381b08048246b18bee25b9f91b8f56bf328ac6d4fcb603b2f829286e88bdbae79a21ef4cf6daa3e9357d8ddf650463107b584de304ac53c583f472106b15eeb89ad0a6fee1b1f8dbedc4cd0e71bf242d72036ababef29930aca219281714478f8e5c9b35395189d14c174c507d9bf1d943fc61183856d0223eb1a11e82aa38e4ece5814099f0382f1594253035c7e241d50a0aa99249e0303cd79eac5bca571c21884f159872bd937ffcfd9b10ddd0d3e7a1a1f5d0e0840ae4eba03feed7fd33103893f77a0b277edb43bd2bb0af3a3478ed8620e2f4213df9d639ab88460a2a66331fb134f2508f6b302cabc8ed7f0f77274c483848bd1ed3c539a321e52335b8a8c84d26371b83af08d45840159433badbb3ed70a4f411a42df3af954fdb4bd1e799b84ce62ff514a15b70e7e5d10a5cf9cb28bc7ea81d153f0709f101014b2c0f622ac4f1ecb84bb9d45aa5e085301cb8d5a7312f4adfa9bd9f567a583be40f0815d5e95e7d52ab3b73374559c2a42da9dd186ff5bcf4ac5b533b4a3ea2012977cb44727af04d1588aa3b1434593e8f31611655d9d429a232d4f46804b759c6960095f960f74877ef019f21baee297fd754a20c7c54e98d0aea3df2d20f6ad68940db77355f8a7f20c6e4cd395a20b766511ea51cecfe0d44ea0a9
]

set_option maxHeartbeats 8000000 in
theorem cert_ok : check 1 11 allPats cert [target] = true := by decide +kernel

theorem target_E_bits : ∀ a b : Fin 21, target.testBit (441 + (21 * a + b)) = true →
    (a ≠ b ∧ max a.val b.val < 10 ∧
      ((max a.val b.val = 8 ∧ min a.val b.val < 3) ∨
       (max a.val b.val = 9 ∧ (min a.val b.val < 1 ∨ (3 ≤ min a.val b.val ∧ min a.val b.val < 5))))) ∨
    (a.val, b.val) ∈ ([(1, 10), (10, 1), (2, 10), (10, 2), (5, 10), (10, 5), (6, 10), (10, 6), (7, 10), (10, 7), (9, 10), (10, 9), (0, 11), (11, 0), (5, 11), (11, 5), (1, 11), (11, 1)] : List (ℕ × ℕ)) := by decide +kernel

theorem target_N_bits : ∀ a b : Fin 21, target.testBit (21 * a + b) = true →
    (a ≠ b ∧ max a.val b.val < 10 ∧
      ¬ ((max a.val b.val = 8 ∧ min a.val b.val < 3) ∨
         (max a.val b.val = 9 ∧ (min a.val b.val < 1 ∨ (3 ≤ min a.val b.val ∧ min a.val b.val < 5))))) ∨
    (a.val, b.val) ∈ ([(2, 11), (11, 2)] : List (ℕ × ℕ)) ∨
    ∃ z : Fin 21, target.testBit (441 + (21 * a + z)) = true ∧ target.testBit (441 + (21 * b + z)) = true := by decide +kernel

theorem target_S_bits :
    target < 2 ^ (2 * 441 + 64) ∧ ∀ i : Fin 64, target.testBit (2 * 441 + i) = true → keyNo (key i) < 5822 := by
  decide +kernel

end M1Dag

open M1Dag SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro C hC hM hmax hK hforb0 I x y w w₂ hI hi ox oy oxy nxy hp hq hc hyw hAw hDw hw2_0 hw2_D hAw2_1
  by_contra hE
  obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hc
  have hv0 : v0 ∈ I ∧ C.Adj x v0 ∧ C.Adj y v0 := by
    have : v0 ∈ I.filter (C.Adj x) ∩ I.filter (C.Adj y) := hv0_eq ▸ Finset.mem_singleton_self v0
    simp only [Finset.mem_inter, Finset.mem_filter] at this; exact ⟨this.1.1, this.1.2, this.2.2⟩
  have hA_card : (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z).card = 2 := by
    have hsp : I.filter (C.Adj x) = (I.filter (C.Adj x) ∩ I.filter (C.Adj y)) ∪ (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]; tauto
    have hdj : Disjoint (I.filter (C.Adj x) ∩ I.filter (C.Adj y)) (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z) := by
      rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_inter, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
    have := congrArg Finset.card hsp; rw [Finset.card_union_of_disjoint hdj] at this; omega
  have hB_card : (I.filter fun z => C.Adj y z ∧ ¬ C.Adj x z).card = 2 := by
    have hsp : I.filter (C.Adj y) = (I.filter (C.Adj x) ∩ I.filter (C.Adj y)) ∪ (I.filter fun z => C.Adj y z ∧ ¬ C.Adj x z) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]; tauto
    have hdj : Disjoint (I.filter (C.Adj x) ∩ I.filter (C.Adj y)) (I.filter fun z => C.Adj y z ∧ ¬ C.Adj x z) := by
      rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_inter, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.1.2
    have := congrArg Finset.card hsp; rw [Finset.card_union_of_disjoint hdj] at this; omega
  have hD_card : (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z).card = 3 := by
    have hsp : I = (I.filter (C.Adj x) ∪ I.filter (C.Adj y)) ∪ (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z) := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdj : Disjoint (I.filter (C.Adj x) ∪ I.filter (C.Adj y)) (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z) := by
      rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; tauto
    have hcu := Finset.card_union_add_card_inter (I.filter (C.Adj x)) (I.filter (C.Adj y))
    have := congrArg Finset.card hsp; rw [Finset.card_union_of_disjoint hdj] at this; omega
  obtain ⟨v1, hv1_eq⟩ := Finset.card_eq_one.mp hAw2_1
  have hv1_f : v1 ∈ I ∧ C.Adj x v1 ∧ ¬ C.Adj y v1 ∧ C.Adj w₂ v1 := by
    have : v1 ∈ I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z := hv1_eq ▸ by simp
    simp only [Finset.mem_filter] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  have hv1 : v1 ∈ I ∧ C.Adj x v1 ∧ ¬ C.Adj y v1 := ⟨hv1_f.1, hv1_f.2.1, hv1_f.2.2.1⟩
  have hw2_v1 : C.Adj w₂ v1 := hv1_f.2.2.2
  have hA_nw2_card : (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ ¬ C.Adj w₂ z).card = 1 := by
    have hsp : (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z) =
        (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z) ∪ (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ ¬ C.Adj w₂ z) := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdj : Disjoint (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z) (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ ¬ C.Adj w₂ z) := by
      rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2.2.2 h1.2.2.2
    have := congrArg Finset.card hsp; rw [Finset.card_union_of_disjoint hdj] at this; omega
  obtain ⟨v2, hv2_eq⟩ := Finset.card_eq_one.mp hA_nw2_card
  have hv2_f : v2 ∈ I ∧ C.Adj x v2 ∧ ¬ C.Adj y v2 ∧ ¬ C.Adj w₂ v2 := by
    have : v2 ∈ I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ ¬ C.Adj w₂ z := hv2_eq ▸ by simp
    simp only [Finset.mem_filter] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  have hv2 : v2 ∈ I ∧ C.Adj x v2 ∧ ¬ C.Adj y v2 := ⟨hv2_f.1, hv2_f.2.1, hv2_f.2.2.1⟩
  have hw2_nv2 : ¬ C.Adj w₂ v2 := hv2_f.2.2.2
  have h12 : v1 ≠ v2 := fun h => hw2_nv2 (h ▸ hw2_v1)
  have hAw_eq : (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z) = (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z) := by
    have hsub : (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z) ⊆ (I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z) :=
      fun z hz => by simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1, hz.2.2.1⟩
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hw_v1 : C.Adj w v1 := by
    have : v1 ∈ I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z := hAw_eq.symm ▸ Finset.mem_filter.mpr ⟨hv1.1, hv1.2.1, hv1.2.2⟩
    simp only [Finset.mem_filter] at this; exact this.2.2.2
  have hw_v2 : C.Adj w v2 := by
    have : v2 ∈ I.filter fun z => C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z := hAw_eq.symm ▸ Finset.mem_filter.mpr ⟨hv2.1, hv2.2.1, hv2.2.2⟩
    simp only [Finset.mem_filter] at this; exact this.2.2.2
  obtain ⟨v3, v4, h34, hB_eq⟩ := Finset.card_eq_two.mp hB_card
  have hv3 : v3 ∈ I ∧ C.Adj y v3 ∧ ¬ C.Adj x v3 := by
    have : v3 ∈ I.filter fun z => C.Adj y z ∧ ¬ C.Adj x z := hB_eq ▸ by simp
    simp only [Finset.mem_filter] at this; exact ⟨this.1, this.2.1, this.2.2⟩
  have hv4 : v4 ∈ I ∧ C.Adj y v4 ∧ ¬ C.Adj x v4 := by
    have : v4 ∈ I.filter fun z => C.Adj y z ∧ ¬ C.Adj x z := hB_eq ▸ by simp
    simp only [Finset.mem_filter] at this; exact ⟨this.1, this.2.1, this.2.2⟩
  have hDw_eq : (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z) = (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z) := by
    have hsub : (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z) ⊆ (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z) :=
      fun z hz => by simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1, hz.2.2.1⟩
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨v5, hv5_m⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w₂ z).card)
  simp only [Finset.mem_filter] at hv5_m
  have hv5 : v5 ∈ I ∧ ¬ C.Adj x v5 ∧ ¬ C.Adj y v5 := ⟨hv5_m.1, hv5_m.2.1, hv5_m.2.2.1⟩
  have hw2_v5 : C.Adj w₂ v5 := hv5_m.2.2.2
  have hD_rem : ((I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z).erase v5).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv5.1, hv5.2.1, hv5.2.2⟩), hD_card]
  obtain ⟨v6, v7, h67, hD_rem_eq⟩ := Finset.card_eq_two.mp hD_rem
  have hv6_m : v6 ∈ (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z).erase v5 := hD_rem_eq ▸ by simp
  have hv7_m : v7 ∈ (I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z).erase v5 := hD_rem_eq ▸ by simp
  have h56 : v5 ≠ v6 := (Finset.mem_erase.mp hv6_m).1.symm
  have h57 : v5 ≠ v7 := (Finset.mem_erase.mp hv7_m).1.symm
  have hv6 : v6 ∈ I ∧ ¬ C.Adj x v6 ∧ ¬ C.Adj y v6 := by
    have := (Finset.mem_erase.mp hv6_m).2; simp only [Finset.mem_filter] at this; exact ⟨this.1, this.2.1, this.2.2⟩
  have hv7 : v7 ∈ I ∧ ¬ C.Adj x v7 ∧ ¬ C.Adj y v7 := by
    have := (Finset.mem_erase.mp hv7_m).2; simp only [Finset.mem_filter] at this; exact ⟨this.1, this.2.1, this.2.2⟩
  have hw_v5 : C.Adj w v5 := by
    have : v5 ∈ I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z := hDw_eq.symm ▸ Finset.mem_filter.mpr ⟨hv5.1, hv5.2.1, hv5.2.2⟩
    simp only [Finset.mem_filter] at this; exact this.2.2.2
  have hw_v6 : C.Adj w v6 := by
    have : v6 ∈ I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z := hDw_eq.symm ▸ Finset.mem_filter.mpr ⟨hv6.1, hv6.2.1, hv6.2.2⟩
    simp only [Finset.mem_filter] at this; exact this.2.2.2
  have hw_v7 : C.Adj w v7 := by
    have : v7 ∈ I.filter fun z => ¬ C.Adj x z ∧ ¬ C.Adj y z ∧ C.Adj w z := hDw_eq.symm ▸ Finset.mem_filter.mpr ⟨hv7.1, hv7.2.1, hv7.2.2⟩
    simp only [Finset.mem_filter] at this; exact this.2.2.2
  have hw2_v0 : C.Adj w₂ v0 := hw2_0 v0 hv0.1 hv0.2.1 hv0.2.2
  have hw2_in_I_nbr : v0 ∈ I ∧ C.Adj v0 w₂ := ⟨hv0.1, hw2_v0.symm⟩
  have hw2x : w₂ ≠ x := fun h => hv5.2.1 (h ▸ hw2_v5)
  have hw2y : w₂ ≠ y := fun h => hv5.2.2 (h ▸ hw2_v5)
  have hww2 : w ≠ w₂ := fun h => tri_not_adj hC hv0.2.2 hyw (h ▸ hw2_v0.symm)
  have hw_out : w ∉ I := fun h => hi (Finset.mem_coe.mpr hv1.1) (Finset.mem_coe.mpr h) hw_v1.symm.ne hw_v1.symm
  have hwx : w ≠ x := fun h => nxy (h ▸ hyw.symm)
  have hwy : w ≠ y := hyw.symm.ne
  have hw2_out : w₂ ∉ I := fun h => hi (Finset.mem_coe.mpr hw2_in_I_nbr.1) (Finset.mem_coe.mpr h) hw2_in_I_nbr.2.ne hw2_in_I_nbr.2
  set L₀ : List (Fin 21) := [v0, v1, v2, v3, v4, v5, v6, v7, x, y, w, w₂]
  have hnod : L₀.Nodup := by
    have hdisj_I : ∀ u ∈ I, ∀ v ∈ [x, y, w, w₂], u ≠ v := by
      intro u hu v hv h; subst h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ox hu
      · exact oy hu
      · exact hw_out hu
      · exact hw2_out hu
    have h01 : v0 ≠ v1 := fun h => hv1.2.2 (h ▸ hv0.2.2)
    have h02 : v0 ≠ v2 := fun h => hv2.2.2 (h ▸ hv0.2.2)
    have h03 : v0 ≠ v3 := fun h => hv3.2.2 (h ▸ hv0.2.1)
    have h04 : v0 ≠ v4 := fun h => hv4.2.2 (h ▸ hv0.2.1)
    have h05 : v0 ≠ v5 := fun h => hv5.2.1 (h ▸ hv0.2.1)
    have h06 : v0 ≠ v6 := fun h => hv6.2.1 (h ▸ hv0.2.1)
    have h07 : v0 ≠ v7 := fun h => hv7.2.1 (h ▸ hv0.2.1)
    have h13 : v1 ≠ v3 := fun h => hv3.2.2 (h ▸ hv1.2.1)
    have h14 : v1 ≠ v4 := fun h => hv4.2.2 (h ▸ hv1.2.1)
    have h15 : v1 ≠ v5 := fun h => hv5.2.1 (h ▸ hv1.2.1)
    have h16 : v1 ≠ v6 := fun h => hv6.2.1 (h ▸ hv1.2.1)
    have h17 : v1 ≠ v7 := fun h => hv7.2.1 (h ▸ hv1.2.1)
    have h23 : v2 ≠ v3 := fun h => hv3.2.2 (h ▸ hv2.2.1)
    have h24 : v2 ≠ v4 := fun h => hv4.2.2 (h ▸ hv2.2.1)
    have h25 : v2 ≠ v5 := fun h => hv5.2.1 (h ▸ hv2.2.1)
    have h26 : v2 ≠ v6 := fun h => hv6.2.1 (h ▸ hv2.2.1)
    have h27 : v2 ≠ v7 := fun h => hv7.2.1 (h ▸ hv2.2.1)
    have h35 : v3 ≠ v5 := fun h => hv5.2.2 (h ▸ hv3.2.1)
    have h36 : v3 ≠ v6 := fun h => hv6.2.2 (h ▸ hv3.2.1)
    have h37 : v3 ≠ v7 := fun h => hv7.2.2 (h ▸ hv3.2.1)
    have h45 : v4 ≠ v5 := fun h => hv5.2.2 (h ▸ hv4.2.1)
    have h46 : v4 ≠ v6 := fun h => hv6.2.2 (h ▸ hv4.2.1)
    have h47 : v4 ≠ v7 := fun h => hv7.2.2 (h ▸ hv4.2.1)
    simp only [L₀, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨h01, h02, h03, h04, h05, h06, h07, hdisj_I v0 hv0.1 x (by simp), hdisj_I v0 hv0.1 y (by simp), hdisj_I v0 hv0.1 w (by simp), hdisj_I v0 hv0.1 w₂ (by simp)⟩,
      ⟨h12, h13, h14, h15, h16, h17, hdisj_I v1 hv1.1 x (by simp), hdisj_I v1 hv1.1 y (by simp), hdisj_I v1 hv1.1 w (by simp), hdisj_I v1 hv1.1 w₂ (by simp)⟩,
      ⟨h23, h24, h25, h26, h27, hdisj_I v2 hv2.1 x (by simp), hdisj_I v2 hv2.1 y (by simp), hdisj_I v2 hv2.1 w (by simp), hdisj_I v2 hv2.1 w₂ (by simp)⟩,
      ⟨h34, h35, h36, h37, hdisj_I v3 hv3.1 x (by simp), hdisj_I v3 hv3.1 y (by simp), hdisj_I v3 hv3.1 w (by simp), hdisj_I v3 hv3.1 w₂ (by simp)⟩,
      ⟨h45, h46, h47, hdisj_I v4 hv4.1 x (by simp), hdisj_I v4 hv4.1 y (by simp), hdisj_I v4 hv4.1 w (by simp), hdisj_I v4 hv4.1 w₂ (by simp)⟩,
      ⟨h56, h57, hdisj_I v5 hv5.1 x (by simp), hdisj_I v5 hv5.1 y (by simp), hdisj_I v5 hv5.1 w (by simp), hdisj_I v5 hv5.1 w₂ (by simp)⟩,
      ⟨h67, hdisj_I v6 hv6.1 x (by simp), hdisj_I v6 hv6.1 y (by simp), hdisj_I v6 hv6.1 w (by simp), hdisj_I v6 hv6.1 w₂ (by simp)⟩,
      ⟨hdisj_I v7 hv7.1 x (by simp), hdisj_I v7 hv7.1 y (by simp), hdisj_I v7 hv7.1 w (by simp), hdisj_I v7 hv7.1 w₂ (by simp)⟩,
      ⟨oxy, hwx.symm, hw2x.symm⟩,
      ⟨hwy.symm, hw2y.symm⟩, hww2⟩
  obtain ⟨f, hf⟩ := emb_of_nodup_list L₀ hnod
  have hf0 : f 0 = v0 := hf 0 (by simp [L₀])
  have hf1 : f 1 = v1 := hf 1 (by simp [L₀])
  have hf2 : f 2 = v2 := hf 2 (by simp [L₀])
  have hf3 : f 3 = v3 := hf 3 (by simp [L₀])
  have hf4 : f 4 = v4 := hf 4 (by simp [L₀])
  have hf5 : f 5 = v5 := hf 5 (by simp [L₀])
  have hf6 : f 6 = v6 := hf 6 (by simp [L₀])
  have hf7 : f 7 = v7 := hf 7 (by simp [L₀])
  have hf8 : f 8 = x := hf 8 (by simp [L₀])
  have hf9 : f 9 = y := hf 9 (by simp [L₀])
  have hf10 : f 10 = w := hf 10 (by simp [L₀])
  have hf11 : f 11 = w₂ := hf 11 (by simp [L₀])
  have h09 := adj09_of_list hi hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9
    ⟨hv0.1, hv1.1, hv2.1, hv3.1, hv4.1, hv5.1, hv6.1, hv7.1⟩
    ⟨hv0.2.1, hv1.2.1, hv2.2.1, hv3.2.2, hv4.2.2, hv5.2.1, hv6.2.1, hv7.2.1⟩
    ⟨hv0.2.2, hv1.2.2, hv2.2.2, hv3.2.1, hv4.2.1, hv5.2.2, hv6.2.2, hv7.2.2⟩ nxy
  have hS : ∀ J ∈ allPats, Imp C (fun i => keyNo (key i) < 5822) J := by
    have hbp := base_pats_imp hE hmax hK
    intro J hJ; simp only [allPats, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hJ
    rcases hJ with hJ | rfl | rfl | rfl | rfl
    · exact hbp J hJ
    · exact imp_axT1 (fun J u v w' a b c d e f g h i j h1 => by have := (hforb0 J u v w' a b c d e f g h i j (by omega)).1; omega)
    · exact imp_axT2 (fun J u v w' a b c d e f g h i j h1 => by have := hforb0 J u v w' a b c d e f g h i j h1; exact ⟨this.1, by omega⟩)
    · exact imp_axT3 (fun J u v w' a b c d e f g h i j h1 => by have := hforb0 J u v w' a b c d e f g h i j h1; exact ⟨this.1, this.2.1⟩)
    · exact imp_axT4a0 hforb0
  have hImpTgt := check_sound hC hM hS cert_ok target (List.mem_singleton.mpr rfl)
  have hE_all : ∀ a b : Fin 21, target.testBit (441 + (21 * a + b)) = true → C.Adj (f a) (f b) := by
    intro a b ht
    rcases target_E_bits a b ht with ⟨hab, hlt, hcond⟩ | hmem
    · exact (h09 a b hab hlt).mpr hcond
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha' : a = 1 := Fin.ext ha; have hb' : b = 10 := Fin.ext hb; subst ha'; subst hb'; rw [hf1, hf10]; exact hw_v1.symm
      · have ha' : a = 10 := Fin.ext ha; have hb' : b = 1 := Fin.ext hb; subst ha'; subst hb'; rw [hf10, hf1]; exact (hw_v1.symm).symm
      · have ha' : a = 2 := Fin.ext ha; have hb' : b = 10 := Fin.ext hb; subst ha'; subst hb'; rw [hf2, hf10]; exact hw_v2.symm
      · have ha' : a = 10 := Fin.ext ha; have hb' : b = 2 := Fin.ext hb; subst ha'; subst hb'; rw [hf10, hf2]; exact (hw_v2.symm).symm
      · have ha' : a = 5 := Fin.ext ha; have hb' : b = 10 := Fin.ext hb; subst ha'; subst hb'; rw [hf5, hf10]; exact hw_v5.symm
      · have ha' : a = 10 := Fin.ext ha; have hb' : b = 5 := Fin.ext hb; subst ha'; subst hb'; rw [hf10, hf5]; exact (hw_v5.symm).symm
      · have ha' : a = 6 := Fin.ext ha; have hb' : b = 10 := Fin.ext hb; subst ha'; subst hb'; rw [hf6, hf10]; exact hw_v6.symm
      · have ha' : a = 10 := Fin.ext ha; have hb' : b = 6 := Fin.ext hb; subst ha'; subst hb'; rw [hf10, hf6]; exact (hw_v6.symm).symm
      · have ha' : a = 7 := Fin.ext ha; have hb' : b = 10 := Fin.ext hb; subst ha'; subst hb'; rw [hf7, hf10]; exact hw_v7.symm
      · have ha' : a = 10 := Fin.ext ha; have hb' : b = 7 := Fin.ext hb; subst ha'; subst hb'; rw [hf10, hf7]; exact (hw_v7.symm).symm
      · have ha' : a = 9 := Fin.ext ha; have hb' : b = 10 := Fin.ext hb; subst ha'; subst hb'; rw [hf9, hf10]; exact hyw
      · have ha' : a = 10 := Fin.ext ha; have hb' : b = 9 := Fin.ext hb; subst ha'; subst hb'; rw [hf10, hf9]; exact (hyw).symm
      · have ha' : a = 0 := Fin.ext ha; have hb' : b = 11 := Fin.ext hb; subst ha'; subst hb'; rw [hf0, hf11]; exact hw2_v0.symm
      · have ha' : a = 11 := Fin.ext ha; have hb' : b = 0 := Fin.ext hb; subst ha'; subst hb'; rw [hf11, hf0]; exact (hw2_v0.symm).symm
      · have ha' : a = 5 := Fin.ext ha; have hb' : b = 11 := Fin.ext hb; subst ha'; subst hb'; rw [hf5, hf11]; exact hw2_v5.symm
      · have ha' : a = 11 := Fin.ext ha; have hb' : b = 5 := Fin.ext hb; subst ha'; subst hb'; rw [hf11, hf5]; exact (hw2_v5.symm).symm
      · have ha' : a = 1 := Fin.ext ha; have hb' : b = 11 := Fin.ext hb; subst ha'; subst hb'; rw [hf1, hf11]; exact hw2_v1.symm
      · have ha' : a = 11 := Fin.ext ha; have hb' : b = 1 := Fin.ext hb; subst ha'; subst hb'; rw [hf11, hf1]; exact (hw2_v1.symm).symm
  have hN_all : ∀ a b : Fin 21, target.testBit (21 * a + b) = true → ¬ C.Adj (f a) (f b) := by
    intro a b ht
    rcases target_N_bits a b ht with ⟨hab, hlt, hcond⟩ | hmem | ⟨z, hz1, hz2⟩
    · exact fun h => hcond ((h09 a b hab hlt).mp h)
    ·
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha' : a = 2 := Fin.ext ha; have hb' : b = 11 := Fin.ext hb; subst ha'; subst hb'; rw [hf2, hf11]; exact fun h => hw2_nv2 h.symm
      · have ha' : a = 11 := Fin.ext ha; have hb' : b = 2 := Fin.ext hb; subst ha'; subst hb'; rw [hf11, hf2]; exact fun h => (fun h => hw2_nv2 h.symm) h.symm
    · exact tri_not_adj hC (hE_all a z hz1).symm (hE_all b z hz2).symm
  refine hImpTgt ⟨f, hN_all, hE_all, fun _ h => absurd h (Nat.not_lt_zero _), fun i hi => ?_⟩
  by_cases hk : i < 64
  · exact target_S_bits.2 ⟨i, hk⟩ hi
  · rw [Nat.testBit_lt_two_pow (target_S_bits.1.trans_le (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))] at hi
    cases hi

