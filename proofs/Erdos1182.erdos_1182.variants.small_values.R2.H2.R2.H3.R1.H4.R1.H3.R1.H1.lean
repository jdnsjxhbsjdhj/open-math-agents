/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H3_R1
import Mathlib

/-!
Let `v` be a vertex of minimum degree and suppose that the template does not occur. The graph on the
non-neighbours of `v` has no independent set of 7 vertices and no copy of the template without vertex 10. It lies
in a maximal triangle-free graph with the same properties. `L1`, `L2`, ... list these graphs on 1, 2, ... vertices:
each arises from a smaller one by adding a vertex of minimum degree (`cov_step`). A search through the possible
neighbourhoods of the neighbours of `v` excludes each listed graph (`segR_sound`).

A graph on `m` vertices is stored as a number whose bit `m * i + j` tells whether `i` and `j` are adjacent. The
other large numbers are certificates: copies of the template (or 8 pairwise non-adjacent vertices) that rule out
choices in the search, and isomorphisms to listed graphs. They are checked by the kernel.
-/

open SimpleGraph
open scoped Classical

namespace OpenTarget

noncomputable def tb (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

noncomputable def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

noncomputable def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun x _ ih i => Nat.rec x (fun j _ => ih j) i) l

def E64 : ℕ := 18446744073709551616

noncomputable def nfN {α : Type} (l : List ℕ) : (List ℕ → α) → α :=
  List.rec (fun k => k []) (fun x _ ih k => force x fun y => ih fun t => k (y :: t)) l

noncomputable def allN (l : List ℕ) (p : ℕ → Bool) : Bool :=
  List.rec true (fun x _ ih => Bool.rec false ih (p x)) l

noncomputable def allB (p : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun i ih => Bool.rec false ih (p i)) n

noncomputable def cnt (p : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => Bool.rec ih (Nat.succ ih) (p i)) n

noncomputable def prod (t k y m : ℕ) : ℕ :=
  force (Nat.mod t E64) fun t =>
  Nat.rec (Nat.lor E64 t) (fun i ih => force ih fun P => Bool.rec
    (Nat.lor P (Nat.shiftLeft (Nat.xor P t) (Nat.pow 2 i)))
    (Bool.rec P (Nat.lor (Nat.shiftLeft (Nat.xor P t) (Nat.pow 2 i)) t) (tb y i)) (tb k i)) m

noncomputable def digits (B r : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih e => Nat.mod e B :: force (Nat.div e B) ih) r

noncomputable def patOf (R i n : ℕ) : ℕ :=
  Nat.rec 0 (fun j ih => Bool.rec (Bool.rec (Nat.lor ih (Nat.pow 2 (Nat.mul 21 j))) ih (Nat.beq j i)) ih
    (tb R j)) n

noncomputable def pats (R : List ℕ) (n : ℕ) : List ℕ :=
  List.rec (fun _ => []) (fun r _ ih i => patOf r i n :: ih (Nat.succ i)) R 0

noncomputable def spread (P : List ℕ) : List ℕ → ℕ :=
  List.rec (fun _ => 0) (fun x _ ih ps => List.rec 0 (fun p ps' _ =>
    Nat.lor (Nat.shiftLeft x p) (ih ps')) ps) P

noncomputable def blk (A j : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul 21 j)) 2097151

noncomputable def distinct (l : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun p _ ih u =>
    Bool.rec (force (Nat.lor u (Nat.pow 2 p)) ih) false (tb u p)) l

noncomputable def lg (j : ℕ) (x : ℕ) : ℕ → ℕ :=
  Nat.rec (fun a => a) (fun j ih a => force (Nat.add a (Nat.pow 2 j)) fun p =>
    Bool.rec (ih a) (ih p) (Nat.ble (Nat.pow 2 p) x)) j

noncomputable def pairs (p : ℕ) (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => [2097151]) (fun _ ih W => Bool.rec
    (force (lg 5 W 0) fun b => Nat.lor (Nat.pow 2 p) (Nat.pow 2 b) :: ih (Nat.xor W (Nat.pow 2 b)))
    [] (Nat.beq W 0)) fuel

noncomputable def viol (g : List ℕ) (m A : ℕ) (ps : List ℕ) : ℕ → List ℕ :=
  List.rec (fun _ => []) (fun p _ ih j => Bool.rec (force (Nat.succ j) ih)
    (pairs p 21 (Nat.land (Nat.land (blk A j) (nth g p)) (Nat.sub (Nat.pow 2 p) 1)) ++
      force (Nat.succ j) ih) (Nat.ble (Nat.succ p) m)) ps

noncomputable def ysum (B s : ℕ) (vs : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun w _ ih a => force (Nat.div a B) fun a' =>
    Bool.rec (ih a') (Nat.lor w (ih a')) (Nat.beq (Nat.mod a B) s)) vs

noncomputable def dgOK (q : ℕ) (vs : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun _ _ ih a =>
    Bool.rec false (force (Nat.div a q) ih) (Nat.ble (Nat.succ (Nat.mod a q)) q)) vs

noncomputable def xs (A p : ℕ) (ps : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun x _ ih j => Bool.rec (force (Nat.succ j) ih) (blk A j) (Nat.beq x p)) ps

abbrev Slot := ℕ × ℕ × ℕ

noncomputable def slots {α : Type} (b m A a : ℕ) (ps vs : List ℕ) (bad : α) (q : ℕ) :
    List Slot → (List Slot → α) → α :=
  Nat.rec (fun acc K => K acc) (fun s ih acc K =>
    force (xs A (Nat.add (Nat.succ m) s) ps 0) fun Q =>
    force (Nat.land Q (Nat.sub (Nat.pow 2 m) 1)) fun X =>
    force (ysum b s vs a) fun Y =>
    Bool.rec (Bool.rec bad
      (force (Nat.lor X Y) fun k => force (prod (Nat.add k (Nat.mul 1048576 Y)) k Y m) fun B => ih ((k, Y, B) :: acc) K)
      (Nat.beq (Nat.land X Y) 0)) bad (tb Q m)) q

noncomputable def entry {α : Type} (P : List ℕ) (r : ℕ) (vf : Bool) (g : List ℕ) (m q e : ℕ)
    (bad : α) (K : List Slot → α) : α :=
  Bool.rec bad (nfN (digits (Nat.add (Nat.succ m) q) r e) fun ps =>
  Bool.rec bad (Bool.rec bad (force (spread P ps) fun A =>
    nfN (viol g m A ps 0) fun vs => force (Nat.div e (Nat.pow (Nat.add (Nat.succ m) q) r)) fun a =>
    Bool.rec bad (slots q m A a ps vs bad q [] K) (dgOK q vs a))
    (distinct ps 0))
    (allN ps fun p => Bool.rec false (Bool.rec vf true (Bool.rec true false (Nat.beq p m)))
      (Nat.ble (Nat.succ p) (Nat.add (Nat.succ m) q)))) (Nat.ble (Nat.add (Nat.succ m) q) 21)

abbrev EN := ℕ × ℕ

noncomputable def facts {α : Type} (P : List ℕ) (r : ℕ) (vf : Bool) (g : List ℕ) (m : ℕ) (es : List EN) :
    ℕ → List (List Slot) → (ℕ → List (List Slot) → α) → α :=
  List.rec (fun k ts K => K k ts) (fun x _ ih k ts K =>
    entry P r vf g m x.1 x.2 (ih k ts K) fun t => List.rec (ih k ts K) (fun s t' _ =>
      List.rec (force (Nat.xor (Nat.lor k s.2.2) (Nat.mod x.2 E64)) fun k' => ih k' ts K)
        (fun _ _ _ => ih k (t :: ts) K) t') t) es

abbrev Tw := ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def twOf {α : Type} (g : List ℕ) (m b : ℕ) (a : ℕ) : List Tw → (List Tw → α) → α :=
  Nat.rec (fun acc K => K acc) (fun a ih acc K => Bool.rec (ih acc K)
    (force (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) fun ab =>
     force (prod 0 ab (Nat.pow 2 a) m) fun P => force (prod 0 ab (Nat.pow 2 b) m) fun Q =>
     force (Nat.sub (Nat.pow 2 b) (Nat.pow 2 a)) fun d => force a fun a' => force b fun b' =>
      ih ((a', b', P, Q, d) :: acc) K)
    (Nat.beq (nth g a) (nth g b))) a

noncomputable def twins {α : Type} (g : List ℕ) (m n : ℕ) : List Tw → (List Tw → α) → α :=
  Nat.rec (fun acc K => K acc) (fun b ih acc K => twOf g m b b acc fun acc' => ih acc' K) n

noncomputable def swp (t : Tw) (K : ℕ) : ℕ :=
  Nat.lor K (Nat.lor (Nat.shiftLeft (Nat.land K t.2.2.1) t.2.2.2.2)
    (Nat.shiftRight (Nat.land K t.2.2.2.1) t.2.2.2.2))

noncomputable def clos (tw : List Tw) : ℕ → ℕ :=
  List.rec (fun K => K) (fun t _ ih K => force (swp t K) ih) tw

noncomputable def twF {α : Type} (S : ℕ) (tw : List Tw) : List Tw → (List Tw → α) → α :=
  List.rec (fun acc K => K acc) (fun t _ ih acc K => Bool.rec (ih acc K) (ih (t :: acc) K)
    (Nat.beq (Nat.land (Nat.shiftRight S t.1) 1) (Nat.land (Nat.shiftRight S t.2.1) 1))) tw

noncomputable def minus (c K : ℕ) : ℕ := Nat.xor c (Nat.land c K)

abbrev WS := ℕ × ℕ

def zof (S : ℕ) : ℕ := Nat.lor S (Nat.shiftLeft (Nat.xor S 1048575) 20)

noncomputable def toW {α : Type} (t : List Slot) : (List WS → α) → α :=
  List.rec (fun K => K []) (fun s _ ih K =>
    force (Nat.mod (Nat.lor (Nat.xor s.1 (Nat.land s.1 s.2.1)) (Nat.shiftLeft s.2.1 20))
      E64) fun w =>
    force s.2.2 fun B => ih fun l => K ((w, B) :: l)) t

noncomputable def toWs {α : Type} (ts : List (List Slot)) :
    List (List WS) → (List (List WS) → α) → α :=
  List.rec (fun acc K => K acc) (fun t _ ih acc K => toW t fun l => ih (l :: acc) K) ts

noncomputable def rapp {α : Type} (pre : List WS) : List WS → (List WS → α) → α :=
  List.rec (fun r K => K r) (fun s _ ih r K => ih (s :: r) K) pre

abbrev Stp (α : Type) := ℕ → List (List WS) → (ℕ → List (List WS) → α) → α

noncomputable def hitW {α : Type} (s : WS) (r : List WS) (ih : List WS → Stp α) (pre : List WS) : Stp α :=
  fun k acc K => rapp pre r fun l => List.rec (ih (s :: pre) k acc K) (fun x l' _ =>
    List.rec (force (Nat.xor (Nat.lor k x.2) x.1) fun k' => ih (s :: pre) k' acc K)
      (fun _ _ _ => ih (s :: pre) k (l :: acc) K) l') l

noncomputable def resW {α : Type} (Z : ℕ) (t : List WS) : List WS → Stp α :=
  List.rec (fun _ k acc K => K k acc) (fun s r ih =>
    Nat.rec (hitW s r ih) (fun _ _ pre => ih (s :: pre)) (Nat.land Z s.1)) t

noncomputable def stepW {α : Type} (Z : ℕ) (ts : List (List WS)) : Stp α :=
  List.rec (fun k acc K => K k acc) (fun t _ ih k acc K =>
    resW Z t [] k acc fun k acc => ih k acc K) ts

def ones8 : ℕ := 0x000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001

noncomputable def bundle {α : Type} (ts : List (List WS)) : ℕ → ℕ → List (List WS) →
    List (ℕ × List (List WS)) → (List (ℕ × List (List WS)) → α) → α :=
  List.rec (fun W _ cur acc K => K ((W, cur) :: acc)) (fun t _ ih W n cur acc K =>
    (List.rec (fun W' n' => Bool.rec (ih W' n' (t :: cur) acc K)
        ((List.rec (fun V v => ih V v [t] ((W, cur) :: acc) K) (fun s _ ih2 V v =>
          force (Nat.land (Nat.add (Nat.shiftLeft V 48) s.1) (Nat.sub (Nat.pow 2 384) 1)) fun V' =>
          force (Nat.succ v) (ih2 V')) t : ℕ → ℕ → α) (Nat.mul ones8 1048577) 0) (Nat.ble 9 n'))
      (fun s _ ih2 W' n' =>
        force (Nat.land (Nat.add (Nat.shiftLeft W' 48) s.1) (Nat.sub (Nat.pow 2 384) 1)) fun V' =>
        force (Nat.succ n') (ih2 V')) t : ℕ → ℕ → α) W n) ts

noncomputable def stepB' {α : Type} (Z Zr H : ℕ) (bs : List (ℕ × List (List WS))) : Stp α :=
  List.rec (fun k acc K => K k acc) (fun b _ ih =>
    Nat.rec ih (fun _ _ k acc K => stepW Z b.2 k acc fun k acc => ih k acc K)
      (Nat.land (Nat.sub H (Nat.land Zr b.1)) H)) bs

noncomputable def stepB {α : Type} (Z : ℕ) (bs : List (ℕ × List (List WS))) : Stp α :=
  force (Nat.mul Z ones8) fun Zr => force (Nat.shiftLeft ones8 47) fun H => stepB' Z Zr H bs

inductive Memo where
  | nil : Memo
  | leaf (a b k : ℕ) (r : List (List WS)) : Memo
  | node (l r : Memo) : Memo

noncomputable def look {α : Type} (a b : ℕ) (T : Memo) : ℕ → (ℕ → List (List WS) → α) → α → α :=
  Memo.rec (fun _ _ no => no) (fun a' b' k r _ K no => Bool.rec no (Bool.rec no (K k r) (Nat.beq b' b))
      (Nat.beq a' a))
    (fun _ _ ihl ihr x K no => force (Nat.div x 2) fun x' =>
      Bool.rec (ihl x' K no) (ihr x' K no) (tb x 0)) T

noncomputable def ins {α : Type} (a b k : ℕ) (r : List (List WS)) (d : ℕ) : ℕ → Memo → (Memo → α) → α :=
  Nat.rec (fun _ _ K => K (.leaf a b k r)) (fun _ ih x T K => force (Nat.div x 2) fun x' =>
    Memo.rec (Bool.rec (ih x' .nil fun a => K (.node a .nil)) (ih x' .nil fun a => K (.node .nil a)) (tb x 0))
      (fun _ _ _ _ => K T)
      (fun l r _ _ => Bool.rec (ih x' l fun a => K (.node a r)) (ih x' r fun a => K (.node l a)) (tb x 0)) T) d

noncomputable def fetch {α : Type} (n a b x : ℕ) (st : Stp α) (T : Memo)
    (K : ℕ → List (List WS) → Memo → α) : α :=
  look a b T x (fun k r => K k r T) (st 0 [] fun k r => ins a b k r n x T fun T' => K k r T')

noncomputable def sub {α : Type} (L : List ℕ) : List (List WS) → ℕ → (ℕ → α) → α :=
  List.rec (fun _ k K => K k) (fun o _ ih r k K => List.rec (K k) (fun _ _ _ =>
    ih r k fun k => force (zof o) fun Z => stepW Z r k [] fun k' r' => ih r' k' K) r) L

noncomputable def olds {α : Type} (S : ℕ) (r : List (List WS)) (C : List ℕ) :
    ℕ → Memo → (ℕ → Memo → α) → α :=
  List.rec (fun k T K => K k T) (fun o L ih k T K => force (zof o) fun Z =>
    fetch 28 o S (Nat.add S (Nat.mul 16384 o)) (stepW Z r) T fun k2 r2 T' =>
      force (Nat.xor (Nat.lor k k2) (Nat.mod (Nat.add S (Nat.mul 16384 o)) E64)) fun k' => sub L r2 k' fun k'' => ih k'' T' K) C

noncomputable def around {α : Type} (x : ℕ) (C : List ℕ) : ℕ → ℕ → (ℕ → ℕ → α) → α :=
  List.rec (fun a b K => K a b) (fun S _ ih a b K => Bool.rec (ih a b K)
    (force (Nat.lor a S) fun a' => force (Nat.succ b) fun b' => ih a' b' K) (tb S x)) C

noncomputable def aU (x : ℕ) (C : List ℕ) : ℕ → ℕ :=
  List.rec (fun a => a) (fun S _ ih a => Bool.rec (ih a) (ih (Nat.lor a S)) (tb S x)) C

noncomputable def cP (x : ℕ) (C : List ℕ) : ℕ :=
  List.rec 0 (fun S _ n => Bool.rec n (Nat.succ n) (tb S x)) C

noncomputable def dB (g : List ℕ) (m x : ℕ) (C : List ℕ) : ℕ :=
  Nat.add (cnt (tb (minus (nth g x) (aU x C 0))) m) (cP x C)

noncomputable def degB {α : Type} (g : List ℕ) (m x : ℕ) (C : List ℕ) (K : ℕ → α) : α :=
  around x C 0 0 fun a b => force (minus (nth g x) a) fun r => force (Nat.add (cnt (tb r) m) b) K

abbrev Cont := ℕ → Memo → Memo → Bool

noncomputable def orb (tw : List Tw) (S : ℕ) : ℕ :=
  clos tw (Nat.lor (Nat.pow 2 (Nat.add S 64)) (Nat.mod S E64))

noncomputable def top (td : ℕ) : ℕ := Nat.sub (lg 18 td 0) 64

noncomputable def loop (tw : List Tw) (rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool) (K : Cont)
    (fuel : ℕ) : ℕ → ℕ → ℕ → Memo → Memo → Bool :=
  Nat.rec (fun _ _ _ _ _ => false) (fun _ ih td c D T T2 => Bool.rec
    (force (top td) fun S => rc S c D T T2 fun D' T' T2' =>
      Bool.rec false (force (orb tw S) fun O => force (minus td O) fun td' =>
        force (minus c O) fun c' => ih td' c' D' T' T2') (Nat.beq (clos tw c) c))
    (K D T T2) (Nat.ble td 18446744073709551615)) fuel

noncomputable def skip {α : Type} (tw : List Tw) (l : List ℕ) : ℕ → ℕ → (ℕ → ℕ → α) → α :=
  List.rec (fun td c K => K td c) (fun S _ ih td c K => force (orb tw S) fun O =>
    force (minus td O) fun td' => force (minus c O) fun c' => ih td' c' K) l

noncomputable def pick (tw : List Tw) (rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool) (l : List ℕ)
    (K : ℕ → ℕ → Cont) : ℕ → ℕ → Cont :=
  List.rec K (fun S _ ih td c D T T2 => rc S c D T T2 fun D' T' T2' => force (orb tw S) fun O =>
    force (minus td O) fun td' => force (minus c O) fun c' => ih td' c' D' T' T2') l

abbrev Nd := List ℕ → List Tw → ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool

noncomputable def child (m : ℕ) (fs : List (ℕ × List (List WS))) (nd : Nd) (C : List ℕ) (tw : List Tw) :
    ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool :=
  fun S c D T T2 K => force (zof S) fun Z => fetch m S 0 S (stepB Z fs) T fun k0 r T' =>
    olds S r C k0 T2 fun kl' T2' => twF S tw [] fun tw' => nd (S :: C) tw' kl' c D T' T2' K

noncomputable def node (g : List ℕ) (m d : ℕ) (vs : List ℕ) (fs : List (ℕ × List (List WS))) (k : ℕ) : Nd :=
  Nat.rec (fun _ _ _ _ _ _ _ _ => false) (fun k ih C tw kl c D T T2 K =>
    Bool.rec (force (Nat.mod D (Nat.succ m)) fun x => force (Nat.div D (Nat.succ m)) fun D' =>
    degB g m x C fun b =>
    Bool.rec (K D' T T2)
      (Bool.rec false
        (force (clos tw kl) fun kl' => force (Nat.xor (minus c kl') (Nat.mod D' E64)) fun c' =>
         force (Bool.rec c' (Nat.land c' (nth vs x)) (Nat.ble (Nat.succ x) m)) fun td =>
          loop tw (child m fs ih C tw) K 5000 td c' D' T T2)
        (Bool.rec true (Nat.ble (Nat.succ b) d) (Nat.ble (Nat.succ x) m)))
      (Bool.rec true (Nat.ble d (Nat.add b (Nat.succ k))) (Nat.ble (Nat.succ x) m)))
      false (Nat.beq D 1)) k

noncomputable def sizes (i : ℕ) : List ℕ :=
  Nat.rec [1, 0, 0, 0, 0, 0, 0, 0] (fun i ih => force (Nat.pow 2 i) fun p =>
    nfN (List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) ih 0)
      fun l => l) i

noncomputable def closed (g : List ℕ) (m : ℕ) (y : ℕ) : ℕ → ℕ :=
  Nat.rec (fun c => c) (fun y ih c =>
    force (minus c (prod (Nat.pow 7 y) (Nat.lor (nth g y) (Nat.pow 2 y)) 0 m)) ih) y

noncomputable def rowsOf (G m : ℕ) : List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih G =>
    Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: force (Nat.shiftRight G m) ih) m G

def TR : List ℕ := [22, 141, 107, 278, 105, 20, 148, 66, 8, 0, 0]

noncomputable def szUnion (sz : List ℕ) (lo hi : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => Bool.rec ih (Nat.lor ih (sz.getD i 0)) (Nat.ble lo i)) hi

noncomputable def symB (g : List ℕ) (m : ℕ) : Bool :=
  allB (fun i => force (nth g i) fun r => allB (fun j => Bool.rec (Bool.rec true false (tb r j)) (tb r j)
    (tb (nth g j) i)) i) m

noncomputable def vsets (m : ℕ) : List ℕ :=
  (Nat.rec (fun acc => acc) (fun x ih acc =>
    ih (prod 18446744073709551615 (Nat.pow 2 x) (Nat.pow 2 x) m :: acc)) m : List ℕ → List ℕ) []

abbrev Fs := List (ℕ × List (List WS))

def R8 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0]

abbrev GS := List EN × List EN

noncomputable def root {α : Type} (m d G : ℕ) (gs : GS) (x : ℕ) (bad : α)
    (K : List ℕ → List ℕ → List Tw → Fs → ℕ → ℕ → α) : α :=
  nfN (pats TR 11) fun P => nfN (vsets m) fun vs => nfN (sizes m) fun sz =>
  force (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion sz (d - 1) 7) 64)) fun sz =>
  nfN (rowsOf G m) fun g => Bool.rec bad (Bool.rec bad (twins g m m [] fun tw =>
    facts P 11 true g m gs.1 0 [] fun kl ts =>
    nfN (pats R8 8) fun P8 => facts P8 8 true g m gs.2 kl ts fun kl ts => toWs ts [] fun ws =>
    bundle ws (Nat.mul ones8 1048577) 0 [] [] fun fs =>
    force (closed g m m sz) fun c => force (clos tw kl) fun kl' => force (minus c kl') fun c' =>
    force (Bool.rec c' (Nat.land c' (nth vs x)) (Nat.ble (Nat.succ x) m)) fun td => K g vs tw fs td c')
    (Bool.rec true (Nat.ble (Nat.succ (dB g m x [])) d) (Nat.ble (Nat.succ x) m))) (symB g m)

noncomputable def seg (m d G : ℕ) (gs : GS) (x : ℕ) (ex ks : List ℕ) (z : Bool)
    (D : ℕ) : Bool :=
  root m d G gs x false fun g vs tw fs td c => skip tw ex td c fun td c =>
    pick tw (child m fs (node g m d vs fs (d - 1)) [] tw) ks (fun td c D T T2 =>
      Bool.rec (loop tw (child m fs (node g m d vs fs (d - 1)) [] tw) (fun _ _ _ => true) 5000 td c D T T2)
        true z) td c D .nil .nil

noncomputable def cut {α : Type} (t k : ℕ) (K : ℕ → ℕ → α) : α :=
  force (Nat.mod t k) fun a => force (Nat.div t k) fun b => K a b

noncomputable def pop (x : ℕ) : ℕ :=
  Nat.mod (Nat.land (Nat.mul x 0x10000200004000080001) 0x42108421084210842108421) 31

noncomputable def pickB (c d : ℕ) : ℕ :=
  force (Nat.rec c (fun _ y => force y fun x => Nat.land x (Nat.sub x 1)) d) fun x =>
    Nat.xor x (Nat.land x (Nat.sub x 1))

noncomputable def posB (b : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight 0x129a0054b8003314078000044e468160002030000200400 (Nat.mul 5 (Nat.mod b 37))) 31

abbrev Tab := ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def cand (A u mk r full : ℕ) : ℕ :=
  Bool.rec (minus (Nat.xor full u) (Nat.shiftRight A (Nat.mul 21 r)))
    (Nat.land (Nat.xor full u) (Nat.shiftRight A (Nat.mul 21 r))) (tb mk r)

noncomputable def addR (G m full p A : ℕ) (P : List ℕ) (r : ℕ) : ℕ :=
  Nat.lor A (Nat.mul (Nat.land (Nat.shiftRight G (Nat.mul m p)) full) (nth P r))

noncomputable def roles {α : Type} (G m B full mk sk : ℕ) (P : List ℕ) (K : ℕ → ℕ → α) :
    ℕ → ℕ → ℕ → ℕ → ℕ → α :=
  Nat.rec (fun _ _ _ e t => K e t) (fun _ ih O A u e t => cut O 16 fun r O => Bool.rec
    (force (cand A u mk r full) fun c => cut t (pop c) fun d t => force (pickB c d) fun b => force (posB b) fun p =>
      force (addR G m full p A P r) fun A => force (Nat.lor u b) fun u =>
      force (Nat.add e (Nat.mul p (Nat.pow B r))) fun e => ih O A u e t)
    (ih O A u e t) (tb sk r)) 11

noncomputable def fixd {α : Type} (B n : ℕ) (K : ℕ → ℕ → α) : ℕ → ℕ → ℕ → ℕ → α :=
  Nat.rec (fun _ _ sk e => K sk e) (fun _ ih T p sk e => cut T 16 fun r T => force (Nat.succ p) fun p' =>
    Bool.rec (force (Nat.lor sk (Nat.pow 2 r)) fun sk => force (Nat.add e (Nat.mul p (Nat.pow B r))) fun e =>
      ih T p' sk e) (ih T p' sk e) (Nat.beq r 15)) n

noncomputable def readE {α : Type} (Tb : Tab) (P P' : List ℕ) (G m full ty mk dg t : ℕ)
    (K : ℕ → EN → ℕ → α) : α :=
  force (Nat.land (Nat.shiftRight Tb.2.1 (Nat.mul 40 ty)) 1099511627775) fun T => cut T 16 fun kd T =>
  cut T 16 fun row T => cut T 16 fun q T => force (Nat.add (Nat.succ m) q) fun B =>
  fixd B (Nat.succ q) (fun sk e => roles G m B full mk sk (Bool.rec P P' (tb kd 0)) (fun e t =>
      force (Nat.add e (Nat.mul dg (Nat.pow B (Nat.land (Nat.shiftRight 0x7a8b (Nat.mul 4 kd)) 15)))) fun e =>
      K kd (q, e) t) (Nat.shiftRight Tb.1 (Nat.mul 44 row)) 0 0 e t)
    T m (Nat.land (Nat.shiftRight 0x780400700000 (Nat.mul 12 kd)) 4095) 0

noncomputable def readZ {α : Type} (k : ℕ) (K : ℕ → ℕ → α) : ℕ → ℕ → α :=
  Nat.rec K (fun _ ih z N => cut N k fun d N => force (Nat.add z d) fun z =>
    Bool.rec (K z N) (ih z N) (Nat.beq (Nat.succ d) k)) 500

noncomputable def readS {α : Type} (Tb : Tab) (raw : Bool) (z N : ℕ) (K : ℕ → ℕ → ℕ → ℕ → α) : α :=
  Bool.rec
    (cut (Nat.land (Nat.shiftRight Tb.2.2.2.2 (Nat.mul 24 z)) 16777215) 512 fun ty x => cut x 512 fun i dg =>
      force (Nat.land (Nat.shiftRight Tb.2.2.1 (Nat.mul 12 i)) 4095) fun mk => K ty mk dg N)
    (cut z Tb.2.2.2.1 fun i ty => force (Nat.land (Nat.shiftRight Tb.2.2.1 (Nat.mul 12 i)) 4095) fun mk =>
      force (Nat.land (Nat.shiftRight Tb.2.1 (Nat.add (Nat.mul 40 ty) 8)) 15) fun q =>
      Bool.rec (force (Nat.pow q (pop mk)) fun Q => cut N (Nat.succ Q) fun d N =>
        Bool.rec (K ty mk d N) (cut N 65536 fun d N => K ty mk d N) (Nat.beq d Q)) (K ty mk 0 N) (Nat.ble q 1)) raw

noncomputable def readL {α : Type} (Tb : Tab) (P P' : List ℕ) (G m full : ℕ) (raw : Bool) (k n : ℕ)
    (K : ℕ → List EN → List EN → α) : ℕ → ℕ → List EN → List EN → α :=
  Nat.rec (fun _ N a b => K N a b) (fun _ ih z N a b => readZ k (fun z N => readS Tb raw z N fun ty mk dg N =>
    readE Tb P P' G m full ty mk dg N fun kd x N =>
    Bool.rec (ih z N (x :: a) b) (ih z N a (x :: b)) (tb kd 0)) z N) n

noncomputable def readG (Tb : Tab) (G m N : ℕ) : GS × ℕ :=
  nfN (pats TR 11) fun P => nfN (pats R8 8) fun P' => force (Nat.sub (Nat.pow 2 m) 1) fun full =>
  cut N 32 fun k N => cut N 2048 fun n N => readL Tb P P' G m full false (Nat.pow 2 k) n
    (fun N a b => cut N 32 fun k N => cut N 2048 fun n N => readL Tb P P' G m full true (Nat.pow 2 k) n
      (fun N a b => ((a, b), N)) 0 N a b) 0 N [] []

noncomputable def iso (X P : List ℕ) (n D : ℕ) : ℕ × ℕ :=
  force (Nat.sub (Nat.pow 2 n) 1) fun full => force (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 21 n)) 1) 2097151) fun I =>
  (List.rec (fun _ _ _ e _ t => (e, t)) (fun p _ ih j A u e w t =>
    force (minus (Nat.xor full u) (Nat.shiftRight A j)) fun c => force (pop c) fun k => cut t k fun d t =>
    force (pickB c d) fun b => force (posB b) fun y => force (nth X y) fun r =>
    force (Nat.lor A (Nat.lor (Nat.mul r p) (Nat.mul (Nat.xor full r) (Nat.xor I p)))) fun A =>
    force (Nat.add j 21) fun j => force (Nat.lor u b) fun u => force (Nat.add e (Nat.mul y w)) fun e =>
    force (Nat.mul w n) fun w => ih j A u e w t) P :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) 0 0 0 0 1 D

lemma tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  have h : Nat.land (Nat.shiftRight m n) 1 = m / 2 ^ n % 2 := by
    rw [show Nat.land (Nat.shiftRight m n) 1 = (m >>> n) &&& 1 from rfl, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq, tb, h, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

@[simp] lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

@[simp] lemma nfN_eq {α : Type} (l : List ℕ) (k : List ℕ → α) : nfN l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x r ih =>
    change force x (fun y => nfN r fun t => k (y :: t)) = _
    rw [force_eq, ih]

lemma brec_true {a b : Bool} : (Bool.rec false a b : Bool) = true ↔ b = true ∧ a = true := by
  cases b <;> simp

lemma brec_eq {α : Type} {x y : α} {b : Bool} : (Bool.rec x y b : α) = if b = true then y else x := by
  cases b <;> rfl

lemma nth_eq (l : List ℕ) (i : ℕ) : nth l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons x r ih => cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (by simp)

lemma allN_iff {l : List ℕ} {p : ℕ → Bool} : allN l p = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp [allN]
  | cons x r ih =>
    rw [show allN (x :: r) p = Bool.rec false (allN r p) (p x) from rfl, brec_true, ih]; simp

lemma testBit_land (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

lemma testBit_lor (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

lemma testBit_xor' (a b i : ℕ) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) :=
  Nat.testBit_xor a b i

lemma testBit_shl (a b i : ℕ) : (Nat.shiftLeft a b).testBit i = (decide (b ≤ i) && a.testBit (i - b)) :=
  Nat.testBit_shiftLeft a

lemma testBit_shr (a b i : ℕ) : (Nat.shiftRight a b).testBit i = a.testBit (b + i) :=
  Nat.testBit_shiftRight a

lemma testBit_pow2 (a i : ℕ) : (Nat.pow 2 a).testBit i = decide (a = i) :=
  Nat.testBit_two_pow

lemma testBit_minus (c K i : ℕ) : (minus c K).testBit i = (c.testBit i && !K.testBit i) := by
  rw [minus, testBit_xor', testBit_land]
  cases c.testBit i <;> cases K.testBit i <;> rfl

def Bad (m k y S : ℕ) : Prop := ∀ i < m, k.testBit i = true → S.testBit i = y.testBit i

noncomputable def prd (k y m : ℕ) : ℕ :=
  Nat.rec 1 (fun i P => if k.testBit i = true then
    (if y.testBit i = true then Nat.shiftLeft P (Nat.pow 2 i) else P)
    else Nat.lor P (Nat.shiftLeft P (Nat.pow 2 i))) m

lemma testBit_prd (k y m : ℕ) : ∀ S, (prd k y m).testBit S = true ↔ S < 2 ^ m ∧ Bad m k y S := by
  induction m with
  | zero =>
    intro S
    rw [show prd k y 0 = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    simp only [pow_zero, Nat.lt_one_iff, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.symm, fun i hi => absurd hi (by omega)⟩, fun h => h.1.symm⟩
  | succ i ih =>
    intro S
    have e : prd k y (i + 1) = if k.testBit i = true then
        (if y.testBit i = true then Nat.shiftLeft (prd k y i) (Nat.pow 2 i) else prd k y i)
        else Nat.lor (prd k y i) (Nat.shiftLeft (prd k y i) (Nat.pow 2 i)) := rfl
    have hs : ∀ S, (Nat.shiftLeft (prd k y i) (Nat.pow 2 i)).testBit S = true ↔
        2 ^ i ≤ S ∧ S < 2 ^ (i + 1) ∧ Bad i k y S := by
      intro S
      rw [testBit_shl, Bool.and_eq_true, decide_eq_true_eq, ih]
      change 2 ^ i ≤ S ∧ (S - 2 ^ i < 2 ^ i ∧ _) ↔ _
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, by rw [pow_succ]; omega, fun j hj hk => ?_⟩
        rw [← h3 j hj hk]
        obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [Nat.testBit_two_pow_add_gt hj, show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega]
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, by rw [pow_succ] at h2; omega, fun j hj hk => ?_⟩
        rw [← h3 j hj hk]
        obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [Nat.testBit_two_pow_add_gt hj, show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega]
    have hbig : ∀ S, 2 ^ i ≤ S → S < 2 ^ (i + 1) → S.testBit i = true := by
      intro S h1 h2
      obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by rw [pow_succ] at h2; omega)]; rfl
    have hsm : ∀ S, S < 2 ^ i → S.testBit i = false := fun S h => Nat.testBit_lt_two_pow h
    have hB : Bad (i + 1) k y S ↔ Bad i k y S ∧ (k.testBit i = true → S.testBit i = y.testBit i) := by
      constructor
      · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        exacts [h1 j h, h2]
    have hlt : S < 2 ^ i → S < 2 ^ (i + 1) := fun h => h.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [e, hB]
    split_ifs with h1 h2
    · rw [hs]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨b, c, fun _ => by rw [hbig S a b, h2]⟩
      · rintro ⟨a, b, c⟩
        refine ⟨?_, a, b⟩
        by_contra hc
        have := c h1
        rw [hsm S (by omega), h2] at this
        exact absurd this (by simp)
    · rw [ih]
      constructor
      · rintro ⟨a, b⟩; exact ⟨hlt a, b, fun _ => by rw [hsm S a]; simpa using h2⟩
      · rintro ⟨a, b, c⟩
        refine ⟨?_, b⟩
        by_contra hc
        have := c h1
        rw [hbig S (by omega) a] at this
        exact h2 this.symm
    · rw [testBit_lor, Bool.or_eq_true, ih, hs]
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b, c⟩)
        exacts [⟨hlt a, b, fun h => absurd h h1⟩, ⟨b, c, fun h => absurd h h1⟩]
      · rintro ⟨a, b, -⟩
        by_cases hc : S < 2 ^ i
        exacts [Or.inl ⟨hc, b⟩, Or.inr ⟨by omega, a, b⟩]

lemma testBit_low (t i : ℕ) : (Nat.mod t E64).testBit (i + 64) = false := by
  rw [show Nat.mod t E64 = t % 2 ^ 64 from rfl, Nat.testBit_mod_two_pow]
  simp

lemma prod_eq (t k y m : ℕ) : prod t k y m = Nat.lor (Nat.shiftLeft (prd k y m) 64) (Nat.mod t E64) := by
  rw [prod, force_eq]
  have ht : ∀ i, 64 ≤ i → (Nat.mod t E64).testBit i = false := fun i hi => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact testBit_low t j
  generalize Nat.mod t E64 = T at ht
  induction m with
  | zero =>
    change Nat.lor E64 T = Nat.lor (Nat.shiftLeft 1 64) T
    rw [show Nat.shiftLeft 1 64 = E64 by decide]
  | succ i ih =>
    change force (Nat.rec (Nat.lor E64 T) (fun i ih => force ih fun P => Bool.rec
      (Nat.lor P (Nat.shiftLeft (Nat.xor P T) (Nat.pow 2 i)))
      (Bool.rec P (Nat.lor (Nat.shiftLeft (Nat.xor P T) (Nat.pow 2 i)) T) (tb y i)) (tb k i)) i : ℕ) _ = _
    rw [force_eq, ih, show prd k y (i + 1) = if k.testBit i = true then
      (if y.testBit i = true then Nat.shiftLeft (prd k y i) (Nat.pow 2 i) else prd k y i)
      else Nat.lor (prd k y i) (Nat.shiftLeft (prd k y i) (Nat.pow 2 i)) from rfl, brec_eq, brec_eq,
      tb_eq, tb_eq]
    generalize prd k y i = a
    generalize Nat.pow 2 i = p
    have hx : Nat.xor (Nat.lor (Nat.shiftLeft a 64) T) T = Nat.shiftLeft a 64 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_xor', testBit_lor, testBit_shl]
      by_cases hj : 64 ≤ j
      · rw [ht j hj]; simp
      · simp [hj]
    have hs : Nat.shiftLeft (Nat.shiftLeft a 64) p = Nat.shiftLeft (Nat.shiftLeft a p) 64 := by
      change (a <<< 64) <<< p = (a <<< p) <<< 64
      rw [← Nat.shiftLeft_add, ← Nat.shiftLeft_add, add_comm]
    have hl : ∀ u w, Nat.shiftLeft (Nat.lor u w) 64 = Nat.lor (Nat.shiftLeft u 64) (Nat.shiftLeft w 64) := by
      intro u w
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_lor, testBit_shl, testBit_shl, testBit_shl, testBit_lor]
      cases decide (64 ≤ j) <;> simp
    rw [hx, hs]
    split_ifs
    · rfl
    · rfl
    · rw [hl]
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [testBit_lor]
      cases (Nat.shiftLeft a 64).testBit j <;> cases T.testBit j <;> simp

lemma testBit_prod (t k y m S : ℕ) :
    (prod t k y m).testBit (S + 64) = true ↔ S < 2 ^ m ∧ Bad m k y S := by
  rw [prod_eq, testBit_lor, testBit_low, Bool.or_false, testBit_shl, Nat.add_sub_cancel, ← testBit_prd]
  simp

lemma testBit_tag (A t S : ℕ) : (Nat.xor A (Nat.mod t E64)).testBit (S + 64) = A.testBit (S + 64) := by
  rw [testBit_xor', testBit_low, Bool.xor_false]

def NA (R : List ℕ) (n i j : ℕ) : Prop := i < n ∧ j < n ∧ i ≠ j ∧ (R.getD i 0).testBit j = false

lemma testBit_patOf (R i : ℕ) (n : ℕ) : ∀ j < n, j ≠ i → R.testBit j = false →
    (patOf R i n).testBit (21 * j) = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj hji hR
    rw [show patOf R i (n + 1) = Bool.rec (Bool.rec (Nat.lor (patOf R i n) (Nat.pow 2 (Nat.mul 21 n)))
      (patOf R i n) (Nat.beq n i)) (patOf R i n) (tb R n) from rfl, brec_eq, brec_eq, tb_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · have := ih j h hji hR
      split_ifs
      exacts [this, this, by rw [testBit_lor, this, Bool.true_or]]
    · rw [if_neg (by simp [hR]), if_neg (by simpa using hji), testBit_lor, testBit_pow2]
      simp

lemma pats_getD (R : List ℕ) (n : ℕ) : (pats R n).length = R.length ∧
    ∀ i < R.length, (pats R n).getD i 0 = patOf (R.getD i 0) i n := by
  have key : ∀ (R : List ℕ) (a : ℕ),
      ((List.rec (fun _ => []) (fun r _ ih i => patOf r i n :: ih (Nat.succ i)) R : ℕ → List ℕ) a).length
        = R.length ∧ ∀ i < R.length,
      ((List.rec (fun _ => []) (fun r _ ih i => patOf r i n :: ih (Nat.succ i)) R : ℕ → List ℕ) a).getD i 0
        = patOf (R.getD i 0) (a + i) n := by
    intro R
    induction R with
    | nil => exact fun a => ⟨rfl, fun i hi => by simp at hi⟩
    | cons r R ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (a + 1)
      refine ⟨by simpa using h1, fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ i =>
        have := h2 i (by simpa using hi)
        rw [show a + (i + 1) = a + 1 + i by ring]
        simpa using this
  obtain ⟨h1, h2⟩ := key R 0
  exact ⟨h1, fun i hi => (h2 i hi).trans (by rw [Nat.zero_add])⟩

lemma testBit_spread (P : List ℕ) : ∀ (ps : List ℕ) (i s : ℕ), i < P.length → i < ps.length →
    (P.getD i 0).testBit s = true → (spread P ps).testBit (s + ps.getD i 0) = true := by
  induction P with
  | nil => intro ps i s h; simp at h
  | cons x P ih =>
    intro ps i s h1 h2 h3
    cases ps with
    | nil => simp at h2
    | cons p ps =>
      rw [show spread (x :: P) (p :: ps) = Nat.lor (Nat.shiftLeft x p) (spread P ps) from rfl, testBit_lor,
        testBit_shl]
      cases i with
      | zero =>
        have : x.testBit s = true := by simpa using h3
        simp [this]
      | succ i =>
        have := ih ps i s (by simpa using h1) (by simpa using h2) (by simpa using h3)
        simp only [List.getD_cons_succ]
        rw [this, Bool.or_true]

lemma testBit_blk (A j b : ℕ) (hb : b < 21) : (blk A j).testBit b = A.testBit (21 * j + b) := by
  rw [blk, testBit_land, testBit_shr, show (2097151 : ℕ) = 2 ^ 21 - 1 by norm_num,
    Nat.testBit_two_pow_sub_one]
  simp [hb]

lemma distinct_spec (l : List ℕ) : ∀ u, distinct l u = true → l.Nodup ∧ ∀ p ∈ l, u.testBit p = false := by
  induction l with
  | nil => simp
  | cons p l ih =>
    intro u h
    rw [show distinct (p :: l) u = Bool.rec (force (Nat.lor u (Nat.pow 2 p)) (distinct l)) false (tb u p)
      from rfl, brec_eq, tb_eq, force_eq] at h
    split_ifs at h with h1
    obtain ⟨h2, h3⟩ := ih _ h
    have h4 : ∀ q ∈ l, u.testBit q = false ∧ p ≠ q := by
      intro q hq
      have := h3 q hq
      rw [testBit_lor, testBit_pow2] at this
      simpa using this
    refine ⟨List.nodup_cons.mpr ⟨fun h => (h4 p h).2 rfl, h2⟩, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    exacts [by simpa using h1, (h4 q hq).1]

lemma pairs_spec (p : ℕ) (hp : p < 21) (n : ℕ) : ∀ W b, b < 21 → W.testBit b = true →
    ∃ w ∈ pairs p n W, w.testBit p = true ∧ w.testBit b = true := by
  induction n with
  | zero =>
    intro W b hb _
    refine ⟨2097151, by simp [pairs], ?_⟩
    rw [show (2097151 : ℕ) = 2 ^ 21 - 1 by norm_num, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one]
    simp [hb, hp]
  | succ n ih =>
    intro W b hb hW
    have h0 : Nat.beq W 0 = false := by
      by_contra h
      have : W = 0 := Nat.eq_of_beq_eq_true (by simpa using h)
      subst this; simp at hW
    rw [show pairs p (n + 1) W = Bool.rec (force (lg 5 W 0) fun b =>
      Nat.lor (Nat.pow 2 p) (Nat.pow 2 b) :: pairs p n (Nat.xor W (Nat.pow 2 b))) [] (Nat.beq W 0) from rfl,
      h0]
    simp only [force_eq]
    generalize lg 5 W 0 = c
    by_cases hc : c = b
    · subst hc
      exact ⟨_, List.mem_cons_self, by rw [testBit_lor, testBit_pow2]; simp, by rw [testBit_lor, testBit_pow2, testBit_pow2]; simp⟩
    · obtain ⟨w, h1, h2⟩ := ih (Nat.xor W (Nat.pow 2 c)) b hb (by
        rw [testBit_xor', testBit_pow2, hW]; simp [hc])
      exact ⟨w, List.mem_cons_of_mem _ h1, h2⟩

lemma viol_spec (g : List ℕ) (m A : ℕ) (hm : m ≤ 21) (ps : List ℕ) : ∀ (a t b : ℕ), t < ps.length →
    ps.getD t 0 < m → b < ps.getD t 0 → (blk A (a + t)).testBit b = true →
    (nth g (ps.getD t 0)).testBit b = true →
    ∃ w ∈ viol g m A ps a, w.testBit (ps.getD t 0) = true ∧ w.testBit b = true := by
  induction ps with
  | nil => intro a t b h; simp at h
  | cons p ps ih =>
    intro a t b h1 h2 h3 h4 h5
    have e : viol g m A (p :: ps) a = Bool.rec (force (Nat.succ a) (viol g m A ps))
      (pairs p 21 (Nat.land (Nat.land (blk A a) (nth g p)) (Nat.sub (Nat.pow 2 p) 1)) ++
        force (Nat.succ a) (viol g m A ps)) (Nat.ble (Nat.succ p) m) := rfl
    rw [e, brec_eq, force_eq]
    cases t with
    | zero =>
      simp only [List.getD_cons_zero] at h2 h3 h5 ⊢
      rw [if_pos (Nat.ble_eq.mpr h2)]
      obtain ⟨w, h6, h7⟩ := pairs_spec p (by omega) 21
        (Nat.land (Nat.land (blk A a) (nth g p)) (Nat.sub (Nat.pow 2 p) 1)) b (by omega) (by
          rw [testBit_land, testBit_land, show Nat.sub (Nat.pow 2 p) 1 = 2 ^ p - 1 from rfl,
            Nat.testBit_two_pow_sub_one, h5]
          simpa [h3] using h4)
      exact ⟨w, List.mem_append_left _ h6, h7⟩
    | succ t =>
      simp only [List.getD_cons_succ] at h2 h3 h5 ⊢
      obtain ⟨w, h6, h7⟩ := ih (a + 1) t b (by simpa using h1) h2 h3
        (by rw [show a + 1 + t = a + (t + 1) by ring]; exact h4) h5
      split_ifs
      exacts [⟨w, List.mem_append_right _ h6, h7⟩, ⟨w, h6, h7⟩]

lemma ysum_spec (q : ℕ) (vs : List ℕ) : ∀ a, dgOK q vs a = true → ∀ w ∈ vs, ∃ s < q,
    ∀ i, w.testBit i = true → (ysum q s vs a).testBit i = true := by
  induction vs with
  | nil => simp
  | cons x vs ih =>
    intro a h w hw
    rw [show dgOK q (x :: vs) a = Bool.rec false (force (Nat.div a q) (dgOK q vs))
      (Nat.ble (Nat.succ (Nat.mod a q)) q) from rfl, brec_true, force_eq, Nat.ble_eq] at h
    have e : ∀ s, ysum q s (x :: vs) a = if Nat.beq (Nat.mod a q) s = true then
        Nat.lor x (ysum q s vs (Nat.div a q)) else ysum q s vs (Nat.div a q) := by
      intro s
      rw [show ysum q s (x :: vs) a = force (Nat.div a q) fun a' =>
        Bool.rec (ysum q s vs a') (Nat.lor x (ysum q s vs a')) (Nat.beq (Nat.mod a q) s) from rfl, force_eq,
        brec_eq]
    rcases List.mem_cons.mp hw with rfl | hw
    · refine ⟨_, h.1, fun i hi => ?_⟩
      rw [e, if_pos (Nat.beq_refl _), testBit_lor, hi, Bool.true_or]
    · obtain ⟨s, h1, h2⟩ := ih _ h.2 w hw
      refine ⟨s, h1, fun i hi => ?_⟩
      rw [e]
      split_ifs
      exacts [by rw [testBit_lor, h2 i hi, Bool.or_true], h2 i hi]

lemma xs_spec (A p : ℕ) (ps : List ℕ) : ∀ (a t : ℕ), ps.Nodup → t < ps.length → ps.getD t 0 = p →
    xs A p ps a = blk A (a + t) := by
  induction ps with
  | nil => intro a t _ h; simp at h
  | cons x ps ih =>
    intro a t hn h1 h2
    rw [show xs A p (x :: ps) a = Bool.rec (force (Nat.succ a) (xs A p ps)) (blk A a) (Nat.beq x p) from rfl,
      brec_eq, force_eq]
    cases t with
    | zero => rw [if_pos (by simpa using h2)]; rfl
    | succ t =>
      have h3 : t < ps.length := by simpa using h1
      have h4 : ps.getD t 0 = p := by simpa using h2
      have h5 : x ≠ p := by
        rintro rfl
        refine (List.nodup_cons.mp hn).1 ?_
        rw [← h4, List.getD_eq_getElem _ _ h3]
        exact List.getElem_mem h3
      rw [if_neg (by simpa using h5), ih (a + 1) t (List.nodup_cons.mp hn).2 h3 h4]
      congr 1; ring

structure SOK (b m A : ℕ) (ps vs : List ℕ) (a s : ℕ) (x : Slot) : Prop where
  v : (xs A (m + 1 + s) ps 0).testBit m = false
  x1 : ∀ i < m, (xs A (m + 1 + s) ps 0).testBit i = true → x.1.testBit i = true ∧ x.2.1.testBit i = false
  y1 : ∀ i, (ysum b s vs a).testBit i = true → x.1.testBit i = true ∧ x.2.1.testBit i = true
  wf : ∃ t, x.2.2 = prod t x.1 x.2.1 m

lemma slots_spec {b m A a : ℕ} {ps vs : List ℕ} {bad : Bool} {K : List Slot → Bool} (q : ℕ) :
    ∀ acc, slots b m A a ps vs bad q acc K = true → bad = true ∨
      ∃ t, t.length = q ∧ K (t ++ acc) = true ∧ ∀ s < q, SOK b m A ps vs a s (t.getD s (0, 0, 0)) := by
  induction q with
  | zero => exact fun acc h => Or.inr ⟨[], rfl, h, fun s hs => by omega⟩
  | succ q ih =>
    intro acc h
    have e : slots b m A a ps vs bad (q + 1) acc K = force (xs A (Nat.add (Nat.succ m) q) ps 0) fun Q =>
      force (Nat.land Q (Nat.sub (Nat.pow 2 m) 1)) fun X => force (ysum b q vs a) fun Y =>
      Bool.rec (Bool.rec bad (force (Nat.lor X Y) fun k => force (prod (Nat.add k (Nat.mul 1048576 Y)) k Y m) fun B =>
        slots b m A a ps vs bad q ((k, Y, B) :: acc) K) (Nat.beq (Nat.land X Y) 0)) bad (tb Q m) := rfl
    rw [e] at h
    simp only [force_eq, brec_eq, tb_eq] at h
    split_ifs at h with h1 h2
    · exact Or.inl h
    · rcases ih _ h with h3 | ⟨t, h3, h4, h5⟩
      · exact Or.inl h3
      · refine Or.inr ⟨t ++ [_], by simp [h3], by simpa using h4, fun s hs => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
        · rw [List.getD_append _ _ _ _ (by omega)]
          exact h5 s hs'
        · rw [List.getD_append_right _ _ _ _ (by omega), h3, Nat.sub_self]
          simp only [List.getD_cons_zero]
          have h6 := Nat.eq_of_beq_eq_true h2
          have h7 : ∀ i, i < m → (xs A (Nat.add (Nat.succ m) s) ps 0).testBit i = true →
              (ysum b s vs a).testBit i = false := by
            intro i hi hx
            have := congrArg (fun z => Nat.testBit z i) h6
            simp only [testBit_land] at this
            rw [show Nat.sub (Nat.pow 2 m) 1 = 2 ^ m - 1 from rfl, Nat.testBit_two_pow_sub_one, hx] at this
            simpa [hi] using this
          refine ⟨by simpa using h1, fun i hi hx => ⟨?_, h7 i hi hx⟩, fun i hy => ⟨?_, hy⟩, ⟨_, rfl⟩⟩
          · change (_ % 2 ^ m ||| ysum b s vs a).testBit i = true
            rw [Nat.testBit_or, Nat.testBit_mod_two_pow]
            simp only [hi, decide_true, Bool.true_and, Bool.or_eq_true]
            exact Or.inl hx
          · change (_ % 2 ^ m ||| ysum b s vs a).testBit i = true
            rw [Nat.testBit_or, hy, Bool.or_true]
    · exact Or.inl h

lemma digits_length (B r : ℕ) : ∀ e, (digits B r e).length = r := by
  induction r with
  | zero => exact fun _ => rfl
  | succ r ih =>
    intro e
    rw [show digits B (r + 1) e = Nat.mod e B :: force (Nat.div e B) (digits B r) from rfl, force_eq,
      List.length_cons, ih]

structure EOK (R : List ℕ) (n : ℕ) (vf : Bool) (g : List ℕ) (m q : ℕ) (ps : List ℕ) (t : List Slot) :
    Prop where
  len : ps.length = n
  nodup : ps.Nodup
  bound : ∀ p ∈ ps, p < m + 1 + q
  vuse : m ∈ ps → vf = true
  tlen : t.length = q
  hh : ∀ i j, NA R n i j → ps.getD j 0 < m → ps.getD i 0 < ps.getD j 0 →
    (nth g (ps.getD j 0)).testBit (ps.getD i 0) = true →
    ∃ s < q, ∀ p, p = ps.getD i 0 ∨ p = ps.getD j 0 →
      (t.getD s (0, 0, 0)).1.testBit p = true ∧ (t.getD s (0, 0, 0)).2.1.testBit p = true
  hs : ∀ i j s, NA R n i j → ps.getD i 0 < m → s < q → ps.getD j 0 = m + 1 + s →
    (t.getD s (0, 0, 0)).1.testBit (ps.getD i 0) = true ∧
      (t.getD s (0, 0, 0)).2.1.testBit (ps.getD i 0) = false
  hv : ∀ i j s, NA R n i j → ps.getD i 0 = m → s < q → ps.getD j 0 ≠ m + 1 + s
  wf : ∀ x ∈ t, ∃ s, x.2.2 = prod s x.1 x.2.1 m

lemma entry_spec {R : List ℕ} {n : ℕ} (hR : R.length = n) {vf : Bool} {g : List ℕ} {m q e : ℕ}
    (hm : m < 20) {bad : Bool} {K : List Slot → Bool}
    (h : entry (pats R n) n vf g m q e bad K = true) :
    bad = true ∨ ∃ ps t, EOK R n vf g m q ps t ∧ K t = true := by
  rw [entry] at h
  simp only [nfN_eq, force_eq, brec_eq] at h
  split_ifs at h with h0 h1 h2 h3
  rotate_left
  all_goals try exact Or.inl h
  rcases slots_spec q [] h with h4 | ⟨t, h4, h5, h6⟩
  · exact Or.inl h4
  right
  generalize hps : digits (Nat.add (Nat.succ m) q) n e = ps at *
  have hlen : ps.length = n := by rw [← hps, digits_length]
  obtain ⟨hnd, -⟩ := distinct_spec ps 0 h2
  rw [allN_iff] at h1
  have hbd : ∀ p ∈ ps, p < m + 1 + q ∧ (p = m → vf = true) := by
    intro p hp
    have := h1 p hp
    by_cases a : Nat.ble (Nat.succ p) (Nat.add (Nat.succ m) q) = true
    · have a' : p + 1 ≤ m + 1 + q := Nat.ble_eq.mp a
      refine ⟨by omega, fun hpm => ?_⟩
      rw [if_pos a, if_neg (by simp [hpm])] at this
      exact this
    · rw [if_neg a] at this
      exact absurd this (by simp)
  have hmem : ∀ i < n, ps.getD i 0 ∈ ps := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have h20 : ∀ p ∈ ps, p < 21 := fun p hp => by
    have := (hbd p hp).1
    have h0' : m + 1 + q ≤ 21 := Nat.ble_eq.mp h0
    omega
  have hblk : ∀ i j, NA R n i j → (blk (spread (pats R n) ps) j).testBit (ps.getD i 0) = true := by
    rintro i j ⟨hi, hj, hij, hb⟩
    obtain ⟨p1, p2⟩ := pats_getD R n
    rw [testBit_blk _ _ _ (h20 _ (hmem i hi))]
    exact testBit_spread _ ps i (21 * j) (by omega) (by omega)
      (by rw [p2 i (by omega)]; exact testBit_patOf _ i n j hj hij.symm hb)
  refine ⟨ps, t, ⟨hlen, hnd, fun p hp => (hbd p hp).1, fun hp => (hbd m hp).2 rfl, h4, ?_, ?_, ?_, ?_⟩,
    by simpa using h5⟩
  · intro i j hij hj hlt hg
    obtain ⟨w, w1, w2, w3⟩ := viol_spec g m (spread (pats R n) ps) (by omega) ps 0 j (ps.getD i 0)
      (by have := hij.2.1; omega) hj hlt (by rw [Nat.zero_add]; exact hblk i j hij) hg
    obtain ⟨s, s1, s2⟩ := ysum_spec q _ _ h3 w w1
    refine ⟨s, s1, ?_⟩
    rintro p (rfl | rfl)
    exacts [(h6 s s1).y1 _ (s2 _ w3), (h6 s s1).y1 _ (s2 _ w2)]
  · intro i j s hij hi hs hj
    refine (h6 s hs).x1 _ hi ?_
    rw [xs_spec _ _ ps 0 j hnd (by have := hij.2.1; omega) hj, Nat.zero_add]
    exact hblk i j hij
  · intro i j s hij hi hs hj
    have := (h6 s hs).v
    rw [xs_spec _ _ ps 0 j hnd (by have := hij.2.1; omega) hj, Nat.zero_add, ← hi, hblk i j hij] at this
    exact absurd this (by simp)
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
    have := (h6 s (by omega)).wf
    rwa [List.getD_eq_getElem _ _ hs] at this

noncomputable def mk (p : ℕ → Prop) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => if p i then ih ||| 2 ^ i else ih) n

lemma testBit_mk (p : ℕ → Prop) (n i : ℕ) : (mk p n).testBit i = true ↔ i < n ∧ p i := by
  induction n with
  | zero => simp [mk]
  | succ n ih =>
    rw [show mk p (n + 1) = if p n then mk p n ||| 2 ^ n else mk p n from rfl]
    split_ifs with h
    · rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (⟨a, b⟩ | rfl)
        exacts [⟨by omega, b⟩, ⟨by omega, h⟩]
      · rintro ⟨a, b⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp a with h | rfl
        exacts [Or.inl ⟨h, b⟩, Or.inr rfl]
    · rw [ih]
      constructor
      · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
      · rintro ⟨a, b⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp a with h' | rfl
        exacts [⟨h', b⟩, absurd b h]

noncomputable def cone (G : SimpleGraph (Fin 21)) (m : ℕ) (f : ℕ → Fin 21) (u : Fin 21) : ℕ :=
  mk (fun i => G.Adj u (f i)) m

lemma testBit_cone {G : SimpleGraph (Fin 21)} {m : ℕ} {f : ℕ → Fin 21} {u : Fin 21} {i : ℕ} :
    (cone G m f u).testBit i = true ↔ i < m ∧ G.Adj u (f i) := testBit_mk _ _ _

lemma cone_lt (G : SimpleGraph (Fin 21)) (m : ℕ) (f : ℕ → Fin 21) (u : Fin 21) :
    cone G m f u < 2 ^ m := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [← Bool.not_eq_true, testBit_cone]
  omega

structure Base (G : SimpleGraph (Fin 21)) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 21) : Prop where
  inj : ∀ i < m, ∀ j < m, f i = f j → i = j
  nadj : ∀ i < m, ∀ j < m, i ≠ j → (nth g i).testBit j = false → ¬ G.Adj (f i) (f j)

def Tri (G : SimpleGraph (Fin 21)) : Prop := ∀ x y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z

lemma place {G : SimpleGraph (Fin 21)} (tri : Tri G) {R : List ℕ} {n : ℕ} {vf : Bool} {g : List ℕ}
    {m q : ℕ} {ps : List ℕ} {t : List Slot} (hsym : ∀ i j, NA R n i j → NA R n j i)
    (E : EOK R n vf g m q ps t) {f : ℕ → Fin 21} (hf : Base G m g f) {v : Fin 21}
    (us : List (Fin 21)) (hl : us.length = q) (hnd : us.Nodup)
    (hv : vf = true → (∀ i < m, f i ≠ v ∧ ¬ G.Adj v (f i)) ∧ ∀ u ∈ us, u ≠ v)
    (huf : ∀ u ∈ us, ∀ i < m, u ≠ f i) (hind : ∀ u ∈ us, ∀ w ∈ us, ¬ G.Adj u w)
    (hb : ∀ s < q, Bad m (t.getD s (0, 0, 0)).1 (t.getD s (0, 0, 0)).2.1 (cone G m f (us.getD s v))) :
    ∃ h : ℕ → Fin 21, (∀ i < n, ∀ j < n, h i = h j → i = j) ∧ (∀ i j, NA R n i j → ¬ G.Adj (h i) (h j)) ∧
      ∀ i < n, (∃ p < m, h i = f p) ∨ h i ∈ us ∨ vf = true := by
  let pos : ℕ → Fin 21 := fun p => if p < m then f p else if p = m then v else us.getD (p - m - 1) v
  have p1 : ∀ p < m, pos p = f p := fun p hp => by simp [pos, hp]
  have p2 : pos m = v := by simp [pos]
  have p3 : ∀ s, pos (m + 1 + s) = us.getD s v := fun s => by
    have h1 : ¬ m + 1 + s < m := by omega
    have h2 : m + 1 + s ≠ m := by omega
    have h3 : m + 1 + s - m - 1 = s := by omega
    simp only [pos, h1, h2, h3, if_false]
  have hus : ∀ s < q, us.getD s v ∈ us := fun s hs => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hmem : ∀ i < n, ps.getD i 0 ∈ ps := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by have := E.len; omega)]; exact List.getElem_mem _
  have hne : ∀ i < n, ∀ j < n, i ≠ j → ps.getD i 0 ≠ ps.getD j 0 := by
    intro i hi j hj hij h
    have hlen := E.len
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact hij ((List.Nodup.getElem_inj_iff E.nodup).mp h)
  have kind : ∀ p ∈ ps, p < m ∨ (p = m ∧ vf = true) ∨ ∃ s < q, p = m + 1 + s := by
    intro p hp
    have := E.bound p hp
    rcases lt_trichotomy p m with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, E.vuse (h ▸ hp)⟩)
    · exact Or.inr (Or.inr ⟨p - (m + 1), by omega, by omega⟩)
  have inj' : ∀ p ∈ ps, ∀ p' ∈ ps, p < p' → pos p ≠ pos p' := by
    intro p hp p' hp' hlt
    rcases kind p' hp' with h' | ⟨rfl, hvf⟩ | ⟨s', hs', rfl⟩
    · rw [p1 p (by omega), p1 p' h']
      exact fun h => hlt.ne (hf.inj p (by omega) p' h' h)
    · rw [p1 p hlt, p2]
      exact ((hv hvf).1 p hlt).1
    · rcases kind p hp with h | ⟨rfl, hvf⟩ | ⟨s, hs, rfl⟩
      · rw [p1 p h, p3]
        exact (huf _ (hus s' hs') p h).symm
      · rw [p2, p3]
        exact ((hv hvf).2 _ (hus s' hs')).symm
      · rw [p3, p3, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        exact fun h => by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have adj' : ∀ i j, NA R n i j → ps.getD i 0 < ps.getD j 0 →
      ¬ G.Adj (pos (ps.getD i 0)) (pos (ps.getD j 0)) := by
    intro i j hij hlt
    have hi := hmem i hij.1
    have hj := hmem j hij.2.1
    rcases kind _ hj with h' | ⟨h', hvf⟩ | ⟨s', hs', h'⟩
    · rw [p1 _ (hlt.trans h'), p1 _ h']
      cases hg : (nth g (ps.getD j 0)).testBit (ps.getD i 0)
      · exact fun h => hf.nadj _ h' _ (hlt.trans h') hlt.ne' hg h.symm
      · obtain ⟨s, hs, h1⟩ := E.hh i j hij h' hlt hg
        have c : ∀ p, p = ps.getD i 0 ∨ p = ps.getD j 0 → p < m → G.Adj (us.getD s v) (f p) := by
          intro p hp hpm
          obtain ⟨h2, h3⟩ := h1 p hp
          have := hb s hs p hpm h2
          rw [h3, testBit_cone] at this
          exact this.2
        exact tri _ _ _ (c _ (Or.inl rfl) (hlt.trans h')) (c _ (Or.inr rfl) h')
    · rw [p1 _ (by omega), h', p2]
      exact fun h => ((hv hvf).1 _ (by omega)).2 h.symm
    · rw [h', p3]
      rcases kind _ hi with h | ⟨h, hvf⟩ | ⟨s, hs, h⟩
      · rw [p1 _ h]
        obtain ⟨h2, h3⟩ := E.hs i j s' hij h hs' h'
        have := hb s' hs' _ h h2
        rw [h3] at this
        exact fun ha => by
          rw [← Bool.not_eq_true, testBit_cone] at this
          exact this ⟨h, ha.symm⟩
      · exact absurd h' (E.hv i j s' hij h hs')
      · rw [h, p3]
        exact hind _ (hus s hs) _ (hus s' hs')
  refine ⟨fun i => pos (ps.getD i 0), fun i hi j hj h => ?_, fun i j hij => ?_, fun i hi => ?_⟩
  · by_contra hij
    rcases lt_or_gt_of_ne (hne i hi j hj hij) with h1 | h1
    exacts [inj' _ (hmem i hi) _ (hmem j hj) h1 h, inj' _ (hmem j hj) _ (hmem i hi) h1 h.symm]
  · rcases lt_or_gt_of_ne (hne i hij.1 j hij.2.1 hij.2.2.1) with h1 | h1
    exacts [adj' i j hij h1, fun h => adj' j i (hsym i j hij) h1 h.symm]
  · rcases kind _ (hmem i hi) with h | ⟨-, h⟩ | ⟨s, hs, h⟩
    · exact Or.inl ⟨_, h, p1 _ h⟩
    · exact Or.inr (Or.inr h)
    · refine Or.inr (Or.inl ?_)
      change pos (ps.getD i 0) ∈ us
      rw [h, p3]; exact hus s hs

def Fact (m : ℕ) (κ : Fin 21 → ℕ) : Finset (Fin 21) → List Slot → Prop
  | _, [] => False
  | R, s :: r => ∀ u ∈ R, Bad m s.1 s.2.1 (κ u) → Fact m κ (R.erase u) r

lemma Fact.perm {m : ℕ} {κ : Fin 21 → ℕ} {t t' : List Slot} (p : t.Perm t') :
    ∀ {R : Finset (Fin 21)}, Fact m κ R t → Fact m κ R t' := by
  induction p with
  | nil => exact fun h => h
  | cons s _ ih => exact fun h u hu hb => ih (h u hu hb)
  | swap a b l =>
    intro R h u hu hb w hw hb'
    have := h w (Finset.mem_of_mem_erase hw) hb' u
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hw).symm, hu⟩) hb
    rwa [Finset.erase_right_comm]
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

lemma fact_of {m : ℕ} {κ : Fin 21 → ℕ} (t : List Slot) : ∀ (R : Finset (Fin 21)),
    (∀ us : List (Fin 21), us.Nodup → (∀ u ∈ us, u ∈ R) →
      List.Forall₂ (fun u s => Bad m s.1 s.2.1 (κ u)) us t → False) → Fact m κ R t := by
  induction t with
  | nil => exact fun R h => h [] (by simp) (by simp) List.Forall₂.nil
  | cons s r ih =>
    intro R h u hu hb
    refine ih _ fun us h1 h2 h3 => h (u :: us)
      (List.nodup_cons.mpr ⟨fun hc => by simpa using h2 u hc, h1⟩) ?_ (List.Forall₂.cons hb h3)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    exacts [hu, Finset.mem_of_mem_erase (h2 w hw)]

lemma forall₂_getD {m : ℕ} {κ : Fin 21 → ℕ} {v : Fin 21} {us : List (Fin 21)} {t : List Slot}
    (h : List.Forall₂ (fun u s => Bad m s.1 s.2.1 (κ u)) us t) :
    ∀ s < t.length, Bad m (t.getD s (0, 0, 0)).1 (t.getD s (0, 0, 0)).2.1 (κ (us.getD s v)) := by
  induction h with
  | nil => intro s hs; simp at hs
  | cons h1 _ ih =>
    intro s hs
    cases s with
    | zero => simpa using h1
    | succ s => simpa using ih s (by simpa using hs)

def SwR (a b S S' : ℕ) : Prop := ∀ i, S'.testBit i = S.testBit (Equiv.swap a b i)

lemma SwR.symm {a b S S' : ℕ} (h : SwR a b S S') : SwR a b S' S := fun i => by
  rw [h, Equiv.swap_apply_self]

lemma testBit_add_pow {x a : ℕ} (h : x.testBit a = false) (j : ℕ) :
    (x + 2 ^ a).testBit j = (x.testBit j || decide (a = j)) := by
  have hr : x % 2 ^ (a + 1) < 2 ^ a := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    rcases Nat.lt_or_ge i (a + 1) with h1 | h1
    · have : i = a := by omega
      subst this; simp [h]
    · simp [Nat.not_lt.mpr h1]
  have hx := (Nat.div_add_mod x (2 ^ (a + 1))).symm
  generalize x % 2 ^ (a + 1) = r at hr hx
  generalize x / 2 ^ (a + 1) = q at hx
  subst hx
  have hr' : r < 2 ^ (a + 1) := hr.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hr2 : r + 2 ^ a < 2 ^ (a + 1) := by rw [pow_succ]; omega
  rw [add_assoc, Nat.testBit_two_pow_mul_add _ hr2, Nat.testBit_two_pow_mul_add _ hr',
    ← Nat.or_two_pow_eq_add_of_lt hr, Nat.testBit_or, Nat.testBit_two_pow]
  split_ifs with h1
  · rfl
  · have : a ≠ j := by omega
    simp [this]

lemma swR_add {a b S : ℕ} (hab : a < b) (ha : S.testBit a = true) (hb : S.testBit b = false) :
    SwR a b S (S + (2 ^ b - 2 ^ a)) := by
  have hp : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have hS : 2 ^ a ≤ S := Nat.ge_two_pow_of_testBit ha
  obtain ⟨R, rfl⟩ : ∃ R, S = R + 2 ^ a := ⟨S - 2 ^ a, by omega⟩
  have hRa : R.testBit a = false := by
    have := Nat.testBit_two_pow_add_eq R a
    rw [add_comm, ha] at this
    simpa using this.symm
  have hbits := testBit_add_pow hRa
  have hRb : R.testBit b = false := by
    have := hbits b
    rw [hb] at this
    simpa using (Bool.or_eq_false_iff.mp this.symm).1
  intro i
  rw [show R + 2 ^ a + (2 ^ b - 2 ^ a) = R + 2 ^ b by omega, testBit_add_pow hRb, hbits]
  by_cases h1 : i = a
  · subst h1; rw [Equiv.swap_apply_left, hRa, hRb]; simp [hab.ne, hab.ne']
  · by_cases h2 : i = b
    · subst h2; rw [Equiv.swap_apply_right, hRa, hRb]; simp
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [Ne.symm h1, Ne.symm h2]

structure TwW (g : List ℕ) (m : ℕ) (t : Tw) : Prop where
  ab : t.1 < t.2.1
  bm : t.2.1 < m
  row : nth g t.1 = nth g t.2.1
  P : t.2.2.1 = prod 0 (Nat.lor (Nat.pow 2 t.1) (Nat.pow 2 t.2.1)) (Nat.pow 2 t.1) m
  Q : t.2.2.2.1 = prod 0 (Nat.lor (Nat.pow 2 t.1) (Nat.pow 2 t.2.1)) (Nat.pow 2 t.2.1) m
  d : t.2.2.2.2 = 2 ^ t.2.1 - 2 ^ t.1

lemma testBit_P {a b m S : ℕ} (hab : a < b) (hb : b < m) :
    ((prod 0 (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) (Nat.pow 2 a) m).testBit (S + 64) = true ↔
      S < 2 ^ m ∧ S.testBit a = true ∧ S.testBit b = false) ∧
    ((prod 0 (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) (Nat.pow 2 b) m).testBit (S + 64) = true ↔
      S < 2 ^ m ∧ S.testBit a = false ∧ S.testBit b = true) := by
  have key : ∀ y, Bad m (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) y S ↔
      S.testBit a = y.testBit a ∧ S.testBit b = y.testBit b := by
    intro y
    constructor
    · intro h
      exact ⟨h a (hab.trans hb) (by rw [testBit_lor, testBit_pow2]; simp),
        h b hb (by rw [testBit_lor, testBit_pow2, testBit_pow2]; simp)⟩
    · rintro ⟨h1, h2⟩ i _ hi
      rw [testBit_lor, testBit_pow2, testBit_pow2] at hi
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
      rcases hi with rfl | rfl
      exacts [h1, h2]
  constructor
  · rw [testBit_prod, key, testBit_pow2, testBit_pow2]; simp [hab.ne]
  · rw [testBit_prod, key, testBit_pow2, testBit_pow2]; simp [hab.ne']

lemma prod_low {k y m i : ℕ} (hi : i < 64) : (prod 0 k y m).testBit i = false := by
  rw [prod_eq, testBit_lor, testBit_shl, show Nat.mod 0 E64 = 0 from rfl]
  simp [Nat.not_le.mpr hi]

lemma swp_iff {g : List ℕ} {m : ℕ} {t : Tw} (h : TwW g m t) {K S' : ℕ} (hS' : S' < 2 ^ m) :
    ((swp t K).testBit (S' + 64) = true → K.testBit (S' + 64) = true ∨
      ∃ S < 2 ^ m, SwR t.1 t.2.1 S S' ∧ K.testBit (S + 64) = true) ∧
    (∀ S < 2 ^ m, SwR t.1 t.2.1 S S' → K.testBit (S + 64) = true →
      (swp t K).testBit (S' + 64) = true) := by
  obtain ⟨a, b, P, Q, d⟩ := t
  obtain ⟨hab, hbm, -, eP, eQ, eD⟩ := h
  dsimp only at hab hbm eP eQ eD ⊢
  have hp : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have hPl : ∀ i < 64, P.testBit i = false := fun i hi => by rw [eP]; exact prod_low hi
  have hP : ∀ S, P.testBit (S + 64) = true ↔ S < 2 ^ m ∧ S.testBit a = true ∧ S.testBit b = false :=
    fun S => by rw [eP]; exact (testBit_P hab hbm).1
  have hQ : ∀ S, Q.testBit (S + 64) = true ↔ S < 2 ^ m ∧ S.testBit a = false ∧ S.testBit b = true :=
    fun S => by rw [eQ]; exact (testBit_P hab hbm).2
  have e : (swp (a, b, P, Q, d) K).testBit (S' + 64) = true ↔
      K.testBit (S' + 64) = true ∨ (2 ^ b - 2 ^ a ≤ S' ∧ K.testBit (S' - (2 ^ b - 2 ^ a) + 64) = true ∧
        (S' - (2 ^ b - 2 ^ a)).testBit a = true ∧ (S' - (2 ^ b - 2 ^ a)).testBit b = false) ∨
      (K.testBit (2 ^ b - 2 ^ a + S' + 64) = true ∧ 2 ^ b - 2 ^ a + S' < 2 ^ m ∧
        (2 ^ b - 2 ^ a + S').testBit a = false ∧ (2 ^ b - 2 ^ a + S').testBit b = true) := by
    simp only [swp]
    rw [testBit_lor, testBit_lor, testBit_shl, testBit_shr, testBit_land, testBit_land, Bool.or_eq_true,
      Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, eD,
      ← add_assoc, hQ]
    by_cases hd : 2 ^ b - 2 ^ a ≤ S'
    · rw [show S' + 64 - (2 ^ b - 2 ^ a) = S' - (2 ^ b - 2 ^ a) + 64 by omega, hP]
      have h4 : S' - (2 ^ b - 2 ^ a) < 2 ^ m := by omega
      have h5 : 2 ^ b - 2 ^ a ≤ S' + 64 := by omega
      tauto
    · have h6 : ¬ (2 ^ b - 2 ^ a ≤ S' + 64 ∧ K.testBit (S' + 64 - (2 ^ b - 2 ^ a)) = true ∧
          P.testBit (S' + 64 - (2 ^ b - 2 ^ a)) = true) := by
        rintro ⟨h7, -, h8⟩
        rw [hPl _ (by omega)] at h8
        exact absurd h8 (by simp)
      tauto
  constructor
  · intro h
    rcases e.mp h with h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h
    · refine Or.inr ⟨S' - (2 ^ b - 2 ^ a), by omega, ?_, h2⟩
      have := swR_add hab h3 h4
      rwa [Nat.sub_add_cancel h1] at this
    · refine Or.inr ⟨2 ^ b - 2 ^ a + S', h2, ?_, h1⟩
      have hge : 2 ^ b ≤ 2 ^ b - 2 ^ a + S' := Nat.ge_two_pow_of_testBit h4
      have hSa : S'.testBit a = true ∧ S'.testBit b = false := by
        obtain ⟨R, hR⟩ : ∃ R, 2 ^ b - 2 ^ a + S' = R + 2 ^ b := ⟨2 ^ b - 2 ^ a + S' - 2 ^ b, by omega⟩
        have hRb : R.testBit b = false := by
          have := Nat.testBit_two_pow_add_eq R b
          rw [add_comm, ← hR, h4] at this
          simpa using this.symm
        have hbits := testBit_add_pow hRb
        rw [← hR] at hbits
        have hRa : R.testBit a = false := by
          have := hbits a
          rw [h3] at this
          simpa using (Bool.or_eq_false_iff.mp this.symm).1
        have hS : S' = R + 2 ^ a := by omega
        rw [hS, testBit_add_pow hRa, testBit_add_pow hRa, hRa, hRb]
        simp [hab.ne]
      have := (swR_add hab hSa.1 hSa.2).symm
      rwa [add_comm S'] at this
  · intro S hS hsw hK
    rw [e]
    have hSa : S'.testBit a = S.testBit b := by rw [hsw, Equiv.swap_apply_left]
    have hSb : S'.testBit b = S.testBit a := by rw [hsw, Equiv.swap_apply_right]
    have uniq : ∀ T, SwR a b S T → T = S' := fun T hT => Nat.eq_of_testBit_eq fun i => by rw [hT, hsw]
    cases h1 : S.testBit a <;> cases h2 : S.testBit b
    · left
      have : S = S' := Nat.eq_of_testBit_eq fun i => by
        rw [hsw]
        by_cases h3 : i = a
        · subst h3; rw [Equiv.swap_apply_left, h1, h2]
        · by_cases h4 : i = b
          · subst h4; rw [Equiv.swap_apply_right, h1, h2]
          · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
      rwa [← this]
    · right; right
      have h3 : S = S' + (2 ^ b - 2 ^ a) :=
        Nat.eq_of_testBit_eq fun i => by
          rw [swR_add hab (hSa.trans h2) (hSb.trans h1), hsw, Equiv.swap_apply_self]
      rw [show 2 ^ b - 2 ^ a + S' = S by omega]
      exact ⟨hK, hS, h1, h2⟩
    · right; left
      have h3 := uniq _ (swR_add hab h1 h2)
      have h4 : S' - (2 ^ b - 2 ^ a) = S := by omega
      rw [h4]
      exact ⟨by omega, hK, h1, h2⟩
    · left
      have : S = S' := Nat.eq_of_testBit_eq fun i => by
        rw [hsw]
        by_cases h3 : i = a
        · subst h3; rw [Equiv.swap_apply_left, h1, h2]
        · by_cases h4 : i = b
          · subst h4; rw [Equiv.swap_apply_right, h1, h2]
          · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
      rwa [← this]

lemma clos_cons (t : Tw) (tw : List Tw) (K : ℕ) : clos (t :: tw) K = clos tw (swp t K) := by
  rw [show clos (t :: tw) K = force (swp t K) (clos tw) from rfl, force_eq]

lemma clos_sound {g : List ℕ} {m : ℕ} {B : ℕ → Prop} (tw : List Tw) (hW : ∀ t ∈ tw, TwW g m t)
    (hB : ∀ t ∈ tw, ∀ S S', S < 2 ^ m → S' < 2 ^ m → SwR t.1 t.2.1 S S' → B S → B S') :
    ∀ K, (∀ S < 2 ^ m, K.testBit (S + 64) = true → B S) →
      ∀ S < 2 ^ m, (clos tw K).testBit (S + 64) = true → B S := by
  induction tw with
  | nil => exact fun K h => h
  | cons t tw ih =>
    intro K h S hS hc
    rw [clos_cons] at hc
    refine ih (fun t ht => hW t (List.mem_cons_of_mem _ ht)) (fun t ht => hB t (List.mem_cons_of_mem _ ht))
      _ (fun T hT hK => ?_) S hS hc
    rcases (swp_iff (hW t List.mem_cons_self) hT).1 hK with h1 | ⟨U, hU, h1, h2⟩
    exacts [h T hT h1, hB t List.mem_cons_self U T hU hT h1 (h U hU h2)]

lemma clos_mono {tw : List Tw} : ∀ {K S : ℕ}, K.testBit S = true → (clos tw K).testBit S = true := by
  induction tw with
  | nil => exact fun h => h
  | cons t tw ih =>
    intro K S h
    rw [clos_cons]
    exact ih (by rw [swp, testBit_lor, h, Bool.true_or])

lemma clos_complete {g : List ℕ} {m : ℕ} (tw : List Tw) (hW : ∀ t ∈ tw, TwW g m t) : ∀ (K S S' : ℕ),
    S < 2 ^ m → S' < 2 ^ m → (∃ t ∈ tw, SwR t.1 t.2.1 S S') → K.testBit (S + 64) = true →
    (clos tw K).testBit (S' + 64) = true := by
  induction tw with
  | nil => rintro K S S' _ _ ⟨t, h, -⟩; simp at h
  | cons t tw ih =>
    rintro K S S' hS hS' ⟨t', ht', hs⟩ hK
    rw [clos_cons]
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact clos_mono ((swp_iff (hW _ List.mem_cons_self) hS').2 S hS hs hK)
    · exact ih (fun t ht => hW t (List.mem_cons_of_mem _ ht)) _ S S' hS hS' ⟨t', ht', hs⟩
        (by rw [swp, testBit_lor, hK, Bool.true_or])

lemma twins_sound {g : List ℕ} {m : ℕ} {K : List Tw → Bool} (n : ℕ) (hn : n ≤ m) : ∀ acc,
    (∀ t ∈ acc, TwW g m t) → twins g m n acc K = true → ∃ tw, K tw = true ∧ ∀ t ∈ tw, TwW g m t := by
  have key : ∀ (b : ℕ), b < m → ∀ (a : ℕ), a ≤ b → ∀ (acc : List Tw) (K : List Tw → Bool),
      (∀ t ∈ acc, TwW g m t) → twOf g m b a acc K = true → ∃ tw, K tw = true ∧ ∀ t ∈ tw, TwW g m t := by
    intro b hb a
    induction a with
    | zero => exact fun _ acc K h h1 => ⟨acc, h1, h⟩
    | succ a ih =>
      intro ha acc K h h1
      have e : twOf g m b (a + 1) acc K = Bool.rec (twOf g m b a acc K)
        (force (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) fun ab =>
         force (prod 0 ab (Nat.pow 2 a) m) fun P => force (prod 0 ab (Nat.pow 2 b) m) fun Q =>
         force (Nat.sub (Nat.pow 2 b) (Nat.pow 2 a)) fun d => force a fun a' => force b fun b' =>
          twOf g m b a ((a', b', P, Q, d) :: acc) K)
        (Nat.beq (nth g a) (nth g b)) := rfl
      rw [e, brec_eq] at h1
      simp only [force_eq] at h1
      split_ifs at h1 with h2
      · refine ih (by omega) _ K (fun t ht => ?_) h1
        rcases List.mem_cons.mp ht with rfl | ht
        exacts [⟨by show a < b; omega, hb, Nat.eq_of_beq_eq_true h2, rfl, rfl, rfl⟩, h t ht]
      · exact ih (by omega) _ K h h1
  induction n generalizing K with
  | zero => exact fun acc h h1 => ⟨acc, h1, h⟩
  | succ n ih =>
    intro acc h h1
    obtain ⟨tw, h2, h3⟩ := key n (by omega) n le_rfl acc (fun acc' => twins g m n acc' K) h h1
    exact ih (by omega) tw h3 h2

def Mem (B S : ℕ) : Prop := B.testBit (S + 64) = true

def FactW (κ : Fin 21 → ℕ) : Finset (Fin 21) → List WS → Prop
  | _, [] => False
  | R, s :: r => ∀ u ∈ R, Mem s.2 (κ u) → FactW κ (R.erase u) r

lemma FactW.perm {κ : Fin 21 → ℕ} {t t' : List WS} (p : t.Perm t') :
    ∀ {R : Finset (Fin 21)}, FactW κ R t → FactW κ R t' := by
  induction p with
  | nil => exact fun h => h
  | cons s _ ih => exact fun h u hu hb => ih (h u hu hb)
  | swap a b l =>
    intro R h u hu hb w hw hb'
    have := h w (Finset.mem_of_mem_erase hw) hb' u
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hw).symm, hu⟩) hb
    rwa [Finset.erase_right_comm]
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

def WF (m : ℕ) (t : List WS) : Prop :=
  ∀ s ∈ t, (∀ S < 2 ^ m, Nat.land (zof S) s.1 = 0 → Mem s.2 S) ∧ ∀ i, s.1.testBit (i + 64) = false

noncomputable def cv (s : Slot) : WS :=
  (Nat.mod (Nat.lor (Nat.xor s.1 (Nat.land s.1 s.2.1)) (Nat.shiftLeft s.2.1 20)) E64, s.2.2)

lemma toW_eq {α : Type} (t : List Slot) : ∀ K : List WS → α, toW t K = K (t.map cv) := by
  induction t with
  | nil => exact fun K => rfl
  | cons s t ih =>
    intro K
    change force _ (fun w => force s.2.2 fun B => toW t fun l => K ((w, B) :: l)) = _
    rw [force_eq, force_eq, ih]; rfl

lemma toWs_eq {α : Type} (ts : List (List Slot)) : ∀ acc (K : List (List WS) → α),
    toWs ts acc K = K ((ts.map fun t => t.map cv).reverse ++ acc) := by
  induction ts with
  | nil => exact fun acc K => rfl
  | cons t ts ih =>
    intro acc K
    change toW t (fun l => toWs ts (l :: acc) K) = _
    rw [toW_eq, ih]; simp

lemma cv_fact {m : ℕ} {κ : Fin 21 → ℕ} {t : List Slot} : ∀ {R : Finset (Fin 21)},
    (∀ x ∈ t, ∃ s, x.2.2 = prod s x.1 x.2.1 m) → Fact m κ R t → FactW κ R (t.map cv) := by
  induction t with
  | nil => exact fun _ h => h
  | cons s r ih =>
    intro R hw h u hu hb
    refine ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (h u hu ?_)
    obtain ⟨tg, e⟩ := hw s List.mem_cons_self
    change s.2.2.testBit (κ u + 64) = true at hb
    rw [e, testBit_prod] at hb
    exact hb.2

lemma testBit_zof (S i : ℕ) (hi : i < 20) :
    (zof S).testBit i = S.testBit i ∧ ((zof S).testBit (20 + i) = false → S.testBit i = true) := by
  rw [zof, testBit_lor, testBit_lor, testBit_shl, testBit_shl, testBit_xor', testBit_xor',
    show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one]
  have h1 : ¬ 20 ≤ i := by omega
  have h2 : 20 + i - 20 = i := by omega
  simp only [h1, h2, hi, decide_false, Bool.false_and, Bool.or_false, true_and, decide_true]
  cases S.testBit i <;> simp

lemma cv_wf {m : ℕ} (hm : m ≤ 20) {t : List Slot} (hw : ∀ x ∈ t, ∃ s, x.2.2 = prod s x.1 x.2.1 m) :
    WF m (t.map cv) := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨tg, e⟩ := hw s hs
  refine ⟨fun S hS h => ?_, fun i => testBit_low _ _⟩
  change s.2.2.testBit (S + 64) = true
  rw [e, testBit_prod]
  refine ⟨hS, fun i hi hk => ?_⟩
  have hw : ∀ j < 64, (cv s).1.testBit j = (Nat.lor (Nat.xor s.1 (Nat.land s.1 s.2.1))
      (Nat.shiftLeft s.2.1 20)).testBit j := by
    intro j hj
    rw [cv, show ∀ a, Nat.mod a E64 = a % 2 ^ 64 from fun _ => rfl, Nat.testBit_mod_two_pow]
    simp [hj]
  have hz : ∀ j, (zof S).testBit j = true → (cv s).1.testBit j = true → False := by
    intro j h1 h2
    have h3 : (Nat.land (zof S) (cv s).1).testBit j = true := by rw [testBit_land, h1, h2]; rfl
    rw [h, Nat.zero_testBit] at h3
    exact absurd h3 (by simp)
  obtain ⟨z1, z2⟩ := testBit_zof S i (by omega)
  cases hy : s.2.1.testBit i
  · by_contra hc
    refine hz i (by rw [z1]; simpa using hc) ?_
    rw [hw i (by omega), testBit_lor, testBit_xor', testBit_land, hk, hy]; rfl
  · refine z2 ?_
    by_contra hc
    refine hz (20 + i) (by simpa using hc) ?_
    rw [hw _ (by omega), testBit_lor, testBit_shl, show 20 + i - 20 = i by omega, hy]
    simp

structure Ctx (G : SimpleGraph (Fin 21)) (v : Fin 21) (d : ℕ) : Prop where
  tri : Tri G
  mtf : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z
  max : ∀ x, G.degree x ≤ 7
  min : ∀ x, d ≤ G.degree x
  noemb : ¬ ∃ h : ℕ → Fin 21, (∀ i < 11, ∀ j < 11, h i = h j → i = j) ∧
    ∀ i j, NA TR 11 i j → ¬ G.Adj (h i) (h j)
  noind : ¬ ∃ h : ℕ → Fin 21, (∀ i < 8, ∀ j < 8, h i = h j → i = j) ∧
    ∀ i j, NA R8 8 i j → ¬ G.Adj (h i) (h j)

structure Cfg (G : SimpleGraph (Fin 21)) (v : Fin 21) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 21) : Prop
    extends Base G m g f where
  ne : ∀ i < m, f i ≠ v
  nv : ∀ i < m, ¬ G.Adj v (f i)
  surj : ∀ x, x ≠ v → ¬ G.Adj v x → ∃ i < m, f i = x

structure Sel (G : SimpleGraph (Fin 21)) (v : Fin 21) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 21)
    (us : List (Fin 21)) (C : List ℕ) : Prop where
  cfg : Cfg G v m g f
  nodup : us.Nodup
  adj : ∀ u ∈ us, G.Adj v u
  cones : us.map (cone G m f) = C

section
variable {G : SimpleGraph (Fin 21)} {v : Fin 21} {m : ℕ} {g : List ℕ}

noncomputable def rest (G : SimpleGraph (Fin 21)) (v : Fin 21) (us : List (Fin 21)) : Finset (Fin 21) :=
  G.neighborFinset v \ us.toFinset

lemma mem_rest {us : List (Fin 21)} {u : Fin 21} : u ∈ rest G v us ↔ G.Adj v u ∧ u ∉ us := by
  simp [rest]

lemma rest_cons {us : List (Fin 21)} {u : Fin 21} : rest G v (u :: us) = (rest G v us).erase u := by
  ext w; simp only [mem_rest, Finset.mem_erase, List.mem_cons]; tauto

variable (G v m g) in
def VT (C : List ℕ) (t : List WS) : Prop :=
  ∀ f us, Sel G v m g f us C → FactW (cone G m f) (rest G v us) t

variable (G v m g) in
def KO (C : List ℕ) (K : ℕ) : Prop :=
  ∀ f us, Sel G v m g f us C → ∀ u ∈ rest G v us, ¬ Mem K (cone G m f u)

variable (G v m g) in
def FO (C : List ℕ) (ts : List (List WS)) : Prop := ∀ t ∈ ts, VT G v m g C t ∧ WF m t

lemma mem_lor {A B S : ℕ} : Mem (Nat.lor A B) S ↔ Mem A S ∨ Mem B S := by
  rw [Mem, testBit_lor, Bool.or_eq_true]; rfl

lemma mem_minus {A B S : ℕ} : Mem (minus A B) S ↔ Mem A S ∧ ¬ Mem B S := by
  rw [Mem, testBit_minus, Bool.and_eq_true, Mem, Mem]; simp

lemma mem_land {A B S : ℕ} : Mem (Nat.land A B) S ↔ Mem A S ∧ Mem B S := by
  rw [Mem, testBit_land, Bool.and_eq_true]; rfl

lemma mem_tag {A t S : ℕ} : Mem (Nat.xor A (Nat.mod t E64)) S ↔ Mem A S := by
  rw [Mem, testBit_tag]; rfl

lemma KO.lor {C : List ℕ} {K K' : ℕ} (h : KO G v m g C K) (h' : KO G v m g C K') :
    KO G v m g C (Nat.lor K K') := fun f us hs u hu hm =>
  (mem_lor.mp hm).elim (h f us hs u hu) (h' f us hs u hu)

def Below (G : SimpleGraph (Fin 21)) (v : Fin 21) (m : ℕ) (g : List ℕ) (U C : List ℕ) : Prop :=
  ∀ f us, Sel G v m g f us C → ∃ us', Sel G v m g f us' U ∧ rest G v us ⊆ rest G v us'

lemma KO.below {U C : List ℕ} {K : ℕ} (h : KO G v m g U K) (hb : Below G v m g U C) : KO G v m g C K := by
  intro f us hs u hu
  obtain ⟨us', h1, h2⟩ := hb f us hs
  exact h f us' h1 u (h2 hu)

lemma sel_perm {f : ℕ → Fin 21} {us : List (Fin 21)} {C C' : List ℕ} (h : Sel G v m g f us C)
    (p : C.Perm C') : ∃ us', Sel G v m g f us' C' ∧ rest G v us' = rest G v us := by
  have key : ∀ {C C' : List ℕ}, C.Perm C' → ∀ us : List (Fin 21), us.map (cone G m f) = C →
      ∃ us' : List (Fin 21), us'.Perm us ∧ us'.map (cone G m f) = C' := by
    intro C C' p
    induction p with
    | nil => exact fun us h => ⟨us, List.Perm.refl _, h⟩
    | cons S _ ih =>
      intro us h
      cases us with
      | nil => simp at h
      | cons u us =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨us', h1, h2⟩ := ih us h.2
        exact ⟨u :: us', h1.cons u, by rw [List.map_cons, h.1, h2]⟩
    | swap a b l =>
      intro us h
      match us, h with
      | u :: w :: us, h =>
        simp only [List.map_cons, List.cons.injEq] at h
        exact ⟨w :: u :: us, List.Perm.swap _ _ _, by simp [h.1, h.2.1, h.2.2]⟩
    | trans _ _ ih1 ih2 =>
      intro us h
      obtain ⟨us1, h1, h2⟩ := ih1 us h
      obtain ⟨us2, h3, h4⟩ := ih2 us1 h2
      exact ⟨us2, h3.trans h1, h4⟩
  obtain ⟨us', h1, h2⟩ := key p us h.cones
  refine ⟨us', ⟨h.cfg, h1.nodup_iff.mpr h.nodup, fun u hu => h.adj u (h1.mem_iff.mp hu), h2⟩, ?_⟩
  ext w; simp only [mem_rest, h1.mem_iff]

lemma below_of_subperm {U C : List ℕ} (h : U.Subperm C) : Below G v m g U C := by
  have hV : C.Perm (C.diff U ++ U) :=
    ((List.subperm_append_diff_self_of_count_le fun x _ => h.count_le x).symm).trans List.perm_append_comm
  generalize C.diff U = V at hV
  intro f us hs
  obtain ⟨ws, h1, h2⟩ := sel_perm hs hV
  rw [← h2]
  clear hs h2 hV h
  induction V generalizing ws with
  | nil => exact ⟨ws, h1, subset_rfl⟩
  | cons S V ih =>
    obtain ⟨a, b, c, e⟩ := h1
    cases ws with
    | nil => simp at e
    | cons u ws =>
      simp only [List.cons_append, List.map_cons, List.cons.injEq] at e
      obtain ⟨us', h3, h4⟩ := ih ws ⟨a, (List.nodup_cons.mp b).2, fun w hw => c w (List.mem_cons_of_mem _ hw), e.2⟩
      refine ⟨us', h3, fun w hw => h4 ?_⟩
      rw [rest_cons] at hw
      exact Finset.mem_of_mem_erase hw

lemma sel_cons {C : List ℕ} {S : ℕ} {f : ℕ → Fin 21} {us : List (Fin 21)}
    (h : Sel G v m g f us (S :: C)) : ∃ us' u, Sel G v m g f us' C ∧ u ∈ rest G v us' ∧
      cone G m f u = S ∧ rest G v us = (rest G v us').erase u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases us with
  | nil => simp at h4
  | cons u us =>
    simp only [List.map_cons, List.cons.injEq] at h4
    rw [List.nodup_cons] at h2
    exact ⟨us, u, ⟨h1, h2.2, fun w hw => h3 w (List.mem_cons_of_mem _ hw), h4.2⟩,
      mem_rest.mpr ⟨h3 u List.mem_cons_self, h2.1⟩, h4.1, rest_cons⟩

lemma VT.res {C : List ℕ} {S : ℕ} {s : WS} {pre r : List WS} (h : VT G v m g C (pre ++ s :: r))
    (hw : WF m (pre ++ s :: r)) (hS : Nat.land (zof S) s.1 = 0) : VT G v m g (S :: C) (pre ++ r) := by
  intro f us hs
  obtain ⟨us', u, h1, h2, h3, h4⟩ := sel_cons hs
  rw [h4]
  refine (h f us' h1).perm List.perm_middle u h2 ?_
  exact (hw s (by simp)).1 _ (cone_lt G m f u) (by rw [h3]; exact hS)

lemma rapp_eq {α : Type} (pre : List WS) : ∀ r (K : List WS → α), rapp pre r K = K (pre.reverse ++ r) := by
  induction pre with
  | nil => exact fun r K => rfl
  | cons s pre ih =>
    intro r K
    change rapp pre (s :: r) K = _
    rw [ih]; simp

def StepOK (G : SimpleGraph (Fin 21)) (v : Fin 21) (m : ℕ) (g : List ℕ) (C : List ℕ) (F : Stp Bool) : Prop :=
  ∀ k acc K, F k acc K = true → ∃ k' acc', K k' acc' = true ∧
    (∀ Ct, Below G v m g C Ct → KO G v m g Ct k → KO G v m g Ct k') ∧ (FO G v m g C acc → FO G v m g C acc')

lemma resW_ok {C : List ℕ} {S : ℕ} (t : List WS) : ∀ pre, VT G v m g C (pre.reverse ++ t) →
    WF m (pre.reverse ++ t) → StepOK G v m g (S :: C) (resW (zof S) t pre) := by
  induction t with
  | nil => exact fun pre _ _ k acc K h => ⟨k, acc, h, fun _ _ h => h, id⟩
  | cons s r ih =>
    intro pre hv hw k acc K h
    have e : pre.reverse ++ s :: r = (s :: pre).reverse ++ r := by simp
    have ih := ih (s :: pre) (e ▸ hv) (e ▸ hw)
    rw [show resW (zof S) (s :: r) pre k acc K = (Nat.rec (hitW s r (resW (zof S) r))
      (fun _ _ pre => resW (zof S) r (s :: pre)) (Nat.land (zof S) s.1) : List WS → Stp Bool) pre k acc K
      from rfl] at h
    cases hz : Nat.land (zof S) s.1 with
    | succ n => rw [hz] at h; exact ih k acc K h
    | zero =>
      rw [hz] at h
      change hitW s r (resW (zof S) r) pre k acc K = true at h
      rw [hitW, rapp_eq] at h
      have hv' := hv.res hw hz
      have hw' : WF m (pre.reverse ++ r) := fun x hx => hw x (by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
      generalize pre.reverse ++ r = l at hv' hw' h
      match l, hv', hw', h with
      | [], _, _, h => exact ih k acc K h
      | [x], hv', hw', h =>
        change force _ (fun k' => resW (zof S) r (s :: pre) k' acc K) = true at h
        rw [force_eq] at h
        obtain ⟨k', acc', h1, h2, h3⟩ := ih _ acc K h
        refine ⟨k', acc', h1, fun Ct hb hk => h2 Ct hb fun f us hs u hu hm => ?_, h3⟩
        have hx : Mem (Nat.lor k x.2) (cone G m f u) := by
          rw [Mem, testBit_xor', (hw' x (by simp)).2, Bool.xor_false] at hm
          exact hm
        have hv'' : KO G v m g (S :: C) x.2 := fun f us hs u hu => hv' f us hs u hu
        exact (mem_lor.mp hx).elim (hk f us hs u hu) (hv''.below hb f us hs u hu)
      | x :: y :: l, hv', hw', h =>
        obtain ⟨k', acc', h1, h2, h3⟩ := ih k ((x :: y :: l) :: acc) K h
        refine ⟨k', acc', h1, h2, fun ha => h3 fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        exacts [⟨hv', hw'⟩, ha t ht]

lemma stepW_ok {C : List ℕ} {S : ℕ} (ts : List (List WS)) (h : FO G v m g C ts) :
    StepOK G v m g (S :: C) (stepW (zof S) ts) := by
  induction ts with
  | nil => exact fun k acc K h => ⟨k, acc, h, fun _ _ h => h, id⟩
  | cons t ts ih =>
    intro k acc K hK
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    obtain ⟨k1, a1, h3, h4, h5⟩ := resW_ok (S := S) t [] h1 h2 k acc _ hK
    obtain ⟨k2, a2, h6, h7, h8⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) k1 a1 K h3
    exact ⟨k2, a2, h6, fun Ct hb h => h7 Ct hb (h4 Ct hb h), h8 ∘ h5⟩

lemma stepB'_cons {α : Type} (Z Zr H : ℕ) (b : ℕ × List (List WS)) (bs : Fs) :
    (stepB' Z Zr H (b :: bs) : Stp α) = Nat.rec (stepB' Z Zr H bs)
      (fun _ _ k acc K => stepW Z b.2 k acc fun k acc => stepB' Z Zr H bs k acc K)
      (Nat.land (Nat.sub H (Nat.land Zr b.1)) H) := rfl

lemma stepB'_ok {C : List ℕ} {S : ℕ} (Zr H : ℕ) (bs : Fs) (h : ∀ b ∈ bs, FO G v m g C b.2) :
    StepOK G v m g (S :: C) (stepB' (zof S) Zr H bs) := by
  induction bs with
  | nil => exact fun k acc K h => ⟨k, acc, h, fun _ _ h => h, id⟩
  | cons b bs ih =>
    intro k acc K hK
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [stepB'_cons] at hK
    generalize Nat.land (Nat.sub H (Nat.land Zr b.1)) H = M at hK
    cases M with
    | zero => exact ih k acc K hK
    | succ n =>
      obtain ⟨k1, a1, h3, h4, h5⟩ := stepW_ok (S := S) b.2 (h b List.mem_cons_self) k acc _ hK
      obtain ⟨k2, a2, h6, h7, h8⟩ := ih k1 a1 K h3
      exact ⟨k2, a2, h6, fun Ct hb h => h7 Ct hb (h4 Ct hb h), h8 ∘ h5⟩

lemma stepB_ok {C : List ℕ} {S : ℕ} (bs : Fs) (h : ∀ b ∈ bs, FO G v m g C b.2) :
    StepOK G v m g (S :: C) (stepB (zof S) bs) := by
  have e : ∀ (A B : ℕ), (force A fun Zr => force B fun H => stepB' (zof S) Zr H bs : Stp Bool) =
      stepB' (zof S) A B bs := fun A B => by rw [force_eq, force_eq]
  unfold stepB
  rw [e]
  exact stepB'_ok _ _ bs h

lemma bundle_ok {C : List ℕ} {K : Fs → Bool} (ts : List (List WS)) (h : FO G v m g C ts) :
    ∀ W n cur acc, FO G v m g C cur → (∀ b ∈ acc, FO G v m g C b.2) → bundle ts W n cur acc K = true →
      ∃ bs, K bs = true ∧ ∀ b ∈ bs, FO G v m g C b.2 := by
  induction ts with
  | nil =>
    intro W n cur acc hc ha hK
    refine ⟨(W, cur) :: acc, hK, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    exacts [hc, ha b hb]
  | cons t ts ih =>
    have ih := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    have ht : FO G v m g C [t] := fun x hx => by
      rw [List.mem_singleton] at hx; subst hx; exact h _ List.mem_cons_self
    intro W n cur acc hc ha hK
    have fold : ∀ (F : ℕ → ℕ → Bool) (l : List WS) (V n : ℕ),
        (List.rec F (fun s _ ih2 V v =>
          force (Nat.land (Nat.add (Nat.shiftLeft V 48) s.1) (Nat.sub (Nat.pow 2 384) 1)) fun V' =>
          force (Nat.succ v) (ih2 V')) l : ℕ → ℕ → Bool) V n = true → ∃ V' n', F V' n' = true := by
      intro F l
      induction l with
      | nil => exact fun V n h => ⟨V, n, h⟩
      | cons s l ihl =>
        intro V n h
        change force _ (fun V' => force _ _) = true at h
        rw [force_eq, force_eq] at h
        exact ihl _ _ h
    obtain ⟨V, n', h1⟩ := fold _ t W n hK
    rw [brec_eq] at h1
    split_ifs at h1
    · obtain ⟨V', n'', h2⟩ := fold _ t _ _ h1
      refine ih V' n'' [t] ((W, cur) :: acc) ht (fun b hb => ?_) h2
      rcases List.mem_cons.mp hb with rfl | hb
      exacts [hc, ha b hb]
    · refine ih V n' (t :: cur) acc (fun x hx => ?_) ha h1
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [h _ List.mem_cons_self, hc x hx]

variable (G v m g) in
def MOK (U : ℕ → ℕ → List ℕ) : Memo → Prop
  | .nil => True
  | .leaf a b k r => KO G v m g (U a b) k ∧ FO G v m g (U a b) r
  | .node l r => MOK U l ∧ MOK U r

lemma look_sound {U : ℕ → ℕ → List ℕ} {a b : ℕ} {K : ℕ → List (List WS) → Bool} {no : Bool} (T : Memo) :
    ∀ x, MOK G v m g U T → look a b T x K no = true →
      no = true ∨ ∃ k r, (KO G v m g (U a b) k ∧ FO G v m g (U a b) r) ∧ K k r = true := by
  induction T with
  | nil => exact fun _ _ h => Or.inl h
  | leaf a' b' k r =>
    intro x hT h
    rw [show look a b (.leaf a' b' k r) x K no = Bool.rec no (Bool.rec no (K k r) (Nat.beq b' b))
      (Nat.beq a' a) from rfl, brec_eq, brec_eq] at h
    split_ifs at h with h1 h2
    · obtain rfl := Nat.eq_of_beq_eq_true h1
      obtain rfl := Nat.eq_of_beq_eq_true h2
      exact Or.inr ⟨k, r, hT, h⟩
    all_goals exact Or.inl h
  | node l r ihl ihr =>
    intro x hT h
    rw [show look a b (.node l r) x K no = force (Nat.div x 2) fun x' =>
      Bool.rec (look a b l x' K no) (look a b r x' K no) (tb x 0) from rfl, force_eq, brec_eq] at h
    split_ifs at h
    exacts [ihr _ hT.2 h, ihl _ hT.1 h]

lemma ins_sound {U : ℕ → ℕ → List ℕ} {a b k : ℕ} {r : List (List WS)}
    (hL : KO G v m g (U a b) k ∧ FO G v m g (U a b) r) (d : ℕ) : ∀ x T (K : Memo → Bool),
    MOK G v m g U T → ins a b k r d x T K = true → ∃ T', MOK G v m g U T' ∧ K T' = true := by
  induction d with
  | zero => exact fun x T K _ h => ⟨.leaf a b k r, hL, h⟩
  | succ d ih =>
    intro x T K hT h
    have e : ins a b k r (d + 1) x T K = force (Nat.div x 2) fun x' => Memo.rec
      (Bool.rec (ins a b k r d x' .nil fun a => K (.node a .nil))
        (ins a b k r d x' .nil fun a => K (.node .nil a)) (tb x 0))
      (fun _ _ _ _ => K T)
      (fun l q _ _ => Bool.rec (ins a b k r d x' l fun a => K (.node a q))
        (ins a b k r d x' q fun a => K (.node l a)) (tb x 0)) T := rfl
    rw [e, force_eq] at h
    cases T with
    | nil =>
      simp only [brec_eq] at h
      split_ifs at h
      · obtain ⟨a, h1, h2⟩ := ih _ .nil _ trivial h
        refine ⟨.node .nil a, ?_, h2⟩
        exact ⟨trivial, h1⟩
      · obtain ⟨a, h1, h2⟩ := ih _ .nil _ trivial h
        refine ⟨.node a .nil, ?_, h2⟩
        exact ⟨h1, trivial⟩
    | leaf a' b' k' r' => exact ⟨.leaf a' b' k' r', hT, h⟩
    | node l q =>
      simp only [brec_eq] at h
      split_ifs at h
      · obtain ⟨a, h1, h2⟩ := ih _ q _ hT.2 h
        refine ⟨.node l a, ?_, h2⟩
        exact ⟨hT.1, h1⟩
      · obtain ⟨a, h1, h2⟩ := ih _ l _ hT.1 h
        refine ⟨.node a q, ?_, h2⟩
        exact ⟨h1, hT.2⟩

lemma KO.zero {C : List ℕ} : KO G v m g C 0 := fun f us _ u _ h => by simp [Mem] at h

lemma fetch_sound {U : ℕ → ℕ → List ℕ} {n a b x : ℕ} {st : Stp Bool} (hs : StepOK G v m g (U a b) st)
    {T : Memo} (hT : MOK G v m g U T) {K : ℕ → List (List WS) → Memo → Bool}
    (h : fetch n a b x st T K = true) : ∃ k r T', (KO G v m g (U a b) k ∧ FO G v m g (U a b) r) ∧
      MOK G v m g U T' ∧ K k r T' = true := by
  rcases look_sound T x hT h with h | ⟨k, r, h1, h2⟩
  · obtain ⟨k, r, h1, h2, h3⟩ := hs 0 [] _ h
    have hL := And.intro (h2 _ (fun f us hs => ⟨us, hs, subset_rfl⟩) KO.zero) (h3 (by intro t ht; simp at ht))
    obtain ⟨T', h4, h5⟩ := ins_sound hL n x T _ hT h1
    exact ⟨k, r, T', hL, h4, h5⟩
  · exact ⟨k, r, T, h1, hT, h2⟩

lemma sub_sound {Ct : List ℕ} (L : List ℕ) : ∀ (U : List ℕ) r k (K : ℕ → Bool), FO G v m g U r →
    (L ++ U).Subperm Ct → KO G v m g Ct k → sub L r k K = true →
      ∃ k', K k' = true ∧ KO G v m g Ct k' := by
  induction L with
  | nil => exact fun U r k K _ _ hk h => ⟨k, h, hk⟩
  | cons o L ih =>
    intro U r k K hr hU hk h
    cases r with
    | nil => exact ⟨k, h, hk⟩
    | cons t ts =>
      have hU' : (L ++ o :: U).Subperm Ct := List.perm_middle.subperm.trans hU
      have hoU : (o :: U).Subperm Ct := ((List.sublist_append_right L (o :: U)).subperm).trans hU'
      obtain ⟨k1, h1, h2⟩ := ih U (t :: ts) k
        (fun k => force (zof o) fun Z => stepW Z (t :: ts) k [] fun k' r' => sub L r' k' K) hr
        (((List.sublist_cons_self o (L ++ U)).subperm).trans hU) hk h
      rw [force_eq] at h1
      obtain ⟨k2, r2, h3, h4, h5⟩ := stepW_ok (S := o) (t :: ts) hr k1 [] _ h1
      exact ih (o :: U) r2 k2 K (h5 (by intro t ht; simp at ht)) hU' (h4 Ct (below_of_subperm hoU) h2) h3

def two (a b : ℕ) : List ℕ := [a, b]

lemma olds_sound {S : ℕ} {r : List (List WS)} (hr : FO G v m g [S] r) {Ct : List ℕ} (C : List ℕ) :
    ∀ k T (K : ℕ → Memo → Bool), (C ++ [S]).Subperm Ct → KO G v m g Ct k → MOK G v m g two T →
      olds S r C k T K = true → ∃ k' T', K k' T' = true ∧ KO G v m g Ct k' ∧ MOK G v m g two T' := by
  induction C with
  | nil => exact fun k T K _ hk hT h => ⟨k, T, h, hk, hT⟩
  | cons o L ih =>
    intro k T K hC hk hT h
    rw [show olds S r (o :: L) k T K = force (zof o) fun Z =>
      fetch 28 o S (Nat.add S (Nat.mul 16384 o)) (stepW Z r) T fun k2 r2 T' =>
        force (Nat.xor (Nat.lor k k2) (Nat.mod (Nat.add S (Nat.mul 16384 o)) E64)) fun k' =>
          sub L r2 k' fun k'' => olds S r L k'' T' K from rfl, force_eq] at h
    obtain ⟨k2, r2, T', ⟨h1, h2⟩, h3, h4⟩ := fetch_sound (U := two) (a := o) (b := S) (stepW_ok r hr) hT h
    rw [force_eq] at h4
    have hC' : (L ++ [o, S]).Subperm Ct := List.perm_middle.subperm.trans hC
    have hoS : [o, S].Subperm Ct := ((List.sublist_append_right L [o, S]).subperm).trans hC'
    obtain ⟨k3, h5, h6⟩ := sub_sound L [o, S] r2 _ _ h2 hC' (fun f us hs u hu hm =>
      (hk.lor (h1.below (below_of_subperm hoS))) f us hs u hu (mem_tag.mp hm)) h4
    exact ih k3 T' K (((List.sublist_cons_self o (L ++ [S])).subperm).trans hC) h6 h3 h5

variable (g m) in
def TWC (C : List ℕ) (tw : List Tw) : Prop :=
  ∀ t ∈ tw, TwW g m t ∧ ∀ S ∈ C, S.testBit t.1 = S.testBit t.2.1

lemma land_shr_one (S a : ℕ) : Nat.land (Nat.shiftRight S a) 1 = (S.testBit a).toNat := by
  rw [show Nat.land (Nat.shiftRight S a) 1 = (S >>> a) &&& 1 from rfl, Nat.and_one_is_mod,
    Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (S / 2 ^ a) with h | h <;> simp [h]

lemma twF_sound {S : ℕ} {C : List ℕ} {K : List Tw → Bool} (tw : List Tw) (h : TWC m g C tw) :
    ∀ acc, TWC m g (S :: C) acc → twF S tw acc K = true → ∃ tw', K tw' = true ∧ TWC m g (S :: C) tw' := by
  induction tw with
  | nil => exact fun acc ha hK => ⟨acc, hK, ha⟩
  | cons t tw ih =>
    intro acc ha hK
    have ih := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    rw [show twF S (t :: tw) acc K = Bool.rec (twF S tw acc K) (twF S tw (t :: acc) K)
      (Nat.beq (Nat.land (Nat.shiftRight S t.1) 1) (Nat.land (Nat.shiftRight S t.2.1) 1)) from rfl,
      brec_eq] at hK
    split_ifs at hK with hb
    · refine ih _ (fun t' ht' => ?_) hK
      rcases List.mem_cons.mp ht' with rfl | ht'
      · refine ⟨(h _ List.mem_cons_self).1, fun S' hS' => ?_⟩
        rcases List.mem_cons.mp hS' with rfl | hS'
        · have := Nat.eq_of_beq_eq_true hb
          rw [land_shr_one, land_shr_one] at this
          revert this
          cases S'.testBit t'.1 <;> cases S'.testBit t'.2.1 <;> simp
        · exact (h _ List.mem_cons_self).2 S' hS'
      · exact ha t' ht'
    · exact ih _ ha hK

lemma Sel.swap {f : ℕ → Fin 21} {us : List (Fin 21)} {C : List ℕ} (hs : Sel G v m g f us C)
    (hsym : ∀ i < m, ∀ j < m, (nth g i).testBit j = (nth g j).testBit i) {a b : ℕ} (hab : a < b) (hb : b < m)
    (hr : nth g a = nth g b) (hC : ∀ S ∈ C, S.testBit a = S.testBit b) :
    Sel G v m g (f ∘ Equiv.swap a b) us C ∧
      ∀ u, SwR a b (cone G m f u) (cone G m (f ∘ Equiv.swap a b) u) := by
  have hm : ∀ i < m, Equiv.swap a b i < m := by
    intro i hi
    by_cases h1 : i = a
    · subst h1; rw [Equiv.swap_apply_left]; exact hb
    · by_cases h2 : i = b
      · subst h2; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
  have hsw : ∀ u, SwR a b (cone G m f u) (cone G m (f ∘ Equiv.swap a b) u) := by
    intro u i
    rw [Bool.eq_iff_iff, testBit_cone, testBit_cone]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hm i h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by have := hm _ h1; rwa [Equiv.swap_apply_self] at this, h2⟩
  have hrow : ∀ i < m, nth g (Equiv.swap a b i) = nth g i := by
    intro i _
    by_cases h1 : i = a
    · subst h1; rw [Equiv.swap_apply_left, hr]
    · by_cases h2 : i = b
      · subst h2; rw [Equiv.swap_apply_right, hr]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, hs.nodup, hs.adj, ?_⟩, hsw⟩
  · intro i hi j hj h
    exact (Equiv.swap a b).injective (hs.cfg.inj _ (hm i hi) _ (hm j hj) h)
  · intro i hi j hj hij h
    refine hs.cfg.nadj _ (hm i hi) _ (hm j hj) (fun h => hij ((Equiv.swap a b).injective h)) ?_
    rw [hrow i hi, hsym _ hi _ (hm j hj), hrow j hj, hsym _ hj _ hi]
    exact h
  · exact fun i hi => hs.cfg.ne _ (hm i hi)
  · exact fun i hi => hs.cfg.nv _ (hm i hi)
  · intro x h1 h2
    obtain ⟨i, hi, rfl⟩ := hs.cfg.surj x h1 h2
    exact ⟨Equiv.swap a b i, hm i hi, by simp⟩
  · rw [← hs.cones]
    refine List.map_congr_left fun u hu => Nat.eq_of_testBit_eq fun i => ?_
    rw [hsw u i]
    have hu' : cone G m f u ∈ C := by rw [← hs.cones]; exact List.mem_map_of_mem hu
    by_cases h1 : i = a
    · subst h1; rw [Equiv.swap_apply_left, hC _ hu']
    · by_cases h2 : i = b
      · subst h2; rw [Equiv.swap_apply_right, hC _ hu']
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

def Sym (m : ℕ) (g : List ℕ) : Prop := ∀ i < m, ∀ j < m, (nth g i).testBit j = (nth g j).testBit i

lemma KO.clos (hsym : Sym m g) {C : List ℕ} {tw : List Tw} (ht : TWC m g C tw) {K : ℕ}
    (h : KO G v m g C K) : KO G v m g C (clos tw K) := by
  intro f us hs u hu hc
  refine clos_sound (B := fun S => ∀ f us, Sel G v m g f us C → ∀ u ∈ rest G v us, cone G m f u ≠ S)
    tw (fun t h => (ht t h).1) ?_ K ?_ _ (cone_lt G m f u) hc f us hs u hu rfl
  · intro t h1 S S' _ _ hsw hB f us hs u hu he
    obtain ⟨h2, h3⟩ := hs.swap hsym (ht t h1).1.ab (ht t h1).1.bm (ht t h1).1.row (ht t h1).2
    refine hB _ us h2 u hu (Nat.eq_of_testBit_eq fun i => ?_)
    rw [h3 u i, he, hsw, Equiv.swap_apply_self]
  · exact fun S _ hS f us hs u hu he => h f us hs u hu (he ▸ hS)

lemma mem_orb {tw : List Tw} {C : List ℕ} (ht : TWC m g C tw) {S : ℕ} {B : ℕ → Prop}
    (hB : ∀ t ∈ tw, ∀ S S', S < 2 ^ m → S' < 2 ^ m → SwR t.1 t.2.1 S S' → B S → B S') (h : B S) :
    ∀ S' < 2 ^ m, Mem (orb tw S) S' → B S' := by
  refine clos_sound tw (fun t h => (ht t h).1) hB _ fun S' _ hS' => ?_
  rw [testBit_lor, testBit_low, Bool.or_false, testBit_pow2, decide_eq_true_eq] at hS'
  obtain rfl : S = S' := by have : S + 64 = S' + 64 := hS'; omega
  exact h

lemma testBit_aU (x : ℕ) (C : List ℕ) : ∀ a i, (aU x C a).testBit i = true →
    a.testBit i = true ∨ ∃ S ∈ C, S.testBit x = true ∧ S.testBit i = true := by
  induction C with
  | nil => exact fun a i h => Or.inl h
  | cons S C ih =>
    intro a i h
    rw [show aU x (S :: C) a = Bool.rec (aU x C a) (aU x C (Nat.lor a S)) (tb S x) from rfl, brec_eq,
      tb_eq] at h
    split_ifs at h with h1
    · rcases ih _ i h with h2 | ⟨T, h2, h3⟩
      · rw [testBit_lor, Bool.or_eq_true] at h2
        rcases h2 with h2 | h2
        exacts [Or.inl h2, Or.inr ⟨S, List.mem_cons_self, h1, h2⟩]
      · exact Or.inr ⟨T, List.mem_cons_of_mem _ h2, h3⟩
    · rcases ih _ i h with h2 | ⟨T, h2, h3⟩
      exacts [Or.inl h2, Or.inr ⟨T, List.mem_cons_of_mem _ h2, h3⟩]

lemma cnt_eq (p : ℕ → Bool) (n : ℕ) : cnt p n = ((Finset.range n).filter fun i => p i = true).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show cnt p (n + 1) = Bool.rec (cnt p n) (Nat.succ (cnt p n)) (p n) from rfl, brec_eq,
      Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp [ih]

lemma cP_cons (x S : ℕ) (C : List ℕ) :
    cP x (S :: C) = Bool.rec (cP x C) (Nat.succ (cP x C)) (tb S x) := rfl

lemma degB_eq {α : Type} (x : ℕ) (C : List ℕ) (K : ℕ → α) : degB g m x C K = K (dB g m x C) := by
  have key : ∀ (C : List ℕ) a b (K : ℕ → ℕ → α), around x C a b K = K (aU x C a) (b + cP x C) := by
    intro C
    induction C with
    | nil => exact fun a b K => rfl
    | cons S C ih =>
      intro a b K
      rw [show around x (S :: C) a b K = Bool.rec (around x C a b K) (force (Nat.lor a S) fun a' =>
        force (Nat.succ b) fun b' => around x C a' b' K) (tb S x) from rfl,
        show aU x (S :: C) a = Bool.rec (aU x C a) (aU x C (Nat.lor a S)) (tb S x) from rfl, cP_cons,
        force_eq, force_eq, ih, ih]
      cases tb S x
      · rfl
      · change K _ (Nat.succ b + cP x C) = K _ (b + Nat.succ (cP x C))
        rw [Nat.succ_add_eq_add_succ]
  rw [degB, key, force_eq, force_eq, Nat.zero_add]; rfl

lemma dB_eq (x : ℕ) (C : List ℕ) : dB g m x C =
    cnt (tb (minus (nth g x) (aU x C 0))) m + C.countP fun S => S.testBit x := by
  have : ∀ C : List ℕ, cP x C = C.countP fun S => S.testBit x := by
    intro C
    induction C with
    | nil => rfl
    | cons S C ih =>
      rw [List.countP_cons, ← ih, ← tb_eq, cP_cons]
      cases tb S x <;> rfl
  rw [← this]; rfl

lemma deg_le (tri : Tri G) {f : ℕ → Fin 21} {us : List (Fin 21)} {C : List ℕ} (hs : Sel G v m g f us C)
    {x : ℕ} (hx : x < m) : G.degree (f x) ≤
      dB g m x C + ((rest G v us).filter fun u => (cone G m f u).testBit x = true).card := by
  let A : Finset (Fin 21) := ((Finset.range m).filter fun i =>
    tb (minus (nth g x) (aU x C 0)) i = true).image f
  let B : Finset (Fin 21) := us.toFinset.filter fun u => (cone G m f u).testBit x = true
  let D : Finset (Fin 21) := (rest G v us).filter fun u => (cone G m f u).testBit x = true
  have hsub : G.neighborFinset (f x) ⊆ A ∪ B ∪ D := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    by_cases hv : G.Adj v y
    · have hc : (cone G m f y).testBit x = true := testBit_cone.mpr ⟨hx, hy.symm⟩
      by_cases hu : y ∈ us
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [B, hu, hc]))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_rest.mpr ⟨hv, hu⟩, hc⟩)
    · have hne : y ≠ v := by rintro rfl; exact hs.cfg.nv x hx hy.symm
      obtain ⟨j, hj, rfl⟩ := hs.cfg.surj y hne hv
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩))
      rw [Finset.mem_filter, Finset.mem_range, tb_eq, testBit_minus]
      have hxj : x ≠ j := by rintro rfl; exact G.irrefl hy
      refine ⟨hj, ?_⟩
      have h1 : (nth g x).testBit j = true := by
        by_contra h
        exact hs.cfg.nadj x hx j hj hxj (by simpa using h) hy
      have h2 : (aU x C 0).testBit j = false := by
        by_contra h
        rcases testBit_aU x C 0 j (by simpa using h) with h | ⟨S, h3, h4, h5⟩
        · simp at h
        · rw [← hs.cones, List.mem_map] at h3
          obtain ⟨u, -, rfl⟩ := h3
          exact tri u _ _ (testBit_cone.mp h4).2 (testBit_cone.mp h5).2 hy
      rw [h1, h2]; rfl
  have h1 : A.card ≤ cnt (tb (minus (nth g x) (aU x C 0))) m := by
    rw [cnt_eq]; exact Finset.card_image_le
  have h2 : B.card = C.countP fun S => S.testBit x := by
    rw [← hs.cones, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hs.nodup.filter _), List.toFinset_filter]
    rfl
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le (A ∪ B) D
  have h5 := Finset.card_union_le A B
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h3
  rw [dB_eq]
  change _ ≤ _ + D.card
  omega

variable (G v m g) in
def Cl (k : ℕ) (C : List ℕ) (c : ℕ) : Prop := ∀ f us, Sel G v m g f us C → (rest G v us).card = k →
  (∀ u ∈ rest G v us, Mem c (cone G m f u)) → False

def one (a _ : ℕ) : List ℕ := [a]

variable (G v m g) in
def Nice (T T2 : Memo) : Prop := MOK G v m g one T ∧ MOK G v m g two T2

variable (G v m g) in
def NdOK (k : ℕ) (nd : Nd) : Prop := ∀ C tw kl c D T T2 (K : Cont), nd C tw kl c D T T2 K = true →
  TWC m g C tw → KO G v m g C kl → Nice G v m g T T2 →
  Cl G v m g k C c ∧ ∃ D' T' T2', Nice G v m g T' T2' ∧ K D' T' T2' = true

variable (G v m g) in
def ChOK (k : ℕ) (C : List ℕ) (rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool) : Prop :=
  ∀ S c D T T2 (K : Cont), Nice G v m g T T2 → rc S c D T T2 K = true →
    Cl G v m g k (S :: C) c ∧ ∃ D' T' T2', Nice G v m g T' T2' ∧ K D' T' T2' = true

lemma child_sound {k : ℕ} {nd : Nd} (hnd : NdOK G v m g k nd) {fs : Fs} (hf : ∀ b ∈ fs, FO G v m g [] b.2)
    {C : List ℕ} {tw : List Tw} (htw : TWC m g C tw) : ChOK G v m g k C (child m fs nd C tw) := by
  intro S c D T T2 K hT h
  rw [child, force_eq] at h
  obtain ⟨k0, r, T', ⟨h1, h2⟩, h3, h4⟩ := fetch_sound (U := one) (a := S) (b := 0) (stepB_ok fs hf) hT.1 h
  have hp : (C ++ [S]).Subperm (S :: C) := (List.perm_append_comm (l₁ := C) (l₂ := [S])).subperm
  have hS : [S].Subperm (S :: C) := ((List.sublist_append_right C [S]).subperm).trans hp
  obtain ⟨kl', T2', h5, h6, h7⟩ := olds_sound (S := S) h2 C k0 T2 _ hp
    (h1.below (below_of_subperm hS)) hT.2 h4
  obtain ⟨tw', h8, h9⟩ := twF_sound tw htw [] (by intro t ht; simp at ht) h5
  exact hnd _ _ _ _ _ _ _ _ h8 h9 h6 ⟨h3, h7⟩

lemma Cl.imp {k : ℕ} {C : List ℕ} {S c : ℕ} (h : Cl G v m g k (S :: C) c) {f : ℕ → Fin 21}
    {us : List (Fin 21)} (hs : Sel G v m g f us C) (hc : (rest G v us).card = k + 1)
    (hcc : ∀ u ∈ rest G v us, Mem c (cone G m f u)) : ∀ u ∈ rest G v us, cone G m f u ≠ S := by
  intro u hu he
  refine h f (u :: us) ⟨hs.cfg, List.nodup_cons.mpr ⟨(mem_rest.mp hu).2, hs.nodup⟩, ?_, ?_⟩ ?_ ?_
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    exacts [(mem_rest.mp hu).1, hs.adj w hw]
  · rw [List.map_cons, hs.cones, he]
  · rw [rest_cons, Finset.card_erase_of_mem hu, hc]; rfl
  · intro w hw
    rw [rest_cons] at hw
    exact hcc w (Finset.mem_of_mem_erase hw)

lemma empty_td {td S : ℕ} (h : Nat.ble td 18446744073709551615 = true) : ¬ Mem td S := by
  intro hm
  have h1 : 2 ^ (S + 64) ≤ td := Nat.ge_two_pow_of_testBit hm
  have h2 : 2 ^ 64 ≤ 2 ^ (S + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : td ≤ 18446744073709551615 := Nat.ble_eq.mp h
  norm_num at h2
  omega

lemma loop_sound (hsym : Sym m g) {k : ℕ} {C : List ℕ} {tw : List Tw} (ht : TWC m g C tw)
    {rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool} {K : Cont} (hrc : ChOK G v m g k C rc) (n : ℕ) :
    ∀ td c D T T2, Nice G v m g T T2 → loop tw rc K n td c D T T2 = true →
      (∀ f us, Sel G v m g f us C → (rest G v us).card = k + 1 →
        (∀ u ∈ rest G v us, Mem c (cone G m f u)) → ∀ u ∈ rest G v us, ¬ Mem td (cone G m f u)) ∧
      ∃ D' T' T2', Nice G v m g T' T2' ∧ K D' T' T2' = true := by
  induction n with
  | zero => intro td c D T T2 _ h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro td c D T T2 hT h
    rw [show loop tw rc K (n + 1) td c D T T2 = Bool.rec
      (force (top td) fun S => rc S c D T T2 fun D' T' T2' =>
        Bool.rec false (force (orb tw S) fun O => force (minus td O) fun td' =>
          force (minus c O) fun c' => loop tw rc K n td' c' D' T' T2') (Nat.beq (clos tw c) c))
      (K D T T2) (Nat.ble td 18446744073709551615) from rfl, brec_eq] at h
    split_ifs at h with h0
    · exact ⟨fun _ _ _ _ _ _ _ => empty_td h0, D, T, T2, hT, h⟩
    rw [force_eq] at h
    generalize top td = S at h
    obtain ⟨h1, D1, T1, T21, hT1, h2⟩ := hrc S c D T T2 _ hT h
    rw [brec_true] at h2
    simp only [force_eq] at h2
    obtain ⟨hinv, h2⟩ := h2
    have hinv := Nat.eq_of_beq_eq_true hinv
    obtain ⟨h3, h4⟩ := ih _ _ _ _ _ hT1 h2
    refine ⟨?_, h4⟩
    have hO : ∀ f us, Sel G v m g f us C → (rest G v us).card = k + 1 →
        (∀ u ∈ rest G v us, Mem c (cone G m f u)) →
        ∀ u ∈ rest G v us, ¬ Mem (orb tw S) (cone G m f u) := by
      intro f us hs hc hcc u hu hO
      refine mem_orb (B := fun S => ∀ f us, Sel G v m g f us C → (rest G v us).card = k + 1 →
        (∀ u ∈ rest G v us, Mem c (cone G m f u)) → ∀ u ∈ rest G v us, cone G m f u ≠ S)
        ht ?_ (fun f us hs hc hcc => h1.imp hs hc hcc) _ (cone_lt G m f u) hO f us hs hc hcc u hu rfl
      intro t h1 S S' _ _ hsw hB f us hs hc hcc u hu he
      obtain ⟨h2, h3⟩ := hs.swap hsym (ht t h1).1.ab (ht t h1).1.bm (ht t h1).1.row (ht t h1).2
      refine hB _ us h2 hc (fun w hw => ?_) u hu (Nat.eq_of_testBit_eq fun i => ?_)
      · rw [← hinv]
        exact clos_complete tw (fun t h => (ht t h).1) c _ _ (cone_lt G m f w) (cone_lt _ _ _ _)
          ⟨t, h1, h3 w⟩ (hcc w hw)
      · rw [h3 u i, he, hsw, Equiv.swap_apply_self]
    intro f us hs hc hcc u hu hm
    exact h3 f us hs hc (fun w hw => mem_minus.mpr ⟨hcc w hw, hO f us hs hc hcc w hw⟩) u hu
      (mem_minus.mpr ⟨hm, hO f us hs hc hcc u hu⟩)

lemma node_sound (tri : Tri G) (hsym : Sym m g) {d : ℕ} (hd : ∀ x, d ≤ G.degree x) {vs : List ℕ}
    (hvs : ∀ x < m, ∀ S < 2 ^ m, S.testBit x = true → Mem (nth vs x) S) {fs : Fs}
    (hf : ∀ b ∈ fs, FO G v m g [] b.2) (k : ℕ) : NdOK G v m g k (node g m d vs fs k) := by
  induction k with
  | zero => intro C tw kl c D T T2 K h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro C tw kl c D T T2 K h htw hkl hT
    rw [show node g m d vs fs (k + 1) C tw kl c D T T2 K =
      Bool.rec (force (Nat.mod D (Nat.succ m)) fun x => force (Nat.div D (Nat.succ m)) fun D' =>
      degB g m x C fun b =>
      Bool.rec (K D' T T2)
        (Bool.rec false
          (force (clos tw kl) fun kl' => force (Nat.xor (minus c kl') (Nat.mod D' E64)) fun c' =>
           force (Bool.rec c' (Nat.land c' (nth vs x)) (Nat.ble (Nat.succ x) m)) fun td =>
            loop tw (child m fs (node g m d vs fs k) C tw) K 5000 td c' D' T T2)
          (Bool.rec true (Nat.ble (Nat.succ b) d) (Nat.ble (Nat.succ x) m)))
        (Bool.rec true (Nat.ble d (Nat.add b (Nat.succ k))) (Nat.ble (Nat.succ x) m)))
        false (Nat.beq D 1) from rfl, brec_eq] at h
    split_ifs at h
    rw [force_eq, force_eq, degB_eq] at h
    generalize Nat.mod D (Nat.succ m) = x at h
    generalize Nat.div D (Nat.succ m) = D' at h
    simp only [brec_eq, force_eq] at h
    have hloop := fun td h => loop_sound (G := G) (v := v) (K := K) hsym htw (child_sound ih hf htw) 5000 td
      (Nat.xor (minus c (clos tw kl)) (Nat.mod D' E64)) D' T T2 hT h
    have hcc' : ∀ f us, Sel G v m g f us C → (∀ u ∈ rest G v us, Mem c (cone G m f u)) →
        ∀ w ∈ rest G v us, Mem (Nat.xor (minus c (clos tw kl)) (Nat.mod D' E64)) (cone G m f w) :=
      fun f us hs hcc w hw => mem_tag.mpr (mem_minus.mpr ⟨hcc w hw, (hkl.clos hsym htw) f us hs w hw⟩)
    by_cases hxb : Nat.ble (Nat.succ x) m = true
    swap
    · simp only [if_neg hxb, if_true] at h
      obtain ⟨h4, h5⟩ := hloop _ h
      refine ⟨fun f us hs hc hcc => ?_, h5⟩
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (rest G v us).card by omega)
      exact h4 f us hs hc (hcc' f us hs hcc) u hu (hcc' f us hs hcc u hu)
    simp only [if_pos hxb] at h
    have hx : x < m := Nat.ble_eq.mp hxb
    by_cases h2 : Nat.ble d (Nat.add (dB g m x C) (Nat.succ k)) = true
    swap
    · -- the degree of vertex `x` is too small
      rw [if_neg h2] at h
      refine ⟨fun f us hs hc _ => ?_, D', T, T2, hT, h⟩
      have h4 := (hd (f x)).trans (deg_le tri hs hx)
      have h5 := Finset.card_filter_le (rest G v us) fun u => (cone G m f u).testBit x = true
      have h6 : ¬ d ≤ dB g m x C + (k + 1) := fun h => h2 (Nat.ble_eq.mpr h)
      omega
    rw [if_pos h2] at h
    by_cases h3 : Nat.ble (Nat.succ (dB g m x C)) d = true
    swap
    · rw [if_neg h3] at h
      exact absurd h Bool.false_ne_true
    rw [if_pos h3] at h
    obtain ⟨h4, h5⟩ := hloop _ h
    refine ⟨fun f us hs hc hcc => ?_, h5⟩
    have hlt : dB g m x C + 1 ≤ d := Nat.ble_eq.mp h3
    have h6 := (hd (f x)).trans (deg_le tri hs hx)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < ((rest G v us).filter fun u =>
      (cone G m f u).testBit x = true).card by omega)
    rw [Finset.mem_filter] at hu
    exact h4 f us hs hc (hcc' f us hs hcc) u hu.1
      (mem_land.mpr ⟨hcc' f us hs hcc u hu.1, hvs x hx _ (cone_lt G m f u) hu.2⟩)

end

lemma allB_iff {p : ℕ → Bool} {n : ℕ} : allB p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    rw [show allB p (n + 1) = Bool.rec false (allB p n) (p n) from rfl, brec_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      exacts [h2 i h, h1]
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

lemma symB_sound {g : List ℕ} {m : ℕ} (h : symB g m = true) : Sym m g := by
  have key : ∀ i < m, ∀ j < i, (nth g i).testBit j = (nth g j).testBit i := by
    intro i hi j hj
    have h1 := allB_iff.mp h i hi
    rw [force_eq] at h1
    have h2 := allB_iff.mp h1 j hj
    rw [tb_eq, tb_eq] at h2
    revert h2
    cases (nth g i).testBit j <;> cases (nth g j).testBit i <;> simp
  intro i hi j hj
  rcases lt_trichotomy i j with h1 | rfl | h1
  exacts [(key j hj i h1).symm, rfl, key i hi j h1]

lemma nth_rows (m : ℕ) (n : ℕ) : ∀ (G i : ℕ), i < n →
    nth ((Nat.rec (fun _ => []) (fun _ ih G =>
      Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: force (Nat.shiftRight G m) ih) n : ℕ → List ℕ) G) i =
    Nat.land (Nat.shiftRight G (m * i)) (Nat.sub (Nat.pow 2 m) 1) := by
  induction n with
  | zero => intro G i hi; omega
  | succ n ih =>
    intro G i hi
    have e : ∀ F : ℕ → List ℕ, (Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: force (Nat.shiftRight G m) F) =
        Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: F (Nat.shiftRight G m) := fun F => by rw [force_eq]
    refine (congrArg (fun l => nth l i) (e _)).trans ?_
    cases i with
    | zero => rfl
    | succ i =>
      refine (ih (Nat.shiftRight G m) i (by omega)).trans ?_
      congr 1
      change (G >>> m) >>> (m * i) = G >>> (m * (i + 1))
      rw [← Nat.shiftRight_add]
      congr 1; ring

lemma testBit_rows {G m i j : ℕ} (hi : i < m) (hj : j < m) :
    (nth (rowsOf G m) i).testBit j = G.testBit (m * i + j) := by
  rw [rowsOf, nth_rows m m G i hi, testBit_land, testBit_shr,
    show Nat.sub (Nat.pow 2 m) 1 = 2 ^ m - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [hj]

lemma na_symm : ∀ i j, NA TR 11 i j → NA TR 11 j i := by
  have key : ∀ i < 11, ∀ j < 11, (TR.getD i 0).testBit j = (TR.getD j 0).testBit i := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [← key i h1 j h2]; exact h4⟩

lemma na8 : ∀ i j, NA R8 8 i j → NA R8 8 j i := by
  have key : ∀ i < 8, R8.getD i 0 = 0 := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [key j h2, Nat.zero_testBit]⟩

section
variable {G : SimpleGraph (Fin 21)} {v : Fin 21} {m : ℕ} {g : List ℕ} {d : ℕ}

def No (G : SimpleGraph (Fin 21)) (R : List ℕ) (r : ℕ) : Prop := R.length = r ∧
  (∀ i j, NA R r i j → NA R r j i) ∧ ¬ ∃ h : ℕ → Fin 21, (∀ i < r, ∀ j < r, h i = h j → i = j) ∧
    ∀ i j, NA R r i j → ¬ G.Adj (h i) (h j)

lemma eok_fact (hG : Ctx G v d) {R : List ℕ} {r : ℕ} (hR : No G R r) {q : ℕ} {ps : List ℕ} {t : List Slot} (E : EOK R r true g m q ps t) :
    VT G v m g [] (t.map cv) := by
  intro f us hs
  refine cv_fact E.wf (fact_of t _ fun ws h1 h2 h3 => hR.2.2 ?_)
  have hadj : ∀ w ∈ ws, G.Adj v w := fun w hw => (mem_rest.mp (h2 w hw)).1
  obtain ⟨h, p1, p2, -⟩ := place hG.tri hR.2.1 E hs.cfg.toBase (v := v) ws (h3.length_eq.trans E.tlen) h1
    (fun _ => ⟨fun i hi => ⟨hs.cfg.ne i hi, hs.cfg.nv i hi⟩, fun u hu h => G.irrefl (h ▸ hadj u hu)⟩)
    (fun u hu i hi h => hs.cfg.nv i hi (h ▸ hadj u hu))
    (fun u hu w hw => hG.tri v u w (hadj u hu) (hadj w hw)) (fun s hs => forall₂_getD h3 s (by rw [E.tlen]; exact hs))
  exact ⟨h, p1, p2⟩

variable (G v m g) in
def Inv (k : ℕ) (ts : List (List Slot)) : Prop := KO G v m g [] k ∧ FO G v m g [] (ts.map fun t => t.map cv)

lemma facts_sound (hG : Ctx G v d) {R : List ℕ} {r : ℕ} (hR : No G R r) (hm : m < 20) (es : List EN) :
    ∀ k ts (K : ℕ → List (List Slot) → Bool), Inv G v m g k ts →
      facts (pats R r) r true g m es k ts K = true → ∃ k' ts', K k' ts' = true ∧ Inv G v m g k' ts' := by
  induction es with
  | nil => exact fun k ts K h h1 => ⟨k, ts, h1, h⟩
  | cons x es ih =>
    intro k ts K hI h
    rcases entry_spec (R := R) (n := r) hR.1 hm h with h | ⟨ps, t, E, h⟩
    · exact ih _ _ _ hI h
    have hF := eok_fact hG hR E
    have hw : WF m (t.map cv) := cv_wf hm.le E.wf
    match t, hF, hw, h with
    | [], _, _, h => exact ih _ _ _ hI h
    | [s], hF, hw, h =>
      change force _ (fun k' => facts (pats R r) r true g m es k' ts K) = true at h
      rw [force_eq] at h
      refine ih _ _ _ ⟨fun f us hs u hu hx => ?_, hI.2⟩ h
      exact (mem_lor.mp (mem_tag.mp hx)).elim (hI.1 f us hs u hu) (hF f us hs u hu)
    | s :: s' :: r', hF, hw, h =>
      refine ih _ _ _ ⟨hI.1, fun t ht => ?_⟩ h
      rw [List.map_cons] at ht
      rcases List.mem_cons.mp ht with rfl | ht
      exacts [⟨hF, hw⟩, hI.2 t ht]

lemma sizes_spec (i : ℕ) : (sizes i).length = 8 ∧ ∀ j < 8, ∀ S < 2 ^ i, cnt (tb S) i = j →
    (nth (sizes i) j).testBit S = true := by
  have aux : ∀ (p : ℕ) (l : List ℕ) (prev : ℕ),
      ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) l :
        ℕ → List ℕ) prev).length = l.length ∧ ∀ j < l.length,
      nth ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) l :
        ℕ → List ℕ) prev) j = Nat.lor (nth l j) (Nat.shiftLeft (nth (prev :: l) j) p) := by
    intro p l
    induction l with
    | nil => exact fun prev => ⟨rfl, fun j hj => by simp at hj⟩
    | cons x l ih =>
      intro prev
      obtain ⟨h1, h2⟩ := ih x
      refine ⟨by simpa using h1, fun j hj => ?_⟩
      cases j with
      | zero => rfl
      | succ j => exact h2 j (by simpa using hj)
  induction i with
  | zero =>
    refine ⟨rfl, fun j hj S hS h => ?_⟩
    obtain rfl : S = 0 := by simpa using hS
    obtain rfl : 0 = j := h
    rfl
  | succ i ih =>
    have e : sizes (i + 1) = (List.rec (fun _ => []) (fun x _ ih prev =>
        Nat.lor x (Nat.shiftLeft prev (Nat.pow 2 i)) :: ih x) (sizes i) : ℕ → List ℕ) 0 := by
      rw [show sizes (i + 1) = force (Nat.pow 2 i) fun p =>
        nfN ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x)
          (sizes i) : ℕ → List ℕ) 0) fun l => l from rfl, force_eq, nfN_eq]
    obtain ⟨h1, h2⟩ := aux (Nat.pow 2 i) (sizes i) 0
    rw [e]
    refine ⟨h1.trans ih.1, fun j hj S hS h => ?_⟩
    rw [h2 j (by rw [ih.1]; exact hj), testBit_lor, testBit_shl, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [show cnt (tb S) (i + 1) = Bool.rec (cnt (tb S) i) (Nat.succ (cnt (tb S) i)) (tb S i) from rfl,
      brec_eq, tb_eq] at h
    by_cases hlt : S < 2 ^ i
    · rw [if_neg (by rw [Nat.testBit_lt_two_pow hlt]; simp)] at h
      exact Or.inl (ih.2 j hj S hlt h)
    · obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hlt)
      have hT : T < 2 ^ i := by rw [pow_succ] at hS; omega
      rw [if_pos (by rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hT]; rfl)] at h
      have hc : cnt (tb (2 ^ i + T)) i = cnt (tb T) i := by
        rw [cnt_eq, cnt_eq]
        congr 1
        refine Finset.filter_congr fun x hx => ?_
        rw [tb_eq, tb_eq, Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hx)]
      rw [hc] at h
      obtain rfl : cnt (tb T) i + 1 = j := h
      refine Or.inr ⟨Nat.le_add_right _ _, ?_⟩
      rw [show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega]
      exact ih.2 _ (by omega) T hT rfl

lemma szUnion_spec (sz : List ℕ) (lo : ℕ) (hi : ℕ) : ∀ j, lo ≤ j → j < hi → ∀ S,
    (nth sz j).testBit S = true → (szUnion sz lo hi).testBit S = true := by
  induction hi with
  | zero => intro j _ hj; omega
  | succ hi ih =>
    intro j h1 h2 S h
    rw [show szUnion sz lo (hi + 1) = Bool.rec (szUnion sz lo hi) (Nat.lor (szUnion sz lo hi) (sz.getD hi 0))
      (Nat.ble lo hi) from rfl, brec_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | rfl
    · have := ih j h1 h3 S h
      split_ifs
      exacts [by rw [testBit_lor, this, Bool.true_or], this]
    · rw [if_pos (Nat.ble_eq.mpr h1), testBit_lor, ← nth_eq, h, Bool.or_true]

lemma closed_spec {S : ℕ} (n : ℕ) : ∀ c, Mem c S →
    (∀ y < n, ¬ Bad m (Nat.lor (nth g y) (Nat.pow 2 y)) 0 S) → Mem (closed g m n c) S := by
  induction n with
  | zero => exact fun c h _ => h
  | succ n ih =>
    intro c h h1
    rw [show closed g m (n + 1) c = force (minus c (prod (Nat.pow 7 n) (Nat.lor (nth g n) (Nat.pow 2 n)) 0 m))
      (closed g m n) from rfl, force_eq]
    refine ih _ ?_ fun y hy => h1 y (by omega)
    refine mem_minus.mpr ⟨h, fun hc => h1 n (by omega) ?_⟩
    rw [Mem, testBit_prod] at hc
    exact hc.2

lemma cone_card (hG : Ctx G v d) {f : ℕ → Fin 21} (hf : Cfg G v m g f) {u : Fin 21} (hu : G.Adj v u) :
    cnt (tb (cone G m f u)) m + 1 = G.degree u := by
  have e : G.neighborFinset u = insert v (((Finset.range m).filter fun i =>
      tb (cone G m f u) i = true).image f) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hw
      by_cases hv : w = v
      · exact Or.inl hv
      · obtain ⟨i, hi, rfl⟩ := hf.surj w hv (hG.tri u w v hw hu.symm |> fun h h' => h h'.symm)
        refine Or.inr ⟨i, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_range, tb_eq, testBit_cone]
        exact ⟨hi, hi, hw⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact hu.symm
      · rw [Finset.mem_filter, tb_eq, testBit_cone] at hi
        exact hi.2.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, e, Finset.card_insert_of_notMem, cnt_eq,
    Finset.card_image_of_injOn]
  · intro i hi j hj h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    exact hf.inj i hi.1 j hj.1 h
  · intro h
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp h
    exact hf.ne i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) h

lemma cone_start (hG : Ctx G v d) {f : ℕ → Fin 21} (hf : Cfg G v m g f) {u : Fin 21} (hu : G.Adj v u) :
    Mem (closed g m m (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes m) (d - 1) 7) 64)))
      (cone G m f u) := by
  have hc := cone_card hG hf hu
  have h1 := hG.max u
  have h2 := hG.min u
  have h0 := szUnion_spec (sizes m) (d - 1) 7 (cnt (tb (cone G m f u)) m) (by omega) (by omega) _
    ((sizes_spec m).2 (cnt (tb (cone G m f u)) m) (by omega) _ (cone_lt _ _ _ _) rfl)
  refine closed_spec m _ (mem_lor.mpr (Or.inr ?_)) fun y hy hb => ?_
  · rw [Mem, testBit_shl, Nat.add_sub_cancel, h0]; simp
  have h3 : ¬ G.Adj u (f y) := by
    intro h
    have := hb y hy (by rw [testBit_lor, testBit_pow2]; simp)
    rw [testBit_cone.mpr ⟨hy, h⟩, Nat.zero_testBit] at this
    exact absurd this (by simp)
  obtain ⟨z, h4, h5⟩ := hG.mtf u (f y) (fun h => hf.nv y hy (h ▸ hu)) h3
  obtain ⟨k, hk, rfl⟩ := hf.surj z (fun h => hf.nv y hy (h ▸ h5.symm)) (fun h => hG.tri v u z hu h h4)
  have h6 : (nth g y).testBit k = true := by
    by_contra h
    exact hf.nadj y hy k hk (fun h' => G.irrefl (h' ▸ h5)) (by simpa using h) h5
  have := hb k hk (by rw [testBit_lor, h6, Bool.true_or])
  rw [testBit_cone.mpr ⟨hk, h4⟩, Nat.zero_testBit] at this
  exact absurd this (by simp)

lemma vs_spec (m : ℕ) (n : ℕ) : ∀ acc : List ℕ, ∀ x,
    nth ((Nat.rec (fun acc => acc) (fun x ih acc =>
      ih (prod 18446744073709551615 (Nat.pow 2 x) (Nat.pow 2 x) m :: acc)) n : List ℕ → List ℕ) acc) x =
      if x < n then prod 18446744073709551615 (Nat.pow 2 x) (Nat.pow 2 x) m else nth acc (x - n) := by
  induction n with
  | zero => intro acc x; rfl
  | succ n ih =>
    intro acc x
    refine (ih _ x).trans ?_
    rcases lt_trichotomy x n with h | rfl | h
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), Nat.sub_self]; rfl
    · rw [if_neg (by omega), if_neg (by omega), show x - n = (x - (n + 1)) + 1 by omega]; rfl

lemma vsets_spec {x S : ℕ} (hx : x < m) (hS : S < 2 ^ m) (h : S.testBit x = true) :
    Mem (nth (vsets m) x) S := by
  rw [vsets, vs_spec, if_pos hx, Mem, testBit_prod]
  refine ⟨hS, fun i _ hi => ?_⟩
  rw [hi]
  rw [testBit_pow2, decide_eq_true_eq] at hi
  exact hi ▸ h

lemma root_sound (hG : Ctx G v d) (hdeg : G.degree v = d) (hd : 0 < d) (hm : m < 20) {G0 x : ℕ}
    {gs : GS} {K : List ℕ → List ℕ → List Tw → Fs → ℕ → ℕ → Bool}
    (h : root m d G0 gs x false K = true) : ∃ vs tw fs td c, K (rowsOf G0 m) vs tw fs td c = true ∧
      Sym m (rowsOf G0 m) ∧ TWC m (rowsOf G0 m) [] tw ∧ (∀ b ∈ fs, FO G v m (rowsOf G0 m) [] b.2) ∧
      (∀ x < m, ∀ S < 2 ^ m, S.testBit x = true → Mem (nth vs x) S) ∧
      ∀ f, Cfg G v m (rowsOf G0 m) f → (∀ u, G.Adj v u → Mem c (cone G m f u)) ∧
        ∃ u, G.Adj v u ∧ Mem td (cone G m f u) := by
  rw [root, nfN_eq, nfN_eq, nfN_eq, force_eq, nfN_eq, brec_true, brec_true] at h
  obtain ⟨hsym, hx, h⟩ := h
  obtain ⟨tw, h1, h2⟩ := twins_sound m le_rfl [] (by simp) h
  obtain ⟨kl0, ts0, h3, h4⟩ := facts_sound hG ⟨rfl, na_symm, hG.noemb⟩ hm gs.1 0 [] _
    (⟨KO.zero, by intro t ht; simp at ht⟩ : Inv G v m (rowsOf G0 m) 0 []) h1
  rw [nfN_eq] at h3
  obtain ⟨kl, ts, h3, h4, h5⟩ := facts_sound hG ⟨rfl, na8, hG.noind⟩ hm gs.2 kl0 ts0 _ h4 h3
  rw [toWs_eq] at h3
  obtain ⟨fs, h6, h7⟩ := bundle_ok (G := G) (v := v) (g := rowsOf G0 m) (C := [])
    ((ts.map fun t => t.map cv).reverse ++ []) (fun t ht => h5 t (by simpa using ht)) _ _ [] []
    (by intro t ht; simp at ht) (by simp) h3
  simp only [force_eq] at h6
  have htw : TWC m (rowsOf G0 m) [] tw := fun t ht => ⟨h2 t ht, by simp⟩
  refine ⟨_, tw, fs, _, _, h6, symB_sound hsym, htw, h7, fun x hx S hS h => vsets_spec hx hS h, ?_⟩
  intro f hf
  have hs : Sel G v m (rowsOf G0 m) f [] [] := ⟨hf, by simp, by simp, rfl⟩
  have hc : ∀ u, G.Adj v u → Mem (minus (closed (rowsOf G0 m) m m (Nat.lor 18446744073709551615
      (Nat.shiftLeft (szUnion (sizes m) (d - 1) 7) 64))) (clos tw kl)) (cone G m f u) := fun u hu =>
    mem_minus.mpr ⟨cone_start hG hf hu,
      h4.clos (symB_sound hsym) htw f [] hs u (mem_rest.mpr ⟨hu, by simp⟩)⟩
  refine ⟨hc, ?_⟩
  rw [brec_eq] at hx ⊢
  by_cases hxb : Nat.ble (Nat.succ x) m = true
  · rw [if_pos hxb] at hx ⊢
    have hxm : x < m := Nat.ble_eq.mp hxb
    have hxd : dB (rowsOf G0 m) m x [] + 1 ≤ d := Nat.ble_eq.mp hx
    have h6 := (hG.min (f x)).trans (deg_le hG.tri hs hxm)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < ((rest G v []).filter fun u =>
      (cone G m f u).testBit x = true).card by omega)
    rw [Finset.mem_filter] at hu
    have hu1 := (mem_rest.mp hu.1).1
    exact ⟨u, hu1, mem_land.mpr ⟨hc u hu1, vsets_spec hxm (cone_lt G m f u) hu.2⟩⟩
  · rw [if_neg hxb]
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]; exact hd)
    have hu1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    exact ⟨u, hu1, hc u hu1⟩

def Ex (g : List ℕ) (m S S' : ℕ) : Prop :=
  ∃ a b, a < b ∧ b < m ∧ nth g a = nth g b ∧ SwR a b S S'

variable (G v m g) in
def Av (f : ℕ → Fin 21) (l : List ℕ) : Prop :=
  ∀ u, G.Adj v u → ∀ S ∈ l, ¬ Relation.ReflTransGen (Ex g m) S (cone G m f u)

lemma orb_ex {tw : List Tw} (ht : TWC m g [] tw) {S S' : ℕ} (hS' : S' < 2 ^ m) (h : Mem (orb tw S) S') :
    Relation.ReflTransGen (Ex g m) S S' :=
  mem_orb (B := fun S' => Relation.ReflTransGen (Ex g m) S S') ht
    (fun t h1 _ _ _ _ hsw hB => hB.tail ⟨t.1, t.2.1, (ht t h1).1.ab, (ht t h1).1.bm, (ht t h1).1.row, hsw⟩)
    Relation.ReflTransGen.refl S' hS' h

lemma skip_sound {tw : List Tw} (ht : TWC m g [] tw) {K : ℕ → ℕ → Bool} (l : List ℕ) : ∀ td c,
    skip tw l td c K = true → ∃ td' c', K td' c' = true ∧ ∀ f, Av G v m g f l → ∀ u, G.Adj v u →
      (Mem c (cone G m f u) → Mem c' (cone G m f u)) ∧ (Mem td (cone G m f u) → Mem td' (cone G m f u)) := by
  induction l with
  | nil => exact fun td c h => ⟨td, c, h, fun _ _ _ _ => ⟨id, id⟩⟩
  | cons S l ih =>
    intro td c h
    rw [show skip tw (S :: l) td c K = force (orb tw S) fun O => force (minus td O) fun td' =>
      force (minus c O) fun c' => skip tw l td' c' K from rfl, force_eq, force_eq, force_eq] at h
    obtain ⟨td', c', h1, h2⟩ := ih _ _ h
    refine ⟨td', c', h1, fun f hf u hu => ?_⟩
    obtain ⟨h3, h4⟩ := h2 f (fun u hu S hS => hf u hu S (List.mem_cons_of_mem _ hS)) u hu
    have h5 : ¬ Mem (orb tw S) (cone G m f u) := fun h =>
      hf u hu S List.mem_cons_self (orb_ex ht (cone_lt _ _ _ _) h)
    exact ⟨fun h => h3 (mem_minus.mpr ⟨h, h5⟩), fun h => h4 (mem_minus.mpr ⟨h, h5⟩)⟩

lemma avoid_orbit (hsym : Sym m g) {ex : List ℕ} {S : ℕ}
    (h : ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u → cone G m f u ≠ S) :
    ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u →
      ¬ Relation.ReflTransGen (Ex g m) S (cone G m f u) := by
  have key : ∀ S', Relation.ReflTransGen (Ex g m) S S' →
      ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u → cone G m f u ≠ S' := by
    intro S' hr
    induction hr with
    | refl => exact h
    | tail _ hstep ih =>
      intro f hf hav u hu he
      obtain ⟨a, b, hab, hb, hr, hsw⟩ := hstep
      obtain ⟨h2, h3⟩ := (⟨hf, by simp, by simp, rfl⟩ : Sel G v m g f [] []).swap hsym hab hb hr (by simp)
      refine ih _ h2.cfg (fun w hw T hT hc => hav w hw T hT (hc.tail ⟨a, b, hab, hb, hr, (h3 w).symm⟩)) u hu
        (Nat.eq_of_testBit_eq fun i => ?_)
      rw [h3 u i, he, hsw, Equiv.swap_apply_self]
  exact fun f hf hav u hu hc => key _ hc f hf hav u hu rfl

lemma pick_sound (hsym : Sym m g) {tw : List Tw} (ht : TWC m g [] tw) {k : ℕ} (hdeg : G.degree v = k + 1)
    {rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool} (hrc : ChOK G v m g k [] rc) {K : ℕ → ℕ → Cont}
    (l : List ℕ) : ∀ ex td c D T T2, Nice G v m g T T2 → pick tw rc l K td c D T T2 = true →
      (∀ f, Cfg G v m g f → Av G v m g f ex → (∀ u, G.Adj v u → Mem c (cone G m f u)) ∧
        ∃ u, G.Adj v u ∧ Mem td (cone G m f u)) →
      (∀ f, Cfg G v m g f → Av G v m g f ex → Av G v m g f l) ∧
      ∃ td' c' D' T' T2', K td' c' D' T' T2' = true ∧ Nice G v m g T' T2' ∧
        ∀ f, Cfg G v m g f → Av G v m g f ex → (∀ u, G.Adj v u → Mem c' (cone G m f u)) ∧
          ∃ u, G.Adj v u ∧ Mem td' (cone G m f u) := by
  induction l with
  | nil => exact fun ex td c D T T2 hT h h1 => ⟨fun _ _ _ _ _ _ hS => by simp at hS, td, c, D, T, T2, h, hT, h1⟩
  | cons S l ih =>
    intro ex td c D T T2 hT h h1
    obtain ⟨h2, D1, T1, T21, hT1, h3⟩ := hrc S c D T T2 _ hT h
    rw [force_eq, force_eq, force_eq] at h3
    have hS := avoid_orbit (G := G) (v := v) hsym (ex := ex) (S := S) fun f hf hav u hu => by
      have hs : Sel G v m g f [] [] := ⟨hf, by simp, by simp, rfl⟩
      refine h2.imp hs ?_ (fun u hu => (h1 f hf hav).1 u (mem_rest.mp hu).1) u (mem_rest.mpr ⟨hu, by simp⟩)
      rw [← hdeg, ← SimpleGraph.card_neighborFinset_eq_degree, rest]; simp
    have hext : ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u → ¬ Mem (orb tw S) (cone G m f u) :=
      fun f hf hav u hu h => hS f hf hav u hu (orb_ex ht (cone_lt _ _ _ _) h)
    obtain ⟨h4, td', c', D', T', T2', h5, h6, h7⟩ := ih ex _ _ _ _ _ hT1 h3 (fun f hf hav => by
      obtain ⟨h8, u, h9, h10⟩ := h1 f hf hav
      exact ⟨fun u hu => mem_minus.mpr ⟨h8 u hu, hext f hf hav u hu⟩, u, h9,
        mem_minus.mpr ⟨h10, hext f hf hav u h9⟩⟩)
    refine ⟨fun f hf hav u hu T hT => ?_, td', c', D', T', T2', h5, h6, h7⟩
    rcases List.mem_cons.mp hT with rfl | hT
    exacts [hS f hf hav u hu, h4 f hf hav u hu T hT]

end

theorem seg_sound {m d G0 x D : ℕ} {gs : GS} {ex ks : List ℕ} {z : Bool} (hm : m < 20)
    (hd : 0 < d) (h : seg m d G0 gs x ex ks z D = true) (G : SimpleGraph (Fin 21)) (v : Fin 21)
    (hG : Ctx G v d) (hdeg : G.degree v = d) (f : ℕ → Fin 21) (hf : Cfg G v m (rowsOf G0 m) f)
    (hex : Av G v m (rowsOf G0 m) f ex) : Av G v m (rowsOf G0 m) f ks ∧ z = true := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨vs, tw, fs, td, c, h1, hsym, htw, hfs, hvs, h2⟩ := root_sound hG hdeg hd hm h
  obtain ⟨td1, c1, h3, h4⟩ := skip_sound (G := G) (v := v) htw ex td c h1
  have hch : ChOK G v m (rowsOf G0 m) k [] (child m fs (node (rowsOf G0 m) m (k + 1) vs fs (k + 1 - 1)) [] tw) :=
    child_sound (node_sound hG.tri hsym hG.min hvs hfs k) hfs htw
  obtain ⟨h5, td2, c2, D', T', T2', h6, h7, h8⟩ := pick_sound hsym htw hdeg hch ks ex td1 c1 D .nil .nil
    ⟨trivial, trivial⟩ h3 (fun f hf hav => by
      obtain ⟨h5, u, h6, h7⟩ := h2 f hf
      exact ⟨fun u hu => (h4 f hav u hu).1 (h5 u hu), u, h6, (h4 f hav u h6).2 h7⟩)
  refine ⟨h5 f hf hex, ?_⟩
  cases z with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨h9, -⟩ := loop_sound hsym htw hch 5000 td2 c2 D' T' T2' h7 h6
    obtain ⟨h10, u, h11, h12⟩ := h8 f hf hex
    have hs : Sel G v m (rowsOf G0 m) f [] [] := ⟨hf, by simp, by simp, rfl⟩
    refine h9 f [] hs ?_ (fun u hu => h10 u (mem_rest.mp hu).1) u (mem_rest.mpr ⟨h11, by simp⟩) h12
    rw [← hdeg, ← SimpleGraph.card_neighborFinset_eq_degree, rest]; simp

theorem seg_done {m d G0 x D : ℕ} {gs : GS} (hm : m < 20) (hd : 0 < d)
    (h : seg m d G0 gs x [] [] false D = true) (G : SimpleGraph (Fin 21)) (v : Fin 21)
    (hG : Ctx G v d) (hdeg : G.degree v = d) (f : ℕ → Fin 21) : ¬ Cfg G v m (rowsOf G0 m) f := fun hf =>
  absurd (seg_sound hm hd h G v hG hdeg f hf (fun _ _ _ hS => by simp at hS)).2 (by simp)

noncomputable def exr (g : List ℕ) (n S i : ℕ) : ℕ :=
  Bool.rec (Bool.rec (nth g i) (Nat.lor (minus (nth g i) S) (Nat.pow 2 n)) (tb S i)) S (Nat.beq i n)

noncomputable def exl (g : List ℕ) (n S k : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih i => exr g n S i :: ih (Nat.succ i)) k

noncomputable def nb2 (X : List ℕ) (r k : ℕ) : ℕ :=
  Nat.rec 0 (fun b ih => Bool.rec ih (Nat.lor ih (nth X b)) (tb r b)) k

noncomputable def okS (g : List ℕ) (n S : ℕ) : Bool :=
  force (Nat.sub (Nat.pow 2 n) 1) fun full => allB (fun a => Bool.rec true (force (nth g a) fun q => Bool.rec
    (force (minus q S) fun r => Bool.rec false (Nat.ble (cnt (tb S) n) (Nat.succ (cnt (tb r) n)))
      (Nat.beq (Nat.land (Nat.lor (nb2 g r n) (Nat.lor r S)) full) full))
    true (Nat.beq (Nat.land q S) 0)) (tb S a)) n

noncomputable def allI (f : ℕ → ℕ → Bool) (l : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun p _ ih j => Bool.rec false (force (Nat.succ j) ih) (f j p)) l

noncomputable def fits (g : List ℕ) (n S : ℕ) (X : List ℕ) (M D : ℕ) (K : ℕ → Bool) : Bool :=
  Bool.rec (nfN (rowsOf M (Nat.succ n)) fun R => nfN (pats R (Nat.succ n)) fun P => Prod.rec (fun e D' =>
    nfN (digits (Nat.succ n) (Nat.succ n) e) fun ps => Bool.rec false (Bool.rec false (Bool.rec false (K D')
      (force (spread P ps) fun A => allI (fun j p => Nat.beq (Nat.land (blk A j) (exr g n S p)) 0) ps 0))
      (distinct ps 0)) (allN ps fun p => Nat.ble p n)) (iso X P (Nat.succ n) D)) false (Nat.beq M 0)

noncomputable def tok (g : List ℕ) (n : ℕ) (L : List ℕ) (S D : ℕ) (K : ℕ → Bool) : Bool :=
  Bool.rec (K D) (nfN (exl g n S (Nat.succ n) 0) fun X =>
    cut D 400 fun i D => force (nth L i) fun M => fits g n S X M D K) (okS g n S)

noncomputable def loopE (g : List ℕ) (n : ℕ) (L : List ℕ) (tw : List Tw) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih c D => Bool.rec
    (force (top c) fun S => tok g n L S D fun D' =>
      force (Nat.xor (minus c (orb tw S)) (Nat.mod (Nat.mul S 0x9e3779b97f4a7c15) E64)) fun c' => ih c' D')
    true (Nat.ble c 18446744073709551615)) fuel

noncomputable def degs (sz g : List ℕ) (n : ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (fun c => c) (fun i ih c => force (cnt (tb (nth g i)) n) fun r =>
    force (Nat.shiftLeft (szUnion sz (Nat.succ r) 7) 64) fun G1 =>
    force (Nat.shiftLeft (szUnion sz (Nat.succ (Nat.succ r)) 7) 64) fun G2 =>
    force (minus c (Nat.land G1 (prod 0 (Nat.pow 2 i) 0 n))) fun c1 =>
    force (minus c1 (Nat.land G2 (prod 0 (Nat.pow 2 i) (Nat.pow 2 i) n))) ih) k

def R7 : List ℕ := [0, 0, 0, 0, 0, 0, 0]

noncomputable def ext (Tb : Tab) (n : ℕ) (L sz : List ℕ) (P10 P7 : List ℕ) (full M N : ℕ) : Bool :=
  Prod.rec (fun gs D => nfN (rowsOf M n) fun g => Bool.rec false (twins g n n [] fun tw =>
    facts P10 10 false g n gs.1 0 [] fun k1 _ => facts P7 7 false g n gs.2 k1 [] fun k2 _ =>
    force (degs sz g n n (closed g n n full)) fun c => force (minus c (clos tw k2)) fun c =>
    force D fun D => loopE g n L tw 5000 c D) (symB g n)) (readG Tb M n N)

noncomputable def run (p : ℕ → ℕ → Bool) (c : ℕ) : List ℕ → List ℕ → Bool :=
  Nat.rec (fun _ _ => true) (fun _ ih L D => List.rec false (fun G L' _ => List.rec false (fun N D' _ =>
    Bool.rec false (ih L' D') (force G fun G => p G N)) D) L) c

noncomputable def dropL (a : ℕ) (L : List ℕ) : List ℕ := Nat.rec L (fun _ l => List.rec [] (fun _ r _ => r) l) a

noncomputable def exts (Tb : Tab) (n : ℕ) (L L0 D : List ℕ) (a c : ℕ) : Bool :=
  nfN (sizes n) fun sz => nfN (pats (TR.take 10) 10) fun P10 => nfN (pats R7 7) fun P7 =>
  force (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion sz 0 7) 64)) fun full => nfN L fun L =>
  run (ext Tb n L sz P10 P7 full) c (dropL a L0) (dropL a D)

noncomputable def ups (n r c : ℕ) (l : List ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih N => cut N r fun i N => cut N (Nat.pow 2 n) fun S N =>
    nfN (rowsOf (nth l i) n) (fun g => Nat.rec 0 (fun i ih =>
      Nat.lor ih (Nat.shiftLeft (exr g n S i) (Nat.mul i (Nat.succ n)))) (Nat.succ n)) :: ih N) c

section
variable {G : SimpleGraph (Fin 21)} {W : Finset (Fin 21)} {x : Fin 21} {n : ℕ} {g : List ℕ}

structure Env (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)) : Prop where
  tri : Tri G
  dom : ∀ a b, G.Adj a b → a ∈ W ∧ b ∈ W
  sat : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ¬ G.Adj a b → ∃ z, G.Adj a z ∧ G.Adj b z
  n10 : ¬ ∃ h : ℕ → Fin 21, (∀ i < 10, ∀ j < 10, h i = h j → i = j) ∧
    (∀ i j, NA TR 10 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 10, h i ∈ W
  n7 : ∀ J ⊆ W, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card ≤ 6

structure Pt (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)) (x : Fin 21) (n : ℕ) (g : List ℕ)
    (f : ℕ → Fin 21) : Prop extends Base G n g f where
  mem : ∀ i < n, f i ∈ W ∧ f i ≠ x
  xW : x ∈ W
  surj : ∀ y ∈ W, y ≠ x → ∃ i < n, f i = y
  min : ∀ y ∈ W, G.degree x ≤ G.degree y

def Goal (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)) (n : ℕ) (L : List ℕ) : Prop :=
  ∃ M ∈ L, ∃ h, Base G n (rowsOf M n) h ∧ ∀ i < n, h i ∈ W

def Bs (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)) (x : Fin 21) (n : ℕ) (g : List ℕ) (Z : Prop)
    (S : ℕ) : Prop := ∀ f, Pt G W x n g f → cone G n f x = S → Z

lemma Bs.swap {Z : Prop} (hsym : Sym n g) {t : Tw} (ht : TwW g n t) {S S' : ℕ} (hs : SwR t.1 t.2.1 S S')
    (h : Bs G W x n g Z S) : Bs G W x n g Z S' := by
  intro f hf he
  have hm : ∀ i < n, Equiv.swap t.1 t.2.1 i < n := by
    intro i hi
    have := ht.ab; have := ht.bm
    by_cases h1 : i = t.1
    · subst h1; rw [Equiv.swap_apply_left]; omega
    · by_cases h2 : i = t.2.1
      · subst h2; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
  have hrow : ∀ i, nth g (Equiv.swap t.1 t.2.1 i) = nth g i := by
    intro i
    by_cases h1 : i = t.1
    · subst h1; rw [Equiv.swap_apply_left, ht.row]
    · by_cases h2 : i = t.2.1
      · subst h2; rw [Equiv.swap_apply_right, ht.row]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine h (f ∘ Equiv.swap t.1 t.2.1) ⟨⟨?_, ?_⟩, fun i hi => hf.mem _ (hm i hi), hf.xW, ?_, hf.min⟩ ?_
  · exact fun i hi j hj h => (Equiv.swap _ _).injective (hf.inj _ (hm i hi) _ (hm j hj) h)
  · intro i hi j hj hij h
    refine hf.nadj _ (hm i hi) _ (hm j hj) (fun h => hij ((Equiv.swap _ _).injective h)) ?_
    rw [hrow i, hsym _ hi _ (hm j hj), hrow j, hsym _ hj _ hi]
    exact h
  · intro y h1 h2
    obtain ⟨i, hi, rfl⟩ := hf.surj y h1 h2
    exact ⟨Equiv.swap t.1 t.2.1 i, hm i hi, by simp⟩
  · refine Nat.eq_of_testBit_eq fun i => ?_
    have h1 : S.testBit i = S'.testBit (Equiv.swap t.1 t.2.1 i) := by rw [hs, Equiv.swap_apply_self]
    rw [h1, ← he, Bool.eq_iff_iff, testBit_cone, testBit_cone]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hm i h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by have := hm _ h1; rwa [Equiv.swap_apply_self] at this, h2⟩

lemma clos_bs {Z : Prop} (hsym : Sym n g) {tw : List Tw} (ht : ∀ t ∈ tw, TwW g n t) {K : ℕ}
    (h : ∀ S < 2 ^ n, Mem K S → Bs G W x n g Z S) : ∀ S < 2 ^ n, Mem (clos tw K) S → Bs G W x n g Z S :=
  clos_sound tw ht (fun t h1 _ _ _ _ hs hB => hB.swap hsym (ht t h1) hs) K h

lemma facts1_sound (hE : Env G W) {Z : Prop} {R : List ℕ} {r : ℕ} (hR : R.length = r)
    (hs : ∀ i j, NA R r i j → NA R r j i)
    (hno : ¬ ∃ h : ℕ → Fin 21, (∀ i < r, ∀ j < r, h i = h j → i = j) ∧
      (∀ i j, NA R r i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < r, h i ∈ W)
    (hn : n < 20) (es : List EN) : ∀ k ts (K : ℕ → List (List Slot) → Bool),
      (∀ S < 2 ^ n, Mem k S → Bs G W x n g Z S) → facts (pats R r) r false g n es k ts K = true →
        ∃ k' ts', K k' ts' = true ∧ ∀ S < 2 ^ n, Mem k' S → Bs G W x n g Z S := by
  induction es with
  | nil => exact fun k ts K h h1 => ⟨k, ts, h1, h⟩
  | cons y es ih =>
    intro k ts K hI h
    rcases entry_spec (R := R) (n := r) hR hn h with h | ⟨ps, t, E, h⟩
    · exact ih _ _ _ hI h
    generalize y.1 = q at E
    match t, E, h with
    | [], _, h => exact ih _ _ _ hI h
    | [s], E, h =>
      change force _ (fun k' => facts (pats R r) r false g n es k' ts K) = true at h
      rw [force_eq] at h
      refine ih _ _ _ (fun S hS hm => ?_) h
      rcases mem_lor.mp (mem_tag.mp hm) with hm | hm
      · exact hI S hS hm
      intro f hf he
      obtain ⟨tg, e⟩ := E.wf s List.mem_cons_self
      rw [e, Mem, testBit_prod] at hm
      have hq : q = 1 := E.tlen.symm
      subst hq
      refine absurd ?_ hno
      obtain ⟨h, p1, p2, p3⟩ := place hE.tri hs E hf.toBase (v := x) [x] rfl (by simp) (by simp)
        (fun u hu i hi h => by
          rw [List.mem_singleton] at hu; subst hu; exact (hf.mem i hi).2 h.symm)
        (fun u hu w hw h => by
          rw [List.mem_singleton] at hu hw; subst hu hw; exact G.irrefl h)
        (fun s' hs' => by
          obtain rfl : s' = 0 := by omega
          simpa [he] using hm.2)
      refine ⟨h, p1, p2, fun i hi => ?_⟩
      rcases p3 i hi with ⟨p, hp, e⟩ | hm | hm
      · rw [e]; exact (hf.mem p hp).1
      · rw [List.mem_singleton] at hm; rw [hm]; exact hf.xW
      · simp at hm
    | s :: s' :: r', _, h => exact ih _ _ _ hI h

noncomputable def fx (f : ℕ → Fin 21) (x : Fin 21) (n i : ℕ) : Fin 21 := if i < n then f i else x

lemma exr_eq (g : List ℕ) (n S i : ℕ) : exr g n S i = if i = n then S else
    if S.testBit i = true then Nat.lor (minus (nth g i) S) (Nat.pow 2 n) else nth g i := by
  rw [exr, brec_eq, brec_eq, tb_eq]
  by_cases h : i = n
  · rw [if_pos h, if_pos (by rw [h]; exact Nat.beq_refl n)]
  · rw [if_neg h, if_neg (fun hc => h (Nat.eq_of_beq_eq_true hc))]

lemma Pt.adj (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : G.Adj (fx f x n i) (fx f x n j)) : (exr g n (cone G n f x) i).testBit j = true := by
  have hij : i ≠ j := by rintro rfl; exact G.irrefl h
  rw [exr_eq]
  rcases Nat.lt_or_eq_of_le hi with hi' | rfl
  · rw [if_neg hi'.ne]
    simp only [fx, if_pos hi'] at h
    rcases Nat.lt_or_eq_of_le hj with hj' | rfl
    · simp only [if_pos hj'] at h
      have hb : (nth g i).testBit j = true := by
        by_contra hb; exact hf.nadj i hi' j hj' hij (by simpa using hb) h
      split_ifs with hS
      · have : (cone G n f x).testBit j = false := by
          rw [← Bool.not_eq_true, testBit_cone]
          exact fun hc => hE.tri x _ _ (testBit_cone.mp hS).2 hc.2 h
        rw [testBit_lor, testBit_minus, hb, this]; rfl
      · exact hb
    · simp only [lt_irrefl, if_false] at h
      rw [if_pos (testBit_cone.mpr ⟨hi', h.symm⟩), testBit_lor, testBit_pow2]; simp
  · rw [if_pos rfl]
    have hj' : j < i := lt_of_le_of_ne hj hij.symm
    simp only [fx, lt_irrefl, if_false, if_pos hj'] at h
    exact testBit_cone.mpr ⟨hj', h⟩

lemma Pt.all {f : ℕ → Fin 21} (hf : Pt G W x n g f) {y : Fin 21} (hy : y ∈ W) :
    ∃ i ≤ n, fx f x n i = y := by
  by_cases h : y = x
  · exact ⟨n, le_rfl, by simp [fx, h]⟩
  · obtain ⟨i, hi, rfl⟩ := hf.surj y hy h
    exact ⟨i, hi.le, by simp [fx, hi]⟩

lemma Pt.fxW {f : ℕ → Fin 21} (hf : Pt G W x n g f) {i : ℕ} : fx f x n i ∈ W := by
  rw [fx]; split_ifs with h
  exacts [(hf.mem i h).1, hf.xW]

lemma Pt.fxi {f : ℕ → Fin 21} (hf : Pt G W x n g f) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : fx f x n i = fx f x n j) : i = j := by
  simp only [fx] at h
  split_ifs at h with h1 h2 h2
  exacts [hf.inj i h1 j h2 h, absurd h (hf.mem i h1).2, absurd h.symm (hf.mem j h2).2, by omega]

lemma Pt.deg (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) {i : ℕ} (hi : i ≤ n) :
    G.degree (fx f x n i) ≤ cnt (tb (exr g n (cone G n f x) i)) (n + 1) := by
  have h : G.neighborFinset (fx f x n i) ⊆ ((Finset.range (n + 1)).filter fun j =>
      tb (exr g n (cone G n f x) i) j = true).image (fx f x n) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨j, hj, rfl⟩ := hf.all (hE.dom _ _ hy).2
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, rfl⟩
    rw [tb_eq]; exact hf.adj hE hi hj hy
  rw [← SimpleGraph.card_neighborFinset_eq_degree, cnt_eq]
  exact (Finset.card_le_card h).trans Finset.card_image_le

lemma Pt.degx (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) :
    cnt (tb (cone G n f x)) n = G.degree x := by
  have h : G.neighborFinset x = ((Finset.range n).filter fun j =>
      tb (cone G n f x) j = true).image f := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨j, hj, rfl⟩ := hf.surj y (hE.dom _ _ hy).2 (fun h => G.irrefl (h ▸ hy))
      exact ⟨j, by rw [Finset.mem_filter, Finset.mem_range, tb_eq, testBit_cone]; exact ⟨hj, hj, hy⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_filter, tb_eq, testBit_cone] at hj
      exact hj.2.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, cnt_eq, Finset.card_image_of_injOn]
  intro i hi j hj h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
  exact hf.inj i hi.1 j hj.1 h

lemma allI_iff (F : ℕ → ℕ → Bool) (l : List ℕ) : ∀ a, allI F l a = true →
    ∀ j < l.length, F (a + j) (l.getD j 0) = true := by
  induction l with
  | nil => intro a _ j hj; simp at hj
  | cons p l ih =>
    intro a h j hj
    rw [show allI F (p :: l) a = Bool.rec false (force (Nat.succ a) (allI F l)) (F a p) from rfl, brec_true,
      force_eq] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      have := ih _ h.2 j (by simpa using hj)
      rw [show a + (j + 1) = Nat.succ a + j by omega]
      simpa using this

lemma rows_length (M n : ℕ) : (rowsOf M n).length = n := by
  have : ∀ k M, ((Nat.rec (fun _ => []) (fun _ ih G =>
      Nat.land G (Nat.sub (Nat.pow 2 n) 1) :: force (Nat.shiftRight G n) ih) k : ℕ → List ℕ) M).length = k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro M
      change (_ :: force (Nat.shiftRight M n) _).length = _
      rw [force_eq, List.length_cons, ih]
  exact this n M

lemma testBit_nb2 (X : List ℕ) (r i : ℕ) (k : ℕ) : ∀ b < k, r.testBit b = true → (nth X b).testBit i = true →
    (nb2 X r k).testBit i = true := by
  induction k with
  | zero => intro b hb; omega
  | succ k ih =>
    intro b hb h1 h2
    rw [show nb2 X r (k + 1) = Bool.rec (nb2 X r k) (Nat.lor (nb2 X r k) (nth X k)) (tb r k) from rfl, brec_eq,
      tb_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h | rfl
    · split_ifs
      · rw [testBit_lor, ih b h h1 h2]; rfl
      · exact ih b h h1 h2
    · rw [if_pos h1, testBit_lor, h2, Bool.or_true]

lemma okS_sound (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) : okS g n (cone G n f x) = true := by
  rw [okS, force_eq, allB_iff]
  intro a ha
  rw [brec_eq]
  split_ifs with haS
  swap; · rfl
  rw [force_eq, brec_eq]
  split_ifs
  · rfl
  rw [tb_eq] at haS
  have hex : exr g n (cone G n f x) a = Nat.lor (minus (nth g a) (cone G n f x)) (Nat.pow 2 n) := by
    rw [exr_eq, if_neg ha.ne, if_pos haS]
  have hr : ∀ k < n, (exr g n (cone G n f x) a).testBit k = true →
      (minus (nth g a) (cone G n f x)).testBit k = true := by
    intro k hk h
    rw [hex, testBit_lor, testBit_pow2, decide_eq_false hk.ne', Bool.or_false] at h
    exact h
  rw [force_eq, brec_true]
  refine ⟨(Nat.beq_eq).mpr (Nat.eq_of_testBit_eq fun b => ?_), Nat.ble_eq.mpr ?_⟩
  · rw [testBit_land, show Nat.sub (Nat.pow 2 n) 1 = 2 ^ n - 1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases hb : b < n
    · rw [decide_eq_true hb, Bool.and_true, testBit_lor, testBit_lor]
      by_cases hbS : (cone G n f x).testBit b = true
      · rw [hbS]; simp
      by_cases h : G.Adj (fx f x n a) (fx f x n b)
      · rw [hr b hb (hf.adj hE ha.le hb.le h)]; simp
      obtain ⟨z, h3, h4⟩ := hE.sat _ (hf.fxW (i := a)) _ (hf.fxW (i := b))
        (fun h => hbS (hf.fxi ha.le hb.le h ▸ haS)) h
      obtain ⟨k, hk, rfl⟩ := hf.all (hE.dom _ _ h3).2
      have h5 := hf.adj hE hb.le hk h4
      rw [exr_eq, if_neg hb.ne, if_neg hbS] at h5
      have h6 := hf.adj hE hk hb.le h4.symm
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · have h7 := hr k hk (hf.adj hE ha.le hk.le h3)
        have h8 : ¬ (cone G n f x).testBit k = true := fun h => by simp [testBit_minus, h] at h7
        rw [exr_eq, if_neg hk.ne, if_neg h8] at h6
        rw [testBit_nb2 g _ b n k hk h7 h6]
        rfl
      · rw [exr_eq, if_pos rfl] at h6
        exact absurd h6 hbS
    · rw [decide_eq_false hb, Bool.and_false]
  · have h1 := (hf.min _ hf.fxW).trans (hf.deg hE ha.le)
    rw [← hf.degx hE] at h1
    refine h1.trans ?_
    rw [show cnt (tb (exr g n (cone G n f x) a)) (n + 1) = Bool.rec (cnt (tb (exr g n (cone G n f x) a)) n)
      (Nat.succ (cnt (tb (exr g n (cone G n f x) a)) n)) (tb (exr g n (cone G n f x) a) n) from rfl]
    have h2 : cnt (tb (exr g n (cone G n f x) a)) n ≤ cnt (tb (minus (nth g a) (cone G n f x))) n := by
      rw [cnt_eq, cnt_eq]
      refine Finset.card_le_card fun k hk => ?_
      rw [Finset.mem_filter, Finset.mem_range, tb_eq] at hk ⊢
      exact ⟨hk.1, hr k hk.1 hk.2⟩
    rw [brec_eq]
    split_ifs
    exacts [Nat.succ_le_succ h2, h2.trans (Nat.le_succ _)]

lemma fits_sound (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) {X : List ℕ} {M D : ℕ}
    {K : ℕ → Bool} {L : List ℕ} (hn : n < 19)
    (hM : M ≠ 0 → M ∈ L) (h : fits g n (cone G n f x) X M D K = true) : Goal G W (n + 1) L := by
  rw [fits, nfN_eq, nfN_eq, brec_eq] at h
  generalize iso X (pats (rowsOf M (Nat.succ n)) (Nat.succ n)) (Nat.succ n) D = z at h
  obtain ⟨e, D'⟩ := z
  split_ifs at h with h0
  have hM := hM fun h => h0 (by rw [h]; rfl)
  dsimp only at h
  rw [nfN_eq, brec_true, brec_true, brec_true, force_eq] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  generalize hps : digits (Nat.succ n) (Nat.succ n) e = ps at h1 h2 h3
  have hlen : ps.length = n + 1 := by rw [← hps, digits_length]
  rw [allN_iff] at h1
  have hnd := (distinct_spec ps 0 h2).1
  have hmem : ∀ i < n + 1, ps.getD i 0 ∈ ps := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hle : ∀ i < n + 1, ps.getD i 0 ≤ n := fun i hi => Nat.ble_eq.mp (h1 _ (hmem i hi))
  have h3 := allI_iff _ ps 0 h3
  refine ⟨M, hM, fun i => fx f x n (ps.getD i 0), ⟨?_, ?_⟩, fun i _ => hf.fxW⟩
  · intro i hi j hj h
    have := hf.fxi (hle i hi) (hle j hj) h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    exact (List.Nodup.getElem_inj_iff hnd).mp this
  · intro i hi j hj hij hb ha
    have h4 := hf.adj hE (hle j hj) (hle i hi) ha.symm
    have h5 := Nat.eq_of_beq_eq_true (h3 j (by omega))
    have hR := rows_length M (n + 1)
    obtain ⟨p1, p2⟩ := pats_getD (rowsOf M (n + 1)) (n + 1)
    have h6 : (blk (spread (pats (rowsOf M (n + 1)) (n + 1)) ps) (0 + j)).testBit (ps.getD i 0) = true := by
      rw [testBit_blk _ _ _ (by have := hle i hi; omega), Nat.zero_add]
      refine testBit_spread _ ps i (21 * j) (by omega) (by omega) ?_
      rw [p2 i (by omega)]
      exact testBit_patOf _ i (n + 1) j hj hij.symm (by rw [← nth_eq]; exact hb)
    have h7 := congrArg (fun z => Nat.testBit z (ps.getD i 0)) h5
    simp only [testBit_land] at h7
    rw [h6, h4] at h7
    simp at h7

lemma fits_next {g : List ℕ} {n S : ℕ} {X : List ℕ} {M D : ℕ} {K : ℕ → Bool} (h : fits g n S X M D K = true) :
    ∃ D', K D' = true := by
  rw [fits, nfN_eq, nfN_eq, brec_eq] at h
  generalize iso X (pats (rowsOf M (Nat.succ n)) (Nat.succ n)) (Nat.succ n) D = z at h
  obtain ⟨e, D'⟩ := z
  split_ifs at h
  dsimp only at h
  rw [nfN_eq, brec_true, brec_true, brec_true] at h
  exact ⟨D', h.2.2.2⟩

lemma tok_sound (hE : Env G W) {L : List ℕ} {S D : ℕ} {K : ℕ → Bool} (hn : n < 19)
    (h : tok g n L S D K = true) : Bs G W x n g (Goal G W (n + 1) L) S ∧ ∃ D', K D' = true := by
  rw [tok, brec_eq, nfN_eq] at h
  split_ifs at h with h0
  · rw [cut, force_eq, force_eq, force_eq] at h
    refine ⟨fun f hf he => ?_, fits_next h⟩
    subst he
    refine fits_sound hE hf hn (fun h0 => ?_) h
    rw [nth_eq] at h0 ⊢
    by_cases hl : Nat.mod D 400 < L.length
    · rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
    · exact absurd (List.getD_eq_default _ _ (Nat.not_lt.mp hl)) h0
  · refine ⟨fun f hf he => absurd ?_ h0, D, h⟩
    subst he
    exact okS_sound hE hf

lemma loopE_sound (hE : Env G W) (hsym : Sym n g) {L : List ℕ} {tw : List Tw} (ht : ∀ t ∈ tw, TwW g n t)
    (hn : n < 19) (k : ℕ) : ∀ c D, loopE g n L tw k c D = true →
      ∀ S < 2 ^ n, Mem c S → Bs G W x n g (Goal G W (n + 1) L) S := by
  induction k with
  | zero => intro c D h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro c D h S hS hm
    rw [show loopE g n L tw (k + 1) c D = Bool.rec
      (force (top c) fun S => tok g n L S D fun D' => force (Nat.xor (minus c (orb tw S))
        (Nat.mod (Nat.mul S 0x9e3779b97f4a7c15) E64)) fun c' => loopE g n L tw k c' D') true (Nat.ble c 18446744073709551615) from rfl, brec_eq] at h
    split_ifs at h with h0
    · exfalso
      have h1 : 2 ^ (S + 64) ≤ c := Nat.ge_two_pow_of_testBit hm
      have h2 : 2 ^ 64 ≤ 2 ^ (S + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : c ≤ 18446744073709551615 := Nat.ble_eq.mp h0
      norm_num at h2
      omega
    rw [force_eq] at h
    generalize top c = S0 at h
    obtain ⟨h1, D', h2⟩ := tok_sound (x := x) hE hn h
    rw [force_eq] at h2
    by_cases ho : Mem (orb tw S0) S
    · refine clos_bs hsym ht (fun S' _ hS' => ?_) S hS ho
      rw [mem_lor, Mem, Mem, testBit_low, testBit_pow2, decide_eq_true_eq] at hS'
      rcases hS' with hS' | hS'
      · obtain rfl : S0 = S' := by have : S0 + 64 = S' + 64 := hS'; omega
        exact h1
      · simp at hS'
    · exact ih _ _ h2 S hS (mem_tag.mpr (mem_minus.mpr ⟨hm, ho⟩))

lemma sizes_conv (i : ℕ) : ∀ j S, (nth (sizes i) j).testBit S = true → S < 2 ^ i ∧ cnt (tb S) i = j := by
  have aux : ∀ (p : ℕ) (l : List ℕ) (prev : ℕ), ∀ j,
      nth ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) l :
        ℕ → List ℕ) prev) j = if j < l.length then Nat.lor (nth l j) (Nat.shiftLeft (nth (prev :: l) j) p)
          else 0 := by
    intro p l
    induction l with
    | nil => exact fun prev j => rfl
    | cons x l ih =>
      intro prev j
      cases j with
      | zero => rfl
      | succ j =>
        refine (ih x j).trans ?_
        simp only [List.length_cons, Nat.add_lt_add_iff_right]
        rfl
  induction i with
  | zero =>
    intro j S h
    match j, h with
    | 0, h =>
      rw [show nth (sizes 0) 0 = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact ⟨by rw [← h]; norm_num, rfl⟩
    | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h => exact absurd h (by rw [show nth (sizes 0) _ = 0 from rfl]; simp)
    | j + 8, h => exact absurd h (by rw [show nth (sizes 0) (j + 8) = 0 from rfl]; simp)
  | succ i ih =>
    intro j S h
    have e : sizes (i + 1) = (List.rec (fun _ => []) (fun x _ ih prev =>
        Nat.lor x (Nat.shiftLeft prev (Nat.pow 2 i)) :: ih x) (sizes i) : ℕ → List ℕ) 0 := by
      rw [show sizes (i + 1) = force (Nat.pow 2 i) fun p =>
        nfN ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x)
          (sizes i) : ℕ → List ℕ) 0) fun l => l from rfl, force_eq, nfN_eq]
    rw [e, aux] at h
    split_ifs at h
    swap
    · simp at h
    rw [testBit_lor, testBit_shl, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [show cnt (tb S) (i + 1) = Bool.rec (cnt (tb S) i) (Nat.succ (cnt (tb S) i)) (tb S i) from rfl,
      brec_eq, tb_eq, pow_succ]
    rcases h with h | ⟨h1, h⟩
    · obtain ⟨h1, h2⟩ := ih j S h
      rw [if_neg (by rw [Nat.testBit_lt_two_pow h1]; simp)]
      exact ⟨by omega, h2⟩
    · cases j with
      | zero => exact absurd h (by simp [nth])
      | succ j =>
        obtain ⟨h2, h3⟩ := ih j _ h
        obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ i ≤ S from h1)
        rw [show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega] at h2 h3
        rw [if_pos (by rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h2]; rfl)]
        have hc : cnt (tb (2 ^ i + T)) i = cnt (tb T) i := by
          rw [cnt_eq, cnt_eq]
          congr 1
          refine Finset.filter_congr fun x hx => ?_
          rw [tb_eq, tb_eq, Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hx)]
        exact ⟨by omega, by rw [hc, h3]⟩

lemma szUnion_conv {i lo S : ℕ} (hi : ℕ) (h : (szUnion (sizes i) lo hi).testBit S = true) :
    lo ≤ cnt (tb S) i := by
  induction hi with
  | zero => exact absurd h (by simp [szUnion])
  | succ hi ih =>
    rw [show szUnion (sizes i) lo (hi + 1) = Bool.rec (szUnion (sizes i) lo hi)
      (Nat.lor (szUnion (sizes i) lo hi) ((sizes i).getD hi 0)) (Nat.ble lo hi) from rfl, brec_eq] at h
    split_ifs at h with hl
    · rw [testBit_lor, Bool.or_eq_true, ← nth_eq] at h
      rcases h with h | h
      · exact ih h
      · rw [(sizes_conv i hi S h).2]; exact Nat.ble_eq.mp hl
    · exact ih h

lemma mem_shl {A S : ℕ} : Mem (Nat.shiftLeft A 64) S ↔ A.testBit S = true := by
  rw [Mem, testBit_shl, Nat.add_sub_cancel]; simp

lemma Pt.start (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) :
    Mem (degs (sizes n) g n n (closed g n n
      (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)))) (cone G n f x) := by
  have hc := hf.degx hE
  have h6 : G.degree x ≤ 6 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine hE.n7 _ (fun y hy => (hE.dom _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)).2) ?_
    intro a ha b hb
    rw [SimpleGraph.mem_neighborFinset] at ha hb
    exact hE.tri x a b ha hb
  have h0 : Mem (closed g n n (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)))
      (cone G n f x) := by
    refine closed_spec n _ (mem_lor.mpr (Or.inr (mem_shl.mpr ?_))) fun y hy hb => ?_
    · exact szUnion_spec (sizes n) 0 7 (cnt (tb (cone G n f x)) n) (by omega) (by omega) _
        ((sizes_spec n).2 (cnt (tb (cone G n f x)) n) (by omega) _ (cone_lt _ _ _ _) rfl)
    have h3 : ¬ G.Adj x (f y) := by
      intro h
      have := hb y hy (by rw [testBit_lor, testBit_pow2]; simp)
      rw [testBit_cone.mpr ⟨hy, h⟩, Nat.zero_testBit] at this
      exact absurd this (by simp)
    obtain ⟨z, h4, h5⟩ := hE.sat x hf.xW (f y) (hf.mem y hy).1 (hf.mem y hy).2.symm h3
    obtain ⟨k, hk, rfl⟩ := hf.surj z (hE.dom _ _ h4).2 (fun h => G.irrefl (h ▸ h4))
    have h6 : (nth g y).testBit k = true := by
      by_contra h
      exact hf.nadj y hy k hk (fun h' => G.irrefl (h' ▸ h5)) (by simpa using h) h5
    have := hb k hk (by rw [testBit_lor, h6, Bool.true_or])
    rw [testBit_cone.mpr ⟨hk, h4⟩, Nat.zero_testBit] at this
    exact absurd this (by simp)
  have key : ∀ k ≤ n, ∀ c, Mem c (cone G n f x) → Mem (degs (sizes n) g n k c) (cone G n f x) := by
    intro k
    induction k with
    | zero => exact fun _ c h => h
    | succ i ih =>
      intro hi c h
      have hin : i < n := by omega
      rw [show degs (sizes n) g n (i + 1) c = force (cnt (tb (nth g i)) n) fun r =>
        force (Nat.shiftLeft (szUnion (sizes n) (Nat.succ r) 7) 64) fun G1 =>
        force (Nat.shiftLeft (szUnion (sizes n) (Nat.succ (Nat.succ r)) 7) 64) fun G2 =>
        force (minus c (Nat.land G1 (prod 0 (Nat.pow 2 i) 0 n))) fun c1 =>
        force (minus c1 (Nat.land G2 (prod 0 (Nat.pow 2 i) (Nat.pow 2 i) n))) (degs (sizes n) g n i)
        from rfl]
      simp only [force_eq]
      have hd : G.degree x ≤ cnt (tb (nth g i)) n + if G.Adj x (f i) then 1 else 0 := by
        refine (hf.min _ (hf.mem i hin).1).trans ?_
        have hsub : G.neighborFinset (f i) ⊆ (((Finset.range n).filter fun j =>
            tb (nth g i) j = true).image f) ∪ (if G.Adj x (f i) then {x} else ∅) := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          by_cases hyx : y = x
          · subst hyx
            rw [if_pos hy.symm]; simp
          · obtain ⟨j, hj, rfl⟩ := hf.surj y (hE.dom _ _ hy).2 hyx
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
            rw [Finset.mem_filter, Finset.mem_range, tb_eq]
            refine ⟨hj, ?_⟩
            by_contra hb
            exact hf.nadj i hin j hj (by rintro rfl; exact G.irrefl hy) (by simpa using hb) hy
        rw [← SimpleGraph.card_neighborFinset_eq_degree, cnt_eq]
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        refine Nat.add_le_add Finset.card_image_le ?_
        split_ifs <;> simp
      rw [← hc] at hd
      refine ih (by omega) _ (mem_minus.mpr ⟨mem_minus.mpr ⟨h, fun h1 => ?_⟩, fun h1 => ?_⟩)
      · obtain ⟨h2, h3⟩ := mem_land.mp h1
        have h4 := szUnion_conv 7 (mem_shl.mp h2)
        rw [Mem, testBit_prod] at h3
        have h5 := h3.2 i hin (by rw [testBit_pow2]; simp)
        rw [Nat.zero_testBit, ← Bool.not_eq_true, testBit_cone] at h5
        rw [if_neg (fun h => h5 ⟨hin, h⟩)] at hd
        have : cnt (tb (nth g i)) n + 1 ≤ cnt (tb (cone G n f x)) n := h4
        omega
      · obtain ⟨h2, h3⟩ := mem_land.mp h1
        have h4 : cnt (tb (nth g i)) n + 1 + 1 ≤ cnt (tb (cone G n f x)) n := szUnion_conv 7 (mem_shl.mp h2)
        split_ifs at hd <;> omega
  exact key n le_rfl _ h0

lemma na10 : ∀ i j, NA TR 10 i j → NA TR 10 j i := by
  have key : ∀ i < 10, ∀ j < 10, (TR.getD i 0).testBit j = (TR.getD j 0).testBit i := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [← key i h1 j h2]; exact h4⟩

lemma na7 (i j : ℕ) (hi : i < 7) (hj : j < 7) (hij : i ≠ j) : NA R7 7 i j := by
  refine ⟨hi, hj, hij, ?_⟩
  have : ∀ i < 7, R7.getD i 0 = 0 := by decide
  rw [this i hi, Nat.zero_testBit]

lemma Env.no7 (hE : Env G W) : ¬ ∃ h : ℕ → Fin 21, (∀ i < 7, ∀ j < 7, h i = h j → i = j) ∧
    (∀ i j, NA R7 7 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 7, h i ∈ W := by
  rintro ⟨h, h1, h2, h3⟩
  have := hE.n7 ((Finset.range 7).image h) (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact h3 i (Finset.mem_range.mp hi)) (by
      intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      by_cases hij : i = j
      · subst hij; exact G.irrefl
      · exact h2 i j (na7 i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij))
  rw [Finset.card_image_of_injOn] at this
  · simp at this
  · intro i hi j hj h
    exact h1 i (by simpa using hi) j (by simpa using hj) h

lemma ext_sound (hE : Env G W) (hn : n < 19) {L : List ℕ}
    {Tb : Tab} {M N : ℕ} (h : ext Tb n L (sizes n) (pats (TR.take 10) 10) (pats R7 7) (Nat.lor 18446744073709551615
      (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)) M N = true) {f : ℕ → Fin 21}
    (hf : Pt G W x n (rowsOf M n) f) : Goal G W (n + 1) L := by
  rw [ext] at h
  generalize readG Tb M n N = z at h
  obtain ⟨gs, D⟩ := z
  dsimp only at h
  rw [nfN_eq, brec_true] at h
  obtain ⟨hsym, h⟩ := h
  have hsym := symB_sound hsym
  obtain ⟨tw, h1, h2⟩ := twins_sound n le_rfl [] (by simp) h
  have hE10 := hE.n10
  obtain ⟨k1, ts, h3, h4⟩ := facts1_sound (x := x) (g := rowsOf M n) (Z := Goal G W (n + 1) L) hE
    (R := TR.take 10) (r := 10) rfl (by
      intro i j h
      have ht : ∀ i < 10, (TR.take 10).getD i 0 = TR.getD i 0 := by decide
      have := na10 i j ⟨h.1, h.2.1, h.2.2.1, by rw [← ht i h.1]; exact h.2.2.2⟩
      exact ⟨this.1, this.2.1, this.2.2.1, by rw [ht j h.2.1]; exact this.2.2.2⟩) (by
      rintro ⟨h, p1, p2, p3⟩
      refine hE10 ⟨h, p1, fun i j hij => p2 i j ⟨hij.1, hij.2.1, hij.2.2.1, ?_⟩, p3⟩
      have : ∀ i < 10, (TR.take 10).getD i 0 = TR.getD i 0 := by decide
      rw [this i hij.1]; exact hij.2.2.2) (by omega) gs.1 0 [] _ (fun S _ h => by simp [Mem] at h) h1
  obtain ⟨k2, ts2, h5, h6⟩ := facts1_sound (x := x) (g := rowsOf M n) (Z := Goal G W (n + 1) L) hE
    (R := R7) (r := 7) rfl (fun i j h => na7 j i h.2.1 h.1 h.2.2.1.symm) hE.no7 (by omega) gs.2 k1 [] _ h4 h3
  rw [force_eq, force_eq, force_eq] at h5
  by_cases hk : Mem (clos tw k2) (cone G n f x)
  · exact clos_bs hsym h2 h6 _ (cone_lt _ _ _ _) hk f hf rfl
  · exact loopE_sound hE hsym h2 hn 5000 _ _ h5 _ (cone_lt _ _ _ _)
      (mem_minus.mpr ⟨hf.start hE, hk⟩) f hf rfl

end

lemma run_sound {p : ℕ → ℕ → Bool} (c : ℕ) : ∀ L D, run p c L D = true →
    ∀ j < c, ∃ N, p (L.getD j 0) N = true := by
  induction c with
  | zero => intro L D _ j hj; omega
  | succ c ih =>
    intro L D h j hj
    match L, D, h with
    | [], _, h => exact absurd h Bool.false_ne_true
    | _ :: _, [], h => exact absurd h Bool.false_ne_true
    | G :: L, N :: D, h =>
      have h2 := brec_true.mp (show (Bool.rec false (run p c L D) (force G fun G => p G N) : Bool) = true from h)
      cases j with
      | zero => exact ⟨N, by simpa using h2.1⟩
      | succ j => simpa using ih L D h2.2 j (by omega)

lemma dropL_getD (a : ℕ) (L : List ℕ) (j : ℕ) : (dropL a L).getD j 0 = L.getD (a + j) 0 := by
  have h : dropL a L = L.drop a := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [show dropL (a + 1) L = List.rec [] (fun _ r _ => r) (dropL a L) from rfl, ih, ← List.tail_drop]
      cases L.drop a <;> rfl
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

def Rng (p : ℕ → Prop) (L : List ℕ) (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → p (L.getD i 0)

theorem Rng.trans {p : ℕ → Prop} {L : List ℕ} {a b c : ℕ} (h : Rng p L a b) (h' : Rng p L b c) : Rng p L a c :=
  fun i h1 h2 => by
  by_cases hb : i < b
  exacts [h i h1 hb, h' i (by omega) h2]

theorem Rng.mem {p : ℕ → Prop} {L : List ℕ} {c : ℕ} (h : Rng p L 0 c) (hl : L.length = c) : ∀ M ∈ L, p M := by
  intro M hM
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hM
  rw [← List.getD_eq_getElem _ 0 hi]
  exact h i (Nat.zero_le _) (hl ▸ hi)

lemma rng_run {p : ℕ → ℕ → Bool} {q : ℕ → Prop} (hq : ∀ M N, p M N = true → q M) {a c : ℕ} {L D : List ℕ}
    (h : run p c (dropL a L) (dropL a D) = true) : Rng q L a (a + c) := by
  intro i h1 h2
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨N, h3⟩ := run_sound c _ _ h j (by omega)
  rw [dropL_getD] at h3
  exact hq _ N h3

def Done (Tb : Tab) (n : ℕ) (L : List ℕ) (M : ℕ) : Prop := ∃ N, ext Tb n L (sizes n) (pats (TR.take 10) 10)
  (pats R7 7) (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)) M N = true

theorem exts_done {Tb : Tab} {n a c : ℕ} {L L0 D : List ℕ} (h : exts Tb n L L0 D a c = true) :
    Rng (Done Tb n L) L0 a (a + c) := by
  rw [exts, nfN_eq, nfN_eq, nfN_eq, force_eq, nfN_eq] at h
  exact rng_run (fun M N h => ⟨N, h⟩) h

def Cov (n : ℕ) (L : List ℕ) : Prop := ∀ (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)), W.card = n → Tri G →
  (¬ ∃ h : ℕ → Fin 21, (∀ i < 10, ∀ j < 10, h i = h j → i = j) ∧
    (∀ i j, NA TR 10 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 10, h i ∈ W) →
  (∀ J ⊆ W, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card ≤ 6) → Goal G W n L

lemma cov_one : Cov 1 [0] := by
  intro G W hW _ _ _
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hW
  refine ⟨0, by simp, fun _ => y, ⟨fun i hi j hj _ => by omega, fun i hi j hj hij => absurd hij (by omega)⟩,
    fun i _ => by simp⟩

theorem cov_step {Tb : Tab} {n c : ℕ} {L0 L : List ℕ} (hn : n < 19) (hl : L0.length = c) (h : Rng (Done Tb n L) L0 0 c)
    (hc : Cov n L0) :
    Cov (n + 1) L := by
  intro G0 W hW htri h10 h7
  let P : SimpleGraph (Fin 21) → Prop := fun K => Tri K ∧ (∀ a b, K.Adj a b → a ∈ W ∧ b ∈ W) ∧
    ∀ a ∈ W, ∀ b ∈ W, G0.Adj a b → K.Adj a b
  let K0 : SimpleGraph (Fin 21) := SimpleGraph.mk (fun a b => G0.Adj a b ∧ a ∈ W ∧ b ∈ W)
    ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩ ⟨fun a h => G0.irrefl h.1⟩
  have hK0 : P K0 := ⟨fun x y z h1 h2 h3 => htri x y z h1.1 h2.1 h3.1, fun a b h => h.2,
    fun a ha b hb h => ⟨h, ha, hb⟩⟩
  obtain ⟨K, hK, hmax⟩ := Finite.exists_le_maximal (p := P) hK0
  obtain ⟨⟨k1, k2, k3⟩, hmax⟩ := hmax
  have hE : Env K W := by
    refine ⟨k1, k2, fun a ha b hb hab hn => ?_, ?_, ?_⟩
    · by_contra hno
      push Not at hno
      have hP : P (K ⊔ SimpleGraph.edge a b) := by
        refine ⟨?_, ?_, fun x hx y hy h => Or.inl (k3 x hx y hy h)⟩
        · intro x y z h1 h2 h3
          simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h1 h2 h3
          have hno' : ∀ z, K.Adj a z → K.Adj b z → False := hno
          have s := fun x y => K.adj_comm x y
          rcases h1 with h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1'⟩ <;>
          rcases h2 with h2 | ⟨⟨h2a, h2b⟩ | ⟨h2a, h2b⟩, h2'⟩ <;>
          rcases h3 with h3 | ⟨⟨h3a, h3b⟩ | ⟨h3a, h3b⟩, h3'⟩ <;> subst_vars <;>
          first
            | exact k1 _ _ _ h1 h2 h3
            | exact (K.irrefl h1).elim
            | exact (K.irrefl h2).elim
            | exact (K.irrefl h3).elim
            | exact absurd rfl ‹_›
            | exact hno' _ (by assumption) (by assumption)
            | exact hno' _ ((s _ _).mp (by assumption)) (by assumption)
            | exact hno' _ (by assumption) ((s _ _).mp (by assumption))
            | exact hno' _ ((s _ _).mp (by assumption)) ((s _ _).mp (by assumption))
        · intro x y h
          simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h
          rcases h with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
          exacts [k2 x y h, ⟨ha, hb⟩, ⟨hb, ha⟩]
      have := hmax hP le_sup_left (show (K ⊔ SimpleGraph.edge a b).Adj a b by
        simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hab])
      exact hn this
    · rintro ⟨h, p1, p2, p3⟩
      exact h10 ⟨h, p1, fun i j hij ha => p2 i j hij (k3 _ (p3 i hij.1) _ (p3 j hij.2.1) ha), p3⟩
    · exact fun J hJ hi => h7 J hJ fun a ha b hb h => hi a ha b hb (k3 a (hJ ha) b (hJ hb) h)
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image W (fun v => K.degree v)
    (Finset.card_pos.mp (by omega))
  obtain ⟨M, hM, f, hf, hfW⟩ := hc K (W.erase x) (by rw [Finset.card_erase_of_mem hx]; omega) k1
    (fun ⟨h, p1, p2, p3⟩ => hE.n10 ⟨h, p1, p2, fun i hi => Finset.mem_of_mem_erase (p3 i hi)⟩)
    (fun J hJ => hE.n7 J (hJ.trans (Finset.erase_subset _ _)))
  obtain ⟨N, hext⟩ := h.mem hl M hM
  have hPt : Pt K W x n (rowsOf M n) f := by
    refine ⟨hf, fun i hi => ⟨Finset.mem_of_mem_erase (hfW i hi), Finset.ne_of_mem_erase (hfW i hi)⟩, hx, ?_, hmin⟩
    intro z hz hzx
    have : (Finset.range n).image f = W.erase x := by
      refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        exact hfW i (Finset.mem_range.mp hi)
      · rw [Finset.card_image_of_injOn, Finset.card_range, Finset.card_erase_of_mem hx]
        · omega
        · intro i hi j hj h
          exact hf.inj i (by simpa using hi) j (by simpa using hj) h
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp (this ▸ Finset.mem_erase.mpr ⟨hzx, hz⟩ : z ∈ (Finset.range n).image f)
    exact ⟨i, Finset.mem_range.mp hi, e⟩
  obtain ⟨M', hM', h', hb, hw⟩ := ext_sound hE hn hext hPt
  exact ⟨M', hM', h', ⟨hb.inj, fun i hi j hj hij hbit ha =>
    hb.nadj i hi j hj hij hbit (k3 _ (hw i hi) _ (hw j hj) ha)⟩, hw⟩

noncomputable def segR (Tb : Tab) (m d : ℕ) (L D : List ℕ) (a c : ℕ) : Bool :=
  run (fun G N => Prod.rec (fun gs N => cut N (Nat.succ m) fun x D => seg m d G gs x [] [] false D) (readG Tb G m N)) c
    (dropL a L) (dropL a D)

def NoCfg (m d G0 : ℕ) : Prop := ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
  ∀ f, ¬ Cfg G v m (rowsOf G0 m) f

theorem segR_sound {Tb : Tab} {m d a c : ℕ} {L D : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : segR Tb m d L D a c = true) : Rng (NoCfg m d) L a (a + c) := by
  refine rng_run (fun G N h => ?_) h
  generalize readG Tb G m N = z at h
  obtain ⟨gs, N⟩ := z
  dsimp only at h
  rw [cut, force_eq, force_eq] at h
  exact fun K v hK hdeg f => seg_done hm hd h K v hK hdeg f

theorem chain_step {m d G0 x D : ℕ} {gs : GS} {ex ks : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : seg m d G0 gs x ex ks true D = true)
    (hr : ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f (ex ++ ks)) :
    ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f ex := by
  intro G v hG hdeg f hf hex
  refine hr G v hG hdeg f hf fun u hu S hS => ?_
  rcases List.mem_append.mp hS with hS | hS
  exacts [hex u hu S hS, (seg_sound hm hd h G v hG hdeg f hf hex).1 u hu S hS]

theorem chain_last {m d G0 x D : ℕ} {gs : GS} {ex : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : seg m d G0 gs x ex [] false D = true) (G : SimpleGraph (Fin 21)) (v : Fin 21) (hG : Ctx G v d)
    (hdeg : G.degree v = d) (f : ℕ → Fin 21) (hf : Cfg G v m (rowsOf G0 m) f) :
    ¬ Av G v m (rowsOf G0 m) f ex := fun hex =>
  absurd (seg_sound hm hd h G v hG hdeg f hf hex).2 (by simp)

theorem chain_done {m d G0 : ℕ} (h : ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f []) : NoCfg m d G0 :=
  fun G v hG hdeg f hf => h G v hG hdeg f hf fun _ _ _ hS => by simp at hS

theorem rng_one {p : ℕ → Prop} {a N : ℕ} {L : List ℕ} (hN : L.getD a 0 = N) (h : p N) : Rng p L a (a + 1) :=
  fun i h1 h2 => by rw [show i = a by omega, hN]; exact h

def tl : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)]

lemma tl_mem : ∀ i < 11, ∀ j < 11, i < j → (TR.getD i 0).testBit j = true → (i, j) ∈ tl := by
  have key : ∀ i < 11, ∀ j < 11, (!(Nat.blt i j) || !((TR.getD i 0).testBit j) ||
      tl.any fun p => Nat.beq p.1 i && Nat.beq p.2 j) = true := by decide
  intro i hi j hj h1 h2
  have h := key i hi j hj
  rw [h2, show Nat.blt i j = true from Nat.blt_eq.mpr h1] at h
  simp only [Bool.not_true, Bool.or_self, Bool.false_or, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨a, b⟩, h3, rfl, rfl⟩ := h
  exact h3

def Occ (C : SimpleGraph (Fin 21)) : Prop :=
  ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) → (i.val, j.val) ∈ tl

lemma occ_of {C : SimpleGraph (Fin 21)} (h : ∃ h : ℕ → Fin 21, (∀ i < 11, ∀ j < 11, h i = h j → i = j) ∧
    ∀ i j, NA TR 11 i j → ¬ C.Adj (h i) (h j)) : Occ C := by
  obtain ⟨h, h1, h2⟩ := h
  refine ⟨⟨fun i => h i.val, fun i j hij => Fin.ext (h1 i i.isLt j j.isLt hij)⟩, fun i j hij ha => ?_⟩
  have hij' : i.val < j.val := hij
  by_contra hc
  refine h2 i j ⟨i.isLt, j.isLt, hij'.ne, ?_⟩ ha
  by_contra hb
  exact hc (tl_mem i i.isLt j j.isLt hij' (by simpa using hb))

lemma tri_of {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3) : Tri C := fun x y z h1 h2 h3 =>
  hC {x, y, z} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)

lemma ctx_of {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3)
    (hm : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) (h7 : ∀ v, C.degree v ≤ 7)
    (ha : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7)
    (ho : ¬ Occ C) {v : Fin 21} (hv : ∀ w, C.degree v ≤ C.degree w) : Ctx C v (C.degree v) := by
  refine ⟨tri_of hC, hm, h7, hv, fun h => ho (occ_of h), ?_⟩
  rintro ⟨h, h1, h2⟩
  have h3 := ha ((Finset.range 8).image h) (by
    intro a ha b hb hab
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    have key : ∀ i < 8, R8.getD i 0 = 0 := by decide
    exact h2 i j ⟨hi, hj, fun h => hab (by rw [h]), by rw [key i hi, Nat.zero_testBit]⟩)
  rw [Finset.card_image_of_injOn] at h3
  · simp at h3
  · intro i hi j hj h
    exact h1 i (by simpa using hi) j (by simpa using hj) h

def Fit (C : SimpleGraph (Fin 21)) (v : Fin 21) (m N : ℕ) (f : ℕ → Fin 21) : Prop :=
  (∀ i < m, ∀ j < m, f i = f j → i = j) ∧ (∀ x, (x ≠ v ∧ ¬ C.Adj v x) ↔ ∃ i < m, f i = x) ∧
    ∀ i < m, ∀ j < m, C.Adj (f i) (f j) → N.testBit (m * i + j) = true

lemma cfg_of {C : SimpleGraph (Fin 21)} {v : Fin 21} {m N : ℕ} {f : ℕ → Fin 21} (h : Fit C v m N f) :
    Cfg C v m (rowsOf N m) f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨h1, fun i hi j hj _ hb ha => ?_⟩, fun i hi => ((h2 _).mpr ⟨i, hi, rfl⟩).1,
    fun i hi => ((h2 _).mpr ⟨i, hi, rfl⟩).2, fun x hx hv => (h2 x).mp ⟨hx, hv⟩⟩
  rw [testBit_rows hi hj, h3 i hi j hj ha] at hb
  simp at hb

lemma occ_of_noCfg {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3)
    (hm : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) (h7 : ∀ v, C.degree v ≤ 7)
    (ha : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7)
    {v : Fin 21} (hv : ∀ w, C.degree v ≤ C.degree w) {m d N : ℕ} (hd : C.degree v = d) (hN : NoCfg m d N)
    {f : ℕ → Fin 21} (hf : Fit C v m N f) : Occ C := by
  by_contra ho
  subst hd
  exact hN C v (ctx_of hC hm h7 ha ho hv) rfl f (cfg_of hf)

lemma parity {C : SimpleGraph (Fin 21)} (h7 : ∀ v, C.degree v ≤ 7) {v : Fin 21}
    (hv : ∀ w, C.degree v ≤ C.degree w) : C.degree v ≤ 6 := by
  by_contra hn
  have h1 := C.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun w _ => (show C.degree w = 7 by have := h7 w; have := hv w; omega)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

noncomputable def nonN (C : SimpleGraph (Fin 21)) (v : Fin 21) : Finset (Fin 21) :=
  Finset.univ.filter fun x => x ≠ v ∧ ¬ C.Adj v x

lemma nonN_card (C : SimpleGraph (Fin 21)) (v : Fin 21) : C.degree v + (nonN C v).card = 20 := by
  have h1 : (nonN C v) = (insert v (C.neighborFinset v))ᶜ := by
    ext x; simp [nonN]
  rw [h1, Finset.card_compl, Finset.card_insert_of_notMem (by simp), C.card_neighborFinset_eq_degree]
  have : C.degree v < 21 := by simpa using C.degree_lt_card_verts v
  simp only [Fintype.card_fin]
  omega

lemma goal_of {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3)
    (ha : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7) (ho : ¬ Occ C) {v : Fin 21}
    {n : ℕ} {L : List ℕ} (hL : Cov n L) {W : Finset (Fin 21)} (hW : W ⊆ nonN C v) (hc : W.card = n) :
    Goal C W n L := by
  have hv : ∀ x ∈ W, x ≠ v ∧ ¬ C.Adj v x := fun x hx => (Finset.mem_filter.mp (hW hx)).2
  refine hL C W hc (tri_of hC) ?_ ?_
  · rintro ⟨h, h1, h2, h3⟩
    refine ho (occ_of ⟨fun i => if i < 10 then h i else v, ?_, ?_⟩)
    · intro i hi j hj hij
      dsimp only at hij
      split_ifs at hij with a b b
      exacts [h1 i a j b hij, absurd hij (hv _ (h3 i a)).1, absurd hij.symm (hv _ (h3 j b)).1, by omega]
    · rintro i j ⟨hi, hj, hij, hb⟩
      dsimp only
      split_ifs with a b b
      · exact h2 i j ⟨a, b, hij, hb⟩
      · exact fun h => (hv _ (h3 i a)).2 h.symm
      · exact (hv _ (h3 j b)).2
      · exact C.irrefl
  · intro J hJ hi
    have hvJ : v ∉ J := fun h => (hv v (hJ h)).1 rfl
    have := ha (insert v J) (by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact (hv y (hJ hy)).2
      · exact fun h => (hv x (hJ hx)).2 h.symm
      · exact hi x hx y hy)
    rw [Finset.card_insert_of_notMem hvJ] at this
    omega

lemma fit_of {C : SimpleGraph (Fin 21)} {v : Fin 21} {n : ℕ} {L : List ℕ} (hc : (nonN C v).card = n)
    (h : Goal C (nonN C v) n L) : ∃ M ∈ L, ∃ f, Fit C v n M f := by
  obtain ⟨M, hM, f, hf, hW⟩ := h
  have hi : (Finset.range n).image f = nonN C v := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      exact hW i (Finset.mem_range.mp hi)
    · rw [Finset.card_image_of_injOn, Finset.card_range, hc]
      intro i hi j hj h
      exact hf.inj i (by simpa using hi) j (by simpa using hj) h
  refine ⟨M, hM, f, hf.inj, fun x => ?_, fun i hi j hj ha => ?_⟩
  · have : x ∈ nonN C v ↔ x ∈ (Finset.range n).image f := by rw [hi]
    simpa [nonN] using this
  · by_contra hb
    refine hf.nadj i hi j hj (by rintro rfl; exact C.irrefl ha) ?_ ha
    rw [testBit_rows hi hj]; simpa using hb



/-! ### Chaining (`segN`) and Edge-Count Filtering (`segR_filt`) Helpers -/

noncomputable def segN (Tb : Tab) (m d G : ℕ) (ex ks : List ℕ) (z : Bool) (N : ℕ) : Bool :=
  Prod.rec (fun gs N => cut N (Nat.succ m) fun x D => seg m d G gs x ex ks z D) (readG Tb G m N)

theorem segN_step {Tb : Tab} {m d G0 N : ℕ} {ex ks : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : segN Tb m d G0 ex ks true N = true)
    (hr : ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f (ex ++ ks)) :
    ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f ex := by
  rw [segN] at h
  generalize readG Tb G0 m N = z at h
  obtain ⟨gs, N⟩ := z
  dsimp only at h
  rw [cut, force_eq, force_eq] at h
  exact chain_step hm hd h hr

theorem segN_last {Tb : Tab} {m d G0 N : ℕ} {ex : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : segN Tb m d G0 ex [] false N = true) :
    ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f ex := by
  rw [segN] at h
  generalize readG Tb G0 m N = z at h
  obtain ⟨gs, N⟩ := z
  dsimp only at h
  rw [cut, force_eq, force_eq] at h
  exact chain_last hm hd h

noncomputable def rowDeg (m r : ℕ) : ℕ :=
  Nat.rec 0 (fun j ih => Bool.rec ih (Nat.succ ih) (tb r j)) m

noncomputable def edgeSum (m M : ℕ) : ℕ :=
  let g := rowsOf M m
  Nat.rec 0 (fun i ih => Nat.add ih (rowDeg m (nth g i))) m

noncomputable def isTF (m M : ℕ) : Bool :=
  let g := rowsOf M m
  allB (fun i => allB (fun j => !(tb (nth g i) j) || Nat.beq (Nat.land (nth g i) (nth g j)) 0) m) m

noncomputable def segR_filt (Tb : Tab) (m d lo hi : ℕ) (L D : List ℕ) (a c : ℕ) : Bool :=
  run (fun G N => Bool.rec true
    (Prod.rec (fun gs N => cut N (Nat.succ m) fun x D => seg m d G gs x [] [] false D) (readG Tb G m N))
    (and (Nat.ble lo (edgeSum m G)) (Nat.ble (edgeSum m G) hi))) c (dropL a L) (dropL a D)

theorem segR_filt_sound {Tb : Tab} {m d lo hi a c : ℕ} {L D : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : segR_filt Tb m d lo hi L D a c = true) :
    Rng (fun G => lo ≤ edgeSum m G → edgeSum m G ≤ hi → NoCfg m d G) L a (a + c) := by
  refine rng_run (fun G N h hlo hhi => ?_) h
  have hb : (and (Nat.ble lo (edgeSum m G)) (Nat.ble (edgeSum m G) hi)) = true := by
    simp [Nat.ble_eq, hlo, hhi]
  rw [hb] at h
  dsimp only at h
  generalize readG Tb G m N = z at h
  obtain ⟨gs, N⟩ := z
  dsimp only at h
  rw [cut, force_eq, force_eq] at h
  exact fun K v hK hdeg f => seg_done hm hd h K v hK hdeg f

lemma isTF_spec {m M : ℕ} (h : isTF m M = true) :
    ∀ i < m, ∀ j < m, ∀ k < m,
      M.testBit (m * i + j) = true → M.testBit (m * i + k) = true → M.testBit (m * j + k) = false := by
  intro i hi j hj k hk hij hik
  have h1 := allB_iff.mp h i hi
  have h2 := allB_iff.mp h1 j hj
  have hbi : (nth (rowsOf M m) i).testBit j = true := by
    rw [testBit_rows hi hj]; exact hij
  rw [tb_eq, hbi] at h2
  simp only [Bool.not_true, Bool.false_or, Nat.beq_eq] at h2
  have h3 := congrArg (fun z => z.testBit k) h2
  rw [testBit_land, testBit_rows hi hk, testBit_rows hj hk, hik] at h3
  simpa using h3

lemma rowDeg_eq (m r : ℕ) :
    rowDeg m r = ((Finset.range m).filter (fun j => r.testBit j = true)).card := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show rowDeg (m + 1) r = Bool.rec (rowDeg m r) (Nat.succ (rowDeg m r)) (tb r m) from rfl,
      brec_eq, tb_eq, Finset.range_add_one, Finset.filter_insert]
    by_cases hb : r.testBit m = true
    · rw [if_pos hb, if_pos hb, Finset.card_insert_of_notMem (by simp), ih]
    · rw [if_neg hb, if_neg hb, ih]

lemma edgeSum_eq (m M : ℕ) :
    edgeSum m M = ∑ i ∈ Finset.range m, ((Finset.range m).filter (fun j => M.testBit (m * i + j) = true)).card := by
  have aux : ∀ k ≤ m,
      (Nat.rec 0 (fun i ih => Nat.add ih (rowDeg m (nth (rowsOf M m) i))) k : ℕ) =
      ∑ i ∈ Finset.range k, ((Finset.range m).filter (fun j => M.testBit (m * i + j) = true)).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (Nat.rec 0 (fun i ih => Nat.add ih (rowDeg m (nth (rowsOf M m) i))) (k + 1) : ℕ) =
          Nat.add (Nat.rec 0 (fun i ih => Nat.add ih (rowDeg m (nth (rowsOf M m) i))) k)
            (rowDeg m (nth (rowsOf M m) k)) from rfl,
        Finset.sum_range_succ, ← ih (by omega), rowDeg_eq]
      congr 1
      refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
      rw [testBit_rows (by omega) (Finset.mem_range.mp hj)]
  exact aux m le_rfl

lemma maxTF_edgeSum {C D : SimpleGraph (Fin 21)} {v : Fin 21} {m M : ℕ} {f : ℕ → Fin 21}
    (hW : (nonN C v).card = m)
    (hMax : ∀ u ∈ nonN C v, ∀ w ∈ nonN C v, u ≠ w → ¬ D.Adj u w →
      ∃ z ∈ nonN C v, D.Adj u z ∧ D.Adj w z)
    (hBase : Base D m (rowsOf M m) f) (hMem : ∀ i < m, f i ∈ nonN C v)
    (hTF : isTF m M = true) :
    ((nonN C v ×ˢ nonN C v).filter (fun p => D.Adj p.1 p.2)).card = edgeSum m M := by
  have hImg : (Finset.range m).image f = nonN C v := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hMem i (Finset.mem_range.mp hi)
    · rw [Finset.card_image_of_injOn (fun i hi j hj h =>
        hBase.inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h),
        Finset.card_range, hW]
  have hAdj : ∀ i < m, ∀ j < m, D.Adj (f i) (f j) ↔ M.testBit (m * i + j) = true := by
    intro i hi j hj
    constructor
    · intro ha
      by_contra hnb
      have hb : M.testBit (m * i + j) = false := by cases h : M.testBit (m * i + j) <;> simp_all
      have hij : i ≠ j := fun h => by subst h; exact D.loopless.irrefl (f i) ha
      exact hBase.nadj i hi j hj hij (by rw [testBit_rows hi hj]; exact hb) ha
    · intro hb
      by_contra hna
      have hij : i ≠ j := by
        rintro rfl
        exact absurd (isTF_spec hTF i hi i hi i hi hb hb) (by simp [hb])
      obtain ⟨z, hz, huz, hwz⟩ := hMax (f i) (hMem i hi) (f j) (hMem j hj)
        (fun h => hij (hBase.inj i hi j hj h)) hna
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (hImg.symm ▸ hz)
      have hk' := Finset.mem_range.mp hk
      have hik : M.testBit (m * i + k) = true := by
        by_contra hnb
        have hb' : M.testBit (m * i + k) = false := by cases h : M.testBit (m * i + k) <;> simp_all
        have hik_ne : i ≠ k := fun h => by subst h; exact D.loopless.irrefl (f i) huz
        exact hBase.nadj i hi k hk' hik_ne (by rw [testBit_rows hi hk']; exact hb') huz
      have hjk : M.testBit (m * j + k) = true := by
        by_contra hnb
        have hb' : M.testBit (m * j + k) = false := by cases h : M.testBit (m * j + k) <;> simp_all
        have hjk_ne : j ≠ k := fun h => by subst h; exact D.loopless.irrefl (f j) hwz
        exact hBase.nadj j hj k hk' hjk_ne (by rw [testBit_rows hj hk']; exact hb') hwz
      exact absurd (isTF_spec hTF i hi j hj k hk' hb hik) (by simp [hjk])
  rw [edgeSum_eq]
  have hBij : ((nonN C v ×ˢ nonN C v).filter (fun p => D.Adj p.1 p.2)).card =
      ((Finset.range m ×ˢ Finset.range m).filter (fun p => M.testBit (m * p.1 + p.2) = true)).card := by
    symm
    refine Finset.card_bij (fun (p : ℕ × ℕ) _ => (f p.1, f p.2)) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨⟨hMem i hp.1.1, hMem j hp.1.2⟩, (hAdj i hp.1.1 j hp.1.2).mpr hp.2⟩
    · rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨hBase.inj i1 h1.1.1 i2 h2.1.1 heq.1, hBase.inj j1 h1.1.2 j2 h2.1.2 heq.2⟩
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product] at hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hImg.symm ▸ hxy.1.1)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hImg.symm ▸ hxy.1.2)
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      exact ⟨(i, j), by simp [hi', hj', (hAdj i hi' j hj').mp hxy.2], rfl⟩
  rw [hBij, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]


def Tb : Tab := (
  0x520361478a9410236758a9654031278a9a0243167589761243058a9624130758a9762431058a9542136078a9724316058a9a9241360758024316758a9524136078a9824163075a9a9876543210832416075a9a2413607589,
  0xfffa93f3d0fffff203a0fffff21240fffff102f0fffa82f300fffff01350fffff10350fffff043e0fffff10230fffff20250fffff20150ffffff31c0fffa20f430ffa930f400ffff210300fffff623a0fffff102d0fffff17260fffff402e0fffff46250fffff21250ffff6174b0ffff426310ffffff0350fffa90f350fffa93f3a0ffff7212e0fffff01270fffff202c0fffff402a0fffff022a0ffffff2170fffa85f380ffffff21f0ffff76f321ffff504330fff6302350ffff634350fffff17360fffff17350ffff426350fffff012d0ffffff2100ffffff2150ffa973f400fffa97f300ffffff1160fffff64250fffff042e0ffff426250fff7301340fffff64200fffff172f0fffff262a0fffff622a0fffff17290fffa76f300fffa50f300fffa87f300fff7301350ffffff3170ffffff2130ffa986f400fffff67190fff875f410ffa865f410fff7321460fff73214d0fffa75f3f0fffa50f370ffff213310ffff602350ffff210350ffffff5340ffffff1140ffff731210ffa830f4d0fffff31200fff5304370ffff4103e0fffff76390fffff25340ffffff3140ffffff3100ff73201550ff73201540fff63044e0fff5312340ffff2103a0ffff210250fffa30f370fffa30f3f0ff653045d0ffa970f450ffa972f430fffa92f460ffff746450ffff7464c0fff4210450fffff10300ffff4263c0a96530f6d0ffffa9f460ffa810f400ffa840f400ffa930f470ffa942f470fff7321440ffa530f470fff82134a0fff8413410fff84134d0ffff2104a0fff7426400fff7426470fffa94f300fffa10f3a0fffa52f330fffa40f370fff82133a0ffff312300fff850f330ffff654340ffff721340ffff612350fffff103a0ffff210330ffff420300fffff17300fffff17390ffffff8330fff82133d0fff6502330fffa30f310ffff504370fff65343e0ffff746370ffa820f470ffa632f400fff65024f0fff84134a0fff7321470fffa90f300fffa90f370fffa20f3f0ffffff1110fffff67390ffa950f4e0ffa942f400fff7321360ffa730f4f0fffff17200ffff426340fffa20f300ffff602370ffff6543e0ffffa7f200fffff202f0a98650f6e0ffa950f4d0ffa410f400ffa740f450ffa730f490ffa750f450ffa730f400fff6304470fffa94f370fffa90f3d0fffa52f3f0fffa40f300fff4210350fffff10270ffff4203a0ffffff3160fffff31250ffff420270fffff17170ffff420370fffff17370fffa54f370fffa60f300ffff654350ffff210370ffff425380ffffa5f270ffffa5f200fffa10f300fff875f330ffff7463b0ffff823310ffff420330fff73013d0ffa832f470ffa862f400ffa872f400fff51024f0fff65044d0ff73201450ff651024f0fff7321450ff65312410ff653044d0ff842134d0fffa96f3e0fffa90f3a0fffa80f3e0fffa50f3f0fff51023a0fff875f340fffa51f300fff870f330fffa20f370fffa82f330fff7201330fff5102330fff84133a0ffffa0f3c0ffff746350fff6304300fff63043e0ffff5023f0fff7426350fff6304350fffff38310ffffffa300fffa96f300fff7321490fffa86f300fffff202a0ffa860f400ffa630f400fffa91f3d0ffff6023a0ffff602300fffa80f300ffffa9f360fff7426370ffff726290fffff02270ffa832f400fffa70f350ffff813210ffffff4150fffa80f330ffffa8f230ffff6542e0fffff17250fffff17270ffffff11d0ff8750f480ffffff2140fffff17240fffff76290fffff31260fff7301300ffff731390ffffff62a0ffffff7270ffffff1170ffffff1100fffa83f300ffff4102e0ffffff1130ffffff4100fffa93f300ffff721370ffff3013d0fffff17230fffff45280ffffff11a0ffffff3110ffff731270ffff76f221fffff01250fffff10250fffff10150fffff20170ffffff31a0fffff45180fff8213310fff7201350ffff5043d0fff8413310ffffa0f2c0fffff20270fff873f310fff65023f0ffff726390ffff6173b0ffff823210ffff425280fffff25140fffa75f300ffff504270fffff25240ffffff0250fffa92f360ffff721350ffff721270ffff746270ffffff5240ffffff5140fffa52f300fff510f3d0ffffa9f260ffff5022f0fffff76190fffa91f300fffa50f350fffa30f300fff51023f0fff65043d0fff7321370fffff02230ffff301250fffff01230fffff20230ffffff8230ffffff1150fff765f321ffff6172b0fffff67290fffff38210ffffff7221ffffffa200ff7654f421fffff38110ffffff8130ffffffa100ffffff61a0ffffff7121ffffff0150ffffff7170fffff6f172fffff7f182fffff1f172fffff5f172fffff5f1f2fffffff102fffff4f102fffff7f172fffff6f102fffff1f102fffff0f1c2fffff9f162fffff8f102fffff7f102fffff8f132fffff5f102fffff1f1d2fffff1f1a2fffffff123fffff3f102fffff2f102fffff6f123,
  0x44c44105505e05c16416e49656657210d4c413004e0954286080b50d40b409a0ac13408d5002200720350cb58317104b44a48c1821a641055404d60041c0a50921704a007405a4916200330194a24851a21321e158146050145252302c42208a44410c51209c5410931484181dc4a303640c4a848951659044842a4401525484301880d10f014c42003a09909840146a0ca0270c50170c40d008319148d12619514540202b03402a1231850561b04055045a140948446115106611601540408e0e10d800d0070860130510aa5625a042302e09103102540659442940a01602410314340054249d50501a01e0a20c909606a11208c20001d0780850540580c30c112016006903c00b1a00c818004900a1a40304081421224421214a91901631111844905100890434801141500520a900e4685524884941611944a118918110604a01404c4124161055140461624490064144620620260641440630030111a104502903209008200c0440a80841040c00280051410880410b00a40cc0a00e00380a102302114001c018081020068100102061110048445042101094070050022060012040080001009008002010004000,
  288,
  0x16001e140a1e002a1a002c1a00f8b514081e19ea1e0000b344ea8301021a00da1744428300005e08044200d81b000e1304085d00e61a00ce17002e180402210d822000081000000500803500061b103e1e00fc350000811c925000081b08311a180e1e040c6c08081e04081e013a19002e1a18121e00561a0c0cf30c10f500203500b81b008e1b3464360c3a67002016345a36006a1b00601b00007b004e1b00040b0c025000721a104e1e008416008e160c0420040893000e190000c20000c1005417004e1708108a0c12201c788234d61e04d61e2006ab00761800cc160c302100081818901e0c921e044425081086000033007a1608901f00681639841e007e1915841e008f0f005416181625008a1a1c142000641b183e1e39001e00901a00921b010a16004c16000041006a1a0c702010141f00621a0c0a21047a1e00013e00361804041e184a1e009819004e19000091000a1b097425583c83045a1e5c3c830c022000181b083a1e09161e5c1ae100da3501341a146a820830e4000837003817401ae15cea8310921e00f21a0c901f042c3c00041c0c92200404500c0c2001a21600000900321b004c1b200aab08441e04441e000635183c1e00ce3508541e000a1904601e3c0b220c121e08121e08162500006e0c70210078180c0c1e72001e08061e3c908204103c0c54210410eb00101600241b00087519181e085a1e005a1700401818521e14521e00003000021b007e1601681a14801e013a1a104c1e01261a044a1e00d05f00481a05161e18d61e04701e000ca000921808d61e1c7a2004084018642004043c080242000608001417003a1600383501ea1a001035040e1e08781e00040201441a00006f0c3c1e0000a70012350004180000f914661e08201e04161e00081900b216040e3c00201b00f018100a1e3c3e2000ac191c3a672070a600003d00b61a00041700ac1a009217003e19007a1714441e00023504141f0c0c210c0ef408501e08641e0c5a2000001d04501e18662000e41600301700161700a0160c781e08028a3c3af700503500841a00241800301814741e08601e381ae10c925004641e0c2cf0005c1b080c4200aa180c6a1e0c063c144c1e04302108141f0c5e200000c300261a18741e0c441e012e170000a9001416009e19080d3a08321e00983508362500de171c162014781e001e16045e1e00241600901b00083f04062104141e04801e04101e0000ec0000b20c0ebd00041b001c1700da1a0402200c2020006c19040c3c00c41a0c06200020180c526c00ac1b00015804321e00008400007f04181e0c3a21004c350c4c2000005200341800009500ca1b084e1e00000e00004b080c1e040d2d005e1b044e1e0c322000a01a00861800801804341e0054180c1420040c1e00643504921e0c6420000c35085e1e008417000e170c3a200c102000281a005a35080e1e08141e009e175c428300003e005e1700007500ae1a006c1a0000fd01181a0c4c1e04121e20daab08801e08161e0830420c16202016a608921e18441e0000340000bb00801a08341e00681a001e1a00004a08181e0000ae000c1600009400a21b041020043020000004184c1e00d21800000800007600002f00002d008a1600661a0000bf040420000817003c1a0000720000a8007e1b046e1e00005a203ae72166ab00007c00ce1a080a1e040c21040a1e007c1b00be1a001a180c44200000ef00004f00581a04561e0c5220084c1e000c3a00701a00000d00181800501a0000f6044c1e00101b00541a00441b00004e08561e0000b8040620080cab00d81a009e1a00008f00981a005c1700d61a00b21a00002a00323500002300381a000e35000e1b00101800181a00441700000b00601a0000be000006000031005e1a04521e00301a006e1a00341a080486040e20001217000007086e1e00000c000044007a1a003a1a007a1b00003a08521e00002c00000200000a00009900141a00161b000001005a1a00b81a00005d000047005c1a00021a000e1a00521a00201a00002200000000003200002b00121a00061a00241a00161a00041a000040001c1a003e1a00003f00641a00441a00321a00101a001418004e1a000c1a040c20004c1a000a1a00081a00921a00001c)

def L1 : List ℕ := [0]
noncomputable def L2 : List ℕ := nfN L1 fun l => ups 1 1 1 l 0x1
noncomputable def L3 : List ℕ := nfN L2 fun l => ups 2 1 1 l 0x2
noncomputable def L4 : List ℕ := nfN L3 fun l => ups 3 1 2 l 0x2a
noncomputable def L5 : List ℕ := nfN L4 fun l => ups 4 2 3 l 0x5724
noncomputable def L6 : List ℕ := nfN L5 fun l => ups 5 3 4 l 0x3720de6
noncomputable def L7 : List ℕ := nfN L6 fun l => ups 6 4 6 l 0xabc32a293108
noncomputable def L8 : List ℕ := nfN L7 fun l => ups 7 6 9 l 0x33977d0326d1aace37b749
noncomputable def L9 : List ℕ := nfN L8 fun l => ups 8 9 14 l 0xde599cd44cdc7ddec3fa35f603b5b8ad7ce2a6c
noncomputable def L10 : List ℕ := nfN L9 fun l => ups 9 14 25 l 0xc23786253a3c599a12c6871e2c0814472356a1a4ac8c7a0fbd1c4fa754d7bbd06ea1efb66e4df2a3
noncomputable def L11 : List ℕ := nfN L10 fun l => ups 10 25 46 l 0x20be375913afca056377d616dfed5f521c9d2f1fb108cb7c6af9d60ec74fce544eb794c45adecf09162fbe6d63cdac65e2ccba56e7b2e4fa4d856b7fb67f77ae6d3d644666b496f5002535ce4c6a02a7ac1f35531
noncomputable def L12 : List ℕ := nfN L11 fun l => ups 11 46 106 l 0x7888ee63478cd555b334d83425d79baa58e6999ce1a1a20e66ad092a0093f17d1330bf6566b1987262ef737db8892df640a9af8b1c4f4370cba0562ec94320214bcec9af9b416527aa493fca73574eef35e17b84f4e31ad89efa2dcc36a91082cb4c324357b3353a2260d6554cb654ebe261d8731faa62b61fff502f7d46eddcd708e32e1aab31cfc116aa5670fdd809118e10ae515ff13a9e0c2722d4e347390fdb5f2e417a54585244236bee38cc4e62f6fc0191d21e47d0c0ae8b702031e2488c595c621e717abb8e5b26caf0ece44663facf057589331447e8
noncomputable def L13 : List ℕ := nfN L12 fun l => ups 12 106 221 l 0x6a105b72f84ede0bb54a8ecca0de7b98f902c7f9019fb5c2b99cd22dc5fbc3657598ae9e670790e9bf60b2e58391e47f6f292c5907439a9a93df1f884b6ec71c59f2d19cd7f25a94c5f873e304031c1616d6e54f8be30ff3f8227e87d7f6a90e1b7a4e3f902a7304146950b268731f3552db90c833be307b1af495572f2c6847fc58a8d37d871c0f07e0b6bb999f988c9a85228a275767b8593c3fcbc4ace933777baa2b583624f16e76a7998ebd53b9ff383b9f6e10b99d22e57f62230d8d04d59c9b5566a3753cc1e81f6b43ef0f0fe6bf6eebf6c7f152fd8d104b0dc4484ca96dce220108376d43f7b119f7c857b0ba11deffe3a1c9667a06cc51c1bbdb02a212180f094356d53eec63d99370f88093137da13b16f368d97c593ba2d374bfe8f1c835900ae3071e14144b9b69d209cf34b2f7cdeb89bed4e0990caf1581f02d7319f93e24123f7f3bd57d20bdbcfb439bc467c6b9f0ec9781f44461b43b31ec413f00437d192e3fc656632fc485c5f1101307d92f2acf9759e222ba89fb71ad5edf5afff84c128ace2f8613a59760fa2b2de12d0d8d78ccf9868e0e4bd69c6b93048aa5ca633b2199e15e9dfb0eb0c5d2135c5174065889945653382b7b28903382e91e17f52f9429725ec120fe8a00029f32c4b525f767be9f8edb59d711aec138bb7f320c9162179aea8fcc2baa0395b3c6da5cb27d68e3ced262728adf4f426e208be
noncomputable def L14 : List ℕ := nfN L13 fun l => ups 13 221 370 l 0x40021a965f1b6a879e87cd5ba750ba013a605304f7a4e41ebc1d73ddc3bbedbe938c961500d8fa1fa00e8453d111c42fe018ae1cab5ff216381e793c9406d5904d506b9dd51a1f0c9974d30a23cd37f2601d634663e40aaf5963a4fcfa30fbe5d590d80164abb91573e2c92385b8ca6ce4945ef9dbc39b1fe3198b5a90b343cc0420503e13ffa7a0cf4b261f6271528ffa54081519d5ae663ba5d6b7ee02c3c0fa23b7c307498b97c5a5a60cca10640ed4faf478a0c11dd24b8b5305be6beb8a7c0339dc905b5495e0e3789471b7e5b0d6b4c6da0f8c5f5a5310837cd7d59258ee69118fe9894abfab6afb38f9d0b2c0a5a6e5a19e26cc54d8e158962a88903c818d9d5bbb9ea36c489b87e21731e2a19622aca4cb3e9574787dac4daa6f40449b63a3da08017bdc7182c50131dedb328722acccaf7486f8a555d42486e54e46297f0ae1b44bd2b59a27a7521f006d57684115f40f0f8b63ea7dd8e579f939931b1b6e2081f04996777d385cd152a904eb7d6d0e3eed156305ab62bb47bd661e1863eb82cd56f48eae4cdbf757dfe4a93b1fc673d67817076ede53ac1acaee1f5cf87c22d24d159e0b96533bc61ec0d9c4efcdda8ab2068bc088c4de9380a84b90a3b562dda9672e0b0147e8755c02eb148018cf99bffe0825047245fae359f08923c21b05cc1dc9478fdf871c6518a57abea7caa0e3e34c1098ec0501b90eba773cd7fed5469d39e99384e7125ebdbef8a411019b4ccf0b389198a569afc7720bc72683969132c893ab62cf0dc7aa61e2bdc1f5b2ecaa138a92e4fb78ae95ae737c09857c522e5e4083ad377f3e03ac76f67ceaba23013535050c5dd551c1978be9a6b685210b7dfa8d93d46402af55e42e9b9503bfa62def154758ddf58e249e1859547ade2a72057d79452bbca1262724ee9a62debce29f4a08c424fbfd0430a4cdbfef3ff4eddbf7a8383f2d675567f1233afc07534157fc01bfa51fe1fa010c8368e0ce9d9aab171f8aa074c7f3a8b4a7a6f9c626ac836009214f6227be71eccf3cc56f4612e106ca114aaec91156302698dd6e0224715c4e525d1c0d1b2caa13acbcce49e90aa65b239ce69f671fe0802a644bb1be4a6b8953d8b6050855c93a021924d3d1a66353da636e10546e3d7098d8ac030138dd7e49baace113800756a37b3161e0ea8fd35314f39c5b3824f267a8a6c645cade9c6b0ea86f62dc45497145bea498e9cd1fc85ba4b2d5a77362159f391de42393927fd13bbce5ac2b18e7c9a297923be92f988993954afeb1e2fc767cb2fe7676cb0544e2607033b40fb7d676989f65f392b979c4bb81822744ee3fa6fc761ea873c7908b3be0162

def c1 : List ℕ := [0x10001]

def c2 : List ℕ := [0x7530000010001]

def c3 : List ℕ := [0x100010001]

def c4 : List ℕ := [0x10001, 0x2fec12f4100010001]

def c5 : List ℕ := [0x10001, 0x1a87db38dc57896e100010001, 0x20f6002100010001]

def c6 : List ℕ := [0x10001, 0x46720fc68100010001, 0x19c8100010001, 0x13f5ee4004400010001]

def c7 : List ℕ := [0x69180025, 0x44d6122580000010001, 0x7542c0100010001, 0x4c5e000010001, 0x2b80b158f770400010001, 0x9814e5982a8c0500010001]

def c8 : List ℕ := [0x6ce6aa872f0000010001, 0xa8c0100010001, 0xbb8000078180025, 0x300010001, 0x2755dcf17347dd5e6ae26115b325e56dc63ade906e6f8c6ef1c4d8a09ff500010001, 0x64669dee317b6c70defc8c71a4a0600010001, 0x2a1056628400010001, 0x138da9cb8f700010001, 0x62b07a6c4addf27875fc0c00010001]

def c9 : List ℕ := [0x674e81380045, 0xa3380025, 0xa3380025, 0x10001, 0x96788b679a6cecaeb32ed381ea7661cc63e62f67941690400010001, 0x6c40e32ac14c553dda2fb90f8c563368726dc227a362abdd9430b7a400010001, 0x4107a70e864bc07542ab66d868300010001, 0x2c228a3a80f2ae368f821ea500010001, 0xc00010001, 0x4e8fa346ba100010001, 0x144d94e560087180025, 0x41eb1000010001, 0x1bae112aeb488cf378b5200010001, 0x53c49ba8127b6ffa185701500010001]

def c10 : List ℕ := [0xe8980025, 0x181dc520fd9794b628debf4679425716b2c2922275bf0906893300010001, 0xa5ff2fc905c237f13cea3f615836105158696d34800010001, 0x5020e3a73ce3e1e4337a398e3404e7695ab4b00010001, 0x79a531583cb308d9ba7ad336e9caefb800010001, 0xc10af907d821817d60b19987bb118d20f90f38300010001, 0x4ebc793e7eba1364333fe277970d5bdb1a740800010001, 0x3282cf06e6437dc9a6a2fe9f8466fdc13ed24b010700010001, 0x100e6fc5958c8ab9a910a00010001, 0xf267f1edabec4c43bd0c11106609753374cea87de7335a75727d9877350cf484780b82ed4c1000010001, 0x20486a0e1b086df5607400e1180025, 0x9882738e909bb600e1180025, 0x151980025, 0x258180025, 0x4d3f640128a1800180045, 0x1300010001, 0x10380f35078d7db663b3e7474888682b2b21400010001, 0x243f9a75ff8d760f117b80dac4200010001, 0x7636cfe7309c6221b6f88d130c51b5e91e1b0cad5e79c91c00010001, 0xd8de6c50b0845c238e53361e8de1b186e1c73782b00010001, 0x244141f00010001, 0x552db117f3b89e3eb064230f6fa952d44200010001, 0x14cbd96a5323a1d41194c8100010001, 0x35dcc8137564feae83d180096180025, 0x222f603d1db88ab25d20fe987d8fbd02500010001]

def c11 : List ℕ := [0x41c32b40c50a9311a86e519e39bd959b80065, 0x2319bb6127d5bef5a626f3d5e04a2412a780025, 0x358d3d161df4309e02c038532de7d3c77300fd20600010001, 0x242095a1bf6f8531007b6fa3dd824343b00700010001, 0x234e14a9b1008515f6130e466281b80045, 0xa3602a541b214a940b95daa6412a780025, 0x163f667c806f1412a780025, 0x91e1896906039e8e6b64618e1eaeb8c00010001, 0xab164c62ff9951e4954f80300010001, 0x452d829f5069c12a780025, 0xdf1e36ff18d318d025f3275ab9ce00010001, 0x1a12aaa6d8d7866f4201a5f3a4600010001, 0x2cd5a074d8de31e9c6ae800010001, 0xbdd1e9e34d53f214e81d412a780025, 0x2c9c55403c20164380025, 0x6035798c4948164380025, 0x4de913dc66baae91000010001, 0xf8774faaf7dfe25dbd07680e7613f4fde4abaa96d20e754c5145a2fbd7bc1200010001, 0x15dda2e84f24a8d2898904f96bbb0273195de10cdcbe5cf1c553faea7c9e28436c38d7224064388fecb8cb944399104d48461697b48d00010001, 0x173580025, 0x1fb9e8b58a1c627f57d62b4f04fd325b0b82700010001, 0x103cc0f7ccd40788136b1100010001, 0x2d75160fb21ad43d5f2a0d7bda1b0129b07e5cbd00010001, 0x525678ab76b6240173580025, 0x4591d60dca57a40f7ba0a60ca44702a00010001, 0x9071deaaa59c987ea3a7ef24d156f300010001, 0x9ae1e81397cb4594200bb7679063900010001, 0x31d3ac81d5697ab4a2cde6a765d00010001, 0x3a2b0d2a73d312a5616eb3cc6ac8db713f2131470907344694ecbcc09c7ba66d5f86f67ba07a4fd3cccf11cb8960e1612af2fd5f2ced6a95e44ac17501ae723e8a9a5d778509bdeb09ff7027580992d439307a6663c95a30827dd779d2b6d00010001, 0x275ce2a090f588926f2e1f281b700010001, 0x294180025, 0xc2b0764892502e105b49ed00ef0f4031f42b7a03b00010001, 0x188b7552f67a69ff839ad9f100010001, 0x118b9b384f2f87f20607821407c1be1a2ba4eceee11e803e00010001, 0x1969b324e47df0872205ced4a4e039fefd733c9c3b4aec519f100010001, 0x3c348c4e7435a1ecd050216541d48a2bd2f6d2cf0ab2d00010001, 0x21bf2b98e4d2765a0f8298e122328cd67c1c77b5aef535a248c014a180025, 0x12caee4896af22083b2317807fd3d5c2f333cde703585e0da98e921c05100010001, 0x8ba405d2c9409e345b33f0180b0294180025, 0xd833646fa88fd92d642366e889c00787315eac5d60ccc8600010001, 0x1507205cd180025, 0x1cd69a2b44a0a6d1977874ad67501ef180025, 0x67cabaf5b66b4e4ffa6ec600180045, 0x2650985e00010001, 0x663b73c9c1b4f3a58b8f401060d7b2e54d06300010001, 0x4e71545476edc4e85a9806305bd05005c07400a5180025]

def c12 : List ℕ := [0xbd3f7e45da30046, 0x308e8d237a30046, 0x20b4d0c180045, 0x582828b35a30046, 0x88ff5445a80046, 0x612151d5a80046, 0xbea9be14c4da80026, 0x1b84c9f67a30046, 0x1627a30026, 0x7b18138b5230047, 0xc8c58a3ad4810049, 0x60da80026, 0x174180025, 0x40b180025, 0xa1d680026, 0x174380025, 0x808b066f0615000dc7bc0026, 0x10a4bcd39016fd012b21100010001, 0x68e2f0df4ae263bc300010001, 0x21d6b5664b01cf43ac50a7edb4633abd14cf698186f4821c8b3e3dd44a980045, 0x81d89677d177f16a9967fe33dc76cf9bb04329448b00010001, 0x3f554d350e2d8eb8fcd15f545640e0642d2a138218dc736c3329a2439430856c00e4d21202f175e1fa02eaf8aa580184980025, 0x241146eb395c4736f000010001, 0x324d740082cfcaf44a8856794a4ed312b0aa73f3a57aaef33945622a38d84397b356451968a0408da3e090872ad9bbbfb0a2aa8a8f7d5ce564e929c4df787b68ec0d00010001, 0x1a48c48e53ca99e891887b4bed2a40c7959facb4426b76e53a1060b3a0184980025, 0xf118d106bbd12c6eb2e833c1500786d69337f9f5d00010001, 0x2b1b4c84b52541e1b52a81211aab176f2e63fd0e60023ff20026, 0x24eda984b9fa38fe6fd0323d833cac5bb04a20dfba185642ba4d985726a1ad3b2e783bc9d43452a15b6f2213e88f77c4c95f3abbd6720184980025, 0x8ea33922100b17acf0bcef8c54cd521860fdd93c116abb482291234e3ee968a3365e26269cbd6d6d88283e00010001, 0x5718dd151d50d54ea59557e1f781a7a9ba055339f3065784277d19dea81140ad2a1d6a61b1b4ee51b11571b4d8bbb6c32dca16b73825652feed4230d2252be823649eba10a67c460d237a48826b028e00010001, 0xa83f4a6744f0413a07de334035bb60493e2a56683b21ddb71940b5c1d26b49ca01588577b5f98e016cdf43aab8e81253b6e1dd81100fe6b03ed4483918fc862951f809932bec1efc7eea73f2970d1969577425fb71ae7c48219ac6cf11f4ed27c56a6220e829898861bba04ad4d85adcb02e00010001, 0x3ed71d80114de2f84f0dfeadccd324c06662a7af9eec61ddf936f7370aee8406c8a83f6758da1f3e51553ba4ce20c1da3358a5127e152d36ce1a4470051ca1629d7d4efa07c00010001, 0x1ffb4bc161b6bedca7ea0319bda4b2a40c86f31035edeb762bf71516b7af406e1d4c3c2cef4fd1dccab9bb091cefe92edf44a5b176eb4feb0765707a8fdec84fde8a6829519d5eda75e955657d7efe00010001, 0xbe1e99cc3cd3b8d9019499b66acf2b59e6a575e0d7d0f25b4bdd1fbab53f461496f2eee24d86b304694e2ded66e243453326b6283515c92a5c9d7000010001, 0xc4798d78e0a4503445f9dd8e45ed851100010001, 0xf1669084ba2ab82648e4bf3d02c1a598cb9178accea90ef8216cfbc35b23d8fdf46121a3fedb393eb22ceea9b7e67b79448a1eeadced301c3100010001, 0x2986e900492af5a41d644fab1b105dcffcf323cce39d81b5f108d4250ddb373547f97cc1b4101267d4da98d1f2ffc572634c69f567a4b046e37b4384100184980025, 0x20bf1c5e507e0048, 0x8ac6186a7dfb670180049, 0x329f68e6157fe559754815c49bcda9ce805f3be2432c4340ee54043cd7be6c19f9f9020600010001, 0x9506af0fc014a61ffde70046, 0x107520318dc04280046, 0x93a5e784142db9607a80046, 0xd9a9414f3f0047, 0x250a44ff4eb95160430681a9bf0047, 0x26b828a030f0a0ba91b5f546c8c69a3ed01c1d9aedb80f4cc7bd6c3a77c9b044acf6e2920c13235a6cb7d43b3944a92fb1643c1574851072607155188774ac416889b29eb5fabe5cf401576b7a9758ec104df79e2510ffa5856089be74bcd51841a9cf6e7ded8f90790d74abd7d85fe2e02731c204a029000010001, 0x2d1f29b02eeb76b206b00010001, 0x57c7ca6992251660e2ca483d8808f15345e07b0ddb4f6b542eacad4467958fa6fc8f448f6b72cfcffe562eadeda6dc1f7ae3c6b41ba91acf409bcfd334825be93ef70aa76ce0d1b6adbef5fd23338533abe338a2498f19bd73ffd6487f7b3e6e817083ba81b21121220ac18f24a37a89602aa0bf76392eb68a6b4b704ce841db293a0dd9dc4879964aa4f58c8b9870df43feb770a3a2f71df776e681200010001, 0x3b98f4a2e300047, 0x39f5faef9230046, 0x11b9c388f27e0047, 0x15157cc1280046, 0x95a001e113c0026, 0xf7da134300046, 0x157eab58edff4e7f9b80180049, 0x5298f16d753a8e4aff0084, 0x6535e269bf0047, 0xe8db3abe38bfd911a3f5d1d4123c3298a7aacd9c85aaa7c92ee0374d920313746b2c26872aa88ebc18acdcedc130d5b6b6db5451c2c584c95dd4e2e42ec9c3e1a0c8c28f5cc07cc5f3db4086267b00010001, 0x1a4d6dca40d43169a61a676284934be1b92ecceb2472fcad860906b8d06c6d4cb00010001, 0x488354fce2be4ab728deb148f651ed804ec180025, 0x31b9bdb3fd9195f9b7300034ae70026, 0xfe2bda8bbf7aadd849c95180045, 0x2008b28c9017e6474d33ccc332e99046c94892900010001, 0x36f5cc0d4b5762a0180049, 0x2df771563f1219fec460180048, 0x2877c971f2bc093d2c3005299fe4a670046, 0x15326c7e9300047, 0x1782501d96e454e48040fb06ef20046, 0xf7f5134b00046, 0x15835eda07a5befb8a5db9bb0001ca670026, 0x195376030a5a37de5b1460180068, 0x24a1257a415d709945e7e0048, 0x67a2f6db71d2d498804ddd0b2e70046, 0x10e067ac2e86bda300439980025, 0x1e7321ad6edd218d3b51efbfba966aa804f6ace257127d5c8beb359ff1b8000fee70026, 0x68b9f5405f8c7011bd43eb20046, 0x2314c3e4d3f714c1276800010001, 0x566e5c485a2e8bc4f6fad1940f800010001, 0xd7eaf68c86474dc183ffb620543111602ae6c5267167baaed7a7f17591fbe60276180025, 0x9374117dae1f76b0cb517c527ab9688cf73871c24600180045, 0xdda9ef59322c8b7bbafd4f2e24368a14afea02dbb637179801f8180025, 0x35cf59f80456e9e119065259724762fe6fda0a04c8546d609069bfef3a9786b89eb8966fbd0ddfc04c2f2d789000010001, 0x1527758a17e5e005099e417cd875e9dc1bf3cd5aa5e6dbeeded0d666bfdcd265009c425ffc2874a3a9708b34cda21ebe7e0d026ee37ab212b9b956e8b7ccc8e65689800010001, 0x2633427b1cc07c03fdfb61877355bc959af0606277d00dc89de37d7fd000010001, 0x334f15f77de74e1b15372319b5fc1f7681fc0dc58a4000010001, 0x19645710997804685f739d3b180045, 0x7debc62fa9878fd378c5527f00c5, 0x6d62b6473a9dbd038826a94145d762cec180045, 0x6dcf463a9b6172000762180025, 0x23bf4846180611f482b304b40c34bd6414f32000180065, 0x2823e6bc7a3f49ea34c77be388e5aa628fed279cfb2e547d00180045, 0x36a29fe9ec280511a8efa9a2b6e264d0db5ba8258a203b1180025, 0x1e364741ba87103b310ade94c80009f0084, 0x2d0180025, 0x16ef67f2bfbb002ee611295ea3db0010cb2dedbbdcd0b200010001, 0x89474fe3615d6150e1cfe802d0180025, 0x274d40f461df03326ba38c7531cdd7583aef08604f0162ba00010001, 0x1c6c54974710392e116fdc2b40e31a7f5a8c7f0d2b9fc095a31ebe8b600010001, 0x147d678c8a3207c9f6c2cc5ecde3f8e905993bb162410000010001, 0x38b710b60401c3cb8e26443aa02d82ffc05db249058079c6bf1feebdf4b7607e8fbf0661dedf173a14c5600a9ee1c0ba3ae6e09097224dfd5405f59258bd241564b6cb5fba00017d60a19c800010001, 0xb0fa60090f922d86bec3233224450bffc345cd53caac4a45ac08e30aac0c41a8021c180025, 0x35ca00654180025, 0x27f8b506e79a4bf3e71230e2228c2e3cd100010001, 0x362732ef454b94e3f78e2429513f005ab26000180045, 0x25cfaa1f601d7356c21732204d31249d7019e3e0b4fa143d2fec71aa2c58d98653b61100010001, 0x1603ff898402a48f792e6f1a86be7c8f5ffa6e45307ea680180045]

def c13 : List ℕ := [0x1902e80026, 0x134e90db2a80046, 0x1d023991bfde466310cda58844e118b8d7c0086, 0xb600fb2a80026, 0xfd986aab00046, 0x17d0c7345ea30046, 0x3228a4efea30046, 0x49829c565d26ad28d37f06eefa8e3fc4a64cbae39606a4d3800a5, 0xde1a208cea30046, 0x12874d6514f6a52e25da300087, 0x5bd180025, 0x43f1516423850d8f103c0a9339a73ef8fc6f357c608970f42a70dd303a91797431bd9d35dbbbb62e350f31f8bcce88cadf3199e33b0d3c00e7, 0x1c03b94679d82ff3419f66dad9dbe71bbc32a4af14fca1016825d814358ea20aeae87ad40d21550534980107, 0x134503a460e09b92c681ca7dbf8a9475b65aaa0ffb8b8835b679d971b37ea0a7b0a2127bd5b3d15213f00e5, 0x4c392561f02ebaba2d801d6f0c1eb39dd042f7a5812b01608e19433ebc0046, 0x370ecbdda8f820e4d1a6a5554a29ef63d01fc1208a0d3c0fa9adce813f00a5, 0xdcc4530684f3610f405bd180025, 0xba84c0da0874e2b65f5dba1ecf0e4720ecdc258640165698c7a0fba41ac5d21800a9, 0xc746cdefe781b2a30066, 0x523fd085f6aec2cb263c0230046, 0xd8ee06cdbf4f7230066, 0x183c5cf301ab9c012c9219b66f73111c8fe8341800e7, 0x111a21b8134329545d21f8230089, 0x470cc4602a30046, 0x2781228be0ce6ee15087230088, 0x43d629c1aa30046, 0xb12e19e124c43f005c4947da302ca7a56acd42e64847a60679bdcc0c940e722800a8, 0x17f8efc12a30046, 0x1f1a3f50fb9c1aa30066, 0x5a3388fbfd0880670d9e657441d5a316c32e4cfb000e7, 0x95f591a7c05ef94bc774a0e39703ab258a8752700086, 0xc3e55d72e964ef561baf17754ed6acd35fbbadce22e91800c8, 0x13ceb729de33fd15230047, 0x90243f0180045, 0x7a6ff607f07337fef2a71791e725f40c4a80046, 0xf9ef3ccf0131720c56280046, 0x8e0ee9ffc9300b5be5f654eacc00c4f69c306c0d157157be11ff87f8fbf7e7897bbf00a7, 0xc42b9e502d7ecd9113a5abd45705fa30046, 0x93cd69b03bb647e765f6dcccc4b7f67d1978928e1a6e786a225cd7eeadf23153768276fe7bfa82b719f0c2a870cdd86215c1abb255e20a4b77709898984a0a58f655a731ea71246104a57f1ba78b23232ca70086, 0x3a80f97452b96c4056398d7faaa8900b327ee9f926adffcf9c6f759b1ba8a81daadb440618280108, 0x1be5a9e45f2659e74419adacc93e2b5e6196afa2b543af03dacf0dbb591186859cf1d9877f071e7bbf21baf9448031bbf0145, 0x2fc36af8f82bb7e4280049, 0xcc87cbd8230046, 0x17f8efc12a30046, 0xa02a80026, 0x47eb188d2a7400e608aeb78960bd612bc36f49d82bf894d180065, 0x8be0fa186ec2dce781b21c9f3852417583bb024b02ea2337b84d6b6fd21e0d2390b99667fff00e3, 0xac4280026, 0x1ce47b56961a1291505d2cb547ffdbedd8a8740ad62ba7f452ee14689574f0fe4d7136733c26544646f1efc9d534900a8ebbfa1fae468f32e8b5218b1eafe7f8e8fbeca6b4334c9ff0184, 0x13aee5cc5112f51d0a1400b46969e52faade90e3aca85a8f2e71441a6fc5c81020fa70086, 0x7bd0646c57602f42e9c44d8316bb7b4e781d99ccecb2715ff00e4, 0x6512eeb250e7c09c668230087, 0x29c103c63d53f34230067, 0x780f53ab75a89f3635e8be2b6f958a5ff0084, 0x18632d562882d9c3a88a363bfae3c2535ff5209c91f4c3324285f02bb6809ec381f2834fe6df4cadc21254eafe42a3b3275c0f3b0734ef8dd3f265f02f63e1090cb3fb48ab2180126, 0x897fa03f0500c888d3934448475c29e1a4840293c02270955a484754fd55929d6e9b7b8b74abbb461e0d65c87da180166, 0x14275fd4d9e4b635c20e15c9d2300a7, 0x68078e99b23bbab411dd0e9ff5990cf45f7f82c79f53cfa111842286eec25605f016a7689272d7a1cc7d8707e13f00a5, 0x339892ff048659e678684114f3dac37725ec9973fba588b3d4292e301d43b89f45aeeac3942bf3b58fee43aa4e7d0c643403c00a8, 0x21c9e2e5ee02b8d66364381c7aae7ac493c8f900fc2300a7, 0x147680f8280046, 0x159f24d194ca56383a4ebceee8bf0047, 0x5538f3cedf3dee23bb0c59002f1225091e1770ccb644f4830e31ed8282182fe643c46341bd47ad6d57ae37f972e8acf7aafd47371e924899c7ed330563c00e7, 0x12ad3698d41c832cc8a233d0639d92a166354f5a7bc7e412b2d9b1c30d2483a7b65f107faf444de32c064ec6ef9de1f6e568e82b7d2e6260a5d7ec781c7ed7a49ff00e4, 0x4662b30fe12edbee82cc96ce85cf55a7f12c27e16e855c7622d6cc0c6c4c37a8a7fbb96bd4af8244e5671ba180066, 0x68ffd678cac90a747086b72b5ca2113e59996e048d09b069f891b79936d720f70ec9e141efdb740aeddc5fa65fd32f6979d92b89752c5bd146490c172519ff0104, 0x5390d764bfa9c8195d91cc72b2b81f3774c038d81c9c62af48a6928869bffc80a43233b3bf784d8eee79f48909471f221427034134f8c7cb325b7d383ffffff0242, 0x13b84ac104491cb92b9df58c8c4b57985781cee1b9f482fb2cdcda081e75e80a322db27ceee244bfbe936aad9804412bcd89580abaea389863ef4dad3c7458c67fff01a3, 0x16b299fe343525b4e12fc7df32a7555466fa8eb8dc0e49d49e16e50f19bddbf375b557368a072a7de81dd220d1c85d55f4afbd5b1196f3a582880b57c44abd84460fba02968526d7712f287c0cdde02cfa3c4f1c9d76897017abcd6a5408d7827a5772dcbd9357f2c3a6402a9b003670046, 0xa54b949f3e8888f4a55aa80046, 0x2f99dea5937a9002ef7bdd3f52627b363fa1575219812e3ce75d9893c65bdb0546ccf095936da98a40037143ffff0104, 0x6282dea7df847af7ebd89d892f7473de34f2fad7b5ae4984d21abe0b4b93c1d18fe4a095154448484078075033c9e024d2d834aaff00a4, 0x123cbd5179c7327739fbfade708d8faad03193e7e344f434763000abd238b292c06cf64448dc07570d6ae5dbc401e1180025, 0x1fec60374ba608589493e22c4dcb6fdbf79d88521cd1800e5, 0xaa6487cdefab6233635b5de5cc8f7a2300a8, 0x3ed3bc3fdc989d6936805ff00a4, 0x68c6119db01e7cd6101e252787e9513b93ac4c540651d1890a300a6, 0x1d5304ef5645c79982c78d92b6c0e34e41624ce31d5dd505b9b0b25ff0084, 0x36b53bdb6b31d5d0224d587fb48b4d14b5c369d50064581c0992e9a77a4b31f784d4bcd56d5eec90eb18a1499599ed3bd8c2b3ef03da1706cf43e4c3f40d7d0da4812c969ec68774a41036a5a6b7da66c5949e9ff0144, 0x116cca3217d3e14cb103730a37230066, 0x875ef1a1b68693af021af644d110cf723169f49186cf42986bd708a1b5c5b995c904c0a684e74bfbb2eac3dd3649c28221b5887c8d86b96c305db93f878ed41fbc05787be2714864d970d3fc9aa2eea141099270127, 0xc26572f41b05a1d4ac3cff5caf230046, 0x4d9593e3c0152cc91b0cd30e8bd26c7175ecf2b8e23aad5e229180105, 0x78a0b133508e59a0c13b238f6adaded6faf5daed4c04bee630352623f00c5, 0x8981fa2cba3b6cbc6236418eb0d29d501eafd33de7adf91a0291c915d3b107ab859d2ef286d747237119dd54013ffb8b56e3f01b5e785860974180127, 0x74bac01b8a19653061a1fe30066, 0x1a22e9e968db919aa652bd70f28307bc5d6fb0a49927097cefbf1935918e56ab922caded9484415acfd1edb4e9735ebe1f11f0105, 0x8d4804794be14e2913896cb91dd1aa00e2c61f84383407a3a3b666679de002073696a00010001, 0x602e65d992ead8046eca4b2054bf0047, 0x144666fb2e524e67eb98db5f09087a9b8a066bf1aa727cc7c28396f2b6c6a0bd83b3843218124c4c475fe68ff3e741c10341ec7d7dec4a65b303fec74ea1a3f3de044dd41e9b685fe8c5f3d2fe7c5f4d15f2d3d8ff6ecfa6fe2e983627f00c5, 0x3eae170caff51248afc967bf86dedb97eb3ac8d167cd0905f0a480ea7e159857b00086, 0x4e58e292f96283f69ef0019fb7c0026, 0x7cdf03982366945b4200d77ed930181a3a7f664cbf270086, 0x75505091a4a4f670080671a494db953a30046, 0x3acf9d64578f7a974ef003f7b6065e6f272d0ed994ea79ac40d67ec38463b605bf6c8fad63c711f3ab34911ddaa547b44ccef322aaf7f4047c2700a9, 0x13eab59778d77b00066, 0x18022bf8b88d4ad28e7253b801800a5, 0x188bf3b622687d44473f2a00dff680026, 0xe29adf2198653e9b62659378049a8f3037cc89665168bde1ff0fd9021ff8bc842ecf0786c25a7653917a9b52715a93019da3c00a9, 0x2b8e33a4882cc508b91c8429558fe69570d98865cc06c4aa038cfa5c99501f57e0088, 0x5bd180025, 0x10be8187280451180025, 0x13d65a4e8a50bae94e85a6230066, 0x4882355955036146ddb5a2d3fc87c6ebd91d5e3c5979edf4b6805e650c801e1180025, 0x6655a77185631366ea48ee69b08c2d81800c8, 0x4beb410009085730029, 0xa28280026, 0x15092f8cbe30046, 0x1735a324f42d5b6434eae1c03630066, 0x32c2f4c2c8ef6936ed998e88a3c33f539d3f02c1593f3def5c64f45278d607d28447ae9f43b46aedfb4589ed9ac3d210b5e5bebedde14fd74ce4755e89b2469aa089861ebfdb4a8331a50bf4d1d180a02dbf0190718d8550bcc7d4c25cffd531f028629ff0144, 0x70332478083c5ba0f3498f6003517305595ca7bbea0e61d8bd7ddc0a41bf0027, 0x6f027e0563e92e889ba0ec9c543801afb746bdccf44775023f00c5, 0xba8e573310c70d33f0047, 0x311d584895abbde086f0582f98d104aa7b8ed06e37a520f283f0027, 0xcfba80026, 0xc57f35e9e3ad609fed2684360d99e2a1accddeb5f9910752fcf5ca9435916ea4131ac14eb5fb509b735257755a88c4a701cf14bb8ce245c1ea359bfeff87b0893fd8ab13b4f97fffffffff0341, 0xa48280026, 0x12ae8172bc230047, 0x2b37030f416c4e280026, 0x373c97272230046, 0x1872c29c0a30046, 0x6fd89606c230047, 0x7c92fb740f89f630066, 0x629e30026, 0x4227810028, 0x8d6280026, 0xcc8022e180045, 0xce1e80026, 0x3c331b4c230046, 0xf9cbf0027, 0x2067b24ae0c4a863f00046, 0xb57e30026, 0x942889330cb36aa50493f63b308fc685b55be01800a9, 0x43189beee230046, 0x61f17a615fa4ddb00067, 0xb8c0470c2560cb6adc31feeaec6ae6904e6f7c33b43c0047, 0x5bca682e469a534847bac0057de89b60180067, 0x11097ac29cdb7804d259c530c0683c849a4dfb8c8d68b630abf672e653dd8b2e131330581ec4f537f4618597b24117dc12081d9ed7bccd820d0eed65e7e80e4e0fe67b7ac250a5509502aa980025, 0x9fb6f13d2a30046, 0x176509230ea300049, 0x7ff00224e230046, 0x28ecc39a174230049, 0x238ed882280046, 0xd23867decd6adb00180086, 0x2033d8e2998c4be93929000010001, 0xe0e96af29147f9494e63a9614f7e4f5a7e9b543d262e26be06394e1a333b5dad3b4de881f21d896bcee78881800a9, 0x7cb4d5a7ec568ff584df6a9aee0cfc68289400010001, 0x3c5b071af69bcdc2c7d234f05dc84b21fb320124dc763a203925e6aa550ad4b678d3ea623b23efbf46821acb14e909f256be2531d78ff9aa41c4963bf94b68180048, 0x111915fc573084f8ec460de97357db2c853dd11990f21e00010001, 0x8d33181928c36ade6b156f7789376b4898417046fc1b6be547fa8551fcfc5a9c2af373e3158bf76aa2f32135482e1043f7e0cbf027da7a80eb3da6f53e4c5f382e280e42b70702832fba8ee293e69f1bee048f65dda964b62a3473df27e0200010001, 0xac3821b660e64339e18dc2793964f160020763720026, 0xc28ace236e412bd8f12d186af175d5cb8555180025, 0x676fb191b055b7d7713b9b0b0d753053cef825765d96a7f3853d0dbc5e92045956a7f8b8bb0369458b586d4c600fbc692f6c0b12deda0ea15b47c9bfbd6d15b8c31fa905a5da7fff0143, 0xcc30099b8856aebab73956c45df9fa2c5f1ebe466052c3cd8a8f2ecafb8c710272ce8bfdf3590852cb5d601aef8b9dd6e89cc997aabfd5f3c3139f2deb87456c354e93341a8708fe85a68503e843ad187bdcb0bc8e91378a49f4bf68422b981b2c4679e2b42c97e0068, 0x4eea29ce7eb9d8ff14b46b00046, 0x491bd95ccd9d889ede0f6c07518f3617c4db0d3e5bab79e57428ae77ee64b83111d56a7f00c5, 0x85e714a932866c8a393ea861e8b89203174ee50ccd2f171e8b0fbbab6ee817098d86b57d70142bece448f84fdcae5e20ebf8c7fffffffff01e1, 0x4298ee970841d582b3ce573444998322431118b848cdc262959e67fef951677b44eea228e9ed46d702251b133ab2aa7b2cd0f27d4cb753830a8bbef4f8bfc77f768180068, 0x180af121e971d373c9ddea3c5f434e8887bad2233f83fbfd89860fbfce5b200a7, 0x1d38ebdb45b86edcb0a181a180049, 0x1cd05ab00ab8a80026, 0x20891750f7563900bceb2a80046, 0x15a54da327154144dd348bf3d0a80066, 0x12dcc3393bbbfcef4b980046, 0xec6ee61b3b2a0ebd40b641bc34c83725533734e38f4235ff0a17aa80066, 0x935da3499ada54d3300046, 0xacdb99bba230046, 0x6dd025f3c230046, 0x4a816ca60280047, 0x3ed4df6220230046, 0xa87378a65e230046, 0xaa9556e38230046, 0x36f73b806230046, 0x39582d202dc375e30066, 0xb42dbcd3267940ba300069, 0x3d68f600180045, 0x65d414f12001b630066, 0xb5630fd550230046, 0xe4c08d17d7c3987947eafd143809321f32c0d580045, 0x1c80756c7c46d37fa92294fed80045, 0x25e446e3a6195652c41e90abe4ed4e412b02cd00010001, 0x15046b7ae2300047, 0x310060bfb5ecbda903659e73547a56d8294bd0d92892f247bc38783d17975b2dd6dfc3739a3d2db4276f02bacf6004f9e9157add8a2ce897758a4e15800f14a580025, 0x23ec149ab300047, 0x69e34e0f55211820cc8720046, 0xe98c9b50700046, 0x251d3830a85a2524863bdc474d53638387bdbf5a8c0464b82655e51d6d3e529046562808bad676bc9fc0a77571000bfdd2874b7446a9e5c2fdd59dc26ec654df40f12a50f3f5628d79dfd40b5937745e830bf86a1c29bada501cef89288a94d5f2395e76a6ee650573cb7d0840b5647b2a024d21a4c47074f75be5ae43b3b068faac7a7017f57a8fff004c0001, 0x63d7db9ebaebee06dc7e0048, 0x3f1e0a1e91e043f3ac6fb82180048, 0xae39e39b34b80493d80025, 0xef700f6437f8aae7ecaf140b1f83c16002ee6b4356214ddd8d5b1867f20046, 0x130f614122d7f4db00046, 0x646f17581dba268439f5b4de2e39b851d5ef7358640619eb6d6b8224d7fc8d6f216ef63cdb6554239cf08672a4fb68dc0c831f2a874152ea32a7f5871b20ebe537e4b24652e4148a2d624fad5417da032a15e74dff1d98358c618809972e5f7106374195ddd751f5a0f8cca60e805eeac69320086, 0x170447f8700046, 0x97aa93ba34f6464e2059b320066, 0x6afa8c13ffea07b93d96cd15cae3c399196e97ebacbc6716d796ae79e18a9b00c5be529c09b3db0acf6e5ecbc83d67146ea88dcab8b657e0068, 0x10216530d1f7a00de29162c3abad7e0d91e3bf8091784f720066, 0x4e6c646f2e9c1e45c3ae458d53a7bc9d31c1f0b35978e71d3b0cfe80a3e8849a3c6ecba05b983ac6e62a4f72591c603b7b5d55f1e30c8617a14066fa00d29d6eca2a445558c42a8a020fed730049, 0x6e47ce4417b19239d6c39f1f1eb08babdaad55057a37b4c102fd1f2f474bd6f4e7949bbe9cec8ca6a0f86bbe3d4a84089c740180045, 0x60a14e7f34c2f286028afc86cc90bfa6b33001450346bda2c0ae458bf45662760e46f06f6f2266ac7e1a6d536370b7042560dce7f246a8b695b730e0da4012842dad5202ccbad75fef6ca4da06410bbc3ffd80025, 0x21918d3b4e1cb313bd6d45e4e39abff2c41d2a7d148b42cfbfc8a8deab1e484d8b33c535a6a56838d02e66d953319b4a201ac538833bad4d5b83101b97200180065, 0x2a8f0fadbeefa9a9146cfe4bc23443f2f928b0fd89b1803db6a39980045, 0x700485ae18d940341b00047, 0x32b59cc82dd73dacc2c89adb1d2bb137008314f1ae06700180067, 0xd2c1bfa45d63596f078a4038efadaccc77d5180045, 0x46f99ffe1968907f9e07ff980025, 0xf481e008643eb092dc94c42f237a197b4ab055180045, 0xe4e8af7501caf6b254dea574816237b82b47103650a0699e1b6d0d98d80025, 0xdaa6958a9e9a7dafe25a201e2f2a05a983db7c1c5caf00010001, 0x8f12d647f48e08e79029895dbc369ff17e521a336ac1742c9eab15a82bc1423fda38f298365e573e5e009d88b2a43a6dd6985cdbfa42808f5b08c1eefb9fbd662c257e5385f99d0180045, 0x6957d7ca59a818846850a15c2f3af123d15063b992a0718c00fe159c51371e630b1c764749c2dc2428402b664ac54934a896cd263a1c8da1c2f861655affd4c9839e223785c711d85ded7f41c6e2b3a200f3100010001, 0x68bfac5803088878cc065e882f4e99c003cf6d30b0af61304cc77d5180045, 0x5ee27e7013cd905d3683bbf78e15ab3c8009f0084, 0x5ed3775a0db99531c1779383507fc7b0d535241076ee568bff580025, 0x37756934ae9c55423f5cbd52a6eaf9df3b20c786498b5b73ac5bbbef64879a95f8293b8c63f743223030c380025, 0x6fd114af6b07010642cd1b3d9b48ab306180e3285da036ae33166b900010001, 0x7a21ed22da26fa4e0d56b859844ea4dfc696d10434791afc6c3c4c295302124c17d36abb1c5f4e6c21e3c6b7e31e4f17cb2582af3e37371f0ae1618184ca8318e627f2444c6ecadd00010001, 0x64d5206db180025, 0xee832cad8ac6d16e84e78740a562ff9a06db180025, 0x1e17667c5292cb4a52f4f7fbd89bce65e36bb5da345cc29604867f667d0c6e96f8201fdaae3be73caadea3db3fe0af391a20180045, 0x8459d04d1699322d9e121a205eb621a8ff14c26ef84d399b2c3c95528b33ae884c1b54e600180045]

def g14 : List ℕ := [0x1a4d7054c85c2252936bdc9334eeaf23679c94a85969ab51069e7ceb8cfcb527c93cf57ff5868b28e529f3755738658448bdde6bf52f4cdba11a20a1749045eb92933fede044145dd88a19755ff51924abeb63c2fd53e2c96f85b6481956e36de8279ca4be4317a400346, 0x28b74be2a09edea7fa753d6d7fb4870b709f76bdd7ae60b315e2ac1a400b7f63db9e1478c306b4a324e44cb4e0001a7, 0x2ba570f1b2ce3f2da5f7e24f43a947958c6c5286f5c73756619d9fff2449a70a5799d5842c91730c9319a4122557d534ab62e1ce417f5c66a9e9944ef21651a5a6dfef318cfc337830840f458fe93cdd3f67e797a18dcd6908fd841e75800346, 0xe94f8576d674d221ff9922ab158f9b6de670ec06358956b2cf70032c4d1102f3965a92a8693ba551c5a629aefd7b9a65a2f6a48e7868065557009c076f1439ad5f36e2ea39e041bc8db60ac03b7ee8c5aa687a769a61e4a47af094f511aa6a24651001a457c586a046a80e8b84be8ba0fafcba1748647f26e16391b3151cbab4d2b8785504376c3e777796c178548fe7485e7c1da54dfa1538377bc4be1c4faf64be5539a307584825e67995a2ed3a3b4ba496e19f1b3f7f75125c7ca833d62c920918042560f830c16fc8af64782e16adb55692dfaa36b329bb4fd5e0edd46fea64004c5, 0x8f07c5b468c5eccafb0e10289e34f2cbb0f1202fe9973db35378de3c5a3b74c7dec98bc3bda60134f372aa71eaf4feed96886958ac7454440ff9f07c407f55a946fca619117053dd3b8eb8a0108590ab3abf64bbee0adfefe4c830b69e3ea453cbef9c744b24155febdd5c81dc66318d12e6cb766cea7d3c0fcb7dc64213214205bf818d9971f1d79b01452b2166cce5a3d0711ddabc3d63bf91c508bc776e8f5d4425deefe96e7e5736d52605d551926e41332d9a38e15c2a2fd7da57bd614404be09cfad7304ea3c60df53634b212a80666357a04c36cadf0fea781dae3ae45182021237fc8251384983200904, 0x26f303d433a234f82fa8228902b34366bdd30baef0b17dba315a2066d3db55a085f4484f57ed1b0ec698639b1a8134333eb04b4b67bfd8b3ebbb74156e6322c1194d2fe9518731e168ee1dd97a601a6e1ddf1bc928dd32b50c4e04f100218a069433a22ef45ee05c7349b07abb6683fb7a4086f3e49eabe6fc17627523cd2bce980541dc85814700d2a72683273827764a2a2977e9825a014eccdbbcdc0d0bd278f865b4bfaffb4a17903b40a7d97354b7e72bb85c1668b2e6d81242562a277d507fe20138cd4ada304cf371c2eaf674c325597594254e052d516efc2dd1d8c1ac809c2, 0x15161b617032519322b9ad40dc88931035f2334f6e308d8e2935d3c9e4d677f25e3dd221193011185432f81e8ccd74d4c8198d44544cb8a92a59973fa721f89d8a1a064e4dd4e73c7394267a448bbff44c3b20292af5a9abe2f2967587a794ae47b83cb47f11cc0ad556746eace6e616211a8df2ff5c1eec2848567f29435169c098da96440b25ab3f6028d26893caeeb25e3a95b6281058df8f5055461394fbc5bdc19ac05a1a6eafe1ab02ce897420b799ba3a008441dbe52831692fb0cee03840b225c2ecef64c9ea91f6ca90460d150625ea7e8fe20876d245e169a4b62f8626e7328f381ac72f10d468770d018b7f95d88f9ea65efbc3cf88415b5f810a611a413d97f2da59ad5ecdaae04905553fd6800b83, 0x12c4b25ea4ad0ec5112da9dfd81236f4177820ed44e8f99fbfcee3d4e211f11e2ec06fe307c42298289b1aeab635bf840cec89448a590f915bb0046410bbe8dc719fe71704956d2e26f9d00402, 0x1a696c667236ce9fd3758e7344026df299287e7f21df0f40bd1a8b001267911c234334fa5bb35114c5352baa374d71d418039414526ae70d6186141f966577f7d9bfb30e225739720d26e118fc764cbe7ef399c4cb85274f12f86300424, 0x12c4c3c9a952544436dac69930ea556e97b5503373c75f5cfcd5d294b8a54623ac9dacec3582da3c23ae043986d99d0c968283f37605730b972922cc18534ccafad6b451189248e16e95de924096070f28b60bd4681139b0403d3c43918772f270e08d79d71aca7509ca79c34ef3a39692f261fa697fb8a6ee2c54cc5271760df354921cc1913e59080cec3c3632be1232a2798cd7bf235787a11eb878221a731f6c453a75123b6927d65381af9f3590cbff300684, 0x22cb9cd4e0953403ac8e9872b75963e2a7794b9b2c1f9f999bf08bd0449aaea104019e7c5134a5f96efbc2994559b21ca487c2472c0097debf1017d6c85f188626d0041846559b87a1d129edaacc3f6119779c3c0a88f630ad6e39ce886f5d972cf219805a57f3eef7f921391763493bd93dd4a12225804dfd71a1dcd517650b37f4b6a959407abc238256fa855bf519144607868e50e4431026c7ec73b29b2c6d6d185ecfc3347ba580362b2f516e34aaf8b9311277ece42aa242091b0fa7b5d3d46c1939ecfabf359ef36c598a8eeb43f980a8aa1bdd0e7c8a5110cec6d500fbe258de068fe28a00e7aca6936ad314441bf000824, 0xd60a7e3893aeaf95c634be4d95a19cab6e76fbb9c83a30afe19df5f50ce86165091afea601e1f504409537f29ecacd1c298c498974c72ec92d52076a06032f1709fa9cc6ba758e210998d5bcf9c680aa0bd7c160bbd4738a17f16d77e45a519ea5303c003e5, 0x1d9be2ffcd77c5dc7d4bd7f0c5085caa29eaf98071f2e9fbe7ccd511bc55d91dadaa24dcb7c917f42eaf490ec8404ff6a766c084dee93e0ed8c3b30814ce54d0f3d47892e8caf5a222f59c2d8283e1b448cb2da2cc2848533303fa010ed2cb413e9193cc59127e4b5c331676d880a96455f31327b8c2f44f1d7873c965f4abfec1a5c17318f88734ea6c803e5, 0xe1584ce3f519bcc0b8e41413b6ceaaa20cd5af71c80290e4a034bb906e33be975a9c04ac15bfc955b5a95eb6c107b40f19707e432191484d99a6adecf6918fd6aa5e00cca21449a3102dd55a2dbbaedc45f4a672cec974b9d1195833bdaf300a7e1823291dca55a67631d32849dbf7b6723e39b681084d3a80bf7aec152ac67ee9fbd195ea21b074d02d6692d93a05c6d10a6691aa5ab769a0506fc72c83bba536e48794ab4f1376abd176d508974a54845eca5c7f14e20f1a636dec99d7800e88ce31708f68777942e95f13c8e5b0dcacbc2c2452a007a4, 0x1325b7d9041aa396716d5be862015a573f810d83a84d9afd76601631cd01208bce0141b47952efd121f1d39dbb0754270203f3da41250a42dd2e9ddd875eed80c572c1b4e2cd9c70e2bfdbe5cbca5448d90791587be7e308b585108ae12bfe053adb94a4a64821aa67ea8340c637bc3948d23eb66de7f3d756bfda8b099f953ec365bd508157b9bc1200135da77aeee9f519f596dd33f38d92ae28a901abe17ba16647697d595de3967853797dcdb1ea6e51f20b434e51337dfdffe23e2e2b6cd115a13997151e37b7b6145b45654f8570f5d6457fd7cd2cf5daf4eef506ab7a5e8755d7e17b7be8bcc2c3745f59aecd8ec63d0d4e8006e4, 0x1d47cb81fee39bf8477cdd5e720862a04e1e0ceb484e3a627486927497ab93e8c4bed5c5496030c970f8acd79d05175008141cf3b1da3d92d7ac6818602c942fc87ac8632b74545d2a7c5df93c02b98b700094709b2ea6ba93206003b6001b01f55a60e3567f7f16bf5f75175c7b07a426ee9a329623fdcb6ce40a72f63f170024cd7a56142dfbdfed342251de981e94080f46fe756935847a75bf5e600644, 0x13a24f2c9ac240437719e94dc8be020e48a2a95bd473edab050ac3ccdebe65de50969b5f6ed55f32c8879918a96f97cca1c0de0332d76f13736ec7eff9ae95e4876636880380e1894a37b3dcd26973950b09d4d5e6c3e2973d38310a18ebe4a26142f151121141075f0228bf80954e0e812b406688eefd5d6065f50eb68943c1e63b757d67ef9774ad39cef7b53db3db5915200524, 0x26dac7216585c93c51026b98e1eaa78e01f85c132f7326b894067d5d81a6857e61be61c601bec009a46034a48bc530371ed43037f9ff853196eb3767339672d79a8ac60f0296f152f3777dfe29024fcce88841b855f50022bbf082582c5882e739a35fab402efa13a31293622e4265e05b4a7d073f73a410718ca2192e2c1dc2aebc36a6fcd4c8bb1c1b53438a939d3224f82ec1fe0473ebacda9812e66e554515edfa84bcf2b9a6643ed529b774027bf53f4e16ee46ec22f1a662538e0cd20867f9134d662931b60583a7bcd79f0d691a0d3511a8136f212863a59dd0da69481b73c47c8a2df2e1c9628b7336a05299fcb0f0f2e53f6478246731fe49d6007e4, 0x36dd6628624318631ef5af961cad48fe3131e2ce82e4de6637f050aafd41ba4672b2b1360777f1be29dcc3e18ffd417a96f8b600182f3b674fbb1851e941bb90f7aa9992ad4bf9d81eafc3d243e8566150ba95654ec8003a6, 0x217ace1bf30c3eca5978af964faf88fe18a3deca1c0efd6d9fc1b45ad44038468594f4c4f1bf9e12604a28e169b935220587a4c37731d067d3e853836a99c45a162ba9166b9f243021ca88a6b439b1e33f227bc3db9507be83f0420345, 0xc041c02251044b44671f0f59b6d4f7902b4dc613968591d3ae621481f57f8c39861075ac857a69f7e98a51aeae81a904b9148a1b410e71f851fdd8313a901cc1ec95eb877533ae5066b8a066b161adc6fa3857d3b13f84ecfc2ba59b3ec6801ef33ea73ec22d07fdfbaaba6b362613a12434f042c63e040275e3c1f608862c85761dd6966a6fe3b35887cd90bb1ea1dbf0a1203c0c5ac861586855e50e1629d65b2c99d61e72820eb500783, 0x3208f77f9d942834730b9dd29f51a899612caebaf4fb74b5570266a667c151d0903bbd149edea4394d16ec1500dac621d6ebc96d895afc5c641477684f71723eea26e90abf3eecbd6fd35081f452b220384, 0xb55536962694c28aa72e646497b1d7731d12264e883c06895899aac63ee87509b8afe824561a46c2c1c2681b8f35cae7f2f9480ce2e0856f4f7bb7fb0d893c4f1448678029cab534c96b1f7b3cc72494457fce3cb7c57ccf9142cb193ec808d4031d28b6d0e63ad0003c6, 0x205b3636b01a1647dc973e436122a846dab944f4897950554dd872fec7d3eca897ba72b3f1a9352c2ca961e5b6b3e8c87451af4aa8f63a10ad6439cf0af8545d5bbb175c0c120b2e592ffe730be15f3fd1f44ab1a4212eb12241c88a12a56667a2493142971854da6f272e5616f592d4e8ebd10ac336fef86197bfeaa60fc6c1ef038788683a2e34947e1b0c3b960322307fbbd5ad54cefd217d492afbec5f0e97813708b661dceee4ec6da5c88824cf3237a1b43791c61b469e79f463b0e827f6d5e9440f7b0f4e40a4f8f6d8363247c31efa233c80b8a12b885a274fbc0b9a83c7ad7aa64c10b30324ef6cfcebcfb5d79f793256cafee9c1d0def262d79d6f2a89c569113f5985bac91f0bbb1859de39835e6222b66badf9e7aa06c4d005400d85d0159ecbf05f8548e15f7db3e8416187c3ae6ee491204ecd172e727232580a63, 0xcd85ad321d8c3a2c11ef889f2d2a09c877cd8572cde113f04abaf778e0304849e97f6e61b17579ef7a9979c7b7e5c9f17bea6d1d214bf8ef0d218d0f566019c7c19a481d008146aa446a683467c919858ec6c19a3ad5a008e41630cd143a1b2013de02503c809eef2705883239e91e070ca54a8bf99b094a0219a05cf55110ad54c88303d81de8f2b957ebe4721c3d76e3dc3a8311648e9751851f3baa32c117bd55f9ca6856e6c4dff4ad5071839bcce01162e3a45e4d75eb1fa485fbbcd034dfcc14e10ad00803, 0x1c9732dfb1dd7eabe811f0f3ca13271833da1400ada71b8d234a06f868213e5e00f192090b61515addc09d2dffb904b87d992bcfcd3c3f41dbe20273bcfed669faf78e101b42cb971f7dbf9b41f9cedcf1551969f93e44b6a4ec0097d2b903d5ff8f3f50654a7a5f105329774fdcbc487d279195205e0dfe4b89689fac325147d79ae700275d175168ef5b7c258c2b34c498d30a7799a966b2eb30d2d1c21a4939327cf6528779121924962b288c2e83c88d8014adfb484336e254cac71a5d0a5b8980d490fe5845530f8c1f647152b10e329b6487132809de66ec7afadb95cadc2f3a94afe4f289a63d4bb13ac6b5c91e305fc951f4e36dc3c69c00705, 0x5f678f32e755f9b7b7a31aefd2cc4ea9e1d4c7661176593efd195d6a661e89fab2a790ab8d9453a752c068dde3bcda8d9f178622ba98732bb2ff7a2ac9ca486c290db800266, 0x978b98d53ef58a2e470475dba35bf6a93125045118aa2b351c250f0763608f8af60eb284250f2ac2b7b6495fc5aac88c56e3a73c0d4373dcb68581873528967fc8c59f2b1e8224cf31d36156c3873cba5ffafe8bb3e899530a43bf1f22d5056db424cd4fd9d9aeda7c5ff0d67f36987ced807485c47c91d929fbded014f4a79053ac57ef4296cdfbff5912ca79a741cde7265ed6328b751330e8cd1ece09120ee123d7c7d4df2e08ef9ae0490fabef46f4fd81f4b1db95359766e1a4967025d576db04683d1bf8d3f36bb6416c1d732763f9d515517af3e50ac11fd50c8546021d926fb730f1006a4, 0x203985902cc8c8b9ed65cbb45b95afe12351f1018c008111bd8d5294cda7817dfba0f05a813634e9998170bd24195ad3e6ad6a70d6b513934f155945d7dd24724bc2c8d32fae866226afde572b01ff9fe87e420b86108002d1025340a6a4ed0002e6, 0x362cb21faa6c1fb04e7b383ed35455712ddf56c32906c25f83c2414194fd7f2f799210a9ff7229e8a8f3392e423f7fa8fbe888ab47c3b5fd95d5dd207befa7b3f1174cb34771b4b2ecad228748a8f6f1e6c201e2c688bd0002c6, 0x2cec3df090a0915aced79c3e770859532f0d45596aa7a456bfe8990643648a79be050c0eb368edd43c67b9bd7f73bc959d5f7052cefc449a3bce988825a56528aaa8ded7cf2c43986d647e9835a83c781f336f1eeaec2b000345, 0x12aed2553857711c289c8f6bdaacd95aaa7e303790894b600a7de13a4509d9ac38241325f9c707aaf4b24a3e8d468f4ecf9e6dec017e25d841b4a8be64f7da971864a47fe1659886988a388ba5400c7fe156be2ccd9800306, 0x16f95a6a63c8af030ce7fac9105e6ce6418ccf2545a93d965b3a3b3661f56221f0f93397090e2527c21cb8cc36cc233ff7d6ee382213d45bb511a5865c65a134ae3935f84123a0f3e2ccc800325, 0x1204583685e47da16f6eb929fc46244e393c0a8345563dff5199367180c03fa2964f1f079c553439be5481603faaece4ee087432650ae1f2d41a93c778ede88c6abc42c274f33ba338d288a1174edb57b1717433da0d8be180ec547c986f6450020f54434a2fb337307d3cbd70fdcf5faa8036fa5a9ab20d8703cfc8cb0de36f8fed798e8d614b0a29b556e2683add9ec4255f1e5125bf33c7d0f464c7cf91bfffc875ef72be74b891d526bbd0cfc6719bbdaca33e84ebf24866f893c4cc0b75cbc3130dcd845cdaa441e200645, 0x29232247a7a547ac79647369cf4ad7e070f588db2291ee6305257d49e7a1c3c95b3591fa93afc958c5d6d03ed01cb8ae12552d41fb965cb8bb4d3ad1010da19789bbb85a2e73b929de56f4ecb6464a4eca244ee89f4c2d07e1442a3e78906e7ee84375d6e35c0d90c7321ca4593469e740373155d433b317263bb7dd3c30b36b2d2e7f63645e7f9f4ba0e2fb03626e7d4a004c5, 0x189a71fa95b737757366655824a1bdccea767ea391989376d11e4eab93133c094773a1a36500de5f8220a83241c7f42bb56617d2a8d65bb75643bdb49e86f4b67d03be97ef8002e6, 0x24d26489459455d16110c7bba8f86bd29b0dc094ac1edeba44147e4c78ae94211832faca197f924ed6103ed11bf99a5d467018dfa308e135dcce10506f704f741e1f9d33166a10a2b25f6107c6d800286, 0x656c0811ee72a5876e8d05e2666cc5c230b7b4bb85d343157fe17cdf661637e27040b8d86a103d7bcc64df2e13b65590f452f796d04c28e1a1b96238358a611685a4f83e8a5653a838b3c128835f08a806928c9a595d3b90203e4, 0x33f049c05b2a4601fe1cab16e58d5c98f78ac3e59e9ff6084cad348b3d4004ea3326b4b5195e0ea1aeb0d0842b5f0151fcf51ce267abdb5f521e727583e3a9502e1333e0a63f0dac77a82523cd800a8a970002a6, 0x0, 0x0, 0x5379bd10da4ee333d448237ba6c4fc57be8cedfff8c536b8c9bd1bd21a067023bd84428856c8dcd6b9c8205f9aa534a48cfa9b44b6615baf47f7777ebd4abaac707c9d22edb0fb579ab62d7312c6f3800326, 0x217659a93565048e34b09e17be659f6c70c04b7e59447f19cfa4f8e2666b33404b5bb3059fb40a90fd7f82795c0321efbed8e2a82b94940b5781713b4090bca0322, 0x334401b9b6e788f558a85903c3b56a9ebe49c94f17baf38401145f49d5dcf6838cbe0c8d4e84c6e121f79094811967e8e0bc2655ab1547e0694792a584ca46710819daa8b5781713b4090bca0382, 0x1475a39bfa9d0392e04674c8b62736d7020f7a6235bfca0fb2537dedfedba45c4c67ac077045560705979446c16289879e166665b6893e01992a714680f7fd7bc91844083de81639949e4593a8592e70bb59edc61f63e8256fda0ae0410bc002e5, 0x31dd3da7393c62c2f0d3b728b6bc40269557b744f8b322cff598e392b9b60f7a626b16bfacc06d713693e91e0f5f7a605d2494a815a32f862cfcbea1be577ffa7420e0ac72c2fa4ef6553bb5da4176778931e9d4509140b30c9896f880029e1bdfd2cbb8f330dbd1a8951432dcb3d48ef6a35c5d7f9da0f388f4030344a10f13f067e1e5c133c3fd89ce42705170daf44b6646eeb4105805b6456900cf4cddd3053d26f39dfe9935233365a5950e23cb0253a20fb313a344cc43d336020998dd404d4746d444e9369d9d451ac5f2b398ba8e39ab33d62171cce7e18cc183ac416e46e292f36afc9b7b87406b58124c6329512c99e6f986e98d7777dc79d3a1c5ddc1c862ad7fada0e30461a1d774d5b2daea72889ab6181ec394de8f480f34e008e4, 0x86da272a48bc42e64df07c8d90d00961a93b5c89aaac99b0dc28b3037b997d88e7968b22812b6acfa0cb4d4fdb29c8dee92c4f43b1161bf647c0b263e63af911b4d974934bf948aa717aa4dfce091b2088d378fb71086d07124250a18d800a40ddbccaff10ff396e32b42c982eae485e40a0971d31f0b7e7052956b9fc487da6570ff1341d89a222ebcec551ca5e8f0bd8f648a338edef8078bb0cbebddfc19eb5c8996250c6cf4446b0299c1fff0a4c9a35e49f00823, 0x7a71b422a54590e60636b01e18cdde9b6492e3a60c43042eea0e2c218476562d9f1bcae4c7122bc04823e7e10086d391b2bb748128d02ad743fd6aa92671cbea0d586e197676751374b4ec7efbf923fbbfd16524ab29f53fa47838f0f9858b527f94b51ae9fb38d709712a22924fdea43e543b74692c2078d8943575e2ebf16f1cb02414492cba4d6d42294d4c457843732517245ae068d9e861e7234885edb6f95d8d7aff8758a30d6aaaf48fd1e830059ee5d95ecd5d969a98e0e339ea05fef915c27b17f8607119bc1ce19529d6f6a671c95a45c5eb526c14b6721d068692dc97546a138be31bfd42f2b72058d7586e34054b76feaee03796bb7986146560168aec0d8a81233a555bc41606aa38fcc196fff4e1b2e44949b339982f5da5286c6205b2339eaf06d83f0eb7b31e5acf7c46970d39b96dea7a681a8a03bea26ee72c7b15ce6d61b021c7b906f586274ccfcdfd8f3c86e2db2c186f38091abb31be098ba7adae8c5a910e04f7651e99b80fc89c943ccff691b9f180d22dcad3e14df6e67fdd2eb45e148d47b3aa5bc0a5ad4243165f49e3b27b34f646ce550ab7007a0215882435d621525023d96b8802273fe6829ee01d4f7045cb621f80bf902e36c69421b95f8be173cf11024eadb2891af2e25f7d958de3dfc012c2, 0x0, 0x28620fd899dedab921c4b465488d9a2bc6e1ae196e18cb9fb42537a2897357341815e8eddfc9f9754350c051ae4d57799964c3842b0b36169d32d3226dae3e6316958943faad4a06b1b232be0bce3dd447ebcfb03a0672c3d32ec22896b557cfdd39ca0003782359e653435cba7433ed4846560b6f9b9e021de715c706abfda56e74b84676d08e76281c104e5, 0x0, 0xade7a223a1360564e98742c9e9a287de47d50d243a260af5d56959363d4672fde61936bece28499b6ebea589c62e293648718857689df5436880689d27ed45bae8e8accf9e5fa2564769575b6c1a30b7e02f3651019b939935744fce91fd7f22dfbeaf462f6b2a17800346, 0x14e1ac7d3ef99de9333630af6c553e4b11815badb95bb883a32071e7571f991ca666bade28111922105057da23634a99578d6964eae2bb7827baf4219b8264bcc0f2b4765bdbb64fdb6b69a1c4543741f5a6be1ee1f097207265cad12fec46376bb06c529f9959019e21596d4cab94173450f145efa0280fd76dcceb04db782c4a1331712cfd2248d1ae47bcec48af4fd52d657b928c6b49f9350f699b0d8dc9941d68f4184749b6c00665, 0xb4a0222e85e2cdfa082a07a1317133079312b6f2b1da8b38f8713832d94363d839eb343a94b4ffbc0674d73ba5460b3cc9036c532a84d6d509f73f6e8e27171ed26570268bc9001b6b33c9a5473b2b8e91fd0648d7330aed32ff9ec78c572c8e6449bb46a07215aa573ce1a631226ebd3c64333f316b70d0d6fe74375d3b10b4854441ac8895b694bfe3dad46a173b355574a76991e405c29725f90edc49c57245e3303ca0b4084e8b90e98d07de9fbfe290855a8eed07b2f972bdfd6e361e7ee41840ddfdf8d3166ce7c03205dc1e13cf57d0de966b584584805d95485d5a35be84c2f32ac72a241f94e3e3500e07e707fe3b3e54752b5b47215a8bbb7283e709310ef626ad3485ea6377d4eb7f14512327f2c37a1f14b580b03, 0x1685e022762145b454468d402f41633213d62a7efb0e3bba081cfcc3252e7ad5f3fbda6384d41b22f7deb22e622dd4635a43c56c98a8ce360fc78c0912653f806de36bf488b5d5f78002e6, 0xdbd5db8c736703a10b79bc2ae95b718fc8ddd4d2a2981b14c6d6cfa440198bef13db3df1c8609f466352d39cc9f597bc186522a04b9575bae9af6efeffdcab66c850cf25eb1e0f535a60c97a840a33bf5cdc929136d5f00847384305fdb5d42b429a1342cb1c4795b350364186b0b6b5ad0a1fe4e8bd17040385, 0x557ddc03b07510d4aac7c77363d5652d601b2f19b74b3a969b8ff34d4665a1a36e6b3e2402c68019e536799a51dd03d93ee254ca9bf1dcf445a583a1a313f580453338c475082509a4649eb9e5b582f2ca33a35977f5957c0665d546362abb63658492ad525e5e33a380c8fb12d1090189ac52b7fe0a004e4, 0x3cc1aba401073d29eb36f41eec41af9169146f3e20b6f15ee809313e8f549abc4b5c14dbe32fd7dd1d14a053e2fedb441d1c7902537e5488e3b4d6a4c8d52da1f40b87428f43f2efdbaf1789a21611c86778047424ffe6b509dc7e6ff993210d6f202d2f13122ff85f9b1122940575cbb2cd4c2c8b6a358cd7ef95db5410f357c2068c2924437d3664f05b2d661c26b5938a51ece052ac53565ca0de48a02d7713817cdfdbb8c2de1e216c7ffd6f6b4e7346058675e5ecebe1445d14701747d0d70e341b4af73dddda1710c750d4932672ffc952c1d8f1fa54c461e36bc43dd07539c5684827bb18b03c1088c47a228399f22781f9449a118bd75ed5c26eefec6e3a08710b47af64e795de35f2dbe8bfdaa163dbf7477bd3ccbf0b0d07a476cd6df0a1a97b2502fcb3213919e3b697f744457c312e40b299cf217560e17e390ac57297fb1cf76d29d22f2f4076c108b0b650d550aec8a054f9fe129c77a943bece037b4d98bddee4fdea1c762a5d3ab9028984499e4e110a6799dfbdd138428f564846d99f2bd52e60dc4b17644a5d36c28b4fb57ae93fd3651169094c2eb20ca7515a9ac854a260c513ea2fa4b67a86298b8bf5f661357a516980c14b2cf030febce27b974aba8a27d5cb8b14e9461e24285e0ae981b3a7610e52848b1d5f59133f257e2a9e74cd50d00f04a217e62fd280c145bf6f253f7a69b85d70610425b06506ed83c98a30aada44615f99bbfda39dc4494a266e6174d5b6fdc431784699bb07a73ca6bcb2d815a7482be8ddc1fe772a1ce1dcbdae8eb43642f1e66a5c90d31df03fda61a4dfec4b9bf1c395158c93f5c8cac818c7b9e28641404d0c3065b73a3dda32f450882c8b78fa1cfedd34265d255822138d37731ac3aa71de5bab6b5f50d88cdabf18cf1840401ce5abbbe42259d899c8d4c6044f460d03b00243ab787fd24acfb2b24e76894b0dc191fe386984af7c766de462b54516d67ebe0f57af9adb9311b442fae3121221fe2d8f008bee8b7c999cc9b7c75fde12a950ef922068df5142e8efbaeaa8d5d7b46222bd77a3354f5930593571708677445c5d812670fe9e79ff17c96805b41029924cebf88c7a15d07f778a8dc7f60c9cc3405c9a786dee7f62ab2ee6ed174fef848d911332a3d981e58c6696bc85d54eb04cc5df272f82b3d76087d0075c62bf45734ab327f46f3a995511cce5412a55577cb0d4442164c9fed3c4e88fe622aac08fcce9640034cbc3ad3543f50984a4445729e501d5a7ec576a9e8935170f4a479b9eebc04f97828b723b9f9d6c517dace924a6733d05fc02be7e772c2e0294db05d7310e86b7389556b2b2796fd51838a6aa88cdab5595165ca11dd5eba706dd03cf1a53ba1b9b92e8bdccff0bf13fc077068fc7e6245797a51f42b143eaa4dbe0fc5fb4a9a0f07f4102c84045bfc15e137215266f8e178a7098548b4b3d3535ea5ebd016ada8a805eb6fdb712cf4b1c0986c8b9e0c99a46372361, 0x1ace3d3168fc0f124399576a6603619dbc30292b2afbbac1844e38e5836c59e57755fa1ccf6aaeed63b7e4bfa10b9f52849fcc6f2c71b835e3dcef0acefed4dffc02161ed832bfd7df30d5653f9d1f2d6c0f022e109f29f22e171142ed1a6b3b046563395e32e22adc5f56719ef151e2014369b0103ee874c7206a10fc36b6c3ec15162bbf50f820b9874393e90daddb61e5fc795a02bcbd70049e6065b1a6b46f4d2dd520bba077e4bb575c9b251cf0205625742e0ea3656df9b4d974615511a10161902d0eb1447801f6f2d35defcf00864, 0xac619137210fd7e8bca8527b780fa7c2ac0431fcb69e5ba90e1317f31855db91f9e4dec0acbff3346f06b7a58e6cf760cb398dffa13869b7191cb3be47d8a5c03162fa4f94453694bce9e169e704aab84614bc3d841de93091ac486d9087e07f198005a52a862766ee4e987f029de1430b6ce798d117eea4b6683b977d0ae7d68b68fe4f29fafa6741fdd5fbb0a5cd87358abeca7ae4eedf4b0cf061f48bb8fba80445, 0x24d4f92e4f27efa34c382333d606284723d5ed5adc02228281d945f4d2a4c39ebd9149d3365e311425f88a14c106898f166d0fcf73eb49977d6f0ba97345fe18ce42282ff543ff49ae75ed769cfad305bf5a98f20c5602b89637713858165f7b2649525d89381bb12f4227af26b1c765b9a9dbe3ae02dfc7a060003550b3bd58e604df6821fd99770646337e73335a7c3758cd4004bf060f75da2560dfa9f8521a0689ea9cb9bc00704, 0x1a6bc3ee8785fb0041dfe2d58bd98ae2e0cb1d05831340ab7b4f129cbab755253635536e8c02ef6104f46e1e30021f095b375276d1e94138882a00fde076378ee847971213d4ff159c530b831aadf4c2b099cd0c080b1be1accefcb0b6ad94a0ac3782fbdf42416d451635748f9a9c69c549807ac9772bf891b4c1d0b93255cb750fb052c7f12ee4801e4cabcb3e234b80e61ca028ac726eb986e1211ee2a5f17602b9cff07b9f1e1facfc6296f10a183f5b27256875ed3911ed6cc4e9f34c7bc6172fe2e417463fc0cd20b40bd7f4ca5600864, 0x21fc00838e29bbbb78c62dd4635be5a9748905b15ecd759192732fefe36477180ed591bcaa864f4a1c24479c19045ecc2cdfde8efc26ea82aea8587833665f8faf16569f29901a6c167c0296c93ed0c0419a96759cf91c5134e44cb61c41c2d3b6975fa2d3b070037cf3083de691c75365d20a526b5d073d54e267611ea21630a2582e6c2a03f90a8e23bf61cb35a58a10099e4beb00fba691a3344cc61cce91b699bb9be0e24daddbc3095b2d9b93b5f5386d7b9ba34fdbd6d466720c325cfe0887d4c6687b94db1ec651b99170eebb414796f31f53c7d03569c3e70e8f1f51db2bf3f2e36a0c8bdece7c13c602511d0453fc797a4b6f0c04096d40b85419e717646886764f0fb4e5f3aaab008c4, 0x3012406619e8f6b845e693a6c2a1ab16bbc2d1351ae61f0e71e361894c4138102584024ce85972071801e4aef3547373e53098cb2f9366b5eee27bd63c5fc4272e0024b4fa8c2222ab1dbb45c4f5d4ce1ce379a338c85efbf147770054cc0e76a0353691e430865381a88c282584320985e911302227396ac15164650351c1f313739b04f4bfe6363d1c23d8a4ad9419a33af4b5c843f228f89ee5a2f49a9abf960e98eece23f6089fb966afbfc5d9b2e7761fc6bf9a276df481858a1166235acf345b6e858b6843fd34d5f90d8148aba7c323ac663e50ed25baf8dcfec31fce27a8db079cd8836685e82ae176b8480709b7d869d50e4bd5c35a215493f4022a50ab424fbb3b61af1f8f05733510f2d15b82b9a7551ec63e5ec0045f866a79164813c1a39f0c098501ac4df2062fe0a3312faf9d3ad697ff909eaa6ba08c740af58c4e601b1bdea38709e365e3e2250404db83586076e1db5c88cdef30b189e8ef423fd0ae95ff2eea31720f98407cae2b19878bfabc44c78ccc31d63807cde14b8d18a886ff6c603dd298b7428dd4257edbf54f6935a13a3ab4fb7c786b628bd3a991fb6ace77d421071fdb1a94c586a846eb057fda6cbfb6dda774d28df0aebb9d24a2b7ac0311d1dab712135593cec38e300f0e99809a79df6f5be7a5d434d2d001991251fa73b6f32a9d370c192130445230632151408d4c6ca9e9b5570e9473e72aa12ffdb61ce451c79a99fd9a6b595795ec1b8ece063ef38fe118b5f9a135f93dc683e4fd127df99bb5a95a081e6a443658ca75bbf78f34d82281c41ad5bbe08da9158fb79e90a20d9dfc09d03a1497d4d4d2f52a6597f7e1a700cae9d7b4775ca224ba5b4faa0500bbad6c887b4239f21cb478c302670e0bfb68831aa76f9ab5ff51e964e77f1f2e0e3e92e549211678b17baa84db59fa211d74c73ad62bc3f73cbb7358d3b7b47a9c074b3f5727c15733589b085bd043b167513018728d229ecee117c5a26956e474198da9565fca0afb2e9939f83f3eddc39373d764b29a9458c73cad2ff7e50c4771986ad90f2701beb73ae6d278e52fe44ad76a00002e05abeaddf015dfc22248a36a6bed9f580bff908406b83ed20e1a4d082c15617774482ae7656fa5016838b3b7ee29787a6920b9aee413d68640d04cd84b80bdced28b66ae02e5f08667ee34f4d8bcb39df281961240287516fb0e7d4f2b5a54f8b244e6a1551ec9ab3f44094c0766280a098c7a3fdf40cf5e65c5372b87105d832891862ac01dbc7a103acd566f37929a81b89f36966734a2bbe1192e1b1d53574609240ee3893ae54e28595c420f664a690267796e00b46916bb8b35e199328da0159c3a566950b91e8abb1c4f84fc370a6248d7bdc03240a060af909c0b59f7cdb4b8cb481128c058c8469103edc8ef98ea7ba0bb9a382d476d3cf1f41, 0xec2b1745965e9539322d65664e121c7db702a625c9020eb255b3fb9e0d67795ea7abece6a224259b3ce0a31357ba6b13676cd50d46031cbae15b54e36075ec6fbb1e7d56be68c4b7b41f71b194c92fe3d758a0cf3479565d7ea705b9ff45d585355dac9fc2e2b9f9601ebe60dbe0337f2950d649c3cb508d734cf5b4455b7758d8fe847bc8036de6763d783774ef359a16433840bfa7b2bde0d48f468d6a79607d2c4a464b9723d8f88f0efd9b6017c94beb375469229ab66f8d75be6c0ad98853cebeb6cb0d819f256c8c84e1d3baa14ae3e90cc53ad28ee51445a2e871a6ff63a1aaf209434906ed99299a2dbd2ea448b0c35f7b08664e3e600784, 0xbbc7671bfe6580c4cae830f59e77ec4f5ab0bbfa0b4b68ef2f108a1bb4011a775465d1d61398b6ff151fcebc4c10ad35a75a630fbab453a4b927b50096faf5594a36aed8cca789b04bb08cbcce7d1406066b196458f4436f935fb4885371cbba86e658c51cd76f64223b5916709507b879bc51b426400326, 0x1615a512017b16ded428614db3b785134a6a71451162fd9614517e7884655d2278775864e261c3baf6a55462096a69d9c19a3d1712e10ded8c742bd7a975465b870c809599d3cda5141e82e5c5113adc11ef165ab3c19bf9c0a6c42eef4bf5464a5dbf5e0e06b6cc58e05721eace401e015168803aedeaa7761d6d4b4b82892fa3d66ee740cbc00485, 0x5876d394bd75d96c83236a3d03b1bc2327d8e7236e52128da6d3da0d63ee5f85bb4167a182c679877e668b272d001b2d079fae803f5446f274eee9e99de5236abafc55853fde49b116ba1e6eef302c31dd4525f493a538bd8179bf2ffa6d9520fe4a1c83555c0e302461a1e8293a7448b4413e196b8762989de1e5874e6b38002e6, 0xb4dc130c6e055b665249fb9d9f6a90cdfb785a7712d5e92fca7e165153b061cc35cffd316254a3fb9321f9e44dec0d993a8b09b02f3010787d6ecd4b667561a7c51433f99b68475e0c7167b62ebcf1d3f804293f3e9b9615452384201c77ffd4f0b2f609f9179c17c97945fab189a28d78de41dc35f44399b9c2fdb812e3766cb504e86559bdb4b2eadd5665bd61ac0ddac0bae68615bf1db458962d71691753c59b765d13caa9e1e6e1fc9013e1574b0199bc71299e814efc12f8f1731ef00e3e1f3b60489d9dc800f5d0825de93800545, 0x0, 0x0, 0x17f033b256ff83f2fbb74f0c9faebc0403b13d3b4c1c0873b1d5defa1b06803c5d57c62c3aef735d6136557f74b997c43c3ce824120247b2c794cec960b10002a7, 0x22009ca9a8c94859a78ea24500adb03328e665fd43e8096435fcc8a55a743214d514b1fd08f23f947a0cb23fdbde6e0fe238dfc6dbbb5ea8ab3699ece7edf462c859238d210305, 0x4f3a411e26718368b49d930d7a8f2fb8485cfd6db673d9b3a2decfee66b460f038532177ff95d2365d40b11f4a1d10d19cbd24649df3b30c1ddc7a85fd22bd3189ae92499de8f37c773be83cf44124c12d96ab6a948e460fbd8bab120a4aeda00d69301f694f23ad2a7ceae0a3190a7301293b3d65beb24e2bac73cc954a44261ec98d85ad0fb4185cc16f2db4694d0e89fc941eab828a9a81d1d36b2d0bef7239f291095080c8344a18e433e65fa12fd4b0100f011ba0b604d2a811bbfbe09db8cb233fe4b422424c98f20775aea78154b6d2453a4dbe054a6787b9775c6de85d15dda29ffb2f2f67b142354d967ad30acca95b3ed4c3ee362b4d5e6a7eb2d2a4ffb2e573dc4da8b58acd2264e37b65144aa1a33b76b58d882120893f1fedb8e8cab14f93b06cd5fc0549a83e00a84, 0x0, 0x144cf3f8f0105d530379651e2619f9530f6f1ff7d9a166772bacfa89bc47fe30b79be45617d3cc40a1726a60f37d1725750057b8024dc2b28dae642aec5b9914bd45921a1b23670dfccead4500d234bf257a2fb3a8f1cb5bd9e55a50462, 0x0, 0x2a6b0eaa82a0d881f271d33febd348cea03b7485ffc66c4fbe2fad77afd12ef59c1e17eee44a78b22657818d00ae48dc723b7b06a97873b61dd1c9ca74f4c0f748bc7fed2f7ad6f82272467ec5bebb3d019bf878837746328fec477db24ec18198b910dc7cfe3880d17a594f5f82983bd3794272968f343ffacc3979523447a854065bdccd0b393701ea9ddc6f90a49a7f712f2e282480b4049ae64147efb0a7f98b9902b2233d7ffb1b9e66788ac9b892045d6727b4050c78c67ae24675f7a4ffa4fc14e40019b9b11ea05a236a4509433a0441807b0d9c2b963a9662fcb355594363cff157e77130cc2e962c0cd2f8fc9e3c2cbdd5d5fe0d5246614bf78e6ef8137e5afbabf68afeff0865d1cda3b1a0d6fdb436f20fbad1ebc36e98e050d36933c6e8121b63529bfc1522dcfc4e42a00fe8425d4f58526637e9ef71f042972140269f4f4fe4a7b809b4392e4f329ad589906a774d2f636ac4c35d4b59d11a3716181dfa48214630592b445a1079c82bc2b82cee39e328223173b8a9df8cffd12309021194c88216b6c1ac045e88be7440e2210fea04542a61becfc849b232d0aa3150eed30d03cb0e30dc73c51ef00fc2, 0x16584669e746a646cd76c92f149aac23064de452eaeab229c8351a5ff8eee6bf374e5a9a7d1be30d8c3eea648d9528d87a823db123a396c28b27779abd76bfd6e1fcded0a85c714c46362292ebfb51e6a3204ec9b4deb8f183e5189a089df58bf670d04eed3482c937b44f0dff355192308ee6fd42140108ef3af35aa8d1a71d8018e14e3b7c4c0c2f2e4f6dfdffc2c80c47594aaa6b0425248aaef08d32d24ea783528f6cd9a8fb62632c53c6aca9c51052d506b03bc18cacc0349dfa553c8941961c953dbf6d97112f4bf8aa1432c0364d3d5164ebe6207e82237af52187aa607da42ea0f0ac602be0e9938da5f7505ecfe1a7cf0fcba154a01eceb72b6dd1a5afe764fe26b033700d9a94fffb7ccdc83959d88792f7e017755269dd9519236b8ed0a62d9bccca20ea43aa71c2053c7a15b12a7f43215fce6a7bf304953c5219c1bc54b81be0c446f2f4504d3d626cd416d8874df890960a563ce6c09d48fedd4c3ec2eb920bc6f37dfb5908e00ece6246411f73145e97afc7c9a2942a134733384e9b6e64f16eb04d05f96f216bbfb56329bd9620e32a6297a2f115c0e6b9e0bad8911b485b0183d402eb40492f215032082b7d060479557416c867d65fcd7ec7cd21c04631c4b30841410ac70bb48a452aef9cb046580fe3, 0x3c48270ca2fbbc032bc3e508e9f70f99704ae7e9d7bdfd13b766fb007dbc3ddd3b7a47101390a1a9d9668a49a212d1b66b674900a5a29a3df5d2a2a1a86563632e15c2998a1397a674f9f4c91dc32349b4cf157efe93ab3a96c798d38067e5ac1ec94503131f3b4434e8ea56b63373094e783811945cea09e5938c5054d2028a786a54b98f2f39d11e18fc903b648b05ce78cb0bfd073f8170def518dedfcc47a4cb0dc1392c12567e73b96a1b2cb37fd40bcf2270aa13c5f4e0a5ec877dc7558238bf843eee25d422330d2168c9092d0300a7c630848ad08bd3bf7b849de25185464641adc124c6acd94ca65d56f91b07c4a4f7cb2201c120d249729fc8fa1aab342d629b0f916128a7cb2f690fa54b097c8b33c8438be45c0f74e6b424d4164d6736ae0d3cd9f1b11ab9f791890aa1f804257750346e23df9efdc1fcf6ff81e60bb51b2d609242532c82ed0503d4a87d35d92be0c9f9d46d03b47122bfdb3b6dc44f647def6e5c0c73b882988a773d91d55588b81a1d5b027d420aefe0e89ae7fb3838350429566b708e29a91f3cd8ba90df98c609015e9f3c9c52b5ac84e4fa121423f3715ed26dd3c78504c8b0d62c97c4e96331042cf991520eb6ce96068224a44cb97c50331476dc73ab7d0df11cfc819511060f690c833f0692ba506aac5270f998d25d2d08e24b17a2abed0ebb0c2deae3f7f7ea9bd44403f0cc6d9598e0934f788a11d3ec850b9a7736453d178347bd57eb77fe72fd061ee1980eb23f36af3e9387b9fd77a59c4a48c62ee4f8ce9fe7f96ab620ca846d3f67dd5768c18e212016ab46598740c0273bb1e5b22035bcb8c424361de8abd69e64f3afa372fcb0e845d677c71cb3d5bd4f410d029c2ef74723e3c6361285a5e9d5c398fa0ef5f345b748a34568d51061ad2e57739fdb4fcfd037b52737fd841e62928badb59edcf23e3134aceb609da61e3493338bfe30e102f05ba181a9646f52cea98cf9c0f5b0bb2f588ad75190a63c4c53fa945b5e95ab69fbe0be6928892bee8b98be59b573b163791d8931eefe8ab81cba9dd20668064b76a015a79b4c1b5929dec8c87fea06e6424b0c53b64a7658725ef903865e1f354f706102698e65d94d0b3e16d3c5e2807d28d22791582527f7a8e9387312452f8daaba88f1d41, 0x8d646eaf30e65b56fb227e1541c91ec8ecbe4d4751a61d1d8d777512c6d419221df8a30e5d718bac1738105551387b9ab346ae9dc9f792eef891262e42ae1b32c786a249df4e79c5b0caeb50e2cdf68948cf200a4135cee7618763bc1b74aa5c44caac6f6d13a677024fd94f3c42d77a60c1cf910cb48ffce1ef686b95d2d57d70bed659197a8a18bb05c9a592e04da6a71dd86d55ce16d6d5ce07a5a13520af96bd65404253f7927fbce3745ae088fa4f37881b9808c2c283866224ffddc8aedd3323d42e4a7147c415130139bc92ace3d49589d36fccd361af0989bfa20f1e7c186309a3e7c04d0a1d95d6388421e9727be75c7662e1b3007c3, 0x5600ccde700636b167827f3db3e1bb208c50fc3f88de548dfdde1ddd83a323fa3dd9f7f3b8f7bcfbaacb963e0c2a17ce6545af4a9bbf31e27ac104081f93b5d47f4545f61892cbbe616542ee2b03b30ab3d6382dbc0de75243af0d5b1de5ef98196b24b666d14f0cc89637bbd4d9d75c6d3a151b83643ec29538edfc5556128cee2e9fd8ae9fdd677b742ebbe8c9862261ed85c13a60e2e9a685cf7c5c48ab1b35a0a300ea3dee2e25923eced8b7c521e3b441677dac550bd4ad12d0a56aa27588c4e03f1950f82fd9b8c85ddfcb60ed3b16914bfebfa6c01038349b26127e8eb106fda835a99bca11fd800804, 0x1cc42b406b3d7e8b768042f2daaf1a722a093c9f2c37fb06c66ee385ba96320db96aa649961494deb43f256840b588ae9157bd2d9ffe4c7a382c8db2ee5fdf0149721067ca42babc544134bad1cb2068909ad8c05ef96c6d7eb47acd11d97678d0ce1a7b3093c7800a727016cb7d159fab3b778ed173d2e868f59ba13eb6c4c702cb2bc2184ab45ac6d0367e5f8a6ccb5a7d9fcacac6ff091f068921b77feb31c89668666d9b13782402cfa2debab9f189791b94e6328608d86d605f06d0ceb27445b1c5d4feb393d5991d7104884cf371ec0e787f6edf16a71b0e54448548c2121003a421168190e4f262a263ad3d4969458008c4, 0xcab0aa60ef826a72cb0edd0effd1110c734b41feb0cb4d349768e5deaff46f43b738d8834ee680fe0de771c91cf38e7b0b61cdd1b30a96cbfe762644d516a0c582c322ea3a68cd6ee9c56a441522ede9ba13db9078d160daae73cdc73a00776c94db2e47c2ad4bb7f7c8a0bb4539da284813e984894856f9104792ddef9f1fa623cd8962f59580697bba0cb18cafd6d560095c57ef8d231ebbb31250b852800605, 0x917f0f98ed4d725f0527151dd548fc1f807c301ac4810d5c7bb76a5879580447285114ab5618b4fec7da660720411177cad4de6f1f921752e54941c2a7d0fbdfe5d0a4349cf9c8f719928e4b12e38e06588a8e39c155498d974ffecacbef755099091c531f8ab133ecb21ec11277ba6455939781807ee54335abb84491dd7453988f2e3fc1fdc0e8bf3edd8680d16547d6843f7265d13f7ff1f12f1d9535495027e174c06f32fc6acaa513b0ae1eb096b096d1974ee5a473d2e27ed268c2f0016125df006e4, 0x231f36c5379a52b9558cbab66f4fbfb9a9b598a2c63cbd811c04f34390a64841c266bc57e60bbc21bf5fac400d160f99010d0951283cafea0cc3ee5c5d8ef0a970709d3ea318caf7e0e145ece88b13708cec796fdf968883e72eee78e8602d6d45671f8c400465, 0x16b8fb0a13b8bb0c468586fac21773ba208b23a11ca3803b9e1327f8b20851bf785b5cec772b084314ff07c559dbbe4203fe92419012af669a8927d5fe0ef7c34e7ca6d3f96bad36e59544a31cd11942229fc911cbba79ab6c0ffd5b27bf372f2204b51acbfe39814dd463ea412dab7ca7924f296b37b0a387279383d395adbe73b8c3e11336786cdcfe8703529141ba197c693759856d4e6fe8f4204b7a2c7ecde161590ad5ef99b34d790caeb2f5d33085e3cb2268988567393988337b19f74b68276830030023ef673d43cbc2fcf72ba444b10f653550f516b7edf8f74e240715e893f784c7210f86d7af153b33ee6c9ea4f75c43f0c0d0e7b30bfab3a79bbc367c32a3bd3339ac2d1b3d5a90fc57937580b02bf80a23, 0x1bcb99edf7eb8a61b12235648a648552fb6b67aa4c0c6467943a136e4d33f6b3807984010179a909d0a7c750c25f4b9c48213cbee79f21aac0d94c141cc4e79821e8a0d1476c338da0ff78be6bb076d63e5e965a3bc6c319fccebbc1adc6c49ff7479b1d0acae0700260ee1d9bf7701356ff51890383fb6d100192a8c1295a91b2431c4cd3ec79a0414ad2fa7626ec2d749b9271db86f861bcf059796ad47a0644, 0x137252c9dd4ac9f82956b2ee97556eac85b68cd294d95a248caff301abdce0ea06890721f55190a464bd7d94b855f47fe4af9b94972398bb05ac91c8eb90822d296cfae9eb22384b09780d26c886436178410abd17d47723998024e3d9ebfaa03d27d4580769328841ed08ecd7c9f9b92188c2d74b01c5e2f68fb73d5973b6e072e120f1f1a8574c13ef300d4bd266ad2174c5fffef9b8ce4140d527717f438d2a4d217c97a0040351f0be7c7ed2458dbb74f889b6e7a7e2ca4df185d0b94485cf9b8abe75a24f568c0ddd8e31cdf4d70768cb60281e771de764896a1cc03476bf85c2ee67cc2ee02fbbc3d0e00784, 0x10897f05478c90dfbd7cbd74617334b4a0d199df6a59502357db22dfc447f345777119a1b52cfa14e2edca66b5e4423db0bec2a49fcee1c8635afb8e3571976306c2afa69be3f71eaced32b9596fe048d89ddf45ccc9dbe7455d7e1e6469f7383c5b8b571399d0787e90338e9c7633f4341072c36d46dc49874955e7996558246d2811f2435f0f2075db932d3b062803639ce19a9b10908d3ab05f34e209f992ba64097881a28ccb861bda7d24a290f1fe2bb60e945fdc3c02a043e185e83c2ae9b3ad091db6fbf93b46fac83d3d3b34d80acdd9a3309ed1c20cb370ecbcdb284ae6c021ad6b2715b407c006a5, 0x14dcc858e6516c5988a4c512f5da7af65b1c1ce57b6a311b6e1f9d1acbab9d68eedf3741a64631e4971f6f15be427d145b52fb8ddb0656e830a3168a0c4ca4ddaeed72eef712045198d4213b6eb82e1ea8f593c333d6801b02b1c9ecd7e7139726cb2fcf99d2b7ad05706bb9cc40c944f10e4fdf82dea40ed1a922b9da9c4152c36d1e1cf9adb9872428cea4eeda467322ac7a48ddb20a4939a75c66ca605e9d009c1a47f18a1b8a8f1eb36669068f89067d90c62ccf89f47f83a03baba39dd241ba47e75eca4db0f77c6ae641bfb0875725e5a1e04d1094350ed1c702a9323c1d679874fad11ad570dd4904bd23c4b4e941014351048631f05ed15b3ef0c3de418e2d8d41a8d20d099f5778f1306dc152628ee61604ce5cbd1e5312aa343ab8ac4a52937ff0500d04c30c51151a59ce5d6fd060ffd921d714408748cbb7bbd3f2ad0c9cc53455b2b5ede12336139b281517f67bba7f7999bbb8c1601e55c37a5773b2fe54552e5607c9113e64d6f3b5d5836d5464379a241c72335ced97a295f6c7ceb90b553108427e52874bd0c74f41b05cca7c288ccaf5a26bf86b60d93860944720cfced681caf9225f0bc1e183cb0528a9164a7642253b849e4fbd3a8c73d95de346fa42c1df010a22be62c4ebbe2a87e595e54c2cea67f7cddaa719dadfb19badcf1c03d574706c6924c28f3d49e5629d77512847a9b9db58cca335e50d615e6642fb480634f61c2e9d9693db6d1cfc6a4152213fb1d9aebf6ea0c6ea9835740859786b2758c21280b4c23d0d232cf45c41bd8952ff21446e26087497e83f30cf7284bd14cff6d0cb461e47ad239c486908edb6bab273ac0867587927aa46d6a8fe4a56c09ae7f96f33d5019e7e1fc5a87878c10b184ff48445471a7430d0b27af0be5983ebe5ee8e7f21722385553aa898d87003be3f7d58bb63e280434533d8fc4be8884e57ddac2e70b69eca0814029ee0244059a2a456995974aff9e49135f946a07c52613f9beaa9d2e84f58e936586a84860c827759ebd9c631b58c63a0ec98bf2b6a653d708f7c87706dd948c68832687aa0301a183896dc8db1f2176f5f86d063edb47afd12d2c37afa390d960483bbf879f66defa2a1db6e2461622d0997d96e48396e8045916dc5e3964ca4804a4b449074fa56ab8c6a667a769fd8042386d4ba17fab1e8e87975b4d279f84edcc69210337a9d8854ea3b3f11016575e1089cfc117e1cdc2d751cf8379d65b7b7f688e42d4d88685a7e56f68495d5eb2a8d83df2e827ffc7f17e48f2fb3eac84784d7c999b1288f45b6026604ac429041496a2f4d8adac60f1e81, 0x9d7ebb97fcdbaa1fe0d66ecad2a5f7c95278b1b800a4152b0682bfc2c9b95009307a5ed40a1bbf6e4493168d3848f21105f5a98d773f6d8bd65044e86552e82bc6e7be15cb959b1bb77cb774223b945694e7ed951bba8affa1624c4ccf9a982183f303e27e4e35a128cc7ddca08e723555861d4939e97169d44b5f4a20c7ca955aeb12583c09e4f9f22630baeb2ebf9a678a4bfa6bfb43dcef2a677e23a34f4718d30704b1b3f41d6494cbaa75c79da187d0879c663b596f37e0f6ce82065bf5a022c22dc4372a0fb6911f6d34dae03a973511b04bb6c4a7fa0eb720563fa1244bc1c438a25c6c1925f1f14a909b9bea1271b281c56071b951b70c90e9e2abb50655a9151b122c4ba6cd3461b731e0521142912a34f5f5972b408a32c96b6550295229bbc5a8c3bddf189cf4eafe5d018bdc1e1e94f42a600eaad54c7bd359abbfa9561c653fe8f5e142e91f4750f76a90f2939156640ee44e4f92c0cdd1b5ea2194a889735af34014f24daeb26930ab9c58f230431a9c2b1df83c30eee01e2c19989cfde08691074aa8878d68a396e8fa9203e7790e70f3267daf3e3fe8ca73d5a345ad74846954c9d2975ce0f77b4fd95c2ce4705507c85cbaea2e54542583e3bfc88cae9c1ab3af74551663ba07431ecf6137fc3860cfa4eb1a6e1a83ce68e550fd4719773f23366c5c32747f3618156a4ca91dc7642653d94e1d938d10aa184b3cb86aff18469096c6308e64b9c8eb332f655d2561385ffde46ca422c1a2baa09bf31a44275daa07c05a44f16220eff923e8ea7286413b72c8c58b5ee1a78bfe5d99d3aba47de99a96e76dd111a0de12a47a8132ef6503a3bc0404a882dfda57466ddbf9d0b64c4de0df027fb5324ee0cfe3d0478df70e03a2e1db2c4fdc4bd04fd14165d3a52a1ce778abd486881269bacaf500e492f2f2ea2d09b0a3cba13a37261c58d6a3bea9f7d1e6f17a4bfc8163707872ee9f05e53c6c9ba87fca591e7c08926c00ad8e68c7ffcfad28020745f34d2afaedb499ab5976c71741, 0xb7225321d454835925336cbeb077048ea8b6c417b4abeaa25f8b355c457b403e224cc02641edf5a001def0fa84b6c73a9fd52933ef58e8e33a625e1fe9f5aed793d4eb1b186f1afc021151c17f41c71f80ffa41b9b575bb88fdcfa2a72d2a7471fe8ccdd20c719f41b05f57ebc5604a5ce3c074293e849959321beb8f96313ae537cff584eeacd14bc809b5669b240432422e7867695a52537ce9d9d582c0b2b57794d2b72cc065b1b43e04101cee32b1a51ce95375af968d5303d517a41f79489391a00884, 0x0, 0x4dfe286c2f35a74d1d0ea1769114c8281fb994e84a18fd70ebb8fe735c33e41a48d2fdb8515606c55598463317645f478b42e8057cd3cb3513d7026a261ff07a09ba99ed40698e86d396ef31682a202df7d164360bc784db3bf403c4bce347c616e8479f1acb782959137a309f6052d6a40f2da3ad23f88a93007adf2d02f9f0042bb841f341f85003e4, 0x6c88062f83698633f45b5cbc62ec2e0efa1a26ec8f3646e46441d5c04864f87bed9f698561a5f089bba1b647d7da7c439eb306054e283ed9e351e5f3b8f850326117709708921833a4976332192002e3899911189ba3c44c8a83fdfa21b8cc8aba6a863556932de57f22d2f6e908e737424d5e704794246d9a31a5c3e565d1280cc8782db6fbbbd02b950c89c3a4d6bb02672b62fa8ae6dc2055d3c99df3211443eea3b829564fbbffd8f172ea6372cec0891dd85c7387561e8c6a1f8587199c67dd758d88377f020dcbb25655ebca8cffd6d5c5d36e2778738122853415a9ed7d45bb8ec25f8b79d9e1f05a6cb2ec1826c4be874abd0e540f2da9c4fb2fd5556e04f71f0635c426624f6858935f7b88867a8c6f31592fcd3e08dfabd900844, 0x1bc74f8ac808a5a26e55ca23ffa973428f17b65dec50b2971cb4f4f6a08058a7b6e214edf73bb1b700ead457fd6f546c3a731505c5aead3bfd402c2, 0x8cb014f8ec5a5ae5239b6c78b184f17d5b3ed713c1d9530ac1c77bd8e22b90650e7fc1c38df7ac048562a3ea4a1a7282c205593b3c4ab73898c7426abdbf685b41954acdfb88b416aabc9cb53c2db0f0670f14c6ff3bdd28e8ef47ac79b4ce53b547a0087d44d3d449ac8e1ce509d62437ca06dc54bcd943ac016ab1ef93e2e52543da960b88095a85568fa9500524, 0x111fdc56a8a658141c04b5be229ee5b6f6ac1a9d230a62fe74208ae56d49eea72db17bd4454984ba20572917cb103c78227267fd5bf4a595773fa70af69128d1937721cdef4837d4f3b18a9fc661f336bf2f3190d178502bcee6636e6e8cd5c97fd87bd146bf76b18c1f01363e0dc00505, 0x144deb6a6cf6bc73394adedd928de0b834c34f0047aec6915909b2fd9e46995fab310a4adbd0b15b5343a37a87d0dded7deac287d40bf4439125f9175d6a8fa63ec22d21c7ba0f9563f88cce31786ddcd2c211f1078dde4c27d049d098eecdadff63394d675b0ff705d7c90e837db7a4668bd114cdea127f80ccabc36e83c689e2a75b67959b3761b8e2eed381fec3fcffeacd6822c2767a5cd5748f650f268a7d71ddeb8c452e718b5302bb8e2a527eda6e834869bfe9f149cac0c5bc2e276a0a32ac770c27bdd7b5ceb23f5e7ee2a1fb2db2d939dc647dd1e0416eee83d2760780723674d39f6e23bbd8e370cc6661fa7dcbdf7ee218595feedd18df6a91b1a8851e516249c480b9209b57c404fdb5a604764194842e5c990e825ce7bdcb01d9352f8e09a9f605e007eaa7f90e8c2612e5285889c7162c0779e98a1df9c5d856d2907d0c6a07a8fd68c18a5f9730043d44dfff37c61224cc9400a6bf2657e71bed688f03c0ce9d68071530879dbd10b8ba527ce481db48ded5cf71b01e7d4a249e274ee442f5c9c8eb62e4691f474618c1c17cb28a75b71d5eedbaf2a8ee3c8b137b15ba5c045a3a82a8e62fa1dfbd8faf8eb8773490551936ccf38012ac8dca224aa1ac4e8b5c8147ea51054cd9ee50f5ef025cd88424bec0e41442e5c673cab7394122d825db1a8ce9195616cd2c08fcc24d3a485f581af940ba02c897ba8702983121ad2a43ee0e7967614bd7aa77488de9e7ebc5eeb805a1b62594fdf2f795df07b39124ea84fbc0cb77d53ad16727daa8e73370e40ff1e19632ee080a0140e72cd24f559b405f1b1a6f0030bf7f9f6e7401e4a1caa5676e12acf62c2c71da95988b025705543ccd881faf3b74a4222c71521ca5f46be084095dcd3f75e0f8b8eda0a1cef4b4bde53ae320fc89f0fd00f76b23f84f35f5d155ca76a6ae48adf85d641468e3f7f19dc75cf5c8558682567da2be5607d61b63087eb678d08ea8e96868bf80738c7dd2cfec723d3812a03d52722993543314216e7cf41ec3c6ac388eae02de64a2ebb338c2b849e508aac3b0565ac149eac187f8becbf12ed2295e1180d60156bfa1c68583738344640bd2da24d981206f4b375b0fb653cf0c7aa5118877d93b664582ead4a09d5f13cbc9f2c266b437df685322d67b7cdd0fa9e754e033108bf6895ea5e6ad7474f4bee5f305578427f1ce81c4faa75c271c3df9118432f242a29f6b7870836b5820bfa11ce67b2d8144f83fd5d51a425f30f1ce1, 0x4d38dd11b6a0254a291edc91fc3602ce5bd959a0dfff75e79007d999514c14481e6a00486454c9227d2fefdfb060272f1e108b773195bac18a1bf1c3c9501a02ca81ba5739b59071a487977474024529438468840f6354b42bc3a3fd997119c8b34b2cf04c6062d105e760ea2b9a417bd41a96c990e9e0883be0140c9d8019940eb355bc01d8cc4310b70905fd00349b2e2fac1f5ae441737974a5b14fff494a9ecff244707ba9ca7514346761e00c430eb4b0bb65eef44a24f72308e009667127cba90d632ab4f1faefa944b55a60a48856ac46400485, 0x595d3451057afffb44157653e41efb34b033ac16b100c76bc4bfaae0457c3ca15bf2086a4953931ee0c3c84257054df4791815ce43f51b0969c44bcc123caee0ea849a824df809221a95fe631c989e43b760629a182a417a7b644a0bac908f2ece7585c9ce4fd72b700e7bf206ec2a13f6b52800465, 0x4251c5365049e0e0047caf746fe97f0b809571bb49f33d7b5ad4dcea0c1ff21b877bb93e084f495c054bbf9ca9bcb687df9e2ef44aea626be0abcf7090b3d60b9a953af33f5e889f54ba31d28d02a6, 0x463e2240cc63959a364c72f42d068032704e20c0220a15573037af5d31a41c724bb591c3a6d00937304b6a7c52403cd67062ae5c29c84029b00523d522d5eb121c959292eb674e277cf7dea6000384, 0x1ec32e7c8c8c865fb9ab7a3e4bf0e1c5572f572c12138cc38945ada3ad0830796dd7d576026d53e9fdc2d749e9ea54e6718fac68ece64a3b3bc43c8d8bc3cc9aec658bb20174602d21ec1c591207472390553c1ab0794de62e949470d7e33a68938d9b20205948511ad925fd85b14c6bbc4a4d105863c88e053a826be70220e29de25733c133e74e960f7e863ea91d75301ed5ff07a76152649f7bbfc00605, 0x5ecd5848ad4e88324ebb7bd93765a5fac40cecc6296ccf5514a8a13cf7c11782b4b128c7556081766b460592e2d9f51782f0817a33e9355a0b0db027cbc8e46b73213680251e046c6300e7faeffde5014afb20905beb364fc7ce2e047ded998a48c7ca0a6108fdf17632503c9305a41b9a78ca3e83bec7223a5a05138466c206fbdfe256dd901a4df1ee6dab1ad076f49313b4057fb63dfb67e27edd4a9bf180006491b638c3403f37d74e8951c32eec4c39d52920067c395112e1aa5f7fac8f9ecff6b7604e48551af1319ac8b0a363092e423dcb47ee11352bf1b922b556b00f5adbbca2c19542619b5dec8b998d8f670a63b5dbb2a19807e0610dd3919af0612a0eebc1ca8943e528df309ce6337e95eab50d47238aac813b48dbbe161d9d281ad0df4c5f7487c080409d4608fccbb65476ff1690fa7e159f1a39e33f4f16a81a6d08885f9b907683c94dfbce71177371a683dd52d202b4e2cda1ce71f6ad6c6dc8ef514e650530f7c4d4a54660c801d597f4873892a9ff010d4a33698307e88aee725aea90897cd88ba0646155eece9bbeb4a6961cddc555c5d8352d4d9abee35d4c0478ac21fe9e78c30c148740abd00810ccb645b90a4820511d9ebb2ca66e1bf443733a91ec37ced54b1cbd35c9c6a3bcbf5233124419a70d4dd74a109253935204b802d8803ab09befb23e737a3d971900948a850e1f9a34a53ee9826c253520cba9f6064a89736ea5ab232dc03a73f1d6cfdd12f01c076d4a80c2fdca25f24968d04f00e83, 0x1f8d01401185f9c93eaeb84353c8955eec7753588a031a3b200016c75aebc20938cec0c257fd249190dd3c6b3b6d4184a699c64b574177d92ee122df11f1cfac125600660c3e8e5841113e3bfd5810da5d48cc53cbe219c8f5c936df766cde9d7bf88566af1cca0004d8edbec87029bdb9d74ca375a15e902a60d8e13a356edae271c47031273cab03e63c9b1f03f3f348d654c75efafe2d052695b06ac8a3e0c958e50225a69d8952aabb734e6c743760d9f4b16006c4fdf438aabbeebf92d3ecdf8b4a44ad146dc609aa4ae14ae0a1130446afb0b2e8d3ad0bf41e4072f503dc69750fefbd0f9fabd0220e0610a9f71568c7bee6a638beaae04c29017538736909bb8abeb71b0b2b7b9dabc270917c37fdf5d09d2bd6afd6adece5906dfa72bf20b929ab0fccbcaa4e84bfbf3ca493a5bd615465f458b60a8a73033fa514d17f3b1c209eb065345b23bf4a13a1192926a572ee90332af54798121f93604f00ae3, 0x2fb872ff109853bb92a5805742340d201a0235f13aa615b49e1d5757daa716ac32e54e35ab05409650ffd383a605ed2130daf2f35df4ad1e7ef2b6b75d24a191dfebc6232395740f295b9728632a3379a996b773b237f7b5965f8ba77da253e26595ac93ec70d39637200961c76673b6fceafb891a5bddfa322f447982dbfd308c190d9ae79f85e5f3d218d470a3a691888c7b886eadf97fa5102fc841d9e07e02e34c931244970df207bf0312c433c321e8814ba98e28e6f4be6c34c4bc9ee9df4302185f26718b400278b3dbc7d84eaa907cab3e5221b9944e50af5bdb963558071e6dec9309a979964bb323f8950230447be57a156cc3f84057a55b63eaf68d10761aaa09eedb20ca2f732c049b5bc6253dceb2c2495da545541f483655513a50e85325b95f0e15a8cd32cd1b0e26455118813b24c9a3047fb3bb2d28b9069ed1477e1f2ad696666ae8e54eca3f34af84f0d40e5b03c6a30da9408d0a33bce2aadd1827e76c50879399a76149ae7b5056deb053ca3cad8a52d908abcc222bf2bc1e438380cb5b27fca393bd4667d79575274843dce501cf00cc3, 0x0, 0x3d39c80946e0baacb4390131e81a0980f695c35593ed0f34ca672ab53f0ca1014fcd711710209b24ac24499a383ce27b598b4d0ec74681c587a4c47ae9498cdb4fd8ceb2d3d875c728f487fab352999cf27b6fa910192212590c00266, 0x49a5e9895254d5353facce42e5c1a586da04218c7816caabbdd4185f1ed07ce8464225f2e35a79cdaa31a44c325eae7df9233c5f767cc10f4b4edd7f0dfd57efc5d806a965d9d5cda8d92d20df9026f11173a3d02876ce3c59d65f799036b80efad8c55b4c5153dadc9bfe78d77fd652154455255ff75e3604dfdaaa7362b3e1bf5ceba08d367e2e8f95709ec29619fc6eab9840ac9838e014f5689115bee04c820dc38fdd536fc7e9f849d3d9c18b211f2aa57501f05f46b5f9db3feb0e71ae9dec9561d211c7a9d8c1c3b5b4dd9401c9b2a24e3dfbd147ccaf15055eb8cd1b746345e896da9c071494d7d54440490c36352e501839e869706a2d07fa94181d317d5113a2a22174e550c9e3d3a2a8cb41f556a4d20367f007e4, 0x0, 0x51972c7a7d03ea5d974ca66d36fc99d89385d300be114b633fea4285309a507325ef4e5e0d51bbb8ab2e7be3d8f3db535f7d35df769d9b0429f4f87daebf5cbf6820c14254d36bb5488a8b5edf301826c161003b227ff5a778bcafed90ed1f6eb21abb40c8bb824bc4ed55fcbc2d6dca13973b51cd8966aee1c522f8bb099a36f53e9034eec137853f794b97a6b1ace97260c4986bb83032bf35f1f55cbb40a4182bfc6badd33e135bd523aff5d26648e617f711760b9b4feae528ccf305bef333837aaf377dffe75ad9b873407f0f928402a8d54674dbc24d9855f242ac3606645514e7f6cb6a41f58f7ee78c379af22648d1472add9646322784500a5121748a5f86440ce7dd749e5976f5e8396ecc38c8d2cf5bb4ed1e006a4, 0x25a7513d14a60319723c185700e681988e90857fa504c5a1372d7e59ebce707d7047ba5bdcd27f6c78eab6ca1eebe8fac96899b2cb4e4ac9a7b200cfbfceca646dbdb8e83ac03adc9fd596408995dc20a13716c22e26dfc122448103ffa8c7a5aaa5ec0a41a7261b9645e9ee7b6703bab23921ceeafaad39282951ea8cb485717a54c31533813f88dd88e52d5790dc8b3e4536140bd19c75eda78985adf06f15ddb98c8a232731fe6a3a5e092aa09a224ccf71e7f69c9c873456dcc5657b00844, 0xc0c9bac4cea16105ebad22f95822cb8a78f25a0256c9e9e0cb902d43b62091ea029cfcaf2fcc9a6a2be3e37cb9be5576215b37dc4ff1dd43abe52035a7b669d7efe519043a4ce3a30d29dabd82ecd97a3a9156f7004c6772e2b0331ffed3475dc8ba40d26c888f238e3e2737547eaaedac8774967086c835c1237f6bf51fd0402f1598cefa189c93263d57ba4a43c66f019eed356cd9a2f6169f55b2bcc29ae3d4c1203186abdd733f801eb434caac44c92019899e88b9de40b681f9c9c46f637d904b0b071128fe8bab6b4a222e4cdec900b0652b4e994ae5977ec40a7cd6661d4708e9ca9f7c7f577fe4ad85f28f949f45627b85f8f2d5b4a0d28c72dcb07ac87196e31393498f8a3fa754b6fa904d9c69fc71a2b0858676460ba8a1e9d3f65960cf4f4eb4e5d3e3b73ea13db02ef271c9de771bcb1c3ac440d3041a11deeefe80be3, 0x0, 0x25fd7e73a27fc3505ccc6bab8755fd48e35c05110e8609ea7654d8957a102e61a72108e4b7ebe77828b32a406bf0d380af1ece420a27ee6ab9d38abb380fe806be120e04657dfe6afe2034ce4419c94c66f86bf26d53c63abc3ca832b370b62c93037ad62b36e1c8208dff6fa72ebf905513ca5f16c106e738f78f697e97efd733e3a6cd739e5d26d986b2ff55be3faa4b7cfcfcdc187e1172bcc38182b90c90e236d759322fa78b6d6dd1e4c984b5a37a7ffcf843e86aa2e3b6a1cc9baa0ff31ea3a754fcf381fc1e18c25bfb5b4dbe4fdbaffc9b6d6ea8d3966fff61e248fe380f1fe65b055e87bb4cb718006062be901be2a7b94e9c6aaa9492f56419701d2d566bbd0978424ea0d10878b6cdb58200580ae3, 0x0, 0x17305122422caadd0c5e9fbc307c1ee6bf381dc2d600d55139699724aaa3958d609e8ec7bb291daf905ba6b05716f687a214c8bf4ecb83c423a7dc012e97a35b26885e4dbb7f8763eb154b6a661d999d02db3b191741e71c1005ee445568475a0a6010f7ae0dd294cc1457586929d43af85bb2015a14c8600385, 0x2084aef59af3feb8ae5be125a44d346d01525b1c7470d29d04fea9ea77cec4c66d4c32e3c74c4eb87894a723b51dc81baae20a1485e8c260ab4cbd3e203168ed6f3614a960438e8c0747e7c44ff79d0c8ef5a0386a19ff8acc5a9536992a5e6110bda342cc8d0c7efbb3fcc1ba72cb53b8c05c680c1628985729b06be3000d9359160143e0c13b26b94c085945dc2842fe547db8e8b20841537cfb379c64464e0818f88818e6d469a7abc777cc7f35e0f520936151fd3f1b0fb08ba5d3440b1da7fffba9f1888ac61fa22854a41514ca1cb9f2662d5b35b6c9594295200565, 0x0, 0x22d41a4be2a256bd2a4f3b754a35d6ef35adfcd1a4b5e9643e16ecbafbbd19092db5000238b334c8ad67a76615dca02d282df1dd9d33bb7ca0a36b19ef4a4abc4be197528cb767f73eac29194ae56e9f2d483e28c00df2226d68a5f5bcbae2521228bfad5e25df17f3da2784c4ad2ac62a0c32229638b5232d7711537827dbd4c679417f81789832ee3667e058ca463d1f7fbeaadbc1bd27a1b93ee1acb08e97a743e1bf283e1caff9f33088256a7c5ca677c22e1a1857534a0c6a146a0e003e5, 0xb16605e0f3683b0d64c5f81ba0b3552eeb0497d101a1b77d5094e190f4fe331aad3de44774d0315f548a1752e3c4da77bf6411b5c367e8c7bc71c6636c0455d8bb90ab3adfccafc635473fa800306, 0x4acde7ada87db53b49738f94d35191191397e0615b0faf8ce5e255970aa3a709ca558d3342950fef3dd302ede6264cef1dca0ef33c1f0566a5a971dca04cf9ed8e9aefa34a3873af92d89bc80245, 0x1e1d13426613aec18da9aa96bc8fa887d47b8f7b4314c59d8c2aec7c0fda3c05552385c1f55f9484241f371a6d87fe90e7278d699051c31189e272fdef50ec20600e780bfe2c96a3ed79a201e94b72e233deda9d2367c7bccd5871664a903d9c03f3f494bfddc5d0359d907207f33a0d00d845acb88156a63a83d87d6f2a5964fbe72c5dc7dfb47305c69ea25201defa132a707ac9ac860077045ac5cd5248ccb89c42d73175eaa5863fff9514251227a723bb7f1022d98a78108e715f4248c7b3a007f35e0314f72807a3, 0x0, 0x82e4a3f61cabd00ad64409d7e5e10244d3d141af95aca069a185599e00f3a8287affffffffffffffffffffb3e08e12fca919726d299eeb8acbe19181087013d871ad9a1a86c2c9fb8952b9b53867091aeed01388c21ea2dbd47db3b796771550b800246, 0xd4893103012bf0f2e3772edab73258b1ab484d2a19dafe21fdf5a24ff037f246472e67633872b416baf665b8160dfe58a460713cd0e88915ce5d282e427d37bfe5c816c71bbe9d18d85ebf05a8db17bda00763a09b7ed8a7e08de77d03c8102d246b72a8978dd7f658d8cc80e00b274b836ad998a5b140977ff3fb28ed71859f2395a3258e6e74fa1095bebeb85cc7a67c2c81a003a5, 0xb846ebe578fa06cf1e7781a756db909d45175ec57a198c89aefb0f15ec28556decfc63966afa7545961abc80437632075cf29e73b10d53992864d41d15dc2518a3e5438814961be81e34baf8a1a3c81e86efca1abd1ad66b51ddeb80211210ade636c0317b7173cd820286, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3cc30bec82370bc0340f9fd5ddf15d659fd9e4a65d51e3f65aec51dd96542dd2b73dc16579444a2b61ffb0b40c28f17fc45913051a2d2c17cc10101a8, 0x1e19e3b7e329d68bb9dd6825c7b37cdd8ed099bbc6fbd35dc900a80d856e4087d5a015a5ae838fad8908a4ae6cf3e284d7cd1c2ceb3f3c613ea1677ef041368084a8d55a91cbc8905a1b7bf07a196d08c78c0bde99a2f0d27bac4e3686307bba8c15b20a4b16296b9deb272a2e5daa9dfd20af4d9423e9a017902cf3629c9e3bb162714c15fd7ba493f9cbde5b246e27a3608c200465, 0x0, 0x0, 0x0, 0x77a1fbc4180c47ae4ffef1e0f0b325cb1211c6514ade0a91de720c882494ca14b6650ff08c4ca48882282f08b526f00001a8, 0x13a16ef21f612622a3fdfd0b37f04455b2d49e7aefc2904081e0efe19d31a04828a1d0c4281c1593c06bfb740b4fa5a8885c0ba201bd45be4fcf21d8746e19979e75924785c777e0b3a441111eaa7ebd6c8f9f39dbe9b1df832e8490e4c8b245946bbb20b9d602247cd806b077d3fcc67b7c7f07ee96b3c45ca8d61cdcf36c659bc656e5f3d88e2a0003e5, 0x6a034d6f1c6e4e698412de8357c5fdea3fe90c0277310646f72d50fe9e262b80d6e0d45c319c27ac6aea1ac2557f36e65565cd0f7db27b8e941d4d7d7e7374523d0a6a6d7059b9462828fa03f7c2a9edd316a571bc2726c351d649ba3697c2a0b51430aab54419dd44dcc4757f4793664ebb2f2682a0e5257adc98386c856c495572a92912246cd0bbeb07889a036dc2075299072910feca442ab7fafc9e341c63ad9ee0337e3b063e6f01b9493e45263f96d20b59daea639cf2cc8a3ef8615dec8d6abb1cbd1a2a907865b5be33abd528479efa5897695772c5b270e3f07deb93ac60b2f9e35e52633bb77b81aee3012840181d090caa2280b6c2956f830a08890ab88f8809e3, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1492a4b109e76e431441a2a3bba7166a43ec60e57a67e6510f9fc7fd0bcad36824bbf3bae062e5cdaf1c4ec3da1d3f72d197dd8e36448d1e757aeb2e5fb69675f55c7445e5bf5045cba2517d0629c1427757b33726de863b835b5937c327117e58bcab3664cbe89bb98922b447330ea35aaf21863e3465ec21ed0731792aaed32318c8dbbca3c80d405007000364, 0x1a7fd57aeb412ffda0d9902068cc6865ee578db4014102a5d23f50bf045cc13107bcef726ac3e0d91b159daf6ae1af4b53ce2d815082ed2c8a8dc4f6ef5976ae93a4ab7e47a1e3167c036cebb32d255ee37208389d36602dcabda9a55ff3412353500b35fbbda478cc3181c8c19de128d4003c6, 0x7a5213f4aa4e186315edfdc601e1c770daa3638fe2debbeddf08bf429ee41be66da236708ef2bab155920f9ac9ec235c002b9b59799cdbf023c77ba3238ee630dc0f47ac51434e95ef4adbdf780362, 0x1cfe58f9764bb8875e66b36f6cf9cc1495ff5664f01be91e5cdcf9337593e1fadc8ff026a20c9655d597523262fe57185bc4e8a507d847eb36388e94f9825e6ff2831be8cd8f827ffe3c3b6ec63665ef431bffe37c2dc21ec55072a0ceda5ada522f2b78738c77daaa4a1e4dfe7b15603445f28d53587ab8ebbb23da5204b1d149f9635172fc4b01730229da9afc97a91fbddae9075d94aad1122bf1a993a3c6fcffc5646b14c591a8eaa80a0a742e3fe86c692fe8f5a431c4d39e471f797c888dd768de42038c63dc3ef36f86d8a281c38c30e02ccd69e1d6be03ee7faaaf0ff3015ab4238009a3, 0x4e3c2eec3c3739b6fd81823f23399b1bd3c5ab019aaf70c3ec5c70d75f5904ef25dfe7a2b8c0804a3aaa149853f51ec7066a059aeaa2e5e00673b5def62c23cbe829339a6f0c93c61ea09564e2bead5ef2ddf7764b05e40cf7ec0403937b5acbcedff7ae58693cf5d096c84c898ab4099293102e143f81ecc634e25ac310bbed8d800a360bc79257cb429ecf72dc4db6401e85c7a6f4642bc49bd3b8fa7a5ec4836bca8c5251612b3c4c4ec4b46d7705f5124ed7dd66409c5b8a9d63853d9d059b92da3668a11059286f7521d0089a883e8dcc88c9ca827abed28e413bb1ef47f2a736007184d00c04a4c5737b7d076872d9fe6ccc31d691b6ae5cae0334766e457a825672a5508a1496d10e7d06ba071e86ed25bdaac00b2e09c7a75c00100a24, 0x0, 0x0, 0x50c7069a7b6604ec7e49d1142851c5f2418474140b185e051b535e1763b71b6f5e8791fd732edbe9d13d94de14333c76029fab1a8caad55a447b5eb545b3b6a9470325a4ff890eae052cb330cf51f9a6f4eacfbb3f8be942bbf9e2585f326abc3507d0c25f1a80aa46e9886957474ea70d42de5cb2d7ca7ce43faf40dcd8acef7fc2a427bdc20f60db52cdb743514fbbcfdc6d50fece48a7c06d219a14cc772425da799c5c4b48e7ba432b71c78bc3640129a1f60361f56ea43ae7f5d6e870007a4, 0x3238f00910a52e3b8d7a4673cc8d7a75142dd3a9b93b180a98e76c3715209a23caec33ced7258bda13df5f55672d2d5edc6596413f5e00be3ba8214af9cff9a0e39c2593ccf336bea1a93417395cb6281c8eb2493ac6e51b91c7bea7980bb5bc0495933e00bc898035b5b2168bf9914d80019e6f9da3e99338318f59b7de1c047679366e0cce28a12e98e77f2134b28a98205522ba4122e31ae0489a2e25e07b97cd25799ae6d492c6854142578fc6d720ef51507fce90dde680f6b300ab93afefa85e8b5e34458ff9d822ea16fa3bac5c34605be1eac637c93fccddb690597823e1c2554711f2b672a2d0fc257d16d81efac9fa90c2bab4f58af287eb6c702e39abecf19f8dd71a9ec9758c37eac1d631e7c6becc073dd0ff9704acaaa2ab2dd74c39b5dda18cd6eec024dbce2b40fb8c17b5c248345e433791e14c633b0712879afb047c17c98d5b65f959f8a5c7f91b2a50dc92764424b53233f051a1e2ade57071bc67d0f20d3154027890e81ba47792855ccb0080a9a4be39c6fdd79ac3fe87f5da03c18b45a509fd59d9019a62e99826e70c669822402661c5806de3738edc73e04210956c453efe8d8d57617b52f102fecccf4c302291d6fa91b9e6edb2df39de7f181977f9a3d5e4a7e5ee3c8bb89e70c7900c673e1ed118d487c736bc2e96460b181c00f82, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x111aa91939b7955634dc03f42b039c60ab5d786a7ab8939d352368c664f978e15dbf874238f5257930acefa298c219250a937b84b07a1bb29f6671e7387fac85e82c0b9419a96aebfe5fdaa1e82dc6e9b50e32bc23f8ea289bea1136c042991a8c4981ca6544ab40377b7d3430d0d3f1122afe516276c278f3300a4a416b219d12f3619a240c78e964fd245e7928342a8c245847f3ebdf97fbc46a8b1ec684075412ab9984cb66fa60f8229931aabf607549e52218c72e22aafb8f8564ae82fb403f25125613ecbcf83f8fb1475cec627c3ba117b169fcea66884a39d125b37a0c641ee00e79da4c84cda58b61b7a546277417a445e5b58a4da11f93bcf2e646996c724d7aab691f88f9cd2ee91cdb180c15b001c000964, 0x2ebf2260e5b66f886cdac26ccbc76fa2793dd06d151351c71f1a0f66ed08bbb156fb14bf992c73dc74cce269bdea183984c98f44b9fdbdfc78096990b08d397a4e3a7d1312961f67fe0a062930b07a209956fa7565e56c7fbbcfc014fd5782ed19d672d0beddaa3c1f8cf18e36591601f58f199d33ef56f356021fcaad286b3b08845e5c21c4d7a7aedd3f0b620f3d664967323b1bb687af6a82ff4a5e6345f58b6a23a431781dc9840c14693fd1b13a6e2cf56e29d0007a4, 0x26f4d88661731b50d3f90549b2b7490d397ff53835d90edeecf513456c3a2c7d39562998651d1d5c1bc780a239e01d3c1318faac6e349dd8bb0360c5477f05cf24e456bffb675031094aa60f9d9a47b3683a5c313090e8a2fb967e7937a83ac27b0efbb88fa8f62f72fbb670b7e847844693cfb8914ddec73e34c3954466a27a94915602e3366532b753271ca0c5c0e55cc93fd24e6c56d4fbc0df4e6eb6c944565a91404badb5c6db2ad365ffefcd316b39a6f0f73deb5a93450e719a76f151473df25000644, 0x14d9372cdcc645e59d635ebbf9a1420acf8205f8fbf14848ffb65b0e3e8c459c42784e92b26595b36ba61340107570430387738c478bfc8b7a2a5a4cea7caeb3ee952effda042acebcec273a90ab1f3c41aa23e36cfbb3fdee44768d78fa3abaab4a355feed662c70e1283740c1a2d1a8d31c7a546cb9a91a9387adeebaa1be99f8b6b415c6bcabb723ba07182091e762efb92b14710006e4, 0x9caef9189b948ae3de025ff7079fcdf0b59156a362354fb6fb574ce76dc02233df220382863c8456308ddfae08c715e4f97c36abb12c7d2aec456916d9c86b1f8d4ff2d2e37fcfffd7991e669c227cab9095f3ec7cd925ce7ba9ff6362c6651ef67dc1d636e979374b5e92da03aad0ed91ee7f3611bd3a035030df5716a463b54f0ee98f410a916b647e1115854efe08a23488765ded9770a330542841e013990f12599738cb03410cec8b9c11f73c4a09bac96ceed3f04b9479ed144ee5392f521899d0f970adaa9ea43ee89c3c4e0b45adb9ba34d9081fb067eff2b6691be8ab5b1f1af8a7847fcb2ca5b7e57e572604d57bb69912cbc6afa7d0b1d55d238d0f2b577bef35bbe58fe7dcb4df8d25eaaf80e5146476fd369daeec035b020edcbf0db3dd2133463f18e8d32b9fef810f40948be244c84a51020a4d522646125aa69cb4c73838ecd51c8ad62eb2dff1652741ccd089bca1ed4e1eff7612e92c96c09a20b24fae13dcafa8c4b0618e34e6bec178a989ecdd34ae25b91bf390ac17db297c5488358817149484ce1ac6bc12f9a2c2bdff6d1f9e70ad58b887aeeb0dc3b9c8f49b85a9d4ff6ba0f0353b377381c7beb26fb4ed1f0abd34800d63, 0x2f6f26b1704a9baa6e6824f7c9708dabd4b002a85a020fe2541b25b225519632d8ab9350869e4a2f4f559fed0a91e3abc387afe78bb4cefdf01996bc1218ded24b61660d1418df2aea8f918112fc0040ee129ffa6ce95043bac585496d565828be6fad99d976221eb18a567367f09cb776182e0aa2cf4adef5ab7fcec12041900c8efca67e17fdfd45f7f3d397372073989f7cf76faf67ea9fe7f9dff07cf253228200f53ed4c0e40523d3761f7399c85e43487c52cf3927ba51b82ae1a05d386cef4f4e9eb7aac31050da556150bf06d69296d3a3d242e8d3289bcd9d7881681ac9a4613d2a8021357983110a2a91b9661ccca210db0747bf4b9332e78e36a5f855259e972e7d1216cdd7d72e31f99e3d5a80cb3bcb77ed9d1664478cfbf8a3c1e71240da7f0902b7f6d7201f31dc454ec816e7766f6bf902677a70cd9bfd40b62a6062dc2bb1ced9b99fc8e33a753116e09630a86b51798ecf96280122f0b8fb41a892ec0d62, 0x5572c9d52bd076c2eb9aa6d0fa1f939bd84524c358540c70c2a274752b37f0de9cd8ce615e73fbc7ae8d0f21b3786a2947844ddf29b84ce2ec06f874c52a43a600835f37f233a55175816fa249ad3c2b108aa47d41802326f4e8c057b0ef5cbca3c84e29dde5cb4fda403e745271ab622eb8130ce004dc813298a79c137a6a22f82b24bbdddc6e29de27afd7621e181f8d154cd610124cf6aa48e26dc81b2d8e405a75c27320beca1ec2b49bdbd2904c016e6729c0b3ae39cbafc095198713ec76cadec83f8e667068d8f796a5192b75e9de5329e087c318aad12139c577e0263c93f68c8fce711bd1d17c238418860a2996c8e9f649a8e46be06ad927203f857620a53dd3911cf04f4553de882434c5b5f3b54a8e2765284f9df0e3a08041e01270e2b6108acfbe507e7cb29b10944, 0xafd812ab00e296c170b7e504c942d772d3dba38d0c31dc2b87f8baa71eec3d9e452d33b37ba12d027fe6c740070005740aa0f45b5bc004e9cd389691f99bf88ed9695f9e08e0420cee0ddb03012f154d3e3a5b0a24f9a7fda85ccd2c876a99cf7e509330848693e87e3a55c99adf10b9c38303c7332a93258d1f9cd06bb86bf35c9c32f98ba8c0004a6, 0xbf05f2a7fa6ffcc84445c5559b1fd047e78e753d32c6f54348eeb050b4f2ecabf44b20fa3079fa1fb2abe25808337eacc2dcbb5a7f522ccffb657c9f1903c90a4c1a1a30c920b72bc2924623796217636968f983eceae462c3c7e855485558b39433b42713c0d22232ab57164ba6aa1c9b13cd40cd9d794a7423c12b067366b21f2283a0208720273757151f47a0a0b962fd0ab6a233f3644463e3e536e68f5f8c7995d8441b0a584b940217182c63bd6af41f64fc3bc72773bef06769c4c28e2a9e7c082c403ffa4016953f08f2ddf9ad0da9c8ed27db8a0c090e8de4784c093d61bef5ec4920e9000844, 0x3836939bf1bd958714eb6eebc02b21a5350ab2b7661e559c489efe366f192eb15a54b4cf2467a02980b16ea3913e17de115add5923e68fcca2dca6c9668b3ec955b26376a2b1a622e9d3f022ad60a8f2d6832f819a39bf62834fc1b834150c4344c4aebb548e2e153593ee8d364ff0f40d54abdd1595968787c7bf0664f4398f4956ffd77b97237793b314b0d45fd704b43a8086a4e98989c709c4bfa836133386411a102b9655841f1de0e02cc4b82d1155ed6db2e28869332cbae74afac0444f645d7808385c3fde6a7ec8fe74ab90425dc54800903, 0x0, 0x0, 0x2a2e36e5c0d408bde5b4a0fdd23af0298f11b89f4e2f7feea2a90b3c7e43800cb63c620d9fb608548ccf04a979a2dc73113be477a26d7b94489a3e278859629b66a8b3419c05c7819c49d62c22addd7ab103127503ea861a408c1ad831345382d802a6c5a267c6dd3548db84dc4c65e0138bfa1c82eeadb8dcef69cb0732440ec123f621a3e05b0c2402a0b87e5b97254fca1c65f4796a8c8bf5e6c733e57152c17c304318b0384df0dd5ba323479a54a0758bec61724f548842d6d10b841d7239e52f483930c9e62f1626dc4ad7b84cf36e47072e9fececc37f93971a099f16170779cf20439b5a0b83b735000864, 0x0, 0x0, 0x0, 0x1728a955c987feff40931d41c5f70432f87311724f599686d178ddb3dbad6f64e4b2e38b20f722844f8752384d1e69cad5beb3263d2b7c01744b42e3d917cdcad5f4ba6557a73a5ad02715dea87988fcc9f0699ca62ce56217b56eec296645aba9494645a78b0588d79bc59257068d803e4d6fb4fb749d6e6711488dd517abbbb133c17f78a56c6d29913b5c4542a64598ad636818e2ef62039d866007dab7ba9f79b3d2c4d079a3f5683b17cf1b6d0a1a55e8771903f59fd47351766216dbb0a1d35a0449ae57465d46069cfcb3b87bdc105e4, 0x1256e6e44435baec8b0e35885f4fa0389893f57ec2fde96e3d0eab948d08ebfc5191b14aab2f9684d3f35f4a2fdb7cf8d815a67b7c08fbca787b93424173a2a732963c112b340f096c4083b46b24263f7d0689d7c2a3414af3193a7e7f9cbb9439d85f6e40a1068ee243a02be0a612f1d78e78f32e503fb2d4867973dd500541d5fb9b763f67902682b9025171239813b15ca48238300bf51d597b5aed49ec6046454839e1c0b3a24233cefadbbe7c0982592665bc68d2aaa0004c5, 0xa7e9146de088c170af80518f1bb4d03d8ce110ec882519e9590ddb0726cecbdd916946c2edde32cd8ddf71d6e09bf2c1a658e758731f212f0d5d8a6e320239591dbcdfc374ee668a9c16dc3717138a62c7d909ac8540276f6083e7f8eb24feb72c780ae9ca742821476c22a1c144b9cb1d79bee2145d8c3d7e4a3294f909f121d954f7c4ab673012c696b2fdde6ffd72d2b46b2b39a6ff5625cdeaf5b2d66fafc3e7a17f50c780c19f043fb4b065f82e9d2aad328a676e58dbbe9cd56fac1a6475b45ef478e43c34a5d974b9f8ee2328274b4fe41f47c50fedbfc9ea5df542585489789c473fe60069c7c9fc766dec94dc3dc32e5ae323742f6db170a376e03a446ba31509fb9e7adf19161cbb0bebf08a7102968183ab2111e436884ebc1e07a23f6115f0a3b81785c5d123e89d9c25e9f03d8e98c75a58412fdc1f6be28c4a66bc6978f305a6691ceee556b09285421153739b831e0bc2ab18e521dc3bc6fd5dd895507d4731167c7486d5a17fae796584286c0d7f17cfdc23ed15a6963bf30ce6bb75d75a40703a389f0fb63f5efc4098fcfd340e5946fcfcac15ca7a7365a6af370514214219c2af80eb862c8e75867043ad01ba0a1c7f6c9fb08c34800de3, 0x0, 0x0, 0x16ca9648aedcd2e81bd15fb3345bfbe164dff6ab386dfe30249bc19e97b6bd497bcaef8cd0a24ed0e48ff57a0bee35abc185189cdce8e1d069331736097d898adb6f6af48c2f0e4e761a686659357312fb3a369f525c21500820326, 0x20e5a4b36f03fae6c32757d75ec6cdf5221f7e51a4657cb1b402518ec4bf31877c5ae976ff5dc653379d9ebe5da110f84e241d380f359768ec67e626063b869ae0b503604f0b1e31d8dc20e0dd3197de6faa68068738ab8ece26c82a46285c837faf9612a763e6001991ccd052bb72e2180c483f987e34b1fdf911fa46d0acd8deffa4175031e000545, 0x43113c9888f7a7d576d1196db3d0b6845b93747b67f8ea667caf91a5e7ce5a5afc7475990cbec8b7d77a736366f5041d1b276d648b5d5fa438e8c158b393af0844b72e3ab7c98752f31980c7936e4d2f534ce8fc0f7d4a8ac05bb6783b254384ff0a64ea0e8002a6, 0x14d4e4e952e2501e313d4335ee33c335e86b1f3d7e1b4ea3936060665d708c61e7d6266c8906407edc86988a34a67311dd63bd19e4d170f10066ad0ff2851b29a86f1a733ec28e739eae0e956c577df13e5209b3cdbc591737d08b42e434b2da61f6a8e0c4aa7240952bd735aa47a12da8a95db01778387d775440947fd669fef349331693abf76a195519a058a3dfa271b08324b7eee3c1da0ae884927c2ac0d67dec92e86414b9066e38034e49c6f467d586af7ae8928650d60b2b1e6ff2b2f14c3c05370e5201c982989f384a448ded583a3a76559ed83e3b94936ff4b634f0d86d4ca2dda9b4c6e7b7612f663f302bba5827c69941d4ef69711f5d7d049d19007a4, 0x0, 0x1189bb32eb7993415dc5b62459f12cfe2a9815c50d53c15feca83d7b69d4d15f5050528fc99e9ee00c9cde00ef50683b1b20b60311b50c54400246, 0x2d74349d105c07f945a6170d46adcd6e996cbaa23764edb1ea20a1ca235d75d325f15a4206d94fb70faf5f30f647281f2c0b3b5d34a9ea38ee951a1cd1ec8447be386f9fb99e03312dae8b94e910d551b240613a9f1955c0a28ce3293e4470b023bc9eabae7d75032769069971554973e14c5c786f723334a5d20536c4f824e6e9d45ca2bd70a6682464603d9990ec2b6000385, 0x0, 0x60963f9758dd9a11c3d85415b91b4438af2e4b7e2ca42ddd5efb8530d9a54969532071bff2280446c3319d8d6e67cdf695e663b7a56cefdb1dc9b46e93e4a50a5b565336e009ef3530676f53d9f48754bc99bdf60b5850bb15d13ccf7f2804b30e06fc2da5d4ff7c5b76783906827fd99bfa09f5d99a99ccdd14c771ec49553e3a0400161135e13e13347f75aefdbfa6d6ccd76f3395615d3e55ac4da8b6e5c7e4b50066ff1d97f09bbbac01677a54c81e21d4eb7ad8b9c74fae374bc2959a3331442410543ea2922c71b017bdeadc7907599476e417c5d0ba8fe9c46c9a5adccd97152aae09df585add30e9622ef19f95ef58467e3727ed00e79d1ea4d81915334e3198edc100704, 0xd699347bd7808da42e051b4248bb6c3070f3527d6457af5f2779f09e3925f88a4c7c6a943f2f454e78c9d9827263806912ab9f496bfff9b9a8aadddf603e6676e8d20e4594b22fbaccee1868587d119c78c0464f599202a762be6269581873ba56240581, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3d843a0a80186197800862cf49faef803e2958213dc34ad506a90fa8863b80e21ea909255486ceb98e01c270125258d06e3366a64a91f851c8f6f6197350974f85fdd3dec446666fc06b17c7690b016eefc3175a7c50e775f7d708a12e485da5c52ad0fb446d9863f6c0e9c0025f10f13830732ddb5cff109bc12238bf080ed4432c97498e7bd716df3d546ce4179fa293e0457a730f627347f071413e3f5310c6388af81aaec472e601907d31b5d71f109fa276a46cc3179abc88f41f749324f4a95eb9fb14601d31ec9bb8b2cb3983d5e97c2d67f468104baf53dd16e5d09a782254535b1ede9a6e2598c429f7efacc8f1f7d65ce6559b84d08f97d54b13d63f6e0c02777dbdb61eb8812974b67d16adefc296173dd761cfa8e8f100804, 0x0, 0xed945f3eb829cd54e5b2575cef36d2cfce32c38f7c23d2c29154645988bbfd382ac156d5aa078f47dabe5c868ea1a806974113bb0f6b76b4372786431f909014188457d5bf27d61ba2dd7921ebe31ff67accedcbc4912316ad68210ca9429a3895f43446b92bb1155fbc066261ae235b68944f2004cf0cac04ce46745adc10979ff9e64ab115254055b7ac8c2da04fce90d7fd75832c33257efee92dfc397112602e3286db114d9f40bcb3a24911faf3d3bbf835ca62f53473cc0f2e98e5b9064518ca3adb30bb553c039e9aa8eb98ee85875d3c73cf4a7b32340e9c5c2b344cdbd6be6b4841f295886301ae67b890d2badda1ea7bbff231aeee259d639762c5e185876abf3efa453acfa2a6f092ff664f33d4e9f6ae25f5818ab74a828ec57d571f7787185f1644191ecb2d2fab446f16ac079c11c1b3c17ff0cf1e7ad6e565c8ab61e701ef697ff7aa650dda0edc05d3ebd86cbd36f14c1250533d20bb6c055450bcc55de56c1db2fe24a071f7ff392853de1046f65672f46eaa07fa1af9f60574b57f1ecee2a9a5e26bd500eab4cb1c34d0224fc8345bf08593c2147e076c318344a18f22859f237fab49e000f83, 0x0, 0x0, 0x0, 0x0, 0x0, 0x11c763708a706c6c89f1b0cb0ead50cf78c6e73df3e38a5a348382e64eeb3703c6a8526d9f033129b5ec426e98cc1214441c7007acde4b59b48b9217d6b099d09b2960a832d5b4c1f70e3eb79efc2ae756e0728421e0a90d3f216da05099389849a4495b5d3c18079109561c9d482c5e0d4d8ea25f2ea6fed3625bcf4397dc19803f91e9dde7458c093688e28118328f49634be47c117f5a4e83a69aa369d3af71e997c4170d5b6f96443d0e81aa57de26d119845be49083f89bf7aa2723059aacf84730db7d4d1b291e966f0710c162683d28681b18934220950ab04a83261f800983, 0x0, 0x1409b13f864baf7dd5de1f932dfc991bc284161cce4e59372015e4131087fb6cff93caa2195c4bf2bb7bf2eee789eec807c2ebd1a5900620c2b73491ebb7207e3f32b7b82c660b386b4e0ef20c3b152d957f7a70e7eadc5d4b6f7f22f873c493882fa3ec7ce102517c5605e643f9f8feeb41dbea6eae0d01cb06e07d35e07c865ad6974411d051403ef8c481f201cb056bc0d320a43d0f002cd55d844e1badb736f7ac4319906d934271416908342bad63e0449ca1e2e82c5330255dcb54da8b7af7787dd470eee8b5452f1029e689666c7da80a470341996059d50504212aebd78bc15cc465b3ca30a129dd7a17b4230f004dd4b329482bd5de7d82b3af0edfdfc0543289ed176e139c69359de265cb711157f1c5bdfc354e9fa74fd43c9f9e3c180f19137d343aaa9a3a0fe0d8ea4d06bdd4676a7e1ef771dae9836f0dbdfd1a6b1dea4d1485397c79dccc635fd71f8a305b1079d8eacf7d925b5022003a0ce03ff4c20717186ec87b76e744872860150e9d1d9a1500926d85bc23880dc3, 0x1530fa70ec8381dc392329cbde9f0e42db906ad0be3a52bf75d48ada6743e998285a5a5bcd3b766d085c1d6dd8242ba3e35517751f659e15af07a413179c68c34b2fa5c70e8eac84688c10a1b949a64710c9592ad4c83b603a1c3cf7bc9de11d4fa7997f2811ddbaeaf925c4f8f373dbbf4b97019973092e08b3e70e5a35e9af1807381482085f38ce3935870c3ac91263b3bab798ff63b3e98e3affb647ac4db8e6b01b91c65d01f7ce230562360ba7a7fd4210d390f90f7f3426652f20a3e9dd4c5a1c6788906ffd8a77f6efcc82440482e78041877d25cbd7474100fb0dbbed639b14fb80a284ccb024dfc3682f63c4208090a011333acba8d60742667c1e71e5ae681464f66ba80419c548864363ffcfc4792426deda9d1e3f1e4c4478e56a377e4c4d39c55b7425b36f8118443e9b830d2bbc9afd8769a5f4dae78e89d7dd20fa78e5aa7ab15ec9c12a6069735ff5037f4b6480d619fe3bb56ede77a8d595facd63f4dc10a6d06e47d212801a9add1542f83c59dfd5bfc2ae87c0e96d3fcd12720bff6ae5bcf5640bd6c730c42ecce6508d36b737d3a3a957462f0e481bf4f2798a4bc80498fa4a76a2dfaca022e035890dfb10c47236de6a70daafbfcf8c579065fd1fc6ca8dd568b713a3ef4314ac889a791e7e81c206181c01302, 0x5c8fd8c3d175137b5687c020cad7e9b95ec0d50b68fcf2b973a5f5579d9ed6a3c3b0af62b0f56f9258792e36e8d5ae484c63d51a32078bc0e4b6ee7d3dc7ffd1185137c4d30702894f720f15f93f340c232583afc46d663a8d7751f06a411ff2a93b82dc6245b4da62b39280a0d8efea906fc0c406855b18ba774d9d1dd9134dfabd682e67abfe4fe19a49b9b828051286ad2281bbbce83d7d6c46ff73cf9c6149d4e8370bc00e5cfaeb5f4ff0b579e19453a2389f5a1ad76b7775dd0544b71200ab3ec38e34b61541dc16e795675da0747abe367d732459a145814bb9f44137160a3c1d41cd68208721d70001f874f5abc3e0faf8474fb99adbf5ddcc373a940d03c3b302b2ce992853f52464f181ea24a241fee786c48e46a3ba9a0613cdc4f3f5b4343d728be90dbf824f5000844, 0x7fb052645084f9131ecc841a6d59208b3d6e106c9db1164c813f72bde9cfc02833370ea9d484436166ae8138b407827c63333b96026b5dbd4ae1387b2ec0b89c205cc3898e65abdc120d918a0480808d2248f7b8311a973ea74e2420ad06d8d23a76b1307ab1229256c484fd3d224760af801cae6eb2e1e02a732f8a27e871c68b9eef678879fb85f069b1426b6e41f364ef34ab8564cf2c07ffc5ba4d289c648275c2e3e2124462b827cfe580883e05f1f0b4e989abb4def96822a6baa6b70224447cd92c28201446ab45b3d9f69f84c01f413a31431100804, 0x0, 0x1895ff4d3f3b624556d44a9645a6bcca29e1a14b87cf98ad781a4c42fc9539a4ed9411d39f272e743d36b4cee41dad2e8e5a1b062f5751b31cd83e601821370fb1745732860a8652250283411c25b58ad4d3c0a387e1966533a464da9c723470a8fd202a102697994f86097416e32e0eff1721a862ed37c338ab486f1b7b3a53b26e12c54dedd9bb97a5d54041848495fcb2e0be3610399fd853cf27dd5a87207ffd8f377fab4c37f9893cb871fd65f38c8e2a37aa200505, 0x0, 0x45612e832cc8fda05033cd3275d634aa7041c4d991e83c0f7f9257c0e973df614cc74a70cf2679c8fd8cba0b27b6f311344729e37b2a9d161977ba0fd24e3f839d0d3602a18bd115fc53d56292225ca676b8a0a048e2af4d1ab67e9bbd4cc8b6dd1c94c12ea494d9ba74f9bc1c9ed77b7d47b343940c3710d9ad92294deda32c2fe90c961b5e1ccc1270899457802e22337ec65a2c68db873b9ce3280d0221faaa50e76c369c619b07a4bc0265b714f9b9a320a5cac9e6bc932200565, 0x0, 0x1eaa3e332cbfb978f522eb97b9b875cdcbd72395a9ad27a7376d89a852b9a815449d0eaf1c9a9a899d4396af0a2cc6ee598eebce850ae6e1ed7b9be0a7c8608e87d83d44e28c00bde4ed3ac631cba8f5974e9f0d65383f113b1d9c7cd4d8bf08bb4de8b78a5c2de143a4ba15ef4a0e4c186a229c412c35df34455c650ef166eb1653bf4a1cda2f0e1ac7eb6d0661e51d128e61a8be11bf9e0b726bcff7e3a9e9093a4d4f1d7e4f7c6a469d3cef1028c2aa402caeef560f0603a8fa81941258175a7cdeb33b15e37acba6af10a89259f9e7e737478f08ac129ecf8677ae84a4f81d9727ef6f94d9e2d9044a6db71a1abea3d7f1ecfd500dd168277f0b00a878fe11ec499768cc25d76a280e7e2baa739944759dacd1dc311606965545343287871bb7150b7053443b446dc69d00e0008a4, 0x0, 0x13f249a0e0bef593bb70c6f6084ed4063411a80a0ddea65432ed8e215b6ba34ba14da61b55b86a30e970ca6d73dd3cf5b5938d33e2a1da21ba222d1cbc1ef410a0855b7942a17e5193e951874d68232ab85baf2a7e49377db7a5bbbf59e630b1290df8319a3002079e5b228c747e06a654e78fe734a418191fad723a441352a9a5cdb980060aa5ccd3947f18e93da0ab5575fc7d50803f888fa0231d975aaefb3be121d7c3b6d44f53bf80f0a20c07a435adc12f6869e713813721eb893de8e1e77929dd2f7f78c7e197230bbb5d61558cca0017366f67ab6da54de4421d81a46165fb0f8c956fd74da219baf479ecfdf5f3f8480a43, 0x50d253923b3b781830d2ff45ded4cd294257aac411ee02b81246b6b0b188b26e9e66c575dd5cda9cdd6af043ad44685949f9b307d4b50f298a3f3e9b994592057d0eab40d12c757b180ced85cd65c6d69653e158e9b98b6f09a81ecb96ac07ae1712d6a41b25ae9cf2a142e9be536da2b111638e2a555975c2a9165984beb9a3fe7d3a2f78a8cc1957e095931930abb5ca6b1a0d268209e25b3d40133cb7fadb782ee7f9c7079c224f63e22b64967efe1fd42253ceb279738d131d1f2ae75d6ac06ada7d79a340cd680eebb6be91dbeb7e45069eee58c4650700c5e1830ac6c3878bb4958f4748c2cc9fea1f062060f2e3d9cf5f99938aac1ccedad6a1ce429b17e1680e5602f25fc152b20faec532f7b09efd05818d67c7ac0432c93ec723b83fbe4a81e22f410cc1b98d00c018d7c30e82f9c2d5aaecf1229af976285a6ce8698625bb43d7dcc0ebd20e325d790c5f25d1cb2fc9d14a5fd951dd50e1cbabe0c05751515b6455e663e7872a36b401bf0a1e061dcf6812c4f26acaac12634cf29678c9bb0d96d949bf18b495d0bfb373321efa2dc70ff212fd933e250877eb8f700558de57f732c260db721a1a39aec92f310106bfe494b4c6dd904447ca2838925f4036afd82f83b27fd8ada8ab3468d0dd8bd1d9976b34e0610b024f6c3e24975db237174dab298f906645938c766626bb17ef3dc7aa96761addf2d09d38ad2b990aa7b95d868cd966bf3ecc25d58751cb22b6992ddccf276adb0ffb9b5f53e9912f10ca93fe0888f3421d54b7f9eeeb14a47f020e284f343160b51d4bad5bf0d85c5e4b2d538d995aac6a7209c83f51f957cd4561829fd7bbcd4f46d3c333a57348af93768d8ab8fda72b2c6b9c8fae26fcafbb5a3ecb18d64c48b461b17afde93f67c972c1449ecd00cacda9bf7d7941025264fc1bc7957c0df4fa0c72d95f1c2fdbc015f5e38bf0ca0cca8e5f074107c4e44a0200fa15caa761ccc448758bf88d337da83945b8973320dff4de52769596bb13fb4c6f89c9afe0c560d064b4cac587e31be507feee0ddbddf93c9889fef27eff29adc8597bcd8a8defb648caf9e122b4fe0d59ef2e4667579cd39dd26fb620c2ba3b697acc9ed58b5f2e117e9bff3b2518c8ebd6bc81ea38a745ee377e3b3c7e10121850eb4295ce61b89672706ac97d685771bf21a381cc104b93d66591e9a824f8c9d34922436bef4f2dcf5d0b4d7702b11a8d9c2bcbccafb8a82c90e09bc3dc9d6dd4bab845c25e366b94b7b4cbe325774f702acb0d8e30f622da0fdef95da1ce051e38706e7224a32520370ab9f78f724e48fe26d8b3618b33153949f2360e215e961cba731bccf661b9ec7330dd11a4226fa12aad2a6d22691d61, 0x0, 0x1afe9c7122bfe1a2f1fd9b0ae46f2d6747db3f9e845baf7667a937e02fe1c1b647ce7b0854f13b87d78a5eeddc07ff47024d968ae359c2513a6fecc900dd268a273652cbd67f972a06b422843aa5229e3f4ae006d521a2324c8a69331c61555b2af2946b2042a8c09b1087d8d9cd2a1e6b15fd804a2fad9b81c4928d30576d0d286daae79e0fed5ff7f080bf93b78e150ae57d376a518790264366713a8805efd7cd49555eccdc604b470765f17bff9b5e78d222102b70c1fa9b1947ba8b33db28d38fe6e734a064ae36b84453159d8f3e8a08635d49133a7e70f72d64e5b40da7ee15bd9578aa452d2d472e544e4035eea3324332fa864bff2ecee223bf19ef2a25f38a98911164700d86bede2d2c1702f94e70ec956d72f1d45abb94111f08d959c3a26afbe673df21449f997e2c036ee38a5335ac8545bdf6addaa89b7828a4220b104ba78be3c1c3b0b4c0733697e9a629a5181b62ce65353956a983b0cc2360fa3b4d0f23566a857435bb01af753d05cf872afa408a2c0f6a61a360098929b5da3243484cc4215778f06d9411150851fbe395232bc350f4b94506200c538995a30557d295d47a42bb4167f1e8c962a760dc0d5af2e10b63f6d97895992f13d71da74bce802b0458046f4060f4315011bcc4b4b399c208e9857d60207cec528c700a6b78720e63aaf8751809c80afa4c96568ea1355c58431dc3e15d91adbc11913d4f7064f4694763891242, 0x0, 0x185ae02c9adf4a0fe1a9fdc05526dace61cf97dedfe05a22739ecbffab042d03c2e36cb24e4b07f0abf23b1053d62b724bf55096f67ccdf4d393c8818d6913d1202d446422e4e1cb39b12511603cd86a6656ce5e6610ff421e30a1706d19a34dbcb4198e670d7828a4941e0f4243736d73577df7e7c6e94fbdb389c3b49dcd12cfc96be48b76330840f7ad6186fc4bd6448d2b15bbb74c4f8546cc274ef0547c0a94548eb9862f1fee53af9c000e7b4db724294234542eba363a872544e1e61c4954446396feb64da22ef1e39b1fbff16b64f71cf33e1615c5de322658b552715fc58d275a4340816a043005c4b8d9b7521438f4f70f1d7e6e73b4975101068c5203ed074ede1fde865afe3b8788bce21a2f0f6478fc1ff4db06a1a6a740c296813457f2b23795b6cf26f66ab7e59c6f6d99d32095db70ae8f8021f662e782891fa8d669767d904c327d36a8e19b70ea28145a1b7b6426574710135c934873fb18b26799e60db3a91832a3d162cce75df7da7e79cc134297751f93963a06bf2480df2cfc5a01eb77c4dc940a7642a3b817971335f0de63c0c9677ff0f480a0da4f891249c604f4bb9a356dbaf42dea343d3587d157b83d98a9348d2863ba571a56895bda2e888f2bb7b6c78c1a35b138cdb2f185658de22c8fb41f1127cdc90e738a660e3969f0036711cc3f90fc2375a89176a7aec475552ab14c6fcc414bbfc0731590a4b9da3367f6aaaa1e07116b97692a5b0be4dbe23400d6c97c7ff58d4b3138b5233d1301a7c08dc05d3aef15d589f9e041046f759d51cbf59b6a3c62dd79c8dbd2e9908ec9b426754c853813b1301829405c94c98591215212eacd39ade18a553afc12c4d87c82bf7ced7494810209002c40f155c1d43573b531fcc695c8ba9c8596dd782d0f0ee91deeb5938dc0a0590f25db609ce3817d015ef736909c2732de36df477b7c432cbc5369aaa75efa5c55666fc1cbe5e8041c744fb241ff1b1e9cb1ae06008c8c180e2b0ccc9b122f0cf981368eda74b3694b2c7349e581d5d7c5d412edaeb1cb9f0c5513323f0e3352ef2571e265d558f12481e83ce8d46d293cd826f09c09e7e8bd4211584699a8dfd7638c68d1ea503db697c3557c1642, 0xd966274977cc21cfd25b3fe70a6bbada6b76953f46388b8e28ac106bbd8e32cff886f174769756fa26384dfe5dec0cb74367cd554c7da5409b6142db3c4da3c560bb89b634f1bc635d913d6d3dcd9b657db8db97f6190991a10b030d2ed93cc3e64340578163caac4e0fd6516940abed74eb627b48be3cde4689fe8371ea2b52d986e4c979862885bedcad279c0a16d501671d029e08e68a5a991d9bbecfe42d6dc1b1a8445d41c6773c7e8b6bbc4102c4165ce5f3991172d9b38bf50b5f836f4061e6f2b4e2c3a8c0e883fbf4cbf857c2ae5b5835000664, 0x0, 0x68a3d017efb0c7c810cf3e0c892ce99153a363db19726c722197b8c7d495d7e045d8edd697cc245b7de6ddb6e35a3286bd5b3bb9b41118b8ea9e2d5b9582d2c50e5bcde5a301c792ca5cc98cb0db143d5343de098c92a4778ecfe79a7150f2bec8eb49d7de48dfcc7d89a6179d3606e22ebde8ce5f711892e3a178ee825083c4eb29e4f386cea19be68552c21fcd538e0efbb317bb50f824eb61f2cd48420505, 0x2d5e5b24f81baab88f3927e708de54e6c885776a31d173097b623653841b1f31af3d4c07ee90de395fc9da6f6ec73a7ae97075b33b75f580f3f984a1ab09ed9135518559d5e3e1241aedced3f9d39f56789ec3d74205fce6ba16b1be1e0445b66d850f5a96b53c08f4282b4dafd15f77763cbcda6a3fed501c0c21ea3a8e43cfd09f564e3da5ef5f58e52cc91309447751a6fec63ff76674375fad43e797263049b245e00b1eaf8cc629b0e89a0791ac1c56a09f12e55405a494e0c0a03c3b57585a53dfeb0b036382c8b8f47657477fba4fabd230011702c3d21eeae7de5a8c5f2aa25c37f9a497b9e5c99f089b45c90f170dbd2793b6aba8353e94767c41c1c367e3d960812bfa5c96c6d1d37cd9fe0ddc1e5b6f9a2a0c454f57a8a77298504483f9546b6feeee1343d6abdabaa1c85b79be01cbfac07842622affc4059fac2593358f8b42986fd8d3721c603800b03, 0x125202e2482de3587ccc55bc254587560002c40b0b53386748d6fa2ea8415efa30b0808a3909155147b59e7a2ee2d87391a82017448d776e519bbb772f29b0ad1ac268c92a930e0d6a4a5b2f809a8f2e7cba51f9f80334ed3739d2c71e453a96b5e979e417b960bf0de437d8b02e6798595b8fcb5dd33c46fd1b07c81a871a44e5b5e0741b551656ece14885e623ff6d3988b2c3b6c559a0195021b218ecbca8344e3a5329214068649ac8eca09f375e685c8bf77b81dff05019976b944463c722d525e6ae4bfa4214258c792868ae4d3c7a66cbab376aa2f0fbf229c8418bb91a670cde38fb56d7335bb5306b35de965a1837f7ff0b3082ddbbf6c2040154b7f88045c0d9e29d28a8a4b42fb0a537208257f85dec24543cfe01f8db0f9ddb16789b002336f46de34c3c1883ba4725904e0f4a1724d60cacdc002c26ded389814a33757b55c42674bb487eeda390b50a2c9bab0ee4686f03f6d912f3ef4df41da9258a7fbbed733f7876536368eca95b1e3943992ef04e18cc47e4f2313934d82bdaa6a7347b1fa565add5fb0e92b148dde09ce0793c6197ea3bdb54ce112241a5acf230a8024e8b80bbdc1b53c8922fbad608b7f3c62097a1715f93df049d8ae922717e3c0b7d6057ccdea7c04d35b9fca80f0656e4d3ed2e0146e06e855b56fa73cd8e10e11e7872ad6164923a0e9dba7d1e4159f27e43f6da64ba7f7459166131da0bbb69cb16f3e7186672434f9c8a9731f68417930d42e15b14314bb506d7992f9ae6c6d4f54a859b255263b70711bfe42de4f853bd267917c76a2fb6d6cf9b00bcf6bf08f70589a7f16267fe5300d316099c46149a6bb7818b7d305d4b91faed0cd09b7e4879722c02a4ea6e4e27cf8e72acb398579d7c9eb15a70d57a8a336bf2b31a625d8e4419e812458f7b07ccecc8431a226216b432b30d1fe15518eeb45b08559d5e8fb60b50f5055d59f37cbabc319f13953eea8f7831f9a5028b7b33be65ec2a50b1c1ff60f38b2513496b94d14a71ada396a11aa65a20e5adc5e7e0b16443048308f20cf445165d145e34a1fb902330b84f86532fc041b1c7c5787bdf85a788aa88106cc5057c000931ffd3453e070105ffa66750dc488db7c803abc1508486cff75c50fbbb0fc8d6e46e8f9c79732fc59debf27c47cdc73fff47bee357725c9f4a8bcbc4756c5a5e817c31d8d624ce07639233437c744f4588016e2, 0x79c25346b065167cf4126dba30374eebbdfec4dd08238914d1ae321e510baad1eda2102344a7af84c9b499f9353cfc342fa4ca6ae65b4064455a93dfb83bf5ff4552c82ddbdf4e72aff9cc4a21dd4c224316c6acb69ff1328ff19971163a28cbb6ee6ed6df216db29d60d0fa29f1373d659bc47f3822a2097e699ae2c7141bf254ff874693f71ec0b97ffaa58925858036318a66c1e3769a80c7ef7ae4c6daece4a93148bbadf710cbf1939e0eb0bb0ee14a926dc4abe1f49aa40f5c4b91ccea4962a377a0a21299af47fccf1cfbc8cd94a772b87ad5c92fa89b778095ddcc8e0d854e3697bedef9c9e99637f7c8131ca3a49733042dd658baa1d768c98a2947f72c102e8a297d005df397512cac37e55d3fa143578e4a4d30485cb6161825e88e280119fb38afe9dc97f6a197e038a7a2280fe53dd2ed655712b812fdb4b03ef1e9efd2dd1ed7ea8d88f11cb47b3db735e105f0fb6e6dd062179eb9dd8599c02b73488a305ad6c6c6d41d485f77596e35bdc3fd14296673173c10ba3, 0x151ed60a7de28ea78fbb5c5a2d81259a6cada84ef0c51ee365b1cfe0fcc83c7b2855d65c4337502a43ab512f491a07a296647d4a699fd6bef7c8e9226c4bf11483fbb24ff0d08a429c42f4f71ceac27bdd2f4cd2bb75e9bd05dfeab5341ebdc7caf979272acadb3a39368a9868d45400bcf72ed4e56b00ecd26f067bb75dae7c63679ce2700a22a678b46bf4f958f55526e82ad5e80a642042ec967dac8d7d90f73d7c3fd13ca38d9b2a12ad77427477673d9fe7d7de15fff90b74ad297f4f97ce82c5b421dfbf2e21a40dba8e78ed1d39ee51fb120f13a80363d63510b5c55bda120bac0005d7c96b0a9915e395996ae0fc436657c019a3a1f2a5011135a4e9d924fcbf0ea278a44203ed3c307a25e6b0ed4b5a96f820ad94a50d50ded78eabd777428352395dd16a962f224bf28ec59728d0e0ab090b7dcc66eb7ce7a06d4f96f23027a591a88c8cbd9fd900f023ae92ba8c1c659463f965271da392622af975e126a4a83a58dc66674814ca7f8822d3eb1f0edf16c3c488d2be2f44ef0f2769b45d08bcf0d5dcf710ce3, 0x94cb54412952035c1241b6b423f1c07368a880ea30436cf14f7e836d01395a0a06053ccc0d16f2c8c96842dc17ca5cb2d727f70595701da25519084666d0af56fda83d096e0e85d0d824e9da74560c317e75fa2092b13980701f64ed8d01ad1759f1b0ff1db502bd3927b3cdd35d0006a1d0755ed0ffffe65265f9ead31aca49fc531b5f403d27d255e4e42a9c7f9a6eaef7a5ee41d09aa3b774e686c195a59072583020aa5c97dc910edb69d41c7455d807574fc290682, 0xc4d640208f0bd56ae8e6cbbfd0e178bdf59983c12b4f8438b41b4a1ce153c6096510406539f40c63322d23bd0e1cf95936d38bfc872e70a1e849546c84d6eec87eb359fcc7355d054560ac15f1cee7614e0f1d566b5b9880c5235bbe26fed4c8eb4e3ad425f6138a99be63458eb87589fcd572e9d32d636cabede4ddcdaee91c64ea7b413ebb0806e4006554c5a2ddc16dcb9af290ccd4f475c99ff8904e330d3e399fb2a2c90884ce82eda60a0433db00f446cc5b557c33a006f72f1ef2a873183a6eb3be66af50add753cbf1bee5c0eeb4d4b2238e047750664981670b692f3df0e57ef6d41d02a5d41db6d89654e77cb05c7d40b371ed3ac663c24c6e28e4777f8902c8f8ed4d9da8f57401d5ae8c33d2193cd19c86a4ca6c2900b9630afd8723de4421a841f8a0cddddce4300f75e74f8b3351260f870a2b9b53147621ea2ea52de5a9a7d4cc3c9730795ef65a85a7367e9d56ca0bd355e406211ae30c3ad95c3fd6a3470e6648c0772f17c42b31585d41eed60ef5747c36008e17ec7e9ae93516c8ab51303c118a21914590528bfbd03d5ebfd921f51d799e4a4ea5d29a828c82153e22f3fdde9157043e6b71765ba5ca691a26817fc8404cad0f3536cc391e51641a8d9b2b9d8c3c3038aa6086e2e6d86a41d2bd97c0e6d4d3cab2b65fb310b9395394240152f75a1b9fe5fe16d40072211a1b26ceb9b281a4aeb8cd04db3ba851ad7ceb3e6f0f6f62c485abc05e3f5a9f6653c6957595fea237354517a5c923295bc19909243effadce19d2aa0a4df10166e8479e4cef5b9f0d046a1e63fb711243c211a2209133fba5bf027bf6df7b42ca29619d6536b8ccf5dc7a0f9b5cce996065a499434522e571d7b3c0a31efb4b7b78eb1df569eadadd9d51311242, 0x0, 0x0, 0x56a12326655ae9beebc8861ba5b970e9c61251f37940bfae30f857b60cf9d1ffd2ae5e320231d2bfd66ac57827202b0923b455851cf3c1ee1bd6bc427285901671c90f83b6b599a22eceab6a42e62640716d2ca01e95d8a3f20b7797be2849e54b610ca0baa4aa628c6922dff2364448b9419f0aa89dfcab9fa8420be5db66f9e6c01ea212a53f761c003e5, 0x0, 0x0, 0x0, 0x0, 0x93ede3dd97e41c271d003e95f0dd0688fed1ec932153420ce7def286adb2aef6258385607f11b1bfbe2e2ad11ed9a41ca2786da5c1ade7e3644d94733b9402c1aefdd1c58b82492d132c636ee44e85d2c493c9c2501bd951b485ef0889d02331fbe9ffcbecff2b66e24708c88e26d3aca7a26b89fd16f7334c5701d64de43c65b1b960f52459f7101b63d50fe97ad8d09fd781d685feb28c5e199f07ea36003cc38ce150dce1e81efa3608456f23b57252186cfeba0c63ca3d4d71e1c9ed7319ec85b08b9cb04f3f21eaa8db158a01ac24f3c6855563918bed3c40a6a6d1c3ff446d47f96ca5d612662d26a8c5ceff87d59c79b547034e1196e1c98b01b1310d6a2df4a7f609e387db297bab70754114e81036a5217c21bbc8abe3717cdef15a8bedbcd2e4a0b76289255bd6163b332d7e2406f6d26d43b7db9824367e09b6eef9cb23883fcff4a7ade447d0bb33ec77cce22eca949f2c916bd2b0488a11eb7f5ed1c31a7db808a74323772d4231243b8b9291fe1c3f78895d385a604bc4df2259b5c125f9ae541e6373aa15674517427574d29f28b6c13d4477c70496526a61622b989f65a5ad21982dbb7746873c0ae4404a3991582d15234138f966a40cd2e72ab3f0c6d622cd9bbe9e41ee2bc8fb7d1c3188f6f9c954323eb84028dddc774b14b15404c39ba02cb15b2573d3f96c27ed6f61a7e93b013476c6a63608bb82c1325ecb6d97e120a119f5e85d3f610e16a92441df4efab4d1da42896b4fc6ab766de02da977ffaba32975f07e7267c5959eaee9b60a91f5d5e4e69f72258334af63990694100bec0626539744b35ad232e2db9a4bb321613d5462e80f0ce4cac8863a8cb2762df6802241612995610830db6df4e6147d8db458fb5f2f203645875470b5767ae2447bc764cb2bff0fd6b9f3438cb4ec0b5666ee49cc7ce65f28c44f5f3f56f51752ecbb6244f91294ee6291e824bf5f1091fd0e12d15c813d74a9282988db18bf6c673a9fc8190c2d032252c94dde43d00fbc740dbcd17096f7d1442e096e0c41b61403b30ce28ce0ad323e88928c7ba54a56541adf02a786b0c77b98b0788586bceb56d20811f59256d9c67dec3f00dad7ad17d3b3c9335e905b69c37325820fd254c3b533733f3cab1fccb79fad0dea43dfe1d0c41efc089f5c8825ca4483716796c1eab82a657dbfdcbcff6a40fcf6949252825031f843db59c8196e10ce08a4a908862d4b4d7cb93042b67c61d1d84ed607fd2c84cd0353709a8e97c7012034966ee65659f23122091c981bc47e63d518ba559a08bd55a497a54cc7efea3f347c7ff43284d556f3f21452f3420ee2e281c76ccde8d25751c10d5ce18a17ef33e815d964d354bcfede97cb60189a84d46e482b3727b0d6881348bf4f3668bb6c4e7213ffcd81cfeef6e6fcb7aa9e44bca6d49a03610674b5706bf66b541039c2d6fe8c4fec27c960eac5d9fc13e37c642210a3e327c3bc6d8bfcbc653c2d406343191c2e2a3ff6f6c4262e5151cb8bc7e935c3a60779ce35c1fe06a83d800b34cdb4c8726d9f34345933a3846855c24c06a9f39ff128f4e3ad209f46002a7ffce2fe19660a442cc204bca4a4fedf5e528f2cbf0d4a02759f2bd2a9141981417e41c287dab3e245989a564cdb054245c7bb6a769c68298234aaa9f959816bb5cf2c37949b5968f68cf29ee269183a86edd79d344ac9fb8281ca94b1d3d41adf569c296d10396c2dafa2a9b955eacd8882e8d7c9ec4d85df7627a0cb19aec3d76de2b3042c55328a11727adc5db06e8632e9a58757c4f08b0113834b53dace8fa5880e11ab06339574b42e39bda397201d41, 0x10faaf54837705df5aa31160d9ece4b46441f4d0fdbb53577b23189bbfe90bf35f6422fbe8cc3137734aac984db382bdaa95de461bc7dcc44ebe7b8859b2ff7a244b42bef11ac327e2141f763bacb9b10326aa7290e3af855890f7b480a7bde63cc8859f8d28fb129a6ce940272865a16db7181155cddae9d8a7dbcc95402bff9866bb2c4df82f8df512bb8301a5e11c3f1e5e5ac975438beb5e7c857d643bbafd1f51d85f016da35515f12fa1f041db99e9eccc811a4640fbcdf026a732384c311d8039bbd1a1139e5d75b000844, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x13f89ca5e5636ab5f2b272f1b55c16b870342cf3324e56559d70e8590f33cfe8733d84cc4b1fab9ffcd50e0ee6fe92c35432b8001e1daf75a001cc5840d498895dbeb97d69495b553db6242de4d9672f63e177f97235c27c3f5847b4f98ed2e89ea7dc5bba1addaff52c3fef3aebade13cb2d613bd75dcac036f31306c22bed2bdfdf202f8374da7da7093c44e82bf36e2061cd868ee6e4aa19ac1624b9e65c2ea82d1c7cda7ed07a8000685, 0x96f61af2b87cd8a83ded02a8842a56790604e566bcfdb11d54f1529077457871b2bf40c00e27fab2c9849c8130f977b410fbc6a134d893d6c0bb144633cb6d33f7b56124fc144e7b31ae387b7cd09b95b4884fe7d56862edc0cfb8dfda9a9b3d38d01a3bedbd5adfa8513a2a3049cc592310dc8c2d3b4b5873c44a23a1ae81c866d9041bd5f1906d81060b528df8d20b2d2270126758141824d23f1e5c20a5cc6320f961cc654d0bc26f3d3fe62136b72ff9960a0c412067ecf99ce8728e875e34c461e8dfbc2837f539956b040de9f638363f826e323a845d0df8ef80695ff4cc632f1171df973550b31ba15274b84beeabd4773f0bde006e5, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x4557999c7d1fedb63a12501baf4f217de6e24708e63ef611720e05d319504253829e59ec58098182175539134e449eea6e8b022408b6febd5b5d4a5c43588da40373bbb80e066c3cdfa1ad645cc2e366f8bc9fe4cdf862389dc82b59bf2596f46ae92fd5ea1cd2c93ce9373a48c7d9a7972665c6dea864aebe3deebf8d8a6b9cd8a1efd35fe1114a69b86c25f211101ae76300899415df4f448d9d46e76d2c306a8eff4765c921e5df201a3199cd0fb51864e893000784, 0x30f67ae2fc29c1912e411645637cd552fa3bc58bb483bc481723a6ff8ec7027d97e76a3285a83ec10451114716de20916377a18213286a10a1f01e977f095be282c37ee8407f4f2eb10ebdacff346398186bf730352655c8b8bbc4220926cb69188631ecfe16c6040d936ef6afcf3014a06316b5caa5c5200c0745ba214fd73f65c7e3d3f70e40abc3c49e661bd26fc41e2ace54d3525f6d76d50e00d33106c289fbbf97fe430e8258978327350c1091d345ddfdf44134167764fe8b1ceb89dcd3a5bcac46ddc07ddd76ab8088800923, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x170b05ea1db750c625b70cf5ba82f8d4e301891c5fe4640e0221cf63c25827fca611756d5383dedc40f508bda674b4f07a027b6bf4ec016f80420207, 0xb06c65487383826d10c1f0be1eaf13e2376986e4bcc666f06950536a90b011acc00771e70e8b8aa5ec93dd8825267f5a0c3025e5655b7f4ec02df000ff0226, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf4df52c3b1cacbb187518c403ca67bfa4532fcebf2bd4f374884f66458b31b8a79dcd0a96edd84b022996b90798124aec43bc845ae51c47e448d1610bc8cce8d69f31ac0b21d4d7ca84844e8017a3f59080beda5de20e63c6556b3e09ae4ffb7241c1d6a6b4bbaa1ba2d196a374f1553f8e63131e5bb635204c2d2396cd410be7c598fc7b08cb0db9b0e25fea32d8da21d845663dee687cda5db04cd8fab4df8442ba6f4cb08d0e50751c714247faa65a727b2759b7d202e5ace69ae4abe62a3902e4537601a7d442448bd0bc9ac7e283b0b5d78ff6293c05d99a29b05475509ceb76b2aff3214d9bd91c9a0007c4, 0x0, 0x13f8596ac529767f60d46625a328d3033e33c6dc99e6c2562d00b54de6152a74d875dfe790400afed85234cf61f19311f10b890fcef8d9aa2532039eece7ebc14e9a11065fa8c3f194359036a9fad06dbe43dd7de139f370a61d63512fb49ba7cc2a2339d465631d2cdacb138eb0cde9482797399f6c74b14d641a558819e3c53ba06be3d7fb68dca909314b54a82986796cc91801bd6a2f0272bd513f9f2928bf6759b18a3511b2742ff4530ba8c151e5f14dc465f6cf1a1a5288876b280cfe77a252953994b456f41e574405903f8c545274799126c002e2a152f63a508007a3, 0x29555d2aee204de2d92a0dd24893e8b4eb0d3af68dbeafab08d0cc863ca9db34e6466064b316636f36e2c61ac11519e6b8e75e0099186fd67e50d1dc03c89449e609547b7cd5c21c1f27809dd9ce5cf912c49e6d5f2a6732bc63c95666a547a5a95392c051a670c698b5c6f6551b8813af175baed597108800388d397d62aa258c05aeedef9c31267b0a3365c2210644730712391fe8968bbf46bcff00482538f04facfff6caac3f81cf5a4116c74ff90f18a7489152cdfb13205ca3ffe725d39d62a7301df45c7b121fb898b538192db4c240dbe525eab2277107dcf807252f8e59de990ded7b8546d4ce99a9c2cf9c971e3ade8e20fc346c56729c95d73d5a51a38b9d60c8ed4be7f3d6168a8a684398d52423c7e49341266f06d598df040771502502cb3b7ee9534f0ce1dbffc442fb4caca4c0898207d4b5dc1b6982b786d52da0b4d80c57f8157946da68269ac78d3c3a56565071f1276f0ec426fc80deaa769e80549f1f56dac3205579cf0c9b650d4d4bd325ffa90374cc762dcfedda2dcef32b482b5c30692b9e526b5140bce49f87d08808068bb4b43a5ca29718f6bdab197b7f7c7fd83cd104e3d0184a70e991eb303d31651d1737e3b5e607b248d4b9a3822ffa0383fb3359a5fc6f848952ae4b9ad24c94488dbf66b27f171a11e16d35e1f8db67b3bccc1e0d898aaaa4297c65a3ddb2edf2af331d82b83f6ca7e398d46a94463f867ba95f9bfc72874e7605e4fbb021c3e1dc0081634548e8e733a5227fa5fe08e82ee478b0cf5301dba3ab9593af9c22da63483edcb5960cc62f1f1f63d1142, 0x0, 0xb069d11bb4df238cfae0a22698d62eec270dcbd69880e0d97b6163809a94f47636d67e850e110585156d90ce95a2b4d766e41857ebfba1db1d990e5b8cb52899c0a38b38ae7550bea900918e9d5bb5d692aab4f50e0d476e1dd7f851258c06bc770a289fe5488b1b067f83db199bf63da6fdf0e0ab97966458da782d59bcc44a5289864e4dcefb33643fa84f5ce82bbb101cc90d80dd87d507e16e26a8a1f381c2c190e3cef61d0fe4bf037ffc2ae4ecd8da39f049a96c8c60dc8875178fcd219cb73d6a1fdb9d5699f65d278a36578ced443b7c5a30c2f797cd314f87b03a38de95efac7f4beff20e53fe5fa3c81fc1cdb9ef183d0e39fea34627c3db3191051c4ea87bb1cb190de92636f34a73adae2bc1d12cd892982775e2042694fcc576041d8851076c4a3bd25ad7ea68074500ad86b2b258a6bbdb33af08e1651e2db7441538e2a84fe2b2e6f7d8a6a22d3480096c569a8fc349ed5c97c2d4db71af4e57525e93b01e98d429a6d804d5e6557b7603ca312ec1d92f7fa2458bc203653968bab3dd530bd7fb45c968c0625715240c3298cc91a71af292d9c27fb8fef7207c44e7482ef7766eff3f492df2e7181861a01206531669e4095f482bc275db76c5854912dbb33e419c103a78aec5b90b5f8f3788260c035a2de4f4d312214b4579c716b2c7b76a90050d3f6b26bc42221027e354f5c5dce3f7d871e8d1e150127531133bfbe25f3c55a51820efac154b37601071c7c157a51703136d6ad046cb9f6510d1cbd79d3e9e0a3a771a2180d81de7be6bb5993ea6ac8528a3f63a35b87e73f7b7624d11245f22149fe478018d1c4a69dd8caa1f669920c72125ac700e1846195526f917e436cb23b03a4a6213bd1a0c60a3011ab3fc3fea2d7271c23b95a7d3b2d5bb188e4cac49253b2918552343520aa1158e9c9500ed0dcbb1bd5a81594d76c70da9f122d5157ee4cf8ed12cc067c972847c37cf39730e5767c82b60b298a75847f04d9ae464ae186fc2ea30baec95abecba6d2b9ffa82e6a3cd50bad226fd4baf5f7f9c54503dadb276fbf727331e454429fbfb6fb85bccccdf09efa4e5cd29f5e80c722f0f0fef3c76fc5979b3a61e375a9cd20e4648a71de7556c0c9be1f450d90e4cb0e668d83f0fb0791dc8d1e9bf7efde5a38889c2d4c4bfe86c53c9cd8c255d4289732abb17bb4f23cd4567ec409816d4bacd87e5bed26c41b916c757b08468c96dda375b4d6cafd7e37f35ac3aa4a23e095f051b57278d489d9e7dc111d2a1da034f5442169ab22b631e243a531df914c4e567613f4d6e05dd887381439d925c6f899efe40688fd27000c0840bd017886906afdeede41d55b71338df8057c0ee49855c0daf8b6293d02a1a546113dfdc6d6bba36058f5d6793b5bfb47aea1059b6a089799b32723cc5d09fdfcaae0cf71b10d539dc1704d3847fd362e539386a67709d787b95285388c852ca2f116f64556e6395655816df1f63d1a02, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

def ch_14_93 : List (List ℕ × ℕ) := [([14497, 14481, 14465, 14401, 13329, 12465, 12433, 11585, 11523, 11521, 11281], 0x347154a109f9ecc171a8418be2a5a5d74774f60952fbaee91de1600f0c9e0f13330f9f0b1206515e283163d50b21a8897ff5ea649f92cac6a0d25d21ae2de80936edadf9cd13762e8633fb888f84dff1409ded7fc07f6cb35c42408a02e26c255e7e86510b7d2bb1cd57a18b15e1de6d706169ddc5e46b88e7f003926b4ac4ece7584072c0d667888ce67949bcaefdc24fa564f90306b0c78450e7a3e45e296407b64fe744b5f876aaed9de8e545d89e2ad15ad1410d27770317e542008c81a357b5cde4e4abf171dbd9b689a0885878c406ca79d2265b4e8459234e32506faa3240674a96c8de4946e01078751d25d169739661b52210847798621687d7ab5c626107222d92899128f1f905fe6afbdb665623b7ae95dd26f97089423fc284ec00eec419d29b115aee7104e94125b73d00e319a829e07ac4c7e7f72e60ef564e1cedb1c998f4a48d1f7bf45d954322a6a2db72451fa0ed36be01700e2427014feb6e08009125b01d818968278e892e8898a5ecafc7f13f0d21f92f6ca468e0fd44eb6bb80c572f0b5f312be54ff0e8499d91aaf9988577fc2b128498eae0ff3d7b9c6873419827b5c67e35c793b7f6f7e855e67eb00355bc387ea2a9916ad8f9eb3a53c6f687d20161d22149495a1b2d819a91237a569c9206515efe59d3f58e9ff5adf96da3fa0f8c2909d30cf429d2ceeaa7c1b9a95d412f3d67e586ef0a98daa9555ace93e2ef35fa305507d12fb7322251ce9ff8aca9369e29b4ac104bbb25430357d021f38e8f5c4d6393936de98bdd383a670ec2adef6ddcf0dbe7020959632a97f9adefd790bea653378483ab1a08bfca3f7c74185003567a14bbadeabdef9fafc4f0856c9eea1ea4bc216be51ffdd4a2aa54b5f4e574232b373ac585e80bc0bffa5121a13d9cca386bbd5a557ef4edb07bf181b322d7defe857f40b78834a0666151ccd5e37d60a30800208b2ae2d7c7ffc16950087195ddafc3ed1a90514fde9b53337d87b0019f1fa648828615f24038415b64ff5ff1ba96a84de7649b295e6f76c66eb41342ac30830dd71c700f2d16c25c7358c70a96e3356db0ce393fe93de8e8316ee4661d56bce0d426470816ae2927f3a0fbcd91e268f7a5cd51829b495b6b197ffe23a3c7c58ced0cc8e279226c4d78b8ad0a8a16c847732c7772aefb1ef56c05f4f42ac49f4c0725aa49774298b3c02bc668b6ec65d97a2145e5d5beb013a202f39a0d1966af7d04d13160c86b5a9aacc101f8aaf8fc362c0de791a338388f6df21f33dd7ed302df374457f2c648aa7f173823caf7f180f9023ae87905035f86475882607232380b754d5e23059d8dd7b238f81aec5f627c75a6d79d67596319baf1d371062a29cf6573eee80c7808cca0c6956383ffb129602c5c01b1df17467878f9f580ae0d7a78dcecabc1309d11401a3d2e8bfddc24893012a88bec83fe428c51e4c37170694f8ec0e05d3d9b4e31f6458336bcb8b98b75589e0daebcfff59973cd5162807123f5ad031f3e898ae790cce2f0533e3e5b2c8c6a015c3645d64ac8ec6b255fcf2063f3caf09116a4b5205f143f1ac5e90d4a34c44e99866eb0f897ad44936ad8734ec30b6fcf23a472a4df6567a7e73dea4dc43d44de4482116caff62da0582f6aa89beeac975296e2e01dd6a73ad495294305ee6660e0fcb36488d2e2b4b28455fe895a9e747716f05759ac3ed89737929873bb0b9b7a159d58e95966468f25656f12f2048032442aa240940a4004780ca3ed409d391643ec244ede3cef6448731739ef98ab4903dfa194305d5e8bc9f9f2069a418d09a8258e2d831d25173ba5e4d1dd413792cb447f8f3c8431b22792dcbad4cd614195d9f4f550bba53f0054b17b72b45d0e4a21ecedaca1415dbdb9f37e8fdb760060d50b5f551479d8b384891c2f35923739dc36f0dde357d8ad11c298c5a62f117b086c50869ae85649422f3ec6b628ff8af20ffae56e45da87a205dab85f183a8bc35e71602fabd9e20f79a2b694939291c4190e9a569610f644606c3b85bc29662266d7e6cb866ec55939cabed20d3b2921ae4e46a7c7b517f1544483d31a07ec9d66aa62898fe03944953937f866b8261737065cf3c7ef5828d76b3e460d91c898bf036d2cbece1c25ccdb6f13c7b54a21f321efe8e687751a745196c1a89b9e9bc360eb179cf2b6256dcd44a06caf40d2fa20e46ba14bcd2efdc63d33317ce2493794839e314566211bbb2117156dc48eb269a7e62696eba76a4f85d6ce481d6c4749c18106fb79dcf06dad484a22918d9a795948729ba356bc7df3ab6ef51a9c0cd07e3a7bc87dc7739fb4aceacbbf4bd380b687f7b54b836f1ed4eff31426074a21), ([10625], 0x1ce5b5740d9d9654bc34ccc12b5c7d703096f0b7a454bdf674551822f1167b8ec9aef9c40d14336c6bcddb6741d207c8317e122d766c1f0d01097c6d4586128239a6e3d27879e4872e3d64f31575fb8735633ca52a852d141890b6e27c883a2290809d51920f5d614dfcb78e49ba658cc2425628a4bacadcf26bfce49f7a3f865a7c1a13375b38f5960cc84b9f85010cc1891c5b116f53dc93e8e35fb7031682bd9a410f8d8ea794020527db03251476dff933fbff5caa76b78ad625b0fae5f3e8097287766c608ae4cab77cfdc2880b60e4db6451c5a9f5bb0f8e1162ebe9bbf9c470a844c76a22be1ee2ab1ca0c2a269aceb53a534e14ef366d7f125b3cd8fd5cbc464cd0f977ce1aacd3b081a4e2c8a607499f617f9966b0ccfd72f9e2deb1ce3addaceee93ee5c25c721a3680047a6af160ae968db428839ea014ea99741c3b4b876e264435f736a76cdac20b9d45eb419c2af12625e8628dd07f4461c281bb4fff0e5d87e974c62b64414c18b382b1b257e0e8bc8e91f8d272ccdf69c9d9f777791f3d02dc8aa16019b61fe34fde380f4eb7dd1e74ccfed9039548cca344ca6dbc48b43c7e503e25d566232e0c926cb545e1f1854365f6e95bc6f117c6df47a7334f7bde61590198913301eb22bb66cf8f6dd294cfda282783a8142e8be2fd41dda9c2616f74e005a18cd0dfd350f18f0ad31d3613bdfba96fe0bd8b6876291f2fdd2db1ea68a575b29d788ac7a2873ee108400af4a7a8515ba7f522ba00b04ff5b55fd852042e2a8c0d1365083a7383fdce3df3ba33847616e5f8cc6f7352b91975650e08be37b18d8d562a589bb653a6c924c27977355ab6fb1de3812305b81e6242e221916c5baf9ea1db6c15464e896d7af0989c2d531b2bf2d88da0d15b77aafabccf106cce783f30728c6f7fe171ab0c093e77b8f5ff9e6e2409237f33202ae4771611b36b917d999f6830ce5bc9d64d3cbfbd4a0df2d3f4e777cedbeb62e5236909741ed9aff7b1bd27a78382cc697ef60bf26ed85185e8556b5268d02c54ce70d5c11096b67c645f1b12be7a87ee3975faaa8b226bdce3e4322b267c6cd9d218a0f26e34fb7503e89bdb89d1908911fff6f952f2658ff2792c4f8b6a3c20e84deb745a4d834f1a7d144296bb2027c003ee56326a3ac2eb2734b1c3d0ddfd1c8581f5c5aa117f862de8681b283c6c9a54afeda8e3d56956d145e8a6361cbd091d7e7a014f2aab2bfd947454e54e6cee153a15d82c76bae5b803a2c6226f0ce958667ec88b0c4dd2926f700ee13bdfc54981c65906a46d1d1828c0414d2c7a2bf49610a9592f494456eaadf9dc5bd0f9e5d84de51c6659166f43d1a92a448a2568b2b84fc1bfdfc7bfa8b18e03b1dcd1a3422970404b3bca2ae9ee054601a1d019eb9bbc70fb3697906264fc14f42fa6945c038d362cdab61327c6e77728214fb7c631bd1e67d7cbd2871eb40b7fc3b4f7bc53861e09d86defbf340d9cb3449c4eee8073a88d57cf09db7811ace0aad962cc52532cd53883b79bf66a4a0854b8c978e0479229fb6e447619a00d9a598b2548cf542e32eee4382a0c1b8e65f517a12609e01f587e16909fe3448d8f943697e8ade7c92bd984bb508330cf110184e4a1ab91c4ca025326665b00da78005932bb3ab25c73561562053a694931d28c9ac54a964261d6200e3fe83c67996fb56ae62bc6885fe8d531ef7d153c8ee9dcd732a0b053a29d6e24aba99aa28a5f8eac31448cb3adf3171f3bd1e3552b51d6df3edb7de59f95aebc1c0a38491a8d2454302e746d7b9229a5a94f14d66c698fd680e501cebe463c0ab9c4f529a2b2d06f4d1799ede28d137a39cf6d3cfa7573bbbae89f39c9a42c7810a7100ef66495c8a15123fa1479dac3c2fdc423907cd435716331d6c1c6c02533e13e4e5f62c2db1091f7d73271e3cd08434f4c53625af4df428572ca76795cad3a05b626600924b228166694f15a5358457ea0e5a1fc627e2c5448a95befb642e200f283fe74330c79bbd01df8da6faec9fb4f15294c83da61f3cb72330643cae765bc5e6ad38f51495d37c573b8856faa295d9376ccb5cdf0c0a056082547e876e55411be2c13ccd30f3b5547e501fb63df82cf5a534b48277b65e23067154fde8ea571a36a76129005078fda22808532d212d94402e0cb757cff9dde19a9fbde017f7c49e58e0dd6dd20a167b599ab7ba9f8c8fc9bbe567fde8c4425a3279d9a2d25341fd9f2530d54829335026cbeb8a79db63ec141c14b587845362aac3658c786d6686a1fc122e26cef7ec8a6dd34247bda3521abc10fb4f447bc3921c51e559a50e671c6897fe54d1b361e3f3ed2e3abe9935be12d98e68ab38fe5532bbf8a1e5c8b1e6fc0c93c2d7e5c6d0d9a0699c42b6a5f08825846d3cbd66352ad5672fec3e76ebfa809b1bda8e977f23992ae6c882e1473ce3d482770acdcc2324edb34f5de3ed9c5878fcfdf5b752bdc3daa323fc1fb1acdb3d12f721acc238b94cb975607664efdfada4fa703de86b518ae211fc37e314ed102940423e97db9c652d08b8037f80f8f169d2320d7fa879e1da4021c0c17368ecf52447b5dba1809174e790872f4a478971b113b5ebc1a0462ed2c79cb6216ceb093d0655c50b3340bcd55ca7a8766ffacf95118e8033096ba96e21f18cfedaf869dd396fcec3a6ed1cf58bd5a27ade2fa7b2587592c2993f6db05a38163466fd02fb70d581b0599c83795aaaea6f1fb8aea665f2161d14a2b1cbdf4d00befec7b485994e473d5f32113d76280fbbe856627dbef46934e5bef62ecf654e1bce040ee85a4f2b57a5eebeac48f872530401ba2cf7c4920341a71b8d53cdf5471f3ab6ef51a9c0cd07e3a7bc87dc7739fb4aceacbbf4bd380b687f7b54b836f1ed4eff31426075181), ([10563, 10561, 10499, 10417, 10401, 10385, 10275, 9539, 9537, 9489, 9475, 9361, 9297, 9265, 9235, 8369, 7233, 6465, 6337, 6321, 6305, 6289, 6241, 6225, 6211, 5445, 5397, 5317, 5269], 0xc72f36570fe70c0871f0482769b9f2483aa12c2e67e9d1188353724226df90c32db2c46213f3f222f914ca46ae0d2ff5e9b08f87a213d03912f756e0abcb634607efb88c112b69b142a51e7385cf955ebbc69affeb094613c3afcc479794c9271bc0c73bb452f507d845fef1508e556c18d0804efe8bcbc6f6237d97239c29f6b9c6efd74fc470504e8818d234291a81910ee5f55a9149be68b686a9175191db75e48475c1e534ff3ac8b615bcb569fe2ccdf90467495b7feae20e6347eb24a7ee49db6e68990ba01c95984629d634379ae7803f13297196f6031fdfd6e1f6af8cd4a3567fd97a495644ea12a3e2724b0b92514e59d8929d71d1097b026854d1b4317ae55cc10f4881e1a897a76ab307b1ea86fdc0d720b56e652228498861a16f1ed14881e7d9a9584ec43edc0232d118662f1c3658bc8f8fa3638776ab326d2c454bfd5002a49dd334b3a7cfd9a9cd3fa80a990091aabefa3f258de1d7ad096be50d4f487601da7f893e1b0567191588eee5d72ec396014c569202c460b6a41686c400de39c99126ef6a4b6fdbedfe69ad2db57f25889b766ec5250a57e10bd48fee27d7bf42c021f10156f287bfa24de5a5f7d44080a14084d058a194b3dc79e8aae20b71649eb9abfede78e2bb32d70ff45abf12836908767a505dea6fd7c7a5f0b5ae50075ed1a9cb1d006cf2587c7af1abb8b4034b46b24411dbca2ea06702bd15314ac500ac61fd8404a66f4a3de7038c42bbae9338b5d3a9f65d3b6957103adcfabc88404dfdce09de6a8338f94c312941037ba87327ca51a7c7dc96f8c67660d94ac775cf0832af9ffe6d3779f5226609b90458037aba163966801929a007d19389ff8c4ddeedc28674caacccd989c07811747f5cca490c32f3955bb7ca265da58ef48d53fe85a53bedc8bfa89c42199a3e120dd425b053dc7f046f01389c7f3b5020e88e4e4a3ae5d0b9911e9122b414cb8d107063909c5b0d08f00b8980863d57fd66e6b776ba35cad518b352ab46cc6e6ddd26e7287f9e8e600a90b876258c576f0f61f2ae362bd099e7a0d33d31f1fe1faaefd19b1363a1c8c1af9ac94e0479d24a9d90bf7a5b1d5d483597cb53815d9b5609603cfe97e2484f677487c6cf3c4b5623b0966e87dff408811a35f705d6e85e97b16c9a62a4820009c93186439d2e210a626ef2f2a30524e045f01f83ab465f7aa162870516480f73196999f20f4d783cfee32aa788b2a941b0537e88212c10323a650d51b52d18a598c83bed5d272a74de99c19915a046845e854bc277dbc987582c877a96fd5ec2dfae26c3d2e5aa89faaf0dbd17de9503f894386050032947ffeaea91ef1ff7286c9b52f50f67e23e5bdaedb873dfdf700ad2f9ea9dfb3dd56cbd4bde56bf5e0ba7d69fe58cc7d5908c5c718d4df170bbb05bc56d0c54be2a82418c2ce15561cf7ce6dcb5b1498cd1f39fa5fad30b70107160b01a8314d99eefb39998f4c2076ea233db1b56bcd25c1f38d3a4695a5d92ad9c6b24db315a493b6e6071320774acda64c988258f11febfa174d0bbeeebf7d7905215887c36c2731b246feb9df669cdd5e9b72c56c68e269d77cf49e2e3d35110344f823f130cd55bb36bfbfc1c463da6b83dd5cf33bb5780eb6caab87304f42e99f04cc82203557678747259de196dbb91b1db40dbff695a973abc5780c4aca52897cd579db9c4493f1e0e84e1251d3df4328ff54d5eed89f2f897d94624a5a37f2ce5c4dea66087cb23ded702c8af6d5708432026af07b5d6354d67e6a2246805cb5862020b2da297894c58b9601d080361a73526e8ec3df1f8ac8b4c3918afb0cb222b2f7a11a279097f47860a3b63121a4e86a7e741026e518dab43f966ff473771ebfc85fa92c069d07a9aabb7ae7e2c2b2ab25b5c5370a93ac7ed608e6abf1afd85db7d5e1fc72aec5f5d6438f67061e42834807203ce2d5750a0bd1e723c5e54aefb58ae8412af1212c1e45191a2b8678822cb798dcb0228838231310e6435dc2d40a5dc0787267005764452557004d5954d0a2c6105833ad3ffab542daf2059913b36f6a058b9a9dfab9e7db1911350699cc595fd54e4eff57ff3d5471dde89c77845c8a868d087c2da7d22f1396dcd498d94c165ba44a3fca144f9cd49d8f1f046989d3e16d28278422875e537ecf48f45c816653894be62f83e254873fd4a1d1b568ccaade2a53614456824d3537db40a32915f189350f1ced2152af17a305e2b7e3d9bf13e80703ea916158e5c55181750231543e616e2045d9f246e0db38a4668f937afc1b341499dc70fcd399ff67373b248da0211c94d2319d040ee1ea8d906de3d485021f88213ca74879fe942ca290f87ca344af9fe272bf0475e63ab035bd5f63ac0d86bfc80412d9f8fbb5a223d5e05612dd072428425c75b13d24c445bbd1d2ebb4f77a5cff3941a1618ed263dd42c464498d91818e9e783a725d9fc9750a213ed710cc8f9cdceb52b3787c94711402e0236667577ee791e4e123c99a7c5bcb26e4d0950ea14de690dc033922babee03b7cd765a33fda79b25f4500f0fd7f885a88410e08a59195dee20144d1ae46b06e380a3eb384c8954d39633f8783708d3992558d7ab3b4a6c8e72be7eace3d89324b48d6c8518788f56bd0e9b9d5a7afeb0a259b0f85ec73171df0a2dad896e49cf535d6f0401ba2cf7c4920341a71b8d53cdf5471f3ab6ef51a9c0cd07e3a7bc87dc7739fb4aceacbbf4bd380b687f7b54b836f1ed4eff31426075021), ([], 0x34743a3a45e90592efe994a86ec4fec2db717c6b17dd48703e5a17acd4100654bf03adf280133523a113f60c9fc621637b349be2fb0a7cd79474f017958013b537b77aa0580a287bb5f22c140239cc9f25ca237b206e6b87ccf22a564d6ccdbff8fbac1671361deae9f7898d105df9595787b4d2c6dfbc54235b3bbe87ff6fc62f8b23e7bf71a0d54e524c2899f54b4e483311a2d9b0e19b89f8d859e3bef03d54e11e05b4ce8bc2bd774a975097078ea6cb677c88a97e9fa13329eb76bb9fb261af93f0c266f6d0e8d04433d32def6f681abb515a0eda5e23c2d4638850324cb629ff9b3db32788637e10c77cb210eb1dd46a2756c0a8b6242fe33038124cd13f94e8588d5a330c6a619b7f9f74d8407214d4abc3768cf9e2ddd5bfa1b95e752c79724b32980a6093f766e39f1550538687de75c1e80efa809f84896aae2184c657fce98c350bc58207234f217f154d5ab85cebae44de6bcb4d846e55dfe7f8d7ba2b959e26fb25db9aed6f0ef493cab29ed1b63f7cf5ab572d682e87406cf76504a5a1cc933e198858501731436a76108becce8f9ef7ccbdc0e4b0d8c6852ef958221844d5f6088060635e59bc2c8bb99584f576241b8aaf944c0b920fc213bfab3f8e289878eb3b9193f1d5bc188b29dabe8da9ac8f9df9b053ee0dc4373f4461baaf564d7e7bb551219bebcbe480656bcf87a077a2b15c35080c82f045b85a9d51f1adc4ef839a25b2dd742f6a2a9caacde91e09c502e204d0834a2c2333b63b61d0944cbfe30514d01874bb7d45400bb7981ace0c2bb4fc974d8894e44f8fdbac761f51d5d0bf2a147cf9808a09f87d216b253994688069de839150901280662c9e99a583fb76e7e8383fe899b63b1d0633c5a2735f4d65b2831d5a876dfc24bcbfd42b83bfb133847d9458e14ea0dec0f6e0c2a96bc0f2b09953b9388292705f7f32ce3343d2648b88a088aff44aae516191187c21ae2c2650999b2832708b7d1d36d9bfca973ae3c907646eff2803db9590cb02da72d9bec3f9de9f8f72ab256fbb306c96ebb047edcb577cb47c20403db9d27b803abb8d676b4035074c9e1762dc86c4a0d0494c813d650020f1953b728860f37ad517dadac6b128801d916aa7db67ccfdcf1103cc6396700d9b661658c5c94e938f331ba032d1c9fb7ce2b292f86544026d04770acf0eb604f1edb5419338229f2b73bca0004635f29c6c37b7db1cf6a551271e003f453a55c96ce61424e2147cfac248f04b9ccfeea4470ff67acd66f3bbb3e085c2da354b761fd22eac882412668cf8bef3ebc3176366a5ee192f06ae46bc9c2416424beafdf03e6ae1b82798967447978de6176352a07d113c8185fdd200d2e20ee34e69f38f46f27191513feb8f961b264ad5749f33be7a64d11f0c528fd998888d7357bdb625204827f5dccdedaed839300c33515b892de1f17c96191ec6ecf7f627aa1d98cdff68dda77f50cc0519bf96ea61fa7e0decc5871a5a4c40b0d26ce9c361e94a60fb3cd209337cfd360e4b1ccf0472f1c8e455c8b2729e615596c15321075b3ec69baa20257ad1ee2bc7692d6f5bdfe3e7ba6eb6de8c90927351a8be3147d78324a3fc707f59418e1d97d1ad3e3073e151fee879eb33f94f40169ce3cbac043d5072bbb0d58cbc9ef240855f9596a272a7ce203dec861277d7d76b1ff37de3871a893955482090fd78f190297a414ad2d8997e7ac528ae06243b7a02275632236333773e339ed2f75640026a5d595d12bbca31db8413e648cd8c98ddd3f8a4c207df4aa6e9326592221d67e39bd07105c09689fd583cae2a01bdb08d55174a271064b7eccad884d2697dbe9584d1573a774a86d5e39819db92e082f88ce0162c3b11130d6e007e31eb91ceec2af6e11e51b7e40730da881e0fb9edd042d95ea5ad1f15846aa480a9a92655aad114538156c0d1bc0cc6d4dcc2a8f5bd23c69fd5a45dc8aa670c201f84b5cecdb824ad37fcd6ef51a9c0cd07e3a7bc87dc7739fb4aceacbbf4bd380b687f7b54b836f1ed4eff31426073a81)]

def ch_14_125 : List (List ℕ × ℕ) := [([10952, 10948, 10944, 10892, 10888, 10828, 10820, 10764, 9922, 9921, 9920, 9859, 9858, 9795, 9793, 9731, 8908], 0x3858fffb97afc515a18adbab038c9387078261e95a143d69cde4b9e5110dbaf6869d10c42481b52b2373d255280a76b31bc6d22450b2c9fb3063c0beff6f9a85865c5f680fd2faa482f3046b944dd0dcb6194a0df54db2169fdfcff685a3f8db18ea9c724f77199ec5909839a882f737769ed14a83bcb4c11c544a17c4ea833e5573431e101a5e6d173b67adb483641d79033374e7d2658a4d7c6d788b5d0ed2248bb20d16f55a1234703a887b9151109ecbd536bf22e5ea277460873fb5b869a80e75c2919f39394ab48cfcb928a4ebc6fb0fdd459d64af5b69564e070914dbcb1e47a839ea1760e601a0e99eae0a8be4a93165e4aa1bfb95df4dbfb9a4a0a62dc4fde760f7df58c3d03e8577884da8a0f95583f32ae9e8208ec6ade792ed4cd408bc74e5a031a5f0fe0673660edf1ca01ba0eb7ce41e02c8023d2867b4cafd5bc695c290cfff2f7043b5bccc14fd683b9aa41fb614e07c1472e70b07bdc22d0e2975d53ce52e8d3000e6f808c3b153ee73b421751efaf4682cf2b6479cfb4eea4885095a69635a98b0eb8909eeb66209c71b6b4274d20f2923af4ab709f921ad373140acd7df80a8a661a91d4d3338ce3686e34c4f0c09cf8ae1ce3600e30800c83c2a7d830414d4230c55c7098d39267de8c62c70955bccbf76ab8fc0bf21e69a9005549c640714fbd1ad2ce86f733b3a864d26af8ba5c3d7968aa5cdc32f7c76820ecf4ed65068d2a7907fe31b09cf7a39e0b718fea876f0e3ed0d709dd73504cecb40711f3928103d3eda9ab825fd5244225a3ffa988cb41728a860b95add7e7f4825290a73671912d2c898906fbf6ecceeb248c07506ee9bf0253622d4976ef0a7eb4571eafe985348a4a4cf4435a01c7d46fbb57f39995059d17cd7f4fcc11e360027741e52d4011172aa70f289c6db396f2265309cb9931b33f94e101928d2b3d13e9ccba979831ee5eaccbfb6a795663c5c56eee525d8602057f74efa64b438898ddb77f9688f2e3a288ff2af7af56991bd6eeb8c775ed09c0b08e2fe6f3f6cd6786c84d27700ce44588c391b8dd878aeec2d8576b3c0c037c894bfe92839d91502c0016c4d58e5d654f829f759980265cebafd4bf86febc102edc33dccad7e515c33cbd25fd3aae673fcb333b03cdd365cbb74881a751f1f10c3b93263a4e7361dbe984beb180095d21853d27904076d2d28cdd849cb6508e8fc3bc51b2b3047716cfdc4eaadacae5bb8b2cd622a23b27da3686b58ac150494c29d91e6eb13561ef6001eeafc0c93d7ecb4f40cd27d487ae8bcc1407022f340f936fd0b82760e29271767a61ee5aa6d2e1d2f17fd694f2579be40461f913f12c47ef613b23cb4c589d09fcf98a92cb9ad98b347e8642a552b99f1255578a220f3fdcff0277bf4beada054b61bb1bf91ec6ab0152893d790ab555e470c1222b72a858bcaa6858ff8d66aaa88bf43d56fba9a78268cdc144d3fb0b85857a7afd0367724a9949cc60de4f9ab197fd364892ff3c6af1d424838c14cb2e85282fef463c22ad5f7a7fe1246977d65e7f072da64dc7879b3e0c0e9fd13e5f07bb5a2e9a5b7f01a485d21982d274dc254a33cffd780a0964ae79671bb16924cf099f925351285be42dc3f464724317ca272f81), ([8904, 8900, 8899, 8898, 8897, 8844, 8842, 8835, 8780, 8773, 8771, 6848, 6824, 6794, 6792, 6740, 6725, 6724, 6704, 6698, 6696, 6677, 6676], 0x1abc60c6216d5577fdb6d108770fd5ef0cecb086332c5711c813f99480e77df1d07d9b72927b1195a027354690b6b67c646eb8c18ec19309365980cc1b4bc21a9188cf7bcc6e82d327df96906e8247c7f7fedda8eff754a3587233f4c554c0a061f33222a8427ca17041f6c24e84a7dc08061052c518db634431a8100c03e8a88e6587a2ed77a4bd7c960bad47c0e6789649e2e9761070fdee633a6412163fbe5d3dc268ed583751dca7ddaefbba4a37dfeb3d61834694f4d5cacf9a83049101b72066b99840bb06c4643979f1c7d496b2e25e7ccf95c4f09d74f5c685208b3725d8d7be6712ac3164c43ea43278e883c361b960ee4fd1bba2d9fcf366c7defba0ef5e4f61f98b9fb42934aa8c41dec6a6b1f8056ba71a7b8c82938012d280f020c8d245056e5f0296f678a31a70c708d162bc57eeecc3fceb20fd51702c074555d8e59ab50594e2a7159f0a30b2b7111711308d1fff9d867cc94d85e060e0ef5e06ecc841f9aa575ba08bfe6e7071c0b991781dc825a089350b926e25dc047654598aec7b22ec4cac577f7f6af96e64ef74e90e355ad510b0cd9c00857753c690cdb16fa7de6c5b77e6ae0864f6f89273e40ffed54bdca452d3f9855484d209a95d93b2cfec938596199ff1269b127c58eee2fc90438e1be529c2547541377257c3dce7d3c6f010cbf2fc684e3581b754da8b025a755f6cf86f60878833fb1ee1765bf57dfb6fa0378cdfef1fdddbcb389e9b734c0f34a404c472e6ea8961dc18198b6e82ff8a93b385b19090178f88f53ef1ada5316f5437fba3ce684072f5f7e41e961b436d43b850e161e5cac6d531bae965cb6be0da550d793eb8d9aa4fee666b130de1c1abc9de9421342de038c9ba184b4a5495230599e363235dc86bb6cc70ccff8d90d22a08798f1238272fca311c7b8772363e06f54657c9d8f42c87ef590540f3a091356cc64840ccb3b1b5783280534b41d49f3a6f12e9f68ff67d085fb02c39a9bd9fa095c75b424a2776a7acbf605f4fdb598e462d9f6f74f6d5b7e60e3b86db0dddf231d286e842ff7f2377ab2e3ae3e9187cc8872dd9fea9112983f090ac9ef70c7a23926c5879241c4f4534f8d5a6eac5d460ed12f86a917bb3b5d4d866c25a50c2da4b13fd0f7ef66072069b1198b4eb5919a1152ca104d6c476fab719381d34e66e21190c92ed08ef93ecec2f646bef02f03174d2ce0f452bc3e31b425820a2d33d127a7e43b328dd9f52fd3cc3da03ad69d4debc84fb061ba687398329c567135f84e6cf36daec738e4ece210873fc41b0ef3e3a8af8209f667e0a3af83afaf020bfaad87a13bdeb842992c820ab63c343accab42064d2626b39daf30762fcfa5b390b056536086392ae466f0fc8a251639da4a15807760fa0b8999e736858d32b9bf159b2e1b8237dd515bbb1b42c1d2d8737a39421d0343d32d57cad026c1fe4846dd8b862114d7d182a7ae95ffa19ceb4a906f088346aa596cff1811cc57fadf37b2b03c93ba988fa8207d0367724a9949cc60de4f9ab197fd364892ff3c6af1d424838c14cb2e85282fef463c22ad5f7a7fe1246977d65e7f072da64dc7879b3e0c0e9fd13e5f07bb5a2e9a5b7f01a485d21982d274dc254a33cffd780a0964ae79671bb16924cf099f925351285be42dc3f464724317ca2730c1), ([], 0xc2f8a2c92af5a29736c56874196d39d5de81c2cdc85f7fbbfc6de3e34a165c4c631a1348d648431900f91a24dff8981e5c98cd1379f2f62481125e6b560bf9cd0560ad7878611e43e7ce649ab937d5dbd12e6a9b31c8e3c224c79561d72b3978a8324abb7f99e3d91adf367baebd9994e4bcf6126d4781c3c1abb2b9fe0f055a542394a6c9e77b9eb30724dfff3434806498d5b31dea5adb989b987de63fee9f7420e31dd0f4995d399b83f757c1aa328105f6385d26744cd6ae5eda0eb5a90b732922e70cd60152c5d69131f9347c285f953eb2f3672f1f766a8905dcd6b6b1b3ba46460eccbc5910d875d0676c3605c0bfd98945a6a90b6d8b2e707669665fb4a5779d7d8bb32da8196d4506d8dd34e104c5476547df2c4005225108efd0c97f41eb0d3128cbd591d2a2cdd8eeba113d67744c24904e2b6fe03132968810fdef24613b478e1abe953def6046462f4388c728f7f08e7f70ec509a5689ff77ea03136266cb2ef67f04d5e87e0c950563646d4a26ddb5a4d0a7130ddcbf016abb6ef6ba814989552a3b2fd1b45be750231e6ac906cc4a2f4df9e634fe31d21d7dcc41b0ca31e71a63f4a8f00ae8a5574e0ac0424e9d3a2e61a46fcb994b587df9f55cea183e5fa338157035535a18780685726eae131a4f85b4e3074c667c12f0b2a26dcfa57af449042c9307434850cecc0a45507469915844a61539454ddb53c70e2313f884dcd8b2d6fc708c55bf814c9ba00508cfdcddcc83963d4fafda150024bf9248879be6322dafaade0f4cbec5655bbb26eaeb2f9286fac50d0753393d5a01d1a5f5ea0d70bf356803dcd4171199ce2532173efc50025603f203c1c8ab3d204a22327bbf3be1091db0798ecaa3f2870ff55d224ad840feafef33cf479dc892d2a4291d6e5ea3896af0ee24c58a9164bda34f7b27c0948bd060f5cc38d80110b76a290b74dfc489d63a09692531e362fb9afa2e15c04693738f57f679a5f8c1afc450573d22a6e8d21b1629386b7d3acb1454c5695c46d6e61a6bf5b92cfdaaad4c9b2c03e9c268aecee9b62f953775b65c445e8df31905640bff027ad005df86819dd94fdbec617a12662ab0a07cfde2fae49b1b9cb41043d6055467c28a61fe0eb3240e8ded34120541c90cce57feef749ca269b777772be1d6b2e068c9e4f7337d8f5a9db94a9bf81240f7f60d099105fdd5ba6ad1e65b4b835ed082cf995b306f9ee4ff560746957c722ec9034da8dbca968f3c71d0fd7187e32cb9a39a7cc6ed778044e8b87c0f1f25e6aeca48f40b525947d743d35207d0367724a9949cc60de4f9ab197fd364892ff3c6af1d424838c14cb2e85282fef463c22ad5f7a7fe1246977d65e7f072da64dc7879b3e0c0e9fd13e5f07bb5a2e9a5b7f01a485d21982d274dc254a33cffd780a0964ae79671bb16924cf099f925351285be42dc3f464724317ca272e21)]

def ch_14_208 : List (List ℕ × ℕ) := [([14850, 13442, 12962, 12938, 12930, 11298, 11042, 11026, 11010, 10914, 10802, 10794, 10787, 10786, 10771, 10755, 10578, 10562, 10546, 10531, 10518, 10515, 10514, 10502, 10499, 10322, 10290, 10275, 10262, 10259, 9890, 9386, 9378, 8874, 8866], 0xd14ec344dd169d7731c8690292287a2d7e8b1d6960f26a2865faad8625e9bcd76bdb30bd96ec7f23adf5de2952835f6b6fade3647f1232bfe45a1cd89bfb8423ced02c1d2ef0dc8596b8855576f3cf32abec6e522e684efbce35e2111b061d5a6038fcc5ee2a0337ca6b22613330ee8dcd72c5703adb8bf7616c74d168c24934f512317a6b4a9068dd2a19926b4c0c7e91b49f27d7f34c7cebcf1309839323ded332a8b842d96b54a5373397b0ec0ba28e14dad6a5cf5a685dd99cc112479bc5597b6c89bb64f64dcfe7672d44448de0a14de5ff21bcd9873b238c6473223d6357511d54643965a7f98aba1267b9ff963b2ce930708d141e5102cdf7c8ae3e54c03fd0b37187d336c3caea41f1d48eaa022f0137c4b9ac2e7d8b099c7578c48c74f1d69d20fc1ba3ed46457179c226a2cc30c6e26ac422e0893e9f378bf9160c225dfde2cd9b29d992c2661e3258aab4aae435192be3d651f731405b17c64f33d70933aef2ffb0da7f1ddf5c87ef8028ab885d6fdc191c9ed3ae0edc7ff0a562dcef39bfbc8728123e8494cbf8a50a8c3a9a76ff2a44022836e106065382cfb6232700688b55e19cfe65977f7ae57b3b625e7be9815a5cb5369d7884cae3cf6097b559c93e0917163884f029a335c2b422129d08b113a4bf0c2a19c7eab3161c2f36a891db35fb32380bdffbb866bc7f0a052d974f8f2bab90a81044827b1c7f2d810f8ca0d815fccf371012f12b93e8ee62d5bd010d68b8aa99868d04b9c1b9d6bf572a6296959eaf6ec23a6dd0c22ff3421f25c9558eeb476db95dca690cd059924a7883a9166c0c52b33e8bbb2479e511a7528c22935e835676953ffe5b86e028c8e0ad3265e5e0f06fb11e5acca062d954d66e109d14a9254ad25e6a7ce1377f2cce3e24d9b8ac14c349b3df7253f8bad863c2eac914220a04e45c937f49258c9a6821af9d1faf569e1f1ebd48e8c9f03502954b633989c0435c7303069ee2d6652b3f8c05babeaf82b61853ee5eeadfc25cae45200430a3fd2fa95f3e03c961a15fddf88fe5c3e36f17130c8ef98927c17c6a81ffd22eabc1a467a43df71ddcea57c9724cd85619357880dfec64f1c354f5d58e96daf9a367081d568132800133937ff1489ca5ab10dd6d65aabd284ed22085bcaae132f2cba1e1da5ca34486d3d4a1a734ee8d1e218ebf6fc11c8953f03844645d68935da542aa05bbab5b437769f83b5e78c44d28b92b5a55d0c81f31763bfc8dfb70a47401eca7451a901ac64dd0757b9235606b811dba542d81c48d1576c5a9c656eeaf407bdab340b6968c38069f860a8b510cd0a4562a2e092950bd5f2f1a7d6a9b2a2885be00ef5c1f007ff8234f57b5d4797a9f317acdd17dc7da396bc7d59d1742200fdeafd0dd5f8f64820743173b4746f879e209344e329d5b6bfa1ffc684b1a9c8a68f1ffa03bcc77c9dc56f6efb219c656e7b709460b3bafac05605d9bf5f0cc9115c13b098e9a6a394119e2f7ea3506ca3c7dd12bc8074fe7147cfa0ba26828ed193ee706e01de658846ca0243cd422013c785feb70a828ccb5db36434f2da0a688727e5150bf103d7bb555003331fbffa9ed8417f41d870c2ea964cf92bb2b2e9b1170bcbb3ce6087c2c34b19b952c99357597c9b94fea9d293a6d7fc0912a4bd92fe9debca0da7c550c5897d96558b3d9ffcfb81ce267ba2258bedb8a5e9b4ec0ceb04c9256cdd8c8500ae0206a519ab715ea1ad2e7c4ae78573b56faa13dcf192efc357a1cf4062842f96838370293e75df0ecdf7edfcab7df9ff3bc9e3f7470954616bed11e5858b0f9b7bd58e1bad1e75bc4b7e3449ddcbab0c004ae479c1996a29ecd3bf9c473177c16a43db9fd5b0aa03d489e0ec6235a5e82794b0ba4e6237ef4e0d901d7aa19d161415635551ac79fad527b6b7330fe348b6741edc5c44a7cc997299843be0a5e25d1d5aca5f02b32dc11f4236203cd50304661374a6a4d4262142707b2dbbe5de2b5e7b0583c0d0da66c389a993ac0deae6ace71ad3f826f3dcbc1c26c0b44798d2c1a7c176254b8d959463084080237841720f5638186a5c3df276bb1ebe787ea53ba65ac0d384feb791ff97cdbebc047b21135890459b840dc2fe4dbfb9b86a5b410b79f9288482d501148715496fa6b8f54f7f3e56cafb6f9e8d110c06ae1e4753c37f5cb4df45fbd2886d8fe069d99f9ec6d4c3e34f7f12e8839ee0bbd4a08767ff6d014476c11a80c9c7fbb13aa5673e7c6d61b40ecaad9fcef05170c33aaa1f78b9c635bcdfbc3b8fd7e4df76f0dd59cdf6f66aa5612c66513f603e3e8187c7d1a653d533b7895c89b1e8b499ab0497805504a517b84915c472a540f7f3dd971538c409371027f9faaa25ce60ae3a0998083038c7c52a7901ac0f3f8b31f552b245a66f5c54998043bf0de842ef7f827e2ca02315a8ca7d2a97423efeb835e6d09de35a9adbaa9c379437b624d252a8e9b5acc51bddc8ba657041c9867eed5654bc153cc1992c5bbedaf934f56094fc3e02554a9d899f3bf4ee5ac073ceac010a34acdf1ba2e4359f7cc4219bef731ee6fc7af3b58462f01883ac948428be3704dac4b61526f1284a34af28aceea4a57cc0f3aa2aacdbbfbbb56903d6884b2faa92fa4fafcca9929bb2a777c140306a34ea2907c1fcce0e46fd83455e3e5ec0a5d3065889b10423ae9e67d0c6af7f7c2c066d10dd0703301d7c177984033fdc144c8a92c901cd82e819c906bbe7cbb1b43f7f1c40c2758c7a17cdfc66b1b317be09bc1cd790e373ccbf025b4e31d26413d667fc78067c62e39d2f665a5ae7ea63a3ae6c8dad0c93f4f98e8ef6b2ef39214f99058bcec92aee396cfe5a3d11779c29c1d9242101a0be3c6e1e2c92ca6224dc1c7ddcfa143dfb4e5eb0a21576ab459c2d8b686037656341d2c3b7571fba63473aa6c8748d072036a375fd1ac5f0a306e7dc1c39060498a90d1fa0b42be4473d74266b99d86d252ed57206298eaf1572040d6237647e0e376b10debee37a8092c0643ee375f99a82b645dab7bc6b9cbebbfd11b4a635df9dedd21f81fde8311981470022a019771bd371c3b430d9123aee3b8780b02411bddbbbb710e6e7dde6a48d96edbae44f9e276cb0079d2dd3f998b6398073dd60f74d30ceb95f8e82a126207c0ab9e69ce0a13d4261), ([], 0xb2bad288a97943a202e167a85f644b86bf80db0b38230afe455c626b0cb7f168045a39ac65d41385581e84faab5527769be9900684f151d0069f2ce4b0dc1212466f51de0e9b39cc287148496bb9bd82d66be92ca6f22d7822343997d9eee44475e4f5d338f8ac30f15bea26454d856e2ef771375b7accfc1f4f033e494879bfea81d6c6f0ccf0b9d7be194755b4fe0b7335d342b930fd7f6f9fea945f2b7d12f735f23fb478675b19ec931cfde59fe8ea01b806923df295c1e03ee989aa167c2273d625cfefbe9d9e29be752645e54bb35952090e7a73e88abc25d000288dc28b2daf958c535e11eb2ed639e6f8b11659a8d4014295a7ec4af257cf8567de01f267cd1cb4e0605b1b38363ea90d7f332183f732a1c7ca3788932c050f0d2fec0664d2b7243d084520c6cf7e2b92662dfb5f8e3d154ebbf6f884bd86ce02ee8b083fbb896289c88324c843310ee3c6759f8e2a6e7665b6e16e96f71a5630cd1addfda290bdf2a2746c18020632d40077d198b21768060e5c9aa77a71c80f3105a3d4ae0f796cc0f8ac7b2d0ba67082f549eee6b69c3ef31b74901a7882cc11138273c2f9297c86a757baf97b17257b8e95dc1dc08f461046183d43466e6345d635d5375e196ed475a8176f944fab48c627f8535729aee9bda71fb086a92fad3b1c4e843eff7d2135dde0601cbdb954a0c467b6721af21097fd68a4a1394abeaa2d9c5f1013f830ca06ce8c504ea7dece4c62163bbba2a1b6d95d250037e10cb95cd530a25736c1a766520a1d83a2b8a9899f22a12f470026feedb3adc8c97dc6d54c514fc1d98c2484669554d6af1064bf16653666c829924dd08e84276a9460216ad591bca515c1c64e8db1eb84f6d3e013ac1059cf9b167bca2c00dcef728a1c908d5dfc39b674ad111c0dbd7408db8e9a1c960e3753c1baf7ca3c0c254417d79f666e812a7bc88f86b30fbf27ccca4cdd6454de7a2438d10835a05d5d02b29673b7ed2fe75da264088e090ac0529c1232626924029db409bf1d135f5af4dc2ae8507f3505dc704e19c2398a00c72022c94c4824d9b6f6221b67273e2d398a6fa56758099f9ff25fb6743b8a3da5ba7a0eb0b3da5558a06b838b1cc00dd69e1f5d1ad05562de0b2501752f2e8f837a004d5d425b5e01f1eb152af8450067c5e3014d4ced14af908343430f80c0ff59374da2060e282711ba98d15987c05a0a5d6820c81270f2a1e8f7e7ca84502252f49ffcb1c9f77e9d2fcb11feb7f477aea15efe7c8fe6e4007684d4ba97d4ec017734bde822d6c242d9eaa1faf01aa9502fca1b0bc3f25506d1a82af17158e82dee27b9118f0a12a4dea4c2b8798878ce41a952a3b3c1f2323df0a422d7d72aaff55bc9ad4a32075c0440ff781eea30a761916cd9e7e76abcac7ae41c873c9c705ec1761236425122ec2f34ab88dd8ef93bbdcd0d7f2f9d5884c52612a93d109c4794b5acbaff3f682f8f11c89fe600117833ec2ebaec795d2d210e040cd01a59208d79ab985cd905163dfd1138231db09919f20a5cdc8b58d6697e6bbd2c726eb3767e7dc0eae8f6ac26374eb90de94b4436eaf30719206d38095224c6cc358efffc87de395bafee652a295b665dd5555524cbac6166814bc510144298d323b683a993da57b2e41abb43a4015e64415129dcb6a7adbb3c610762e66564bfc484e375a1dd2271e791ae614b92db3d57d9a5d786f7bd5e2bbe2ef4bfd0c6d82cbb18c07c02c9e42648f46020d4182f773e6b6d1dfc827543150ca8c71db48f70e98a2d60ef7bc622d4e5cbade2e0cdad286c4e767b0a4b4ec8b398b2d51c5ec8a0deaa08b2e8a81b489a270a0c3df8a99c1542b063f2b8836de04e8b7c03d967fb050b4e56623115450a6aec09b208712bf0ca876d4f2ec6286e95d3cde325b117e24b31c23fb935a05cb1588571230a6ab55fde3c1a132a264b205da8f88db5eeccd3fbcf932a6ef19675d34c2adf9330b5d1b49fbc4f817ea5f740d8d2e0f2bb5fedb30553e8e7ea8fa1f53f85a34200c74b9bf6155f51a04e806604d45cbe41b3530c2ba4fb3c9f89fadec31ed3060cffecd27197fc462e0a496c935d595c52c795bf1a46aca58ca95099926afd0ee33eba978238382408abcdcf35083d00da1da4c5f9a11eaa3a10646a766dd3639950aa61401e405eb6bb183f859437b3285338953af1a902095eadb11577d8b26502d1d93ac58b3f5ace10bf524362bd3e4335d4f1a9e2b031bacd9c8ea5eb74b06a4b535e844d3a2bc61153f88fc6a8a174a910c5d9d53dc5e69fec7ab183dc88164b64a7b741bdaf90dec70c160f6a219d79f7366afd2fbfa4499f93247aa0485a53689a1572f8554d6899cabf47b6cbbafd9de887d7c52eb8e2aea4db0e86931a188b8487c5a5665ce81bb3d973fc2acdef3ffb20f369c29278b00a100be4d18ac17f21f4395d1cb20cae9386d373665f7c6e85c020d2162aeb93be8eec90d9a63473aa6c8748d072036a375fd1ac5f0a306e7dc1c39060498a90d1fa0b42be4473d74266b99d86d252ed57206298eaf1572040d6237647e0e376b10debee37a8092c0643ee375f99a82b645dab7bc6b9cbebbfd11b4a635df9dedd21f81fde8311981470022a019771bd371c3b430d9123aee3b8780b02411bddbbbb710e6e7dde6a48d96edbae44f9e276cb0079d2dd3f998b6398073dd60f74d30ceb95f8e82a126207c0ab9e69ce0a13d3f01)]

def ch_14_351 : List (List ℕ × ℕ) := [([14417, 14405, 14401, 14357, 14353, 14347], 0x2745ecc0a6d90d3378da186be849b4794aff1bfc1dfe8d6941b67fa356d6cd5c30290fafbea34f56c1a6ce269de726ddc91b1e5970c36b708ffa5350b460182a8f447c42aaf1a6720633ce3160de967795f0d0ad056c0370a0b65f4d610cb18e9166f94aeae60d1fea3b6a1b4e63b6fdc6c37fd8d1e8b90963ca2fcdae8f651103dbdb7d73615d3f33fe76f782245220111da793f9e215da1cebe140a12330ddb591626c10502f2efb0fdc6ce681209db93ff4da36295c991c76f16d2dd282d87169d58a3bf4d41eaf37e620237c6e7e78ea4fceae041dab9e2206ab06941481e98fadae038fa579d9e07c538e02f9341dd26048a356ad1a9ec6443f0ef524b1e82c2cc6cdfd64eabf388cb02f1696c2902c57c4e50387429f5f5a0c2ad36c005f20f2be28850be17ceb1afbd7d314c97e1cedbac4472f6536ebdeb1e8afa79787b5a89cff23ed3d8c71818c57a9dc714ed70f19b19216046aa1e488ffe407bd10375a43caf28bfd84ef2c1b012f39c660c8a551744d83dbfe5f575e9dbb2480a82cbf4614b6564fa76b9c6ed9941a31f12f789e540c48869288c7dcec022ea5fa581c6819b846eacdca3d8a3f6650120c09a6de3cb48daf549f8e286845b16b7eb77399042fc566616505b41eb7e6c5cf13d4566b38ade054c3210e05e103d0104e2bb09cb1cd6e46afbe9ea50b16b78362c6f39c7beea68f65022ee578f244a77a24a883f7c87ede93c6d0e3e737b0a68ec18cc399a6ce4b2c3bd4d74dd2549df97dfa182e74cd5683b18dc14349efa8710b9621acc834fd02b98f4d9aa3f256cf7cb4f33552112cbe46087911a3), ([], 0x825cb60197cad330fcb80db977ccec2069a04bb666a2c6ea69bfbeead067f12c686b9bccddec938550dd603ffda8ddd9dac9eddf6f19de3eae02be573819ac30ba4e5e2fb838013fbf87c1516d43262ce63de88b5a32424fcd49a6f1cb26497c41cd6f37b097456b265d534fbb8dbced53c80498f0d50214b96809ebfb2bb171ab95fca4a53718520717b048e85b39e7ba26ca1a6d499194ca4c2b038e4de74a28105ec52979a009141f28da67746dad8d0ba69ebaf6880e06a293f3a8967ea5cfb01609b4fd46349d6cd2d3d7c1eac6c3fef448c6a91f02d156c8420382e8f580f1ba1cb0e2f9f3242461e015196354f63f83d1141e15bcff6d4d0fbbd1daf69ab63895210a0e8900102dbd3ba380a1b0cb9ff425ba8b0ff7733d1349715996f346eaeb5cf0d835ca2f17103b9642394557d6eacee7f511c7f096a60d8b1ab0c5ab1514ec2dddb3af7a199ff623ec7f5778355198302e5be9d0a38e17c01c89c0a6194d34adf9c89bbac6b0d1d5803006f07d2c49a4fa307e97dfcbcc5aff656c428fdb7e07bcfeab072188b72c071f95f7c54779c4c9ff859333c2eba5f39c52824f3a9a67e348ae5e17332fea8ffc7c114e3971aa3c875dc2d23179458af44e14334c679423300f749c6162a0b4189819f9665e8e4387f884d79b77ef2f482c430ac2ff90d9f67debcf1882f41eba58ee3f46f016761c4e649ae4f25b678c9eb18f53b79bddbc7c58e6740b0a8a836e16935a5db89cb260e03813d440eb29ccbec3f540367428b2ec55ffd22dac9da3a6ef51a4bbaa55f687017218b5933ac7cbf234c87fc87c82a3e1e223e650e5c72e95af900d0775043f7b4ef388e87cae09a773f02719a805981987d93cfb4ed4597d2f61e58a34ae3bc58095a4a29bd2c7e8c509a5c8a601ce494c288a07229eb5690139a1b6c32def75559489469b4b7ecb264f91b0efb18e1cbc5cb8ae7ca9951c3bed63f9e96595e8c19f295bf741b389aa1757239cbebdefc87b9bd0dea4300a7e1590d8b0a381ab24827ea08a3d1682)]

theorem s1 (a c : ℕ) (h : exts Tb 1 L2 L1 c1 a c = true) : Rng (Done Tb 1 L2) L1 a (a + c) := exts_done h

theorem s2 (a c : ℕ) (h : exts Tb 2 L3 L2 c2 a c = true) : Rng (Done Tb 2 L3) L2 a (a + c) := exts_done h

theorem s3 (a c : ℕ) (h : exts Tb 3 L4 L3 c3 a c = true) : Rng (Done Tb 3 L4) L3 a (a + c) := exts_done h

theorem s4 (a c : ℕ) (h : exts Tb 4 L5 L4 c4 a c = true) : Rng (Done Tb 4 L5) L4 a (a + c) := exts_done h

theorem s5 (a c : ℕ) (h : exts Tb 5 L6 L5 c5 a c = true) : Rng (Done Tb 5 L6) L5 a (a + c) := exts_done h

theorem s6 (a c : ℕ) (h : exts Tb 6 L7 L6 c6 a c = true) : Rng (Done Tb 6 L7) L6 a (a + c) := exts_done h

theorem s7 (a c : ℕ) (h : exts Tb 7 L8 L7 c7 a c = true) : Rng (Done Tb 7 L8) L7 a (a + c) := exts_done h

theorem s8 (a c : ℕ) (h : exts Tb 8 L9 L8 c8 a c = true) : Rng (Done Tb 8 L9) L8 a (a + c) := exts_done h

theorem s9 (a c : ℕ) (h : exts Tb 9 L10 L9 c9 a c = true) : Rng (Done Tb 9 L10) L9 a (a + c) := exts_done h

theorem s10 (a c : ℕ) (h : exts Tb 10 L11 L10 c10 a c = true) : Rng (Done Tb 10 L11) L10 a (a + c) := exts_done h

theorem s11 (a c : ℕ) (h : exts Tb 11 L12 L11 c11 a c = true) : Rng (Done Tb 11 L12) L11 a (a + c) := exts_done h

theorem s12 (a c : ℕ) (h : exts Tb 12 L13 L12 c12 a c = true) : Rng (Done Tb 12 L13) L12 a (a + c) := exts_done h

theorem s13 (a c : ℕ) (h : exts Tb 13 L14 L13 c13 a c = true) : Rng (Done Tb 13 L14) L13 a (a + c) := exts_done h

theorem tf14 (a c : ℕ) (h : segR_filt Tb 14 6 0 66 L14 g14 a c = true) : Rng (fun G => 0 ≤ edgeSum 14 G → edgeSum 14 G ≤ 66 → NoCfg 14 6 G) L14 a (a + c) := segR_filt_sound (by norm_num) (by norm_num) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chain_14_93 : Rng (fun G => 0 ≤ edgeSum 14 G → edgeSum 14 G ≤ 66 → NoCfg 14 6 G) L14 93 94 :=
  rng_one rfl (fun _ _ => chain_done (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 93 0) (N := 0x347154a109f9ecc171a8418be2a5a5d74774f60952fbaee91de1600f0c9e0f13330f9f0b1206515e283163d50b21a8897ff5ea649f92cac6a0d25d21ae2de80936edadf9cd13762e8633fb888f84dff1409ded7fc07f6cb35c42408a02e26c255e7e86510b7d2bb1cd57a18b15e1de6d706169ddc5e46b88e7f003926b4ac4ece7584072c0d667888ce67949bcaefdc24fa564f90306b0c78450e7a3e45e296407b64fe744b5f876aaed9de8e545d89e2ad15ad1410d27770317e542008c81a357b5cde4e4abf171dbd9b689a0885878c406ca79d2265b4e8459234e32506faa3240674a96c8de4946e01078751d25d169739661b52210847798621687d7ab5c626107222d92899128f1f905fe6afbdb665623b7ae95dd26f97089423fc284ec00eec419d29b115aee7104e94125b73d00e319a829e07ac4c7e7f72e60ef564e1cedb1c998f4a48d1f7bf45d954322a6a2db72451fa0ed36be01700e2427014feb6e08009125b01d818968278e892e8898a5ecafc7f13f0d21f92f6ca468e0fd44eb6bb80c572f0b5f312be54ff0e8499d91aaf9988577fc2b128498eae0ff3d7b9c6873419827b5c67e35c793b7f6f7e855e67eb00355bc387ea2a9916ad8f9eb3a53c6f687d20161d22149495a1b2d819a91237a569c9206515efe59d3f58e9ff5adf96da3fa0f8c2909d30cf429d2ceeaa7c1b9a95d412f3d67e586ef0a98daa9555ace93e2ef35fa305507d12fb7322251ce9ff8aca9369e29b4ac104bbb25430357d021f38e8f5c4d6393936de98bdd383a670ec2adef6ddcf0dbe7020959632a97f9adefd790bea653378483ab1a08bfca3f7c74185003567a14bbadeabdef9fafc4f0856c9eea1ea4bc216be51ffdd4a2aa54b5f4e574232b373ac585e80bc0bffa5121a13d9cca386bbd5a557ef4edb07bf181b322d7defe857f40b78834a0666151ccd5e37d60a30800208b2ae2d7c7ffc16950087195ddafc3ed1a90514fde9b53337d87b0019f1fa648828615f24038415b64ff5ff1ba96a84de7649b295e6f76c66eb41342ac30830dd71c700f2d16c25c7358c70a96e3356db0ce393fe93de8e8316ee4661d56bce0d426470816ae2927f3a0fbcd91e268f7a5cd51829b495b6b197ffe23a3c7c58ced0cc8e279226c4d78b8ad0a8a16c847732c7772aefb1ef56c05f4f42ac49f4c0725aa49774298b3c02bc668b6ec65d97a2145e5d5beb013a202f39a0d1966af7d04d13160c86b5a9aacc101f8aaf8fc362c0de791a338388f6df21f33dd7ed302df374457f2c648aa7f173823caf7f180f9023ae87905035f86475882607232380b754d5e23059d8dd7b238f81aec5f627c75a6d79d67596319baf1d371062a29cf6573eee80c7808cca0c6956383ffb129602c5c01b1df17467878f9f580ae0d7a78dcecabc1309d11401a3d2e8bfddc24893012a88bec83fe428c51e4c37170694f8ec0e05d3d9b4e31f6458336bcb8b98b75589e0daebcfff59973cd5162807123f5ad031f3e898ae790cce2f0533e3e5b2c8c6a015c3645d64ac8ec6b255fcf2063f3caf09116a4b5205f143f1ac5e90d4a34c44e99866eb0f897ad44936ad8734ec30b6fcf23a472a4df6567a7e73dea4dc43d44de4482116caff62da0582f6aa89beeac975296e2e01dd6a73ad495294305ee6660e0fcb36488d2e2b4b28455fe895a9e747716f05759ac3ed89737929873bb0b9b7a159d58e95966468f25656f12f2048032442aa240940a4004780ca3ed409d391643ec244ede3cef6448731739ef98ab4903dfa194305d5e8bc9f9f2069a418d09a8258e2d831d25173ba5e4d1dd413792cb447f8f3c8431b22792dcbad4cd614195d9f4f550bba53f0054b17b72b45d0e4a21ecedaca1415dbdb9f37e8fdb760060d50b5f551479d8b384891c2f35923739dc36f0dde357d8ad11c298c5a62f117b086c50869ae85649422f3ec6b628ff8af20ffae56e45da87a205dab85f183a8bc35e71602fabd9e20f79a2b694939291c4190e9a569610f644606c3b85bc29662266d7e6cb866ec55939cabed20d3b2921ae4e46a7c7b517f1544483d31a07ec9d66aa62898fe03944953937f866b8261737065cf3c7ef5828d76b3e460d91c898bf036d2cbece1c25ccdb6f13c7b54a21f321efe8e687751a745196c1a89b9e9bc360eb179cf2b6256dcd44a06caf40d2fa20e46ba14bcd2efdc63d33317ce2493794839e314566211bbb2117156dc48eb269a7e62696eba76a4f85d6ce481d6c4749c18106fb79dcf06dad484a22918d9a795948729ba356bc7df3ab6ef51a9c0cd07e3a7bc87dc7739fb4aceacbbf4bd380b687f7b54b836f1ed4eff31426074a21) (ex := []) (ks := [14497, 14481, 14465, 14401, 13329, 12465, 12433, 11585, 11523, 11521, 11281]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 93 0) (N := 0x1ce5b5740d9d9654bc34ccc12b5c7d703096f0b7a454bdf674551822f1167b8ec9aef9c40d14336c6bcddb6741d207c8317e122d766c1f0d01097c6d4586128239a6e3d27879e4872e3d64f31575fb8735633ca52a852d141890b6e27c883a2290809d51920f5d614dfcb78e49ba658cc2425628a4bacadcf26bfce49f7a3f865a7c1a13375b38f5960cc84b9f85010cc1891c5b116f53dc93e8e35fb7031682bd9a410f8d8ea794020527db03251476dff933fbff5caa76b78ad625b0fae5f3e8097287766c608ae4cab77cfdc2880b60e4db6451c5a9f5bb0f8e1162ebe9bbf9c470a844c76a22be1ee2ab1ca0c2a269aceb53a534e14ef366d7f125b3cd8fd5cbc464cd0f977ce1aacd3b081a4e2c8a607499f617f9966b0ccfd72f9e2deb1ce3addaceee93ee5c25c721a3680047a6af160ae968db428839ea014ea99741c3b4b876e264435f736a76cdac20b9d45eb419c2af12625e8628dd07f4461c281bb4fff0e5d87e974c62b64414c18b382b1b257e0e8bc8e91f8d272ccdf69c9d9f777791f3d02dc8aa16019b61fe34fde380f4eb7dd1e74ccfed9039548cca344ca6dbc48b43c7e503e25d566232e0c926cb545e1f1854365f6e95bc6f117c6df47a7334f7bde61590198913301eb22bb66cf8f6dd294cfda282783a8142e8be2fd41dda9c2616f74e005a18cd0dfd350f18f0ad31d3613bdfba96fe0bd8b6876291f2fdd2db1ea68a575b29d788ac7a2873ee108400af4a7a8515ba7f522ba00b04ff5b55fd852042e2a8c0d1365083a7383fdce3df3ba33847616e5f8cc6f7352b91975650e08be37b18d8d562a589bb653a6c924c27977355ab6fb1de3812305b81e6242e221916c5baf9ea1db6c15464e896d7af0989c2d531b2bf2d88da0d15b77aafabccf106cce783f30728c6f7fe171ab0c093e77b8f5ff9e6e2409237f33202ae4771611b36b917d999f6830ce5bc9d64d3cbfbd4a0df2d3f4e777cedbeb62e5236909741ed9aff7b1bd27a78382cc697ef60bf26ed85185e8556b5268d02c54ce70d5c11096b67c645f1b12be7a87ee3975faaa8b226bdce3e4322b267c6cd9d218a0f26e34fb7503e89bdb89d1908911fff6f952f2658ff2792c4f8b6a3c20e84deb745a4d834f1a7d144296bb2027c003ee56326a3ac2eb2734b1c3d0ddfd1c8581f5c5aa117f862de8681b283c6c9a54afeda8e3d56956d145e8a6361cbd091d7e7a014f2aab2bfd947454e54e6cee153a15d82c76bae5b803a2c6226f0ce958667ec88b0c4dd2926f700ee13bdfc54981c65906a46d1d1828c0414d2c7a2bf49610a9592f494456eaadf9dc5bd0f9e5d84de51c6659166f43d1a92a448a2568b2b84fc1bfdfc7bfa8b18e03b1dcd1a3422970404b3bca2ae9ee054601a1d019eb9bbc70fb3697906264fc14f42fa6945c038d362cdab61327c6e77728214fb7c631bd1e67d7cbd2871eb40b7fc3b4f7bc53861e09d86defbf340d9cb3449c4eee8073a88d57cf09db7811ace0aad962cc52532cd53883b79bf66a4a0854b8c978e0479229fb6e447619a00d9a598b2548cf542e32eee4382a0c1b8e65f517a12609e01f587e16909fe3448d8f943697e8ade7c92bd984bb508330cf110184e4a1ab91c4ca025326665b00da78005932bb3ab25c73561562053a694931d28c9ac54a964261d6200e3fe83c67996fb56ae62bc6885fe8d531ef7d153c8ee9dcd732a0b053a29d6e24aba99aa28a5f8eac31448cb3adf3171f3bd1e3552b51d6df3edb7de59f95aebc1c0a38491a8d2454302e746d7b9229a5a94f14d66c698fd680e501cebe463c0ab9c4f529a2b2d06f4d1799ede28d137a39cf6d3cfa7573bbbae89f39c9a42c7810a7100ef66495c8a15123fa1479dac3c2fdc423907cd435716331d6c1c6c02533e13e4e5f62c2db1091f7d73271e3cd08434f4c53625af4df428572ca76795cad3a05b626600924b228166694f15a5358457ea0e5a1fc627e2c5448a95befb642e200f283fe74330c79bbd01df8da6faec9fb4f15294c83da61f3cb72330643cae765bc5e6ad38f51495d37c573b8856faa295d9376ccb5cdf0c0a056082547e876e55411be2c13ccd30f3b5547e501fb63df82cf5a534b48277b65e23067154fde8ea571a36a76129005078fda22808532d212d94402e0cb757cff9dde19a9fbde017f7c49e58e0dd6dd20a167b599ab7ba9f8c8fc9bbe567fde8c4425a3279d9a2d25341fd9f2530d54829335026cbeb8a79db63ec141c14b587845362aac3658c786d6686a1fc122e26cef7ec8a6dd34247bda3521abc10fb4f447bc3921c51e559a50e671c6897fe54d1b361e3f3ed2e3abe9935be12d98e68ab38fe5532bbf8a1e5c8b1e6fc0c93c2d7e5c6d0d9a0699c42b6a5f08825846d3cbd66352ad5672fec3e76ebfa809b1bda8e977f23992ae6c882e1473ce3d482770acdcc2324edb34f5de3ed9c5878fcfdf5b752bdc3daa323fc1fb1acdb3d12f721acc238b94cb975607664efdfada4fa703de86b518ae211fc37e314ed102940423e97db9c652d08b8037f80f8f169d2320d7fa879e1da4021c0c17368ecf52447b5dba1809174e790872f4a478971b113b5ebc1a0462ed2c79cb6216ceb093d0655c50b3340bcd55ca7a8766ffacf95118e8033096ba96e21f18cfedaf869dd396fcec3a6ed1cf58bd5a27ade2fa7b2587592c2993f6db05a38163466fd02fb70d581b0599c83795aaaea6f1fb8aea665f2161d14a2b1cbdf4d00befec7b485994e473d5f32113d76280fbbe856627dbef46934e5bef62ecf654e1bce040ee85a4f2b57a5eebeac48f872530401ba2cf7c4920341a71b8d53cdf5471f3ab6ef51a9c0cd07e3a7bc87dc7739fb4aceacbbf4bd380b687f7b54b836f1ed4eff31426075181) (ex := [14497, 14481, 14465, 14401, 13329, 12465, 12433, 11585, 11523, 11521, 11281]) (ks := [10625]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 93 0) (N := 0xc72f36570fe70c0871f0482769b9f2483aa12c2e67e9d1188353724226df90c32db2c46213f3f222f914ca46ae0d2ff5e9b08f87a213d03912f756e0abcb634607efb88c112b69b142a51e7385cf955ebbc69affeb094613c3afcc479794c9271bc0c73bb452f507d845fef1508e556c18d0804efe8bcbc6f6237d97239c29f6b9c6efd74fc470504e8818d234291a81910ee5f55a9149be68b686a9175191db75e48475c1e534ff3ac8b615bcb569fe2ccdf90467495b7feae20e6347eb24a7ee49db6e68990ba01c95984629d634379ae7803f13297196f6031fdfd6e1f6af8cd4a3567fd97a495644ea12a3e2724b0b92514e59d8929d71d1097b026854d1b4317ae55cc10f4881e1a897a76ab307b1ea86fdc0d720b56e652228498861a16f1ed14881e7d9a9584ec43edc0232d118662f1c3658bc8f8fa3638776ab326d2c454bfd5002a49dd334b3a7cfd9a9cd3fa80a990091aabefa3f258de1d7ad096be50d4f487601da7f893e1b0567191588eee5d72ec396014c569202c460b6a41686c400de39c99126ef6a4b6fdbedfe69ad2db57f25889b766ec5250a57e10bd48fee27d7bf42c021f10156f287bfa24de5a5f7d44080a14084d058a194b3dc79e8aae20b71649eb9abfede78e2bb32d70ff45abf12836908767a505dea6fd7c7a5f0b5ae50075ed1a9cb1d006cf2587c7af1abb8b4034b46b24411dbca2ea06702bd15314ac500ac61fd8404a66f4a3de7038c42bbae9338b5d3a9f65d3b6957103adcfabc88404dfdce09de6a8338f94c312941037ba87327ca51a7c7dc96f8c67660d94ac775cf0832af9ffe6d3779f5226609b90458037aba163966801929a007d19389ff8c4ddeedc28674caacccd989c07811747f5cca490c32f3955bb7ca265da58ef48d53fe85a53bedc8bfa89c42199a3e120dd425b053dc7f046f01389c7f3b5020e88e4e4a3ae5d0b9911e9122b414cb8d107063909c5b0d08f00b8980863d57fd66e6b776ba35cad518b352ab46cc6e6ddd26e7287f9e8e600a90b876258c576f0f61f2ae362bd099e7a0d33d31f1fe1faaefd19b1363a1c8c1af9ac94e0479d24a9d90bf7a5b1d5d483597cb53815d9b5609603cfe97e2484f677487c6cf3c4b5623b0966e87dff408811a35f705d6e85e97b16c9a62a4820009c93186439d2e210a626ef2f2a30524e045f01f83ab465f7aa162870516480f73196999f20f4d783cfee32aa788b2a941b0537e88212c10323a650d51b52d18a598c83bed5d272a74de99c19915a046845e854bc277dbc987582c877a96fd5ec2dfae26c3d2e5aa89faaf0dbd17de9503f894386050032947ffeaea91ef1ff7286c9b52f50f67e23e5bdaedb873dfdf700ad2f9ea9dfb3dd56cbd4bde56bf5e0ba7d69fe58cc7d5908c5c718d4df170bbb05bc56d0c54be2a82418c2ce15561cf7ce6dcb5b1498cd1f39fa5fad30b70107160b01a8314d99eefb39998f4c2076ea233db1b56bcd25c1f38d3a4695a5d92ad9c6b24db315a493b6e6071320774acda64c988258f11febfa174d0bbeeebf7d7905215887c36c2731b246feb9df669cdd5e9b72c56c68e269d77cf49e2e3d35110344f823f130cd55bb36bfbfc1c463da6b83dd5cf33bb5780eb6caab87304f42e99f04cc82203557678747259de196dbb91b1db40dbff695a973abc5780c4aca52897cd579db9c4493f1e0e84e1251d3df4328ff54d5eed89f2f897d94624a5a37f2ce5c4dea66087cb23ded702c8af6d5708432026af07b5d6354d67e6a2246805cb5862020b2da297894c58b9601d080361a73526e8ec3df1f8ac8b4c3918afb0cb222b2f7a11a279097f47860a3b63121a4e86a7e741026e518dab43f966ff473771ebfc85fa92c069d07a9aabb7ae7e2c2b2ab25b5c5370a93ac7ed608e6abf1afd85db7d5e1fc72aec5f5d6438f67061e42834807203ce2d5750a0bd1e723c5e54aefb58ae8412af1212c1e45191a2b8678822cb798dcb0228838231310e6435dc2d40a5dc0787267005764452557004d5954d0a2c6105833ad3ffab542daf2059913b36f6a058b9a9dfab9e7db1911350699cc595fd54e4eff57ff3d5471dde89c77845c8a868d087c2da7d22f1396dcd498d94c165ba44a3fca144f9cd49d8f1f046989d3e16d28278422875e537ecf48f45c816653894be62f83e254873fd4a1d1b568ccaade2a53614456824d3537db40a32915f189350f1ced2152af17a305e2b7e3d9bf13e80703ea916158e5c55181750231543e616e2045d9f246e0db38a4668f937afc1b341499dc70fcd399ff67373b248da0211c94d2319d040ee1ea8d906de3d485021f88213ca74879fe942ca290f87ca344af9fe272bf0475e63ab035bd5f63ac0d86bfc80412d9f8fbb5a223d5e05612dd072428425c75b13d24c445bbd1d2ebb4f77a5cff3941a1618ed263dd42c464498d91818e9e783a725d9fc9750a213ed710cc8f9cdceb52b3787c94711402e0236667577ee791e4e123c99a7c5bcb26e4d0950ea14de690dc033922babee03b7cd765a33fda79b25f4500f0fd7f885a88410e08a59195dee20144d1ae46b06e380a3eb384c8954d39633f8783708d3992558d7ab3b4a6c8e72be7eace3d89324b48d6c8518788f56bd0e9b9d5a7afeb0a259b0f85ec73171df0a2dad896e49cf535d6f0401ba2cf7c4920341a71b8d53cdf5471f3ab6ef51a9c0cd07e3a7bc87dc7739fb4aceacbbf4bd380b687f7b54b836f1ed4eff31426075021) (ex := [14497, 14481, 14465, 14401, 13329, 12465, 12433, 11585, 11523, 11521, 11281, 10625]) (ks := [10563, 10561, 10499, 10417, 10401, 10385, 10275, 9539, 9537, 9489, 9475, 9361, 9297, 9265, 9235, 8369, 7233, 6465, 6337, 6321, 6305, 6289, 6241, 6225, 6211, 5445, 5397, 5317, 5269]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_last (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 93 0) (N := 0x34743a3a45e90592efe994a86ec4fec2db717c6b17dd48703e5a17acd4100654bf03adf280133523a113f60c9fc621637b349be2fb0a7cd79474f017958013b537b77aa0580a287bb5f22c140239cc9f25ca237b206e6b87ccf22a564d6ccdbff8fbac1671361deae9f7898d105df9595787b4d2c6dfbc54235b3bbe87ff6fc62f8b23e7bf71a0d54e524c2899f54b4e483311a2d9b0e19b89f8d859e3bef03d54e11e05b4ce8bc2bd774a975097078ea6cb677c88a97e9fa13329eb76bb9fb261af93f0c266f6d0e8d04433d32def6f681abb515a0eda5e23c2d4638850324cb629ff9b3db32788637e10c77cb210eb1dd46a2756c0a8b6242fe33038124cd13f94e8588d5a330c6a619b7f9f74d8407214d4abc3768cf9e2ddd5bfa1b95e752c79724b32980a6093f766e39f1550538687de75c1e80efa809f84896aae2184c657fce98c350bc58207234f217f154d5ab85cebae44de6bcb4d846e55dfe7f8d7ba2b959e26fb25db9aed6f0ef493cab29ed1b63f7cf5ab572d682e87406cf76504a5a1cc933e198858501731436a76108becce8f9ef7ccbdc0e4b0d8c6852ef958221844d5f6088060635e59bc2c8bb99584f576241b8aaf944c0b920fc213bfab3f8e289878eb3b9193f1d5bc188b29dabe8da9ac8f9df9b053ee0dc4373f4461baaf564d7e7bb551219bebcbe480656bcf87a077a2b15c35080c82f045b85a9d51f1adc4ef839a25b2dd742f6a2a9caacde91e09c502e204d0834a2c2333b63b61d0944cbfe30514d01874bb7d45400bb7981ace0c2bb4fc974d8894e44f8fdbac761f51d5d0bf2a147cf9808a09f87d216b253994688069de839150901280662c9e99a583fb76e7e8383fe899b63b1d0633c5a2735f4d65b2831d5a876dfc24bcbfd42b83bfb133847d9458e14ea0dec0f6e0c2a96bc0f2b09953b9388292705f7f32ce3343d2648b88a088aff44aae516191187c21ae2c2650999b2832708b7d1d36d9bfca973ae3c907646eff2803db9590cb02da72d9bec3f9de9f8f72ab256fbb306c96ebb047edcb577cb47c20403db9d27b803abb8d676b4035074c9e1762dc86c4a0d0494c813d650020f1953b728860f37ad517dadac6b128801d916aa7db67ccfdcf1103cc6396700d9b661658c5c94e938f331ba032d1c9fb7ce2b292f86544026d04770acf0eb604f1edb5419338229f2b73bca0004635f29c6c37b7db1cf6a551271e003f453a55c96ce61424e2147cfac248f04b9ccfeea4470ff67acd66f3bbb3e085c2da354b761fd22eac882412668cf8bef3ebc3176366a5ee192f06ae46bc9c2416424beafdf03e6ae1b82798967447978de6176352a07d113c8185fdd200d2e20ee34e69f38f46f27191513feb8f961b264ad5749f33be7a64d11f0c528fd998888d7357bdb625204827f5dccdedaed839300c33515b892de1f17c96191ec6ecf7f627aa1d98cdff68dda77f50cc0519bf96ea61fa7e0decc5871a5a4c40b0d26ce9c361e94a60fb3cd209337cfd360e4b1ccf0472f1c8e455c8b2729e615596c15321075b3ec69baa20257ad1ee2bc7692d6f5bdfe3e7ba6eb6de8c90927351a8be3147d78324a3fc707f59418e1d97d1ad3e3073e151fee879eb33f94f40169ce3cbac043d5072bbb0d58cbc9ef240855f9596a272a7ce203dec861277d7d76b1ff37de3871a893955482090fd78f190297a414ad2d8997e7ac528ae06243b7a02275632236333773e339ed2f75640026a5d595d12bbca31db8413e648cd8c98ddd3f8a4c207df4aa6e9326592221d67e39bd07105c09689fd583cae2a01bdb08d55174a271064b7eccad884d2697dbe9584d1573a774a86d5e39819db92e082f88ce0162c3b11130d6e007e31eb91ceec2af6e11e51b7e40730da881e0fb9edd042d95ea5ad1f15846aa480a9a92655aad114538156c0d1bc0cc6d4dcc2a8f5bd23c69fd5a45dc8aa670c201f84b5cecdb824ad37fcd6ef51a9c0cd07e3a7bc87dc7739fb4aceacbbf4bd380b687f7b54b836f1ed4eff31426073a81) (ex := [14497, 14481, 14465, 14401, 13329, 12465, 12433, 11585, 11523, 11521, 11281, 10625, 10563, 10561, 10499, 10417, 10401, 10385, 10275, 9539, 9537, 9489, 9475, 9361, 9297, 9265, 9235, 8369, 7233, 6465, 6337, 6321, 6305, 6289, 6241, 6225, 6211, 5445, 5397, 5317, 5269]) (by norm_num) (by norm_num) (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chain_14_125 : Rng (fun G => 0 ≤ edgeSum 14 G → edgeSum 14 G ≤ 66 → NoCfg 14 6 G) L14 125 126 :=
  rng_one rfl (fun _ _ => chain_done (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 125 0) (N := 0x3858fffb97afc515a18adbab038c9387078261e95a143d69cde4b9e5110dbaf6869d10c42481b52b2373d255280a76b31bc6d22450b2c9fb3063c0beff6f9a85865c5f680fd2faa482f3046b944dd0dcb6194a0df54db2169fdfcff685a3f8db18ea9c724f77199ec5909839a882f737769ed14a83bcb4c11c544a17c4ea833e5573431e101a5e6d173b67adb483641d79033374e7d2658a4d7c6d788b5d0ed2248bb20d16f55a1234703a887b9151109ecbd536bf22e5ea277460873fb5b869a80e75c2919f39394ab48cfcb928a4ebc6fb0fdd459d64af5b69564e070914dbcb1e47a839ea1760e601a0e99eae0a8be4a93165e4aa1bfb95df4dbfb9a4a0a62dc4fde760f7df58c3d03e8577884da8a0f95583f32ae9e8208ec6ade792ed4cd408bc74e5a031a5f0fe0673660edf1ca01ba0eb7ce41e02c8023d2867b4cafd5bc695c290cfff2f7043b5bccc14fd683b9aa41fb614e07c1472e70b07bdc22d0e2975d53ce52e8d3000e6f808c3b153ee73b421751efaf4682cf2b6479cfb4eea4885095a69635a98b0eb8909eeb66209c71b6b4274d20f2923af4ab709f921ad373140acd7df80a8a661a91d4d3338ce3686e34c4f0c09cf8ae1ce3600e30800c83c2a7d830414d4230c55c7098d39267de8c62c70955bccbf76ab8fc0bf21e69a9005549c640714fbd1ad2ce86f733b3a864d26af8ba5c3d7968aa5cdc32f7c76820ecf4ed65068d2a7907fe31b09cf7a39e0b718fea876f0e3ed0d709dd73504cecb40711f3928103d3eda9ab825fd5244225a3ffa988cb41728a860b95add7e7f4825290a73671912d2c898906fbf6ecceeb248c07506ee9bf0253622d4976ef0a7eb4571eafe985348a4a4cf4435a01c7d46fbb57f39995059d17cd7f4fcc11e360027741e52d4011172aa70f289c6db396f2265309cb9931b33f94e101928d2b3d13e9ccba979831ee5eaccbfb6a795663c5c56eee525d8602057f74efa64b438898ddb77f9688f2e3a288ff2af7af56991bd6eeb8c775ed09c0b08e2fe6f3f6cd6786c84d27700ce44588c391b8dd878aeec2d8576b3c0c037c894bfe92839d91502c0016c4d58e5d654f829f759980265cebafd4bf86febc102edc33dccad7e515c33cbd25fd3aae673fcb333b03cdd365cbb74881a751f1f10c3b93263a4e7361dbe984beb180095d21853d27904076d2d28cdd849cb6508e8fc3bc51b2b3047716cfdc4eaadacae5bb8b2cd622a23b27da3686b58ac150494c29d91e6eb13561ef6001eeafc0c93d7ecb4f40cd27d487ae8bcc1407022f340f936fd0b82760e29271767a61ee5aa6d2e1d2f17fd694f2579be40461f913f12c47ef613b23cb4c589d09fcf98a92cb9ad98b347e8642a552b99f1255578a220f3fdcff0277bf4beada054b61bb1bf91ec6ab0152893d790ab555e470c1222b72a858bcaa6858ff8d66aaa88bf43d56fba9a78268cdc144d3fb0b85857a7afd0367724a9949cc60de4f9ab197fd364892ff3c6af1d424838c14cb2e85282fef463c22ad5f7a7fe1246977d65e7f072da64dc7879b3e0c0e9fd13e5f07bb5a2e9a5b7f01a485d21982d274dc254a33cffd780a0964ae79671bb16924cf099f925351285be42dc3f464724317ca272f81) (ex := []) (ks := [10952, 10948, 10944, 10892, 10888, 10828, 10820, 10764, 9922, 9921, 9920, 9859, 9858, 9795, 9793, 9731, 8908]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 125 0) (N := 0x1abc60c6216d5577fdb6d108770fd5ef0cecb086332c5711c813f99480e77df1d07d9b72927b1195a027354690b6b67c646eb8c18ec19309365980cc1b4bc21a9188cf7bcc6e82d327df96906e8247c7f7fedda8eff754a3587233f4c554c0a061f33222a8427ca17041f6c24e84a7dc08061052c518db634431a8100c03e8a88e6587a2ed77a4bd7c960bad47c0e6789649e2e9761070fdee633a6412163fbe5d3dc268ed583751dca7ddaefbba4a37dfeb3d61834694f4d5cacf9a83049101b72066b99840bb06c4643979f1c7d496b2e25e7ccf95c4f09d74f5c685208b3725d8d7be6712ac3164c43ea43278e883c361b960ee4fd1bba2d9fcf366c7defba0ef5e4f61f98b9fb42934aa8c41dec6a6b1f8056ba71a7b8c82938012d280f020c8d245056e5f0296f678a31a70c708d162bc57eeecc3fceb20fd51702c074555d8e59ab50594e2a7159f0a30b2b7111711308d1fff9d867cc94d85e060e0ef5e06ecc841f9aa575ba08bfe6e7071c0b991781dc825a089350b926e25dc047654598aec7b22ec4cac577f7f6af96e64ef74e90e355ad510b0cd9c00857753c690cdb16fa7de6c5b77e6ae0864f6f89273e40ffed54bdca452d3f9855484d209a95d93b2cfec938596199ff1269b127c58eee2fc90438e1be529c2547541377257c3dce7d3c6f010cbf2fc684e3581b754da8b025a755f6cf86f60878833fb1ee1765bf57dfb6fa0378cdfef1fdddbcb389e9b734c0f34a404c472e6ea8961dc18198b6e82ff8a93b385b19090178f88f53ef1ada5316f5437fba3ce684072f5f7e41e961b436d43b850e161e5cac6d531bae965cb6be0da550d793eb8d9aa4fee666b130de1c1abc9de9421342de038c9ba184b4a5495230599e363235dc86bb6cc70ccff8d90d22a08798f1238272fca311c7b8772363e06f54657c9d8f42c87ef590540f3a091356cc64840ccb3b1b5783280534b41d49f3a6f12e9f68ff67d085fb02c39a9bd9fa095c75b424a2776a7acbf605f4fdb598e462d9f6f74f6d5b7e60e3b86db0dddf231d286e842ff7f2377ab2e3ae3e9187cc8872dd9fea9112983f090ac9ef70c7a23926c5879241c4f4534f8d5a6eac5d460ed12f86a917bb3b5d4d866c25a50c2da4b13fd0f7ef66072069b1198b4eb5919a1152ca104d6c476fab719381d34e66e21190c92ed08ef93ecec2f646bef02f03174d2ce0f452bc3e31b425820a2d33d127a7e43b328dd9f52fd3cc3da03ad69d4debc84fb061ba687398329c567135f84e6cf36daec738e4ece210873fc41b0ef3e3a8af8209f667e0a3af83afaf020bfaad87a13bdeb842992c820ab63c343accab42064d2626b39daf30762fcfa5b390b056536086392ae466f0fc8a251639da4a15807760fa0b8999e736858d32b9bf159b2e1b8237dd515bbb1b42c1d2d8737a39421d0343d32d57cad026c1fe4846dd8b862114d7d182a7ae95ffa19ceb4a906f088346aa596cff1811cc57fadf37b2b03c93ba988fa8207d0367724a9949cc60de4f9ab197fd364892ff3c6af1d424838c14cb2e85282fef463c22ad5f7a7fe1246977d65e7f072da64dc7879b3e0c0e9fd13e5f07bb5a2e9a5b7f01a485d21982d274dc254a33cffd780a0964ae79671bb16924cf099f925351285be42dc3f464724317ca2730c1) (ex := [10952, 10948, 10944, 10892, 10888, 10828, 10820, 10764, 9922, 9921, 9920, 9859, 9858, 9795, 9793, 9731, 8908]) (ks := [8904, 8900, 8899, 8898, 8897, 8844, 8842, 8835, 8780, 8773, 8771, 6848, 6824, 6794, 6792, 6740, 6725, 6724, 6704, 6698, 6696, 6677, 6676]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_last (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 125 0) (N := 0xc2f8a2c92af5a29736c56874196d39d5de81c2cdc85f7fbbfc6de3e34a165c4c631a1348d648431900f91a24dff8981e5c98cd1379f2f62481125e6b560bf9cd0560ad7878611e43e7ce649ab937d5dbd12e6a9b31c8e3c224c79561d72b3978a8324abb7f99e3d91adf367baebd9994e4bcf6126d4781c3c1abb2b9fe0f055a542394a6c9e77b9eb30724dfff3434806498d5b31dea5adb989b987de63fee9f7420e31dd0f4995d399b83f757c1aa328105f6385d26744cd6ae5eda0eb5a90b732922e70cd60152c5d69131f9347c285f953eb2f3672f1f766a8905dcd6b6b1b3ba46460eccbc5910d875d0676c3605c0bfd98945a6a90b6d8b2e707669665fb4a5779d7d8bb32da8196d4506d8dd34e104c5476547df2c4005225108efd0c97f41eb0d3128cbd591d2a2cdd8eeba113d67744c24904e2b6fe03132968810fdef24613b478e1abe953def6046462f4388c728f7f08e7f70ec509a5689ff77ea03136266cb2ef67f04d5e87e0c950563646d4a26ddb5a4d0a7130ddcbf016abb6ef6ba814989552a3b2fd1b45be750231e6ac906cc4a2f4df9e634fe31d21d7dcc41b0ca31e71a63f4a8f00ae8a5574e0ac0424e9d3a2e61a46fcb994b587df9f55cea183e5fa338157035535a18780685726eae131a4f85b4e3074c667c12f0b2a26dcfa57af449042c9307434850cecc0a45507469915844a61539454ddb53c70e2313f884dcd8b2d6fc708c55bf814c9ba00508cfdcddcc83963d4fafda150024bf9248879be6322dafaade0f4cbec5655bbb26eaeb2f9286fac50d0753393d5a01d1a5f5ea0d70bf356803dcd4171199ce2532173efc50025603f203c1c8ab3d204a22327bbf3be1091db0798ecaa3f2870ff55d224ad840feafef33cf479dc892d2a4291d6e5ea3896af0ee24c58a9164bda34f7b27c0948bd060f5cc38d80110b76a290b74dfc489d63a09692531e362fb9afa2e15c04693738f57f679a5f8c1afc450573d22a6e8d21b1629386b7d3acb1454c5695c46d6e61a6bf5b92cfdaaad4c9b2c03e9c268aecee9b62f953775b65c445e8df31905640bff027ad005df86819dd94fdbec617a12662ab0a07cfde2fae49b1b9cb41043d6055467c28a61fe0eb3240e8ded34120541c90cce57feef749ca269b777772be1d6b2e068c9e4f7337d8f5a9db94a9bf81240f7f60d099105fdd5ba6ad1e65b4b835ed082cf995b306f9ee4ff560746957c722ec9034da8dbca968f3c71d0fd7187e32cb9a39a7cc6ed778044e8b87c0f1f25e6aeca48f40b525947d743d35207d0367724a9949cc60de4f9ab197fd364892ff3c6af1d424838c14cb2e85282fef463c22ad5f7a7fe1246977d65e7f072da64dc7879b3e0c0e9fd13e5f07bb5a2e9a5b7f01a485d21982d274dc254a33cffd780a0964ae79671bb16924cf099f925351285be42dc3f464724317ca272e21) (ex := [10952, 10948, 10944, 10892, 10888, 10828, 10820, 10764, 9922, 9921, 9920, 9859, 9858, 9795, 9793, 9731, 8908, 8904, 8900, 8899, 8898, 8897, 8844, 8842, 8835, 8780, 8773, 8771, 6848, 6824, 6794, 6792, 6740, 6725, 6724, 6704, 6698, 6696, 6677, 6676]) (by norm_num) (by norm_num) (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chain_14_208 : Rng (fun G => 0 ≤ edgeSum 14 G → edgeSum 14 G ≤ 66 → NoCfg 14 6 G) L14 208 209 :=
  rng_one rfl (fun _ _ => chain_done (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 208 0) (N := 0xd14ec344dd169d7731c8690292287a2d7e8b1d6960f26a2865faad8625e9bcd76bdb30bd96ec7f23adf5de2952835f6b6fade3647f1232bfe45a1cd89bfb8423ced02c1d2ef0dc8596b8855576f3cf32abec6e522e684efbce35e2111b061d5a6038fcc5ee2a0337ca6b22613330ee8dcd72c5703adb8bf7616c74d168c24934f512317a6b4a9068dd2a19926b4c0c7e91b49f27d7f34c7cebcf1309839323ded332a8b842d96b54a5373397b0ec0ba28e14dad6a5cf5a685dd99cc112479bc5597b6c89bb64f64dcfe7672d44448de0a14de5ff21bcd9873b238c6473223d6357511d54643965a7f98aba1267b9ff963b2ce930708d141e5102cdf7c8ae3e54c03fd0b37187d336c3caea41f1d48eaa022f0137c4b9ac2e7d8b099c7578c48c74f1d69d20fc1ba3ed46457179c226a2cc30c6e26ac422e0893e9f378bf9160c225dfde2cd9b29d992c2661e3258aab4aae435192be3d651f731405b17c64f33d70933aef2ffb0da7f1ddf5c87ef8028ab885d6fdc191c9ed3ae0edc7ff0a562dcef39bfbc8728123e8494cbf8a50a8c3a9a76ff2a44022836e106065382cfb6232700688b55e19cfe65977f7ae57b3b625e7be9815a5cb5369d7884cae3cf6097b559c93e0917163884f029a335c2b422129d08b113a4bf0c2a19c7eab3161c2f36a891db35fb32380bdffbb866bc7f0a052d974f8f2bab90a81044827b1c7f2d810f8ca0d815fccf371012f12b93e8ee62d5bd010d68b8aa99868d04b9c1b9d6bf572a6296959eaf6ec23a6dd0c22ff3421f25c9558eeb476db95dca690cd059924a7883a9166c0c52b33e8bbb2479e511a7528c22935e835676953ffe5b86e028c8e0ad3265e5e0f06fb11e5acca062d954d66e109d14a9254ad25e6a7ce1377f2cce3e24d9b8ac14c349b3df7253f8bad863c2eac914220a04e45c937f49258c9a6821af9d1faf569e1f1ebd48e8c9f03502954b633989c0435c7303069ee2d6652b3f8c05babeaf82b61853ee5eeadfc25cae45200430a3fd2fa95f3e03c961a15fddf88fe5c3e36f17130c8ef98927c17c6a81ffd22eabc1a467a43df71ddcea57c9724cd85619357880dfec64f1c354f5d58e96daf9a367081d568132800133937ff1489ca5ab10dd6d65aabd284ed22085bcaae132f2cba1e1da5ca34486d3d4a1a734ee8d1e218ebf6fc11c8953f03844645d68935da542aa05bbab5b437769f83b5e78c44d28b92b5a55d0c81f31763bfc8dfb70a47401eca7451a901ac64dd0757b9235606b811dba542d81c48d1576c5a9c656eeaf407bdab340b6968c38069f860a8b510cd0a4562a2e092950bd5f2f1a7d6a9b2a2885be00ef5c1f007ff8234f57b5d4797a9f317acdd17dc7da396bc7d59d1742200fdeafd0dd5f8f64820743173b4746f879e209344e329d5b6bfa1ffc684b1a9c8a68f1ffa03bcc77c9dc56f6efb219c656e7b709460b3bafac05605d9bf5f0cc9115c13b098e9a6a394119e2f7ea3506ca3c7dd12bc8074fe7147cfa0ba26828ed193ee706e01de658846ca0243cd422013c785feb70a828ccb5db36434f2da0a688727e5150bf103d7bb555003331fbffa9ed8417f41d870c2ea964cf92bb2b2e9b1170bcbb3ce6087c2c34b19b952c99357597c9b94fea9d293a6d7fc0912a4bd92fe9debca0da7c550c5897d96558b3d9ffcfb81ce267ba2258bedb8a5e9b4ec0ceb04c9256cdd8c8500ae0206a519ab715ea1ad2e7c4ae78573b56faa13dcf192efc357a1cf4062842f96838370293e75df0ecdf7edfcab7df9ff3bc9e3f7470954616bed11e5858b0f9b7bd58e1bad1e75bc4b7e3449ddcbab0c004ae479c1996a29ecd3bf9c473177c16a43db9fd5b0aa03d489e0ec6235a5e82794b0ba4e6237ef4e0d901d7aa19d161415635551ac79fad527b6b7330fe348b6741edc5c44a7cc997299843be0a5e25d1d5aca5f02b32dc11f4236203cd50304661374a6a4d4262142707b2dbbe5de2b5e7b0583c0d0da66c389a993ac0deae6ace71ad3f826f3dcbc1c26c0b44798d2c1a7c176254b8d959463084080237841720f5638186a5c3df276bb1ebe787ea53ba65ac0d384feb791ff97cdbebc047b21135890459b840dc2fe4dbfb9b86a5b410b79f9288482d501148715496fa6b8f54f7f3e56cafb6f9e8d110c06ae1e4753c37f5cb4df45fbd2886d8fe069d99f9ec6d4c3e34f7f12e8839ee0bbd4a08767ff6d014476c11a80c9c7fbb13aa5673e7c6d61b40ecaad9fcef05170c33aaa1f78b9c635bcdfbc3b8fd7e4df76f0dd59cdf6f66aa5612c66513f603e3e8187c7d1a653d533b7895c89b1e8b499ab0497805504a517b84915c472a540f7f3dd971538c409371027f9faaa25ce60ae3a0998083038c7c52a7901ac0f3f8b31f552b245a66f5c54998043bf0de842ef7f827e2ca02315a8ca7d2a97423efeb835e6d09de35a9adbaa9c379437b624d252a8e9b5acc51bddc8ba657041c9867eed5654bc153cc1992c5bbedaf934f56094fc3e02554a9d899f3bf4ee5ac073ceac010a34acdf1ba2e4359f7cc4219bef731ee6fc7af3b58462f01883ac948428be3704dac4b61526f1284a34af28aceea4a57cc0f3aa2aacdbbfbbb56903d6884b2faa92fa4fafcca9929bb2a777c140306a34ea2907c1fcce0e46fd83455e3e5ec0a5d3065889b10423ae9e67d0c6af7f7c2c066d10dd0703301d7c177984033fdc144c8a92c901cd82e819c906bbe7cbb1b43f7f1c40c2758c7a17cdfc66b1b317be09bc1cd790e373ccbf025b4e31d26413d667fc78067c62e39d2f665a5ae7ea63a3ae6c8dad0c93f4f98e8ef6b2ef39214f99058bcec92aee396cfe5a3d11779c29c1d9242101a0be3c6e1e2c92ca6224dc1c7ddcfa143dfb4e5eb0a21576ab459c2d8b686037656341d2c3b7571fba63473aa6c8748d072036a375fd1ac5f0a306e7dc1c39060498a90d1fa0b42be4473d74266b99d86d252ed57206298eaf1572040d6237647e0e376b10debee37a8092c0643ee375f99a82b645dab7bc6b9cbebbfd11b4a635df9dedd21f81fde8311981470022a019771bd371c3b430d9123aee3b8780b02411bddbbbb710e6e7dde6a48d96edbae44f9e276cb0079d2dd3f998b6398073dd60f74d30ceb95f8e82a126207c0ab9e69ce0a13d4261) (ex := []) (ks := [14850, 13442, 12962, 12938, 12930, 11298, 11042, 11026, 11010, 10914, 10802, 10794, 10787, 10786, 10771, 10755, 10578, 10562, 10546, 10531, 10518, 10515, 10514, 10502, 10499, 10322, 10290, 10275, 10262, 10259, 9890, 9386, 9378, 8874, 8866]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_last (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 208 0) (N := 0xb2bad288a97943a202e167a85f644b86bf80db0b38230afe455c626b0cb7f168045a39ac65d41385581e84faab5527769be9900684f151d0069f2ce4b0dc1212466f51de0e9b39cc287148496bb9bd82d66be92ca6f22d7822343997d9eee44475e4f5d338f8ac30f15bea26454d856e2ef771375b7accfc1f4f033e494879bfea81d6c6f0ccf0b9d7be194755b4fe0b7335d342b930fd7f6f9fea945f2b7d12f735f23fb478675b19ec931cfde59fe8ea01b806923df295c1e03ee989aa167c2273d625cfefbe9d9e29be752645e54bb35952090e7a73e88abc25d000288dc28b2daf958c535e11eb2ed639e6f8b11659a8d4014295a7ec4af257cf8567de01f267cd1cb4e0605b1b38363ea90d7f332183f732a1c7ca3788932c050f0d2fec0664d2b7243d084520c6cf7e2b92662dfb5f8e3d154ebbf6f884bd86ce02ee8b083fbb896289c88324c843310ee3c6759f8e2a6e7665b6e16e96f71a5630cd1addfda290bdf2a2746c18020632d40077d198b21768060e5c9aa77a71c80f3105a3d4ae0f796cc0f8ac7b2d0ba67082f549eee6b69c3ef31b74901a7882cc11138273c2f9297c86a757baf97b17257b8e95dc1dc08f461046183d43466e6345d635d5375e196ed475a8176f944fab48c627f8535729aee9bda71fb086a92fad3b1c4e843eff7d2135dde0601cbdb954a0c467b6721af21097fd68a4a1394abeaa2d9c5f1013f830ca06ce8c504ea7dece4c62163bbba2a1b6d95d250037e10cb95cd530a25736c1a766520a1d83a2b8a9899f22a12f470026feedb3adc8c97dc6d54c514fc1d98c2484669554d6af1064bf16653666c829924dd08e84276a9460216ad591bca515c1c64e8db1eb84f6d3e013ac1059cf9b167bca2c00dcef728a1c908d5dfc39b674ad111c0dbd7408db8e9a1c960e3753c1baf7ca3c0c254417d79f666e812a7bc88f86b30fbf27ccca4cdd6454de7a2438d10835a05d5d02b29673b7ed2fe75da264088e090ac0529c1232626924029db409bf1d135f5af4dc2ae8507f3505dc704e19c2398a00c72022c94c4824d9b6f6221b67273e2d398a6fa56758099f9ff25fb6743b8a3da5ba7a0eb0b3da5558a06b838b1cc00dd69e1f5d1ad05562de0b2501752f2e8f837a004d5d425b5e01f1eb152af8450067c5e3014d4ced14af908343430f80c0ff59374da2060e282711ba98d15987c05a0a5d6820c81270f2a1e8f7e7ca84502252f49ffcb1c9f77e9d2fcb11feb7f477aea15efe7c8fe6e4007684d4ba97d4ec017734bde822d6c242d9eaa1faf01aa9502fca1b0bc3f25506d1a82af17158e82dee27b9118f0a12a4dea4c2b8798878ce41a952a3b3c1f2323df0a422d7d72aaff55bc9ad4a32075c0440ff781eea30a761916cd9e7e76abcac7ae41c873c9c705ec1761236425122ec2f34ab88dd8ef93bbdcd0d7f2f9d5884c52612a93d109c4794b5acbaff3f682f8f11c89fe600117833ec2ebaec795d2d210e040cd01a59208d79ab985cd905163dfd1138231db09919f20a5cdc8b58d6697e6bbd2c726eb3767e7dc0eae8f6ac26374eb90de94b4436eaf30719206d38095224c6cc358efffc87de395bafee652a295b665dd5555524cbac6166814bc510144298d323b683a993da57b2e41abb43a4015e64415129dcb6a7adbb3c610762e66564bfc484e375a1dd2271e791ae614b92db3d57d9a5d786f7bd5e2bbe2ef4bfd0c6d82cbb18c07c02c9e42648f46020d4182f773e6b6d1dfc827543150ca8c71db48f70e98a2d60ef7bc622d4e5cbade2e0cdad286c4e767b0a4b4ec8b398b2d51c5ec8a0deaa08b2e8a81b489a270a0c3df8a99c1542b063f2b8836de04e8b7c03d967fb050b4e56623115450a6aec09b208712bf0ca876d4f2ec6286e95d3cde325b117e24b31c23fb935a05cb1588571230a6ab55fde3c1a132a264b205da8f88db5eeccd3fbcf932a6ef19675d34c2adf9330b5d1b49fbc4f817ea5f740d8d2e0f2bb5fedb30553e8e7ea8fa1f53f85a34200c74b9bf6155f51a04e806604d45cbe41b3530c2ba4fb3c9f89fadec31ed3060cffecd27197fc462e0a496c935d595c52c795bf1a46aca58ca95099926afd0ee33eba978238382408abcdcf35083d00da1da4c5f9a11eaa3a10646a766dd3639950aa61401e405eb6bb183f859437b3285338953af1a902095eadb11577d8b26502d1d93ac58b3f5ace10bf524362bd3e4335d4f1a9e2b031bacd9c8ea5eb74b06a4b535e844d3a2bc61153f88fc6a8a174a910c5d9d53dc5e69fec7ab183dc88164b64a7b741bdaf90dec70c160f6a219d79f7366afd2fbfa4499f93247aa0485a53689a1572f8554d6899cabf47b6cbbafd9de887d7c52eb8e2aea4db0e86931a188b8487c5a5665ce81bb3d973fc2acdef3ffb20f369c29278b00a100be4d18ac17f21f4395d1cb20cae9386d373665f7c6e85c020d2162aeb93be8eec90d9a63473aa6c8748d072036a375fd1ac5f0a306e7dc1c39060498a90d1fa0b42be4473d74266b99d86d252ed57206298eaf1572040d6237647e0e376b10debee37a8092c0643ee375f99a82b645dab7bc6b9cbebbfd11b4a635df9dedd21f81fde8311981470022a019771bd371c3b430d9123aee3b8780b02411bddbbbb710e6e7dde6a48d96edbae44f9e276cb0079d2dd3f998b6398073dd60f74d30ceb95f8e82a126207c0ab9e69ce0a13d3f01) (ex := [14850, 13442, 12962, 12938, 12930, 11298, 11042, 11026, 11010, 10914, 10802, 10794, 10787, 10786, 10771, 10755, 10578, 10562, 10546, 10531, 10518, 10515, 10514, 10502, 10499, 10322, 10290, 10275, 10262, 10259, 9890, 9386, 9378, 8874, 8866]) (by norm_num) (by norm_num) (by decide +kernel))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chain_14_351 : Rng (fun G => 0 ≤ edgeSum 14 G → edgeSum 14 G ≤ 66 → NoCfg 14 6 G) L14 351 352 :=
  rng_one rfl (fun _ _ => chain_done (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 351 0) (N := 0x2745ecc0a6d90d3378da186be849b4794aff1bfc1dfe8d6941b67fa356d6cd5c30290fafbea34f56c1a6ce269de726ddc91b1e5970c36b708ffa5350b460182a8f447c42aaf1a6720633ce3160de967795f0d0ad056c0370a0b65f4d610cb18e9166f94aeae60d1fea3b6a1b4e63b6fdc6c37fd8d1e8b90963ca2fcdae8f651103dbdb7d73615d3f33fe76f782245220111da793f9e215da1cebe140a12330ddb591626c10502f2efb0fdc6ce681209db93ff4da36295c991c76f16d2dd282d87169d58a3bf4d41eaf37e620237c6e7e78ea4fceae041dab9e2206ab06941481e98fadae038fa579d9e07c538e02f9341dd26048a356ad1a9ec6443f0ef524b1e82c2cc6cdfd64eabf388cb02f1696c2902c57c4e50387429f5f5a0c2ad36c005f20f2be28850be17ceb1afbd7d314c97e1cedbac4472f6536ebdeb1e8afa79787b5a89cff23ed3d8c71818c57a9dc714ed70f19b19216046aa1e488ffe407bd10375a43caf28bfd84ef2c1b012f39c660c8a551744d83dbfe5f575e9dbb2480a82cbf4614b6564fa76b9c6ed9941a31f12f789e540c48869288c7dcec022ea5fa581c6819b846eacdca3d8a3f6650120c09a6de3cb48daf549f8e286845b16b7eb77399042fc566616505b41eb7e6c5cf13d4566b38ade054c3210e05e103d0104e2bb09cb1cd6e46afbe9ea50b16b78362c6f39c7beea68f65022ee578f244a77a24a883f7c87ede93c6d0e3e737b0a68ec18cc399a6ce4b2c3bd4d74dd2549df97dfa182e74cd5683b18dc14349efa8710b9621acc834fd02b98f4d9aa3f256cf7cb4f33552112cbe46087911a3) (ex := []) (ks := [14417, 14405, 14401, 14357, 14353, 14347]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_last (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 351 0) (N := 0x825cb60197cad330fcb80db977ccec2069a04bb666a2c6ea69bfbeead067f12c686b9bccddec938550dd603ffda8ddd9dac9eddf6f19de3eae02be573819ac30ba4e5e2fb838013fbf87c1516d43262ce63de88b5a32424fcd49a6f1cb26497c41cd6f37b097456b265d534fbb8dbced53c80498f0d50214b96809ebfb2bb171ab95fca4a53718520717b048e85b39e7ba26ca1a6d499194ca4c2b038e4de74a28105ec52979a009141f28da67746dad8d0ba69ebaf6880e06a293f3a8967ea5cfb01609b4fd46349d6cd2d3d7c1eac6c3fef448c6a91f02d156c8420382e8f580f1ba1cb0e2f9f3242461e015196354f63f83d1141e15bcff6d4d0fbbd1daf69ab63895210a0e8900102dbd3ba380a1b0cb9ff425ba8b0ff7733d1349715996f346eaeb5cf0d835ca2f17103b9642394557d6eacee7f511c7f096a60d8b1ab0c5ab1514ec2dddb3af7a199ff623ec7f5778355198302e5be9d0a38e17c01c89c0a6194d34adf9c89bbac6b0d1d5803006f07d2c49a4fa307e97dfcbcc5aff656c428fdb7e07bcfeab072188b72c071f95f7c54779c4c9ff859333c2eba5f39c52824f3a9a67e348ae5e17332fea8ffc7c114e3971aa3c875dc2d23179458af44e14334c679423300f749c6162a0b4189819f9665e8e4387f884d79b77ef2f482c430ac2ff90d9f67debcf1882f41eba58ee3f46f016761c4e649ae4f25b678c9eb18f53b79bddbc7c58e6740b0a8a836e16935a5db89cb260e03813d440eb29ccbec3f540367428b2ec55ffd22dac9da3a6ef51a4bbaa55f687017218b5933ac7cbf234c87fc87c82a3e1e223e650e5c72e95af900d0775043f7b4ef388e87cae09a773f02719a805981987d93cfb4ed4597d2f61e58a34ae3bc58095a4a29bd2c7e8c509a5c8a601ce494c288a07229eb5690139a1b6c32def75559489469b4b7ecb264f91b0efb18e1cbc5cb8ae7ca9951c3bed63f9e96595e8c19f295bf741b389aa1757239cbebdefc87b9bd0dea4300a7e1590d8b0a381ab24827ea08a3d1682) (ex := [14417, 14405, 14401, 14357, 14353, 14347]) (by norm_num) (by norm_num) (by decide +kernel))))


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_checked : Cov 14 L14 ∧
    (∀ M ∈ L14, isTF 14 M = true) ∧
    (∀ M ∈ L14, 0 ≤ edgeSum 14 M → edgeSum 14 M ≤ 66 → NoCfg 14 6 M) :=
  ⟨(cov_step (by norm_num) (by decide +kernel : L13.length = 221) ((s13 0 30 (by decide +kernel)).trans
    ((s13 30 30 (by decide +kernel)).trans
    ((s13 60 30 (by decide +kernel)).trans
    ((s13 90 30 (by decide +kernel)).trans
    ((s13 120 30 (by decide +kernel)).trans
    ((s13 150 30 (by decide +kernel)).trans
    ((s13 180 30 (by decide +kernel)).trans
    (s13 210 11 (by decide +kernel)))))))))
    (cov_step (by norm_num) (by decide +kernel : L12.length = 106) ((s12 0 35 (by decide +kernel)).trans
    ((s12 35 35 (by decide +kernel)).trans
    ((s12 70 35 (by decide +kernel)).trans
    (s12 105 1 (by decide +kernel)))))
    (cov_step (by norm_num) (by decide +kernel : L11.length = 46) (s11 0 46 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L10.length = 25) (s10 0 25 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L9.length = 14) (s9 0 14 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L8.length = 9) (s8 0 9 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L7.length = 6) (s7 0 6 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L6.length = 4) (s6 0 4 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L5.length = 3) (s5 0 3 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L4.length = 2) (s4 0 2 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L3.length = 1) (s3 0 1 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L2.length = 1) (s2 0 1 (by decide +kernel))
    (cov_step (by norm_num) (by decide +kernel : L1.length = 1) (s1 0 1 (by decide +kernel))
    (cov_one)))))))))))))),
  by
    have h : L14.all (isTF 14) = true := by decide +kernel
    exact List.all_eq_true.mp h,
  Rng.mem ((tf14 0 15 (by decide +kernel)).trans
    ((tf14 15 15 (by decide +kernel)).trans
    ((tf14 30 15 (by decide +kernel)).trans
    ((tf14 45 12 (by decide +kernel)).trans
    ((tf14 57 1 (by decide +kernel)).trans
    ((tf14 58 10 (by decide +kernel)).trans
    ((tf14 68 11 (by decide +kernel)).trans
    ((tf14 79 5 (by decide +kernel)).trans
    ((tf14 84 6 (by decide +kernel)).trans
    ((tf14 90 1 (by decide +kernel)).trans
    ((tf14 91 2 (by decide +kernel)).trans
    (chain_14_93.trans
    ((tf14 94 11 (by decide +kernel)).trans
    ((tf14 105 15 (by decide +kernel)).trans
    ((tf14 120 5 (by decide +kernel)).trans
    (chain_14_125.trans
    ((tf14 126 15 (by decide +kernel)).trans
    ((tf14 141 15 (by decide +kernel)).trans
    ((tf14 156 15 (by decide +kernel)).trans
    ((tf14 171 15 (by decide +kernel)).trans
    ((tf14 186 15 (by decide +kernel)).trans
    ((tf14 201 7 (by decide +kernel)).trans
    (chain_14_208.trans
    ((tf14 209 15 (by decide +kernel)).trans
    ((tf14 224 15 (by decide +kernel)).trans
    ((tf14 239 8 (by decide +kernel)).trans
    ((tf14 247 10 (by decide +kernel)).trans
    ((tf14 257 1 (by decide +kernel)).trans
    ((tf14 258 15 (by decide +kernel)).trans
    ((tf14 273 15 (by decide +kernel)).trans
    ((tf14 288 15 (by decide +kernel)).trans
    ((tf14 303 15 (by decide +kernel)).trans
    ((tf14 318 15 (by decide +kernel)).trans
    ((tf14 333 15 (by decide +kernel)).trans
    ((tf14 348 3 (by decide +kernel)).trans
    (chain_14_351.trans
    ((tf14 352 1 (by decide +kernel)).trans
    ((tf14 353 15 (by decide +kernel)).trans
    (tf14 368 2 (by decide +kernel)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)⟩

end OpenTarget

open OpenTarget in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H3_R1.H1 := by
  intro C hC hm h7 ha h6 v hv W D hDtf hCD hDsupp hDmax hlo hhi
  by_contra ho
  obtain ⟨c14, htf14, hg14⟩ := all_checked
  have hcW : (nonN C v).card = 14 := by have := nonN_card C v; omega
  have hWeq : W = nonN C v := rfl
  have hGoalD : Goal D (nonN C v) 14 L14 := by
    refine c14 D (nonN C v) hcW (tri_of hDtf) ?_ ?_
    · rintro ⟨h, h1, h2, h3⟩
      refine ho (occ_of ⟨fun i => if i < 10 then h i else v, ?_, ?_⟩)
      · intro i hi j hj hij
        dsimp only at hij
        split_ifs at hij with a b b
        exacts [h1 i a j b hij,
          absurd hij (Finset.mem_filter.mp (h3 i a)).2.1,
          absurd hij.symm (Finset.mem_filter.mp (h3 j b)).2.1, by omega]
      · rintro i j ⟨hi, hj, hij, hb⟩
        dsimp only
        split_ifs with a b b
        · intro hadj
          exact h2 i j ⟨a, b, hij, hb⟩ (hCD _ (h3 i a) _ (h3 j b) hadj)
        · exact fun hadj => (Finset.mem_filter.mp (h3 i a)).2.2 hadj.symm
        · exact (Finset.mem_filter.mp (h3 j b)).2.2
        · exact C.irrefl
    · intro J hJW hJind
      have hvJ : v ∉ J := fun h => (Finset.mem_filter.mp (hJW h)).2.1 rfl
      have hCind : C.IsIndepSet ((insert v J : Finset (Fin 21)) : Set (Fin 21)) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact (Finset.mem_filter.mp (hJW hy)).2.2
        · exact fun hadj => (Finset.mem_filter.mp (hJW hx)).2.2 hadj.symm
        · exact fun hadj => hJind x hx y hy (hCD x (hJW hx) y (hJW hy) hadj)
      have := ha (insert v J) hCind
      rw [Finset.card_insert_of_notMem hvJ] at this
      omega
  obtain ⟨M, hM, f, hBaseD, hMem⟩ := hGoalD
  have hES : ((nonN C v ×ˢ nonN C v).filter (fun p => D.Adj p.1 p.2)).card = edgeSum 14 M :=
    maxTF_edgeSum hcW hDmax hBaseD hMem (htf14 M hM)
  have hNo : NoCfg 14 6 M := hg14 M hM (hES ▸ hlo) (hES ▸ hhi)
  have hBaseC : Base C 14 (rowsOf M 14) f :=
    ⟨hBaseD.inj, fun i hi j hj hij hb hadj => hBaseD.nadj i hi j hj hij hb (hCD _ (hMem i hi) _ (hMem j hj) hadj)⟩
  have hFit : Fit C v 14 M f := by
    have hImg : (Finset.range 14).image f = nonN C v := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact hMem i (Finset.mem_range.mp hi)
      · rw [Finset.card_image_of_injOn (fun i hi j hj h =>
          hBaseC.inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h),
          Finset.card_range, hcW]
    refine ⟨hBaseC.inj, fun x => ⟨fun hx => ?_, ?_⟩, fun i hi j hj hadj => ?_⟩
    · have : x ∈ (Finset.range 14).image f := hImg.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp this
      exact ⟨i, Finset.mem_range.mp hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp (hMem i hi)).2
    · by_contra hnb
      have hb : M.testBit (14 * i + j) = false := by cases h : M.testBit (14 * i + j) <;> simp_all
      have hij : i ≠ j := fun h => by subst h; exact C.loopless.irrefl _ hadj
      exact hBaseC.nadj i hi j hj hij (by rw [testBit_rows hi hj]; exact hb) hadj
  exact ho (occ_of_noCfg hC hm h7 ha (fun w => hv.symm ▸ h6 w) hv hNo hFit)
