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
  0x410236758a9a1243607589204316758a9542136078a9102436758a9624130758a9761243058a9712436058a9024316758a9762431058a9524136078a9724316058a9832416075a9a9876543210824163075a9a2413607589,
  0xfff630f370ffff2133a0fffff04240fffff04210ffffff3170ffffff2250ffffff4210ffffff32a0fff510f3a0fff63043e0fffff263a0ffff420260fffa90f3a0fffa50f340ffff504310ffff4203b0fffff103b0fffff403a0fffff21270fffff042b0ffff3012c0fffa92f3a0ffff302310fff4210310fff7426380ffff4132a0ffff423240ffff426270ffffff3140ffff3013c0ffff2102a0ffff7462a0fffff12270fffff642a0fffff21230ffff210340ffff4103f0ffff3122a0fff7301360fffff21200fffff17380ffff413200ffff6342a0ffffff3250fffff462a0ffff721360ffff4262b0fffff121a0fffff211a0fff6302370fffff40140fffa93f380fff65043e0ffff413370fff4210370ffff2132a0ffff426220ffff304270fff6302340ffff6542b0ffffff2110ffff502310fffff25350ffffff31e0ffffff2140fff870f310ffff813370fff65343b0ffff2103a0ffff532210fffff21240fffff022d0fffff212a0ffa830f400ffa986f400ffa875f400ffa960f470ff73201440ffff3013a0ffff426350ffffff8310ffff420320ffff721240fffff32240fffa96f3b0ffff5022b0ffa870f410fff7301440fffa87f300fff510f340fff6502330fff65023e0fffa91f300fff850f340fff5312350fff7201340fff5304360ffff426370ffff5043b0fffa94f300fff650f3b0ffff50f340fff51023a0ffffff3110fff6502370fff5304340ffff5023e0fffff622a0fffff13200ffff5043a0fffff261a0ff65302440f76543f521fff8423310ffffff7321fffff13150ffffff4170fffa98f3e0fff4210340ffff4263a0ffa950f400fffa98f310fff871f300ffff420300fff7321340fff63123a0ffff731200ffff76f221fffff322a0ffff420240fffa97f300ffff420310ffff721250ffff7212f0ffff721260ffff4202a0fffff132c0fffff31250fffff402a0ffffff1200ffffff1240fffa90f370fff6502340fff74263b0ffffff63a0fff7426300fffff453c0ffffffa300ffa873f400ffa631f400ffa530f440ff653044b0fffff67360ffffff1270fffa85f310fffa90f300ffff823230ffff420210fffa98f3a0ffff420350fff5302340ffff4203a0ffff426300ffff843210ffff4132d0ffff426250ffff4262a0fffff13250fffff31270fffff31200ffffff1260fff65043b0ffff504240ffff426200ffff304240fffff13270fffff262a0fffff311a0ffffff1140ffffff1170ffffff3150ffffff31a0fffa96f300ffff813310ffff731300ffff301210ffff504210fffff13240fffff40210fffff451c0fff65023b0fff7426340fffff40260ffff532240ffffff3200fffff202d0ffffff1110fff73013c0fff6304370ffffff3100fffff101b0fffff25150fffff201d0ff7654f421fffa70f340ffff4253c0fffff312a0fffff132a0fffa96f3e0fffa93f3e0fffa30f300fff875f310ffff76f321ffffa9f2e0ffffa8f210ffff210270ffff746240fffff012b0ffffff0270fffff17180ffff617390fff530f340ffff301270fff7301400ffff731240fffff67160ffffff1150ffa875f4c0fff750f340fff7321300ffff726360ffff4102f0fffff25250fff7301410fffa90f340fff875f3c0ffff502240ffff4252c0fffff76260fffff31210fffff17280fffff452c0fffff13210fffff102b0ffffff62a0ffffff5250ffffff5150ffffff61a0fffa83f4a0ffa750f440ffa860f430ffff731360ffff731350fff7301340fffff38330ffff813210ffffff11a0ffff726260ffffff0170fffa93f300fff7301300fff765f321ffff617290fffff67260fffff38230ffffffa200ffffff8210ffffff7221ffffff7240fffff76160fffff38130ffffff7121ffffffa100ffffff7140ffffff8110fffff6f142fffff7f1c2fffff5f142fffffff102fffff4f102fffff0f142fffff7f142fffff6f102fffff5f1e2fffff0f172fffff0f102fffff5f182fffff9f102fffff8f102fffff7f102fffff8f112fffff5f102fffff1f1e2fffffff123fffff3f102fffff2f102fffff6f123,
  0x5761d40f10ab49259619304f1b01a21500170da0ba1b44761551541e44044124140ad1c61c303e02b1041831484b64e30a600f0860d207e1c21824c311c58015605e1900974814e808e08f0aa0d603548e0ac00741d49506505d05903a04d05117019202542811f0d01844290134521110311e809e13210a0d804b41641c1f45564801b10f55614430cd45641e05518a0b00471d018548802442012907a1a80d11190c54a814942a40846a44206e0781204000b80c40ea1f205b0361a31e10761c107c13648b0b61961e24c619c1e00534690960c247249651618608d0c909c06a0850320570b503708b0b102a1231a007405a4cb46b1b50dc02d1631881130b40ca01a02601e00319509d06b49d0a506c0190680c616204901b09a10901509215200e19103c00d11505c0e90691140160234a008c0910a41160635490c80e114001d0e200b04e05202c02e46204308240911210201c1610560d41c00450a90460e00cf0110050e80a30290640341050950280900b208400c0061100141800501000990720980cc08314108a05804c0444940621811220a800a1420c00600411031010a20660700181601211a10940a104a0201940540a00480210220610c1089038081088030042012080040001009008002010004000,
  314,
  0x1c963834be1f1c86383c4a3805461f04303814d61f007828000c27086c1f023c170944340c96213c90210c781f18641ff0544e0018311c52211c462100d63100f21800e2181c184f14521f04544e010419187e1f30e61f08103304441f00ca18151a1f08063330a81e0000f700002f040882191a1f3c983800583200040e18b4330038312cfe1f001a3200ac171e3c38040e1d04101e0c2a350c96200c1835007e17040e3504241e18782000b6180000d0082a1e0c4a200c2c1e00ae1804041f0088181c782118162004441e1c862101b2181c90210544340c0838000097004e1808741e0024171c28380c262058544e10be1f10321f003e160c7e1f142c1f107e1f0c141f000410008c1904121f00101528544e000812281e1f000050142a4e141e1f0c1e1f0060160ca81f201a1f38544e045e1f08321f18521f04601f18361f018e1674321f04044010081f08101f0c284f04047838be1f186c1f01e01600be1734521f301a1f0000b308241e102c1e00021a00085110241e0000ac1c4a2008981f005232000827002c180000ee34321f006c180020183cae2104781f3c862100d21804321f0c6c1f003416147e1f00c0193c0a210056310c103514281f0000ab0c121f0cb41e1c90383c9038040c8018101f0c1a400408410c181f0c4a38040c7b1c042004141f18d61f0c0640040640024816007e160c30380412200cac1f0c0a1f000ca30cfe1f001c19201e1f140a1f14121f007e1919461f0028161c122108b41e70544e10401d005e1802481700000d046c1f00b01718f61f001e3204de1f18de1f3c24213c362004106508122014ac1f0c4c20002c19000a04005e1908842008042008101e0c281f08ac1c08081c0406210c062118141f0c0e3818281f0c0c3800d0180c0c2110141f1c2a2000aa170c122000b41804061f000a32008a1708061f00ae310078310000d6003e3118181f00221700002404b41e0008ec08781f0c04210000671c183510781f146c1f10101e00121600000804361f20881f0cbe1f004a17000010000607009e1600b416013831004a320408380c26380000440408210c062000007a0c042004022010ac1f08ac1f00065f04be1f000860387820040e1f080e1e085e1f100a1f004c180026170004020008040002171c14200000f8040e3b00741600004800fe161c26213c2621180a1f00be1614321f000831081a1f0c401d101e1f00de1600b816003e1710281f04281f1c24200c78200c8638001e16009018000029001816040421006632104c1d00801600d818000e320c4c1d1c0a2104024a00000c081e1f021a1800d816009617087e1f10181f080a1f08be1f00da610c308304087b1c0a3808081f01161911461f010018002a18043021014618040c2000007d0018320012320c0a210096180c7821040221041040040e40002a260c283800b2170032180c022000f019000a17084c1d00002700781700006204521f0c2421080e1d000a1604103504081f00005d040e3800981800d61800e01708141f08521f00861918042000f4180874200000b20c1a2000000f1c1a20040a1f0008190000a9001a1608281f083e1f01e61800041900ac180c14200002160c30210c262100981704083b0000f9008432005e160000a7004a160046170044160c0a3800084d0010320074180c0c20002819000069040e20040c3800781900541800001b00aa1800004a04181f00143200581800501800006a00003c047e1f0038180012260c1020004a180c082100041700063200000700fe1808181f008416000c170c0e20005032043e1f00002b040c21000c18040420000416044c1d000e1600221800a01800741900000e00081700000b00082600521800182600004700083200161900243104062000de1800301900be18005c1600e018000060000616000218000005002a16001016004019007e18001018000006000e18003e1800241804102000041a00542600041800004100121800061800841800000200000900004d00000400781600141600002300281800005e008018000001003418005a18003616002416002e1800005f00003b000000000e19001a18001e18001818005a1600001a000a18000818004c19000022001418007818003618)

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

def c7 : List ℕ := [0x348d0024, 0x44d6122580000010001, 0x7542c0100010001, 0x4c5e000010001, 0x2b80b158f770400010001, 0x9814e5982a8c0500010001]

def c8 : List ℕ := [0x6ce6aa872f0000010001, 0xa8c0100010001, 0x5dc00003c0d0024, 0x300010001, 0x2755dcf17347dd5e6ae26115b325e56dc63ade906e6f8c6ef1c4d8a09ff500010001, 0x64669dee317b6c70defc8c71a4a0600010001, 0x2a1056628400010001, 0x138da9cb8f700010001, 0x62b07a6c4addf27875fc0c00010001]

def c9 : List ℕ := [0x19d3a09d0044, 0x519d0024, 0x519d0024, 0x10001, 0x96788b679a6cecaeb32ed381ea7661cc63e62f67941690400010001, 0x6c40e32ac14c553dda2fb90f8c563368726dc227a362abdd9430b7a400010001, 0x4107a70e864bc07542ab66d868300010001, 0x2c228a3a80f2ae368f821ea500010001, 0xc00010001, 0x4e8fa346ba100010001, 0xa26ca72b00438d0024, 0x41eb1000010001, 0x1bae112aeb488cf378b5200010001, 0x53c49ba8127b6ffa185701500010001]

def c10 : List ℕ := [0x744d0024, 0x181dc520fd9794b628debf4679425716b2c2922275bf0906893300010001, 0xa5ff2fc905c237f13cea3f615836105158696d34800010001, 0x5020e3a73ce3e1e4337a398e3404e7695ab4b00010001, 0x79a531583cb308d9ba7ad336e9caefb800010001, 0xc10af907d821817d60b19987bb118d20f90f38300010001, 0x4ebc793e7eba1364333fe277970d5bdb1a740800010001, 0x3282cf06e6437dc9a6a2fe9f8466fdc13ed24b010700010001, 0x100e6fc5958c8ab9a910a00010001, 0xf267f1edabec4c43bd0c11106609753374cea87de7335a75727d9877350cf484780b82ed4c1000010001, 0x102435070d8436fab03a00708d0024, 0x4c4139c7484ddb00708d0024, 0xa8cd0024, 0x12c0d0024, 0x134fd9004a286000d0044, 0x1300010001, 0x10380f35078d7db663b3e7474888682b2b21400010001, 0x243f9a75ff8d760f117b80dac4200010001, 0x7636cfe7309c6221b6f88d130c51b5e91e1b0cad5e79c91c00010001, 0xd8de6c50b0845c238e53361e8de1b186e1c73782b00010001, 0x244141f00010001, 0x552db117f3b89e3eb064230f6fa952d44200010001, 0x14cbd96a5323a1d41194c8100010001, 0x1aee6409bab27f5741e8c004b0d0024, 0x222f603d1db88ab25d20fe987d8fbd02500010001]

def c11 : List ℕ := [0x838656818a15262350dca33c779afb770063, 0x118cddb093eadf7ad31379eaf025120953d0024, 0x358d3d161df4309e02c038532de7d3c77300fd20600010001, 0x242095a1bf6f8531007b6fa3dd824343b00700010001, 0x8d3852a6c4021457d84c39198a2dd0044, 0x51b0152a0d90a54a05caed5320953d0024, 0xb1fb33e40378a0953d0024, 0x91e1896906039e8e6b64618e1eaeb8c00010001, 0xab164c62ff9951e4954f80300010001, 0x2296c14fa834e0953d0024, 0xdf1e36ff18d318d025f3275ab9ce00010001, 0x1a12aaa6d8d7866f4201a5f3a4600010001, 0x2cd5a074d8de31e9c6ae800010001, 0x5ee8f4f1a6a9f90a740ea0953d0024, 0x164e2aa01e100b21d0024, 0x301abcc624a40b21d0024, 0x4de913dc66baae91000010001, 0xf8774faaf7dfe25dbd07680e7613f4fde4abaa96d20e754c5145a2fbd7bc1200010001, 0x15dda2e84f24a8d2898904f96bbb0273195de10cdcbe5cf1c553faea7c9e28436c38d7224064388fecb8cb944399104d48461697b48d00010001, 0xb9ad0024, 0x1fb9e8b58a1c627f57d62b4f04fd325b0b82700010001, 0x103cc0f7ccd40788136b1100010001, 0x2d75160fb21ad43d5f2a0d7bda1b0129b07e5cbd00010001, 0x292b3c55bb5b1200b9ad0024, 0x4591d60dca57a40f7ba0a60ca44702a00010001, 0x9071deaaa59c987ea3a7ef24d156f300010001, 0x9ae1e81397cb4594200bb7679063900010001, 0x31d3ac81d5697ab4a2cde6a765d00010001, 0x3a2b0d2a73d312a5616eb3cc6ac8db713f2131470907344694ecbcc09c7ba66d5f86f67ba07a4fd3cccf11cb8960e1612af2fd5f2ced6a95e44ac17501ae723e8a9a5d778509bdeb09ff7027580992d439307a6663c95a30827dd779d2b6d00010001, 0x275ce2a090f588926f2e1f281b700010001, 0x14a0d0024, 0xc2b0764892502e105b49ed00ef0f4031f42b7a03b00010001, 0x188b7552f67a69ff839ad9f100010001, 0x118b9b384f2f87f20607821407c1be1a2ba4eceee11e803e00010001, 0x1969b324e47df0872205ced4a4e039fefd733c9c3b4aec519f100010001, 0x3c348c4e7435a1ecd050216541d48a2bd2f6d2cf0ab2d00010001, 0x10df95cc72693b2d07c14c709119466b3e0e3bdad77a9ad124600a50d0024, 0x12caee4896af22083b2317807fd3d5c2f333cde703585e0da98e921c05100010001, 0x45d202e964a04f1a2d99f80c05814a0d0024, 0xd833646fa88fd92d642366e889c00787315eac5d60ccc8600010001, 0xa83902e68d0024, 0xe6b4d15a2505368cbbc3a56b3a80f78d0024, 0x19f2aebd6d9ad393fe9bb1800d0044, 0x2650985e00010001, 0x663b73c9c1b4f3a58b8f401060d7b2e54d06300010001, 0x2738aa2a3b76e2742d4c03182de82802e03a00528d0024]

def c12 : List ℕ := [0x2f4fdfa2ed50045, 0xc23a391bd50045, 0x82d3460d0044, 0x160a0ab9ad50045, 0x88ff54459f0046, 0x612151d59f0046, 0xbed02214c4d9f0026, 0x6e132bb3d50045, 0xb13d50025, 0xf4977f2d550045, 0x64520b162dc0045, 0x60d9f0026, 0xba0d0024, 0x2058d0024, 0xa1d5f0026, 0xba1d0024, 0x808b066f0615000dc7b10026, 0x10a4bcd39016fd012b21100010001, 0x68e2f0df4ae263bc300010001, 0x875ad5992c073d0eb1429fb6d18ceaf4533da6061bd208722cf8f75154d0044, 0x81d89677d177f16a9967fe33dc76cf9bb04329448b00010001, 0x1faaa69a8716c75c7e68afaa2b207032169509c10c6e39b61994d121ca1842b6007269090178baf0fd01757c552c00c24d0024, 0x241146eb395c4736f000010001, 0x324d740082cfcaf44a8856794a4ed312b0aa73f3a57aaef33945622a38d84397b356451968a0408da3e090872ad9bbbfb0a2aa8a8f7d5ce564e929c4df787b68ec0d00010001, 0xd24624729e54cf448c43da5f6952063cacfd65a2135bb729d083059d00c24d0024, 0xf118d106bbd12c6eb2e833c1500786d69337f9f5d00010001, 0x2b1b4c84b52541e1b52a81211aab176f2e63fd0e60023feb0026, 0x1276d4c25cfd1c7f37e8191ec19e562dd825106fdd0c2b215d26cc2b9350d69d973c1de4ea1a2950adb79109f447bbe264af9d5deb3900c24d0024, 0x8ea33922100b17acf0bcef8c54cd521860fdd93c116abb482291234e3ee968a3365e26269cbd6d6d88283e00010001, 0x5718dd151d50d54ea59557e1f781a7a9ba055339f3065784277d19dea81140ad2a1d6a61b1b4ee51b11571b4d8bbb6c32dca16b73825652feed4230d2252be823649eba10a67c460d237a48826b028e00010001, 0xa83f4a6744f0413a07de334035bb60493e2a56683b21ddb71940b5c1d26b49ca01588577b5f98e016cdf43aab8e81253b6e1dd81100fe6b03ed4483918fc862951f809932bec1efc7eea73f2970d1969577425fb71ae7c48219ac6cf11f4ed27c56a6220e829898861bba04ad4d85adcb02e00010001, 0x3ed71d80114de2f84f0dfeadccd324c06662a7af9eec61ddf936f7370aee8406c8a83f6758da1f3e51553ba4ce20c1da3358a5127e152d36ce1a4470051ca1629d7d4efa07c00010001, 0x1ffb4bc161b6bedca7ea0319bda4b2a40c86f31035edeb762bf71516b7af406e1d4c3c2cef4fd1dccab9bb091cefe92edf44a5b176eb4feb0765707a8fdec84fde8a6829519d5eda75e955657d7efe00010001, 0xbe1e99cc3cd3b8d9019499b66acf2b59e6a575e0d7d0f25b4bdd1fbab53f461496f2eee24d86b304694e2ded66e243453326b6283515c92a5c9d7000010001, 0xc4798d78e0a4503445f9dd8e45ed851100010001, 0xf1669084ba2ab82648e4bf3d02c1a598cb9178accea90ef8216cfbc35b23d8fdf46121a3fedb393eb22ceea9b7e67b79448a1eeadced301c3100010001, 0x14c3748024957ad20eb227d58d882ee7fe7991e671cec0daf8846a1286ed9b9aa3fcbe60da080933ea6d4c68f97fe2b931a634fab3d2582371bda1c20800c24d0024, 0x20bf153b50560048, 0x8ac6186a7d464700d0049, 0x329f68e6157fe559754815c49bcda9ce805f3be2432c4340ee54043cd7be6c19f9f9020600010001, 0x2541abc3f005298e7efe0045, 0x107520318e1441f0046, 0x21388926e30ca01d2079f0026, 0xd9a9414f420047, 0x250a44ff4eb95160430681a9c20047, 0x26b828a030f0a0ba91b5f546c8c69a3ed01c1d9aedb80f4cc7bd6c3a77c9b044acf6e2920c13235a6cb7d43b3944a92fb1643c1574851072607155188774ac416889b29eb5fabe5cf401576b7a9758ec104df79e2510ffa5856089be74bcd51841a9cf6e7ded8f90790d74abd7d85fe2e02731c204a029000010001, 0x2d1f29b02eeb76b206b00010001, 0x57c7ca6992251660e2ca483d8808f15345e07b0ddb4f6b542eacad4467958fa6fc8f448f6b72cfcffe562eadeda6dc1f7ae3c6b41ba91acf409bcfd334825be93ef70aa76ce0d1b6adbef5fd23338533abe338a2498f19bd73ffd6487f7b3e6e817083ba81b21121220ac18f24a37a89602aa0bf76392eb68a6b4b704ce841db293a0dd9dc4879964aa4f58c8b9870df43feb770a3a2f71df776e681200010001, 0x8f2a49c89c0045, 0xe7d7ef7c950045, 0x11b9c388f2560047, 0x1515dc3041f0048, 0x2568007289440029, 0x3df689a1c0045, 0x51ae83dcea985200d0068, 0x5299245bb4ec723fff0083, 0x6535e269c20047, 0xe8db3abe38bfd911a3f5d1d4123c3298a7aacd9c85aaa7c92ee0374d920313746b2c26872aa88ebc18acdcedc130d5b6b6db5451c2c584c95dd4e2e42ec9c3e1a0c8c28f5cc07cc5f3db4086267b00010001, 0x1a4d6dca40d43169a61a676284934be1b92ecceb2472fcad860906b8d06c6d4cb00010001, 0x2441aa7e715f255b946f58a47b28f6c02760d0024, 0x18dcded9fec8cafcdb98001a57e0025, 0xfe2bda8bbf7aadd84ab590d0045, 0x2008b28c9017e6474d33ccc332e99046c94892900010001, 0xdbd730352ddda200d0048, 0xb7ddc558fc4868154700d0047, 0xa1df25c7caf024f4b0c014a699253e0045, 0x2fc6289a5c0045, 0x1782501d96e454e48040fb06eeb0046, 0x3dfd49a5c0045, 0xac1af6d03d2df7dc52edcdd8000e53e0025, 0x32a6ec0614b46fc9868700d0067, 0x24a1257a415d704d25e560048, 0x19e8bdb6dc74b5262013779d97e0045, 0x87033d617435ed18021ccd0024, 0xf3990d6b76e90c69da8f7dfdd4b3554027b56712b893eae45f59acff8dc0007f7e0025, 0x68b9f5405f8c7011bd43eab0046, 0x2314c3e4d3f714c1276800010001, 0x566e5c485a2e8bc4f6fad1940f800010001, 0x6bf57b464323a6e0c1ffdb102a1888b01573629338b3dd576bd3f8bac8fdf3013b0d0024, 0x24dd045f6b87ddac32d45f149eae5a233dce1c7091800d0044, 0x6ed4f7ac991645bddd7ea797121b450a57f5016ddb1b8bcc00fc0d0024, 0x35cf59f80456e9e119065259724762fe6fda0a04c8546d609069bfef3a9786b89eb8966fbd0ddfc04c2f2d789000010001, 0x1527758a17e5e005099e417cd875e9dc1bf3cd5aa5e6dbeeded0d666bfdcd265009c425ffc2874a3a9708b34cda21ebe7e0d026ee37ab212b9b956e8b7ccc8e65689800010001, 0x2633427b1cc07c03fdfb61877355bc959af0606277d00dc89de37d7fd000010001, 0x334f15f77de74e1b15372319b5fc1f7681fc0dc58a4000010001, 0x65915c4265eb23f04dce79d8d0044, 0xfbd83bbd06493d6f1954dff00c4, 0x1b58ad91cea76f40e209aa505175d8c760d0044, 0x36e7a31d4db0b90003b10d0024, 0x477e908c300c23e90566096818697ac94c99000370063, 0xa08f9af1e8fd27a8d31def8e2396a98a3fb49e73ecb951f400d0044, 0x1b514ff4f6140288d477d4d15b7132686dadd412c5101d88d0024, 0xf1b23a0dd43881dbdc80ab19000370083, 0x1680d0024, 0x16ef67f2bfbb002ee611295ea3db0010cb2dedbbdcd0b200010001, 0x44a3a7f1b0aeb0a870e7f401680d0024, 0x274d40f461df03326ba38c7531cdd7583aef08604f0162ba00010001, 0x1c6c54974710392e116fdc2b40e31a7f5a8c7f0d2b9fc095a31ebe8b600010001, 0x147d678c8a3207c9f6c2cc5ecde3f8e905993bb162410000010001, 0x38b710b60401c3cb8e26443aa02d82ffc05db249058079c6bf1feebdf4b7607e8fbf0661dedf173a14c5600a9ee1c0ba3ae6e09097224dfd5405f59258bd241564b6cb5fba00017d60a19c800010001, 0x587d300487c916c35f619199122285ffe1a2e6a9e5562522d6047185560620d4010e0d0024, 0x1ae50032a0d0024, 0x27f8b506e79a4bf3e71230e2228c2e3cd100010001, 0xd89ccbbd152e538fde3890a544fc016ac98000d0044, 0x25cfaa1f601d7356c21732204d31249d7019e3e0b4fa143d2fec71aa2c58d98653b61100010001, 0x580ffe26100a923de4b9bc6a1af9f23d7fe9b914c1fa9a00d0044]

def c13 : List ℕ := [0x1902df0026, 0x134e90db29f0046, 0x1d023991bfde466310cda58844e118b8d710086, 0xb600fb29f0026, 0x3f661d55c0045, 0x5f431d22f550045, 0xc8a318cf550045, 0x24c14e2b2e93569469bf83777d472005ed7537baf162e727700a3, 0x378688e67550045, 0x57bb78d6af380fdfb0df0084, 0x2de8d0024, 0x34d822dc1ba05fe10ca07a00bb104d6c528f627d2ea3c9a17657c87ad83842050a3e24f117d091396904e6123ba0f704b43486813b0d3100e7, 0xe01dca33cec17f9a0cfb36d6cedf38dde1952578a7e84a52bd9f3e779601e5c32771c41e1e15513d48d0107, 0x134503a460e09b92c681ca7dbf8a9475b65aaa0ffb0b60fcda8ec9c9ff727d03ccd03c70b449e8b21521f0106, 0x4c392561f02ebaba2d801d6f0c1eb39dd042f7a5812b01608e19433eb10046, 0x370ecbdda8f820e4d1a6a5554a29ef63d04f675cbf34c535382f566be01f00a8, 0x6e6229834279b087a02de8d0024, 0x3f77d6f4dbc437cfd5c8c838b4adbf50897a0030f7b385ad71f07ba41949920d00a9, 0x18e8e710116ad9550065, 0x149107c597abb0b2c9b60150045, 0x14a0127a7925f950065, 0x3078de17fcda32123219b66f73118781e8340d00e7, 0x30a2fc3128361184fc6f0084, 0x11c331a81550045, 0x2781b100986a3b85843950087, 0x10f58ab0d550045, 0xb12e19e124c43f005c4947da302ca7a56acd42e6482f1fc4bdff11b9240e721f00a8, 0x5fe42305550045, 0x3e34cec1dbb0d550065, 0x5a33858b1147c65675a30a352781f1edae146ce01c00e9, 0x95f591a7c05ef94bc774a0e3973e6b9ba8b49df0084, 0x2d7d6dee9e90f14e2c269d935086015147b8761d6d324d00e6, 0x2b2dcee381fee71550045, 0x24090fc0d0044, 0x7a6ff607f07337fef2a71791e725f40c49f0046, 0xf9ef3ccf01317250961f0046, 0x2383ba7ff24c02d6f97d953ab284484438a5027d6c03818b62490c4b5c4cd3038934400a7, 0x310ae7940b5fb36444e96af51736bd50045, 0x93cd69b03bb647e765f6dcccc4b7f67d1978928e1a6e786a225cd7eeadf23153768276fe7bfa82b719f0c2a870cdd86215c1abb255e20a4b77709898984a0a58f655a731ea71246104a57fc754da8c9965e0085, 0xea03e5d14ae5b10158e635feaaa2402cc9fba847493ecc46e9a6bb88afb4ea0415581030c1f0107, 0x31984a798cb5f5295c9f6da4f3fcbee0ad7daa04d07853951338200acc4ec42283481d250d7d9e000a8a54fa0af63f463310147, 0x2fc36af8f81608e41f0049, 0x3321fea4150045, 0x5fe42305550045, 0xa029f0026, 0x47eb188d2a7400e608aeb78960bd612bc36f49d82bf91d50d0065, 0x117c1f430dd85b9cf0364393e70a482eb0776049605d4466f709ad6dfa43c1a4721732cafff00e3, 0xac41f0026, 0xcd75342ed60ebcece624cc258e37e30d211faaf7ba19ffacf8641f597c23238226b34a4fe49e79eb2ab442997a211d5752c861132189f2f03963c8ba025087fa116fa921ebc78021d31e01c6, 0x9d772e628897a8e850a005a34b4f297d56f4871d6542d47972949b3a966efc140107c1e0089, 0x1ef4191b15d80bd0ba711368a3a9111a2279712a0546b212df9e389500e7, 0xf7c4883b93846fc9e4150086, 0xc77f9d1a7834d150065, 0x780f53ab75a89f3635e8be2b6f958a6f0084, 0x18632d562882d9c3a88a363bfae3c2535ff5209c91f4c3324285f02bb6809ec381f2834fe6df4cadc21254eafe42a3b2f66550956a90d4f2b080c74bb64516e8624825981320d0126, 0x112ff407e0a019111a72688908eb853c349080527805720185f9c071bcf67b9555f989706db55f532c209727790d0165, 0x72d5ec7722bfcba9026d3a6f00a4, 0xd00f1d336477756823ba1d3feb3219e8beff058f3ea79f422308450ddd84ac2c66674ae605cdccce88074bbe01f81f00a8, 0x339892ff048659e678684114f3dac37725ec9973fba588b3d4292e301d43b897f2faa37b1c0b654e4a01f414e7d0c643403100c8, 0x21c9e2e5ee02b8d6636437c3a40d10f419528f903f1500a5, 0x147680f81f0046, 0x159f24d194ca56383a4ebceee8c20047, 0x38d0a289ea29496d275d90aaca0c18b0beba4b33242df8575ecbf3ac56baca998282ecd67e2fc8f38fc97aa5766703fa919779c14f95ff694d5b7fd163100e7, 0x9569b4c6a0e4196645119e831cec950b31aa7ad3de3f209596cd8e1869241d3db2f883fd7a226f19603276377cef0fb72b47415bcbf3212774d6548e09a00349e00e5, 0x4662b30fe12edbee82cc96ce85cf55a7f12c27e16e855c7622d6cc0c6c4c37a8a90527cc94af8244e5671ba0d0066, 0x68ffd678cac90a747086b72b5ca2113e59996e048d09b069f891b79936d720f70ec9e141ef4c3b2d71cef034c3f73202b0f52bff7b99bcb2aa0ce0c84cc1702511e0148, 0x14e435d92fea72065764731cacae07cddd300e36072718abd229a4a21a6fff20290c8cecefde1363bb9e7d2b767d213b846b69c0d04d3e31f2cc96df4e0fffff0242, 0x2770958208923972573beb191896af30af039dc373e905f659b9b4103cebd014645b64f9ddc4897f7d26d55d4fa6f661b33238e23239e7bb3d8a6e675630c4fffff01a2, 0x5aca67f8d0d496d384bf1f7cca9d55519bea3ae370392752785b943c66f76fcdd6d55cda281ca9f7a077488347217557d2bef56c465bce960a202d5f112af611183ee80a5a149b5dc4bca1f0337780b3e8f13c7275da25c05eaf35a950235e09e95dcb72f64d5fcb0e9900aa6c01be0045, 0xa54b949f3e8888f47ab29f0046, 0x2f99dea5937a9002ef7bdd3f52627b363fa1575219812e3ce75d9893c65bdb0546ccf095936da98a40037146ffff0104, 0x6282dea7df847af7ebd89d892f7473de34f2fad7b5ae4984d21abe0b4b93c1d18fe4a095154448484078075033c9e025d5a034a1ff00a4, 0x91e5ea8bce3993b9cfdfd6f3846c7d56818c9f3f1a27a1a3b180055e91c594960367b22246e03ab86b572ede200f08d0024, 0xff6301ba5d304c3954ac22bc7f6da98ce816370723700e3, 0x553243e6f8db4b693112b72ef27bd1500a7, 0x3ed3bc3f85b3fd6936806f00a4, 0x346308ced80f3e6b080f128c563d3394d656e2f760cf746485500a5, 0x11e5ebc314681713721247884791e05492aeb4b279d5dd505b9b0b26f0084, 0x36b53bdb6b31d5d0224d587fb48b4d14b5c369d50064581c0992e9a77a4b31f784d4bcd56d5eec90eb18a1499599ed3bd8c2b3ef03da1706cf43e3d3376d58644eb2ea06ad5cfe8609c787959750aa5de7b9366a259409e1e0168, 0x22d994642fa7c29962739631b950065, 0x34a4ec30aa89ab35d626edfe514da601bde217ffb46d0bad0d7e4a77c6b072d6b1babcb289049d8c8cb0a180b18e764f0d1bedf78c5f051f12c4063dffbbaf3a43867ab27fd048923bdfd30a08c304fe1321e0148, 0x30995cbd06c168752b0f3fee93950045, 0x4d9593e3c01525656e16d48dc27ad7e99958f278d017ad68d0104, 0xf1416266a11cb3418276471ed5b5bdadf6fae211a4730ea607098df00c4, 0xf3cdc226052d76244d079cb68d75ff84407c3528d42ec1a94495d8033b7240ca761eb82ca5ef850bd433c549c66a4396f327721cf320d01e6, 0xe97580371432d089890ff50065, 0x2e76f52d2c3102da0b3dc28fe8056315fb713a082cb72d4fe31ad77bad6ed2f820625820b248b1bf2ff10ce27eca0fdcd25f03e1e0107, 0x8d4804794be14e2913896cb91dd1aa00e2c61f84383407a3a3b666679de002073696a00010001, 0x602e65d992ead8046eca4b2054c20047, 0x288ccdf65ca49ccfd731b6be1210f537140cd7e354e4f98f85072de56d8d417b07670864302498988ebfcd1fe7ce83820683d8fafbd894cb6607fd8e9d4347e7bc089ba83d36d0bfd18be7a5fcf8be9a2be5a826034db0a4e5530d8dff00c4, 0x3eae170caff51248afc967bf86dedb97eb3ac8d167cd0905f0a488406a5b62bdc0085, 0x139638a4be58a0fda7bc0074db440029, 0x3e6f81cc11b34a2da0fb7288755892ab4593970cbf1e0086, 0x1d54142469293d9c02019c692536fa9d50045, 0x1d67ceb22bc7bd4ba77801fbdb032f379396876cca753cd6206b3f61c231db02dfb647d6b1e388f9d59a4927a1929102244a0d33b5bf447de0085, 0x27d56f49e3bbdc0065, 0x532e943a087c6d66b412503700a3, 0x188bf3b622687d44473f2a00dff5f0026, 0x4217d669cc72dced52084b030157bf18baf0fd6882693761ea649f4b495336fbe2fc6231ec1050c5eaa0c238f980bc0ced3100a8, 0x2b8e33a4882cc508b91c8429558fe69570d98865cc06c4aa038cebb445501f5560088, 0x2de8d0024, 0x85f40c39402288d0024, 0x27acb49d14a176e69a3d3150065, 0x24411aacaa81b0a36edad169fe43e375ec8eaf1e2cbcf6fa5b402f3286400f08d0024, 0x665578ae16f3d60e85ad4386aab8cb60d00c6, 0x4beb4100090850c0029, 0xa281f0026, 0x5424bf05f50045, 0x2e6b4649e85ab6c86a438701b50065, 0x32c2f4c2c8ef6936ed998e88a3c33f539d3f02c1593f3def5c64f45278d607d28447ae9f43b46aedfb4589ed9ac3d210b5e5bebedde14fd74ce4755e89b2469aa089861ebfdb4a8331a50bf4d1d180a02dbf019a35afb51dbe99f142b1b024c90a312fff0143, 0x70332478083c5ba0f3498f6003517305595ca7bbea0e61d8bd7ddc0a41c20027, 0xde04fc0ac7d25d113741d938a7b117ff59f71535672f488e7501c00c6, 0xba8e573310c70d3420047, 0x311d584895abbde086f0582f98d104aa7b8ed06e37a520f28420027, 0xcfb9f0026, 0x62bf9af4f1d6b04ff693421b06ccf150d666ef5afcc883a97e7ae54a1ac8b752098d60a75afda84db9a92bbaad44625380e78a5dc67122e0f51acdff7fc3d8449fec5589da7cbfffffff0341, 0xa481f0026, 0x2726c655b150045, 0x2b3705a0296c4e1f0026, 0xdcf2de89150045, 0x61cb0d60550045, 0xfc356547150045, 0xf92601283e4fb50065, 0x314f50025, 0x133cfc0025, 0x8d61f0026, 0xcc80ab60d0045, 0xce1df0026, 0xf0cc7a6150045, 0x1f39c60028, 0x2067b24ae0c499c3dc0046, 0x5abf50025, 0x31681cf85b7961ecb250df4b35e87b997b36d00d00a8, 0x10c627377150045, 0x726bd79c2a3f61c0065, 0x5323532bdd9ec1f01649b2c3593045d766e2686aa74560027, 0x2de53417234d29a423e2d19ce899b100d0065, 0x884bd614e6dbc02692ce29860341e424d26fdc646b45b1855fb397329eec5970989982c0f627a9bfa30c2cbd9208bee09040ecf6bde66c1068776b2f3f4072707f33dbd612852a84a81554d0024, 0x27edbdba9550045, 0x6185ca00ebc0045, 0x1ffc00f27150045, 0x3f5c0fe77550045, 0x238ed8821f0046, 0xd238ff96be513300d0085, 0x2033d8e2998c4be93929000010001, 0x4b00782df9560bb2ef39a020c536082fc70513f2f82538a71e72e57552e1b6a75eb1c725045d435d2d990440d00a8, 0x7cb4d5a7ec568ff584df6a9aee0cfc68289400010001, 0x1cbda1dc13e8ab1fccde00d3fbe5791c5f3c62118d8da1c6339824b2a266ae6f45ba3ed9717ed3b06ab7dbff2e875a11e029d71d21f43efda376b31c55f6480d0068, 0x111915fc573084f8ec460de97357db2c853dd11990f21e00010001, 0x8d33181928c36ade6b156f7789376b4898417046fc1b6be547fa8551fcfc5a9c2af373e3158bf76aa2f32135482e1043f7e0cbf027da7a80eb3da6f53e4c5f382e280e42b70702832fba8ee293e69f1bee048f65dda964b62a3473df27e0200010001, 0xac3821b660e64339e18dc2793964f1600207636b0026, 0x61456711b72095ec78968c3578baeae5c2aa8d0024, 0xcedf632360ab6faee27736161aea60a79df04aecbb2d4fe70a7a1b78bd2408b2ad4ff1717606d28b16b0da98c01f78d25ed81625bdb41d45c080958f7ada2b71863f520b4bb2fff0143, 0xcc30099b8856aebab73956c45df9fa2c5f1ebe466052c3cd8a8f2ecafb8c710272ce8bfdf3590852cb5d601aef8b9dd6e89cc997aabfd5f3c3139f2deb87456c354e93341a8708fe85a68503e843ad18121e0a669aabb740fa829bbd871ed3ccb065342c95600e8, 0x13ba8a739fae763fc53235c0045, 0x9237b2b99b3b113dbc1ed80ea31e6c2f89b61a7cb756f3cae85c1a6cef2c2b8a3b5adff00c4, 0x42f38a54994336451c9f5430f45c49018ba7728666978b8f4587ddd5b7740b84c6c35abeb80a15f672247c27ee572f1075fc63fffffff01e1, 0x8531dd2e1083ab05679cae688933064486223170919b84c52b3ccffdf2a2cef689dd4451d3da8dae044a3626756554f659a1e4fa996ea70615177de9f1807fc4240d0067, 0xc057890f4b8e9b9e4eef51e2fa1a74443dd69119fc26f27772ad7ff72eb00a6, 0x1d39633a0f546edcaf7b2da0d0049, 0x1cd05ab00ab89f0026, 0x20891750f7563900bceb29f0046, 0x15a54da327154144dd278cc9809f0066, 0x12dcc3393bbbfd1b9de0d0048, 0xec6ee61b3b2a0ebd40b641bc34c83725533734e38d86dc496680bd41f0069, 0x24d768d266b695e99c0045, 0x2b36e6ddd150045, 0x1b740a55e150045, 0xe7b730f3bc0045, 0xfb537e110150045, 0x2a1cde4b2f150045, 0x2aa555f1c150045, 0xdbdcf003150045, 0x72b05a42377baf50065, 0xa91a665ccd028bbc0065, 0xf5a3d800d0044, 0xcba90804f18db50065, 0x2d58c40aa8150045, 0x39302345f5f0e61e51fabf450e024c87ccb58ad0044, 0x1c80756c7c46d37fa922a4fdcd0045, 0x25e446e3a6195652c41e90abe4ed4e412b02cd00010001, 0x29d2df513bc0045, 0x6200c17f6bd97b5206cb3ce6a8f4adb05297a1b25125e48f7870f07a2f2eb65badbf86e7347a5b684ede05759ec009f3d22af5bb1459d1222285f4c566f40d0049, 0x46ff3d13bc0045, 0x69e34e0f55211820cc86b0046, 0x3a6327483c0045, 0x9474e0c2a168949218ef711d354d8e0e1ef6fd6a301192e099579475b4f94a411958a022eb59daf27f029dd5c4002ff74a1d2dd11aa7970bf7567709bb19537d03c4a943cfd58a35e77f502d64ddd17a0c2fe1a870a6eb694073be24a22a5357c8e579da9bb99415cf2df42102d591eca80934869311c1d3dd6f96b90ecec1a3e3bc6a82e9c2feba50049, 0x63d7db9ebaebc2d65c560048, 0xfc78287a47810fceb469e90d0047, 0x571cf1cd9a5c0249ed0024, 0xef700f6437f8aae7ecaf140b1f83c16002ee6b4356214ddd8d5b1867eb0046, 0x4c3d85048b6026dc0045, 0x646f17581dba268439f5b4de2e39b851d5ef7358640619eb6d6b8224d7fc8d6f216ef63cdb6554239cf08672a4fb68dc0c831f2a874152ea32a7f5871b20ebe537e4b24652e4148a2d624fad5417da032a15e74dff1d98358c618809972e5f7106374195ddd751f5a0f8cca61dfa2eada4dff0084, 0x5c1125c3c0045, 0x97aa93ba34f6464e1e4b32b0066, 0x6afa8c13ffea07b93d96cd15cae3c399196e97ebacbc6716d796ae79e18a9b00c5be529c09b3db0acf6e5ecbc83d67146e74fff2663e5560068, 0x10216530d1f7a00de29162c3abad7e0d91e3bf8091784f6b0066, 0x4e6c646f2e9c1e45c3ae458d53a7bc9d31c1f0b35978e71d3b0cfe80a3e8849a3c6ecba05b983ac6e62a4f72591c603b7b5d55f1e30c8617a14066fa00d29d6eca2a445558c42a8a020fed0c0049, 0x1b91f39105ec648e75b0e7c7c7ac22eaf6ab55415e8ded3040bf47cbd1d2f5bd39e526efa73b2329a83e1aef8f52a102271d00d0044, 0x3050a73f9a61794301457e4366485fd3599800a281a35ed1605722c5fa2b313b07237837b79133563f0d36a9b1b85b8212b06e73f923545b4adb98706d20094216d6a901665d6baff7b6526d032085de1ffed0024, 0x43231a769c3966277ada8bc9c7357fe5883a54fa2916859f7f9151bd563c909b16678a6b4d4ad071a05ccdb2a663369440358a84582ce9eed7063589d900370063, 0x2a8f0fadbeefa9a9146cfe4bc23443f2f928b0fd89b1803db7a388d0045, 0xe0090b5c311247f3dc0045, 0x32b59cc82dd73dacc2c89adb1d2bd62a61a809522202d000d0067, 0x34b06fe91758d65bc1e2900e3beb6b331f4a8d0044, 0x237ccfff0cb4483fcf03ffcd0024, 0x3d207802190fac24b725310bc8de865ed2ad6a8d0044, 0x727457ba80e57b592a6f52ba40b11bdc15a3881b285034cf0db686cc6d0024, 0xdaa6958a9e9a7dafe25a201e2f2a05a983db7c1c5caf00010001, 0x23c4b591fd238239e40a62576f0da7fc5f94868cdab05d0b27aac56a0af0508ff68e3ca60d9795cf978027622ca90e9b75a61736fe90a023d6c2307bbee7ef598b095f94e17e6740d0044, 0x6957d7ca59a818846850a15c2f3af123d15063b992a0718c00fe159c51371e630b1c764749c2dc2428402b664ac54934a896cd263a1c8da1c2f861655affd4c9839e223785c711d85ded7f41c6e2b3a200f3100010001, 0x1a2feb1600c2221e330197a20bd3a67000f3db4c2c2bd84c1331f4a8d0044, 0x2f713f3809e6c82e9b41de2b2689025900370083, 0x2f69bbad06dcca98e0bbc9c1a83fe3d86a9a92083b772b45ffad0024, 0x1bbab49a574e2aa11fae5ea953757cef9d9063c324c5adb9d62dddf7b243cd4afc149dc631fba191181861d0024, 0x6fd114af6b07010642cd1b3d9b48ab306180e3285da036ae33166b900010001, 0x7a21ed22da26fa4e0d56b859844ea4dfc696d10434791afc6c3c4c295302124c17d36abb1c5f4e6c21e3c6b7e31e4f17cb2582af3e37371f0ae1618184ca8318e627f2444c6ecadd00010001, 0x326a9036d8d0024, 0x77419656c56368b74273c3a052b17fcd036d8d0024, 0x785d99f14a4b2d294bd3dfef626f39978daed768d1730a581219fd99f431ba5be0807f6ab8ef9cf2ab7a8f6cff82bce46880d0044, 0x2116741345a64c8b6784868817ad886a3fc5309bbe134e66cb0f2554a2cceba21306d539800d0044]

def g14 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1e7d36bb1f93dce3fd26990ad88f09747aca8f81afebc40ad3327cb45d1bbf65ebf4af2f277d9da9b78ff7a00dab737e081a56a1e2d769ee96bd8b7f9d042cd0d019866147725670be8a0c99139f8183c00f49dd2f564d762d60dd9e6f0f109fda3a82cf9e83eec352e5b7862e4b51caa709f66ebf023df0f52e06beea634d4d4dc02bc7429881fb91bb9f6435e02f1c24891eb51ade5754821ed3e10824c440203c5, 0x847ec760b2233092af9e0c14c3e57d3611905afe19904f1d977dd548595e023c53c24deb65d8b704220015ede0c37cfcf6da3ee261b69ae5a7bb265b0d3c7901c5d181a423a0e256d50b206af73b6ec15af4e796d8f18fcff2311c2e60f7a303c5, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x140a9221135da663539c49924c19332b09d74bf4b39fdc625f695c4a545ff080bd645ea50d8a2fd89d38c1d7ed3f79fb55b14de570c58e4e7f1bec447660939219f9ff50e19f900db44d0f35e48fe3f8dd86aeff2f047f5e35d3c28839a2ce0ad496931993e283cc43316cfd014bfc9057d16daa00c6e8f5dcf373491df7b94a229fffbabdc2a13f5bfa4146a1df808fe3cb7df13a084d3ff2505c0ec2f3de717766fa26666b1385d3af2b550c6de4e323deafbfd34d484677e6034ba7d6d449f141ce626f41b87d8830b66890e976149e4ed926175dbc553d8cc76f91baf2f8c95aa1d8102d4e2fae9c5d0c8ba0cc322f400744, 0x0, 0x4d080b63dbb219e5abdc8d5eb2ea9314488d963200380bf192c963ba9d66fa26d4edea16371ca74903cfbe4e4f887e8544218cf420dc5dac0a73198c201a1299d81522bdd1d00fea85b5d19e9e867a465f301c57f00def2125b9ce0ed89e589cdf34d000a64a827e2d421b3e34f2f84355bd39e94bc8d29c7838cbe0d58ec2ca86efe26f916cbbaa829a86f97cfda26ffe9578e278108ac5c3be05ec6772723fd837ff57838d0c40e0b26a84798fb5495e87287978a838b0a2bc43d57c2c6c86284abf3d28d6a6913e794caf0ed585edaacdee078c7ffc9efdbbf55d656e868e125e3c3961a270b142e275324a5bc226d8eb36ba8f2c8c9f47bd1ec08dbb5465ba6a07fb3d82ec8680cde42860ed2a1540af14ac4480ddfbcb27357ecc5b41837b16d0b03bc6a3f3401d50a235d7535aafbec4e17d9e51d191b9095f40f410770c619badefd3e7f5f8b54fe13dbe01d01340214e5834184c3c78e666c22de1f091607022ca5f6fef2559974a07ce61d790ef1c095ef98c84d1d303f2217238bb5e993ec9d0c3188b1aad112dec1e851285af9f77e5f64e37ee1ef72f6a57ba40af107212e969328d98259ea044c106e2637832f1bfe1655d430bf4d98480b19709ef6009dae94157dc3830ec66ace6dafda96ae5ab4484897c207202c1a1bc37b63842960bf2bfc94ee27ff305266fca7099ef15f9781b42e5ac432b1a79ac84c2690b431f6a88368687f8d5008d90920595af6f80dca0aeb1ae8ddb06b8e320e23, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xa1596da8d617a435b7e455999a85c5fb3501e29d93d1e3681adf9b96ff0ab06f252800176d2f6e06d0d984795c907e8ead70be91f2beade16cd6a2aa0ccc225ed61d1b266636880bf8220284, 0xeb85db61ed49302207efb8dd833ea532f35360162852ef9283a0dd272765b258f972c9fe440ea2875b28940ee77d56fa55d7310b96992dc64bb7d7c962d0b37f059c82ff6dfb6768733c5c0eeaf9f25c31aff9bb1c6db78950322dbb26cd1e368c9c5e5dcc1b505977b56d3c30048d84990dea8d0348bea7cf3080869f6d4e0bedd2267aeacff4c6064c5a4853ec6a6c6461d8feef8faafe1bfaedc033db20cd0ec670e71db0832a9db079a54ea9c78fcc9c28a7d1cd40527c8d4b62cb34d02f3456aef68926e30624, 0x0, 0x0, 0x0, 0x99c3dba80570f3f411c407be31a25dba5ad7ab05568e86fe630f3eefb168603b5e72ba80393001d4bfd3ced772c6b5d915484492d67b31f82ac8d5dbcc67b336a2f7fdd5599ee7bc245363d0ffc19628a0c33b7165186515d9b00ccd8d5f4b783d9e5f82611b2dd84ea12c229c07c16a0b15b3b82c437c39564fd0d4ee1a207a1c459b9c89fa6426ceec597f410e08dc3d2b74cf4e57018a4aeb2d4a1be64d3b638120524, 0x0, 0x324b60f5c2d4b825c659b5ff9ab0a5598231a73ac213b77d9355460e3ec11bcc024d80f1b53711dc2df94a0e1c5923d2b155dd5892e00927b52139da64af4e631b148884f3e6a86058e263567b0c67537238b1be34fc0c3a6b9f03270a650c64dba299810df3b2f81cf1e6f5091e3c68e87a89f72c3f747ca8417df5dc614dc901389c678402854c9399e35708779757f54ffb7f7b3e2436a5e1614204a5, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x694e96a5f46445672b43133bb5d53a2e6b6aacee81b3482d533dfe3531d1fd743b58b40048732b80e10bc620314f9308a16ec725146e9aa0b01745a88f4ce8cf5627af7f7cfca1d86ed2f6b69fa0b3742c54fb3ea5241e6e914c12b34547f0df1e965ac563682877d64f91c164e72a0946873c3787ab9d014da9d6152f25ec5f7652d61bae1ed3c08ba7683a01f95fc78f8f2cd7d97bf191ca369f822f29dad764c64c98e595b95a64a140a1b77df3ccfd1206592a295a9daf0fe23b042fd1d7bf7d41806da253670fbced8120cea4626ef6c8731d9fb7f82104bbba2caf42ad310de6e6404dc1367a12f562ed49b9688f0e8c4405a792f7b00a03, 0x0, 0x0, 0x176d8d797fed0eb3b871d9f424ebe1ebcc57a3dc0a333719b45e66311262abaf11695a85d835a97205cd727f6be383ba8293d8e0d510a2bbc7c2ca063dd4c350204, 0x0, 0x0, 0x0, 0x1ea3ab4eb04f1a5e67a0038bd7a4bbd3234717c54445d9d69009dfad95033b08896f8f57f14d45794cc089b3d60617fe04f2203c13193b5aad83e377029d7d7ab4731fde2d4a97d4de9dc71c4290e6b08bd1cec432c7da48d1d13b38c3f5342e1bd21bbc53ecf8a13c823b88a0180d4f5e2833ec3d0de1a0049749eaf4e15024f41d004e3bfcabcc64ffa5b04f77318d0c016ca1cb538a7bf634a20b2ec33a9841e1804a2cf59e3ebe327026842dbfe28210a284118cc5e7a1c936ce16cf2aac192a5711e27bbfb9f903753fa29ca2a602f8455f668822a8de33540c4788e437ec6b090ecc571b322b6ecf10da0597a803053ceb8063d96ec47bebc51614d581c2b8683aaa1fc10afa7dace1e52af6cb184bc6e8bd03deb706b02d0bc98298ca38efd4d19139d92a6749ec645de4ca3269073e2cc73f5835df285b581e7030dfc4f3c2f728685e66b930aa1474f933ae41f4ef42dc0182cbacec4ecf27a284649927c24e2a9338f3dd920a64, 0x0, 0x229e1b687a827cb2d60b7b29bd73f33ba55417efe9e5a9afaa6e6fdda582f631eb5b02224753d29bbddb6be971dd5437b49e54ce3eeccfeb358bfa999bae8341d259ec0b66dab7e62b2b899b9453172686f1d75890c9ad5c9dff32fbf4fc686b96e57e7eb0a153098f95f210128c91182d868261d930f33f2dd611efb8cece6c2cf13e656c9f9abf9accb1c90e65aaac89600b33a9d6c75e462ee200e8f1039674980b87df14fe4e81ef1348ddb66901856b8cd2c20df074dc585f0377e7397eea593b75e9e6c0958d4fcacc0127155b6d475af3ba25ed9d05da06f96d57d11621607548b0a315645886a851140d4a00c34b8df9306401e62d29d2753f5ab6cc1a6ab3f5c685b6c963b7720af4d399e17fd87147b42a5edf4f094bb6a2efb70b637768a00bc17b208553fcd00edbe31814dca8a0a0bdff110acb2c9e5c7ae099754ea5db75db241f552625c206bb5a4ccec2c8570db6f7cf2bc60c6a61b46426389f0332d14daa7788c0a981ab270f8aa253987b653ccd140d86f7ba8bac1a47f425e14be8a885f56f76592e7d59e35f5f0868654e53b348eb1f0bac6484ab421a3d5fbe8c411d0f16eadb5c3b82645dd66bddb0ec88e0c5a6dbfb8e2028664ff7de3d4c0f4dc88c950a0c86f122600b635c44d833fe4b0737bb83e05b00b5e7090e1a0e3d3d0d03de07637005fe57961253486cd1837cfdc0d69d0f9cd5f796cdef9048e345649a86159124ccf2ad0243797672af8eef22b5603e6921fc1613c5c51f76d4f3bf75c00f03, 0x0, 0x0, 0x36891e18d0a44151ebc2855679aa1f5a06235706eff33c49622a08919626fa1d22b63ba75e83c361c95be0a4a54b268868ef4e21ef2442f5528a6b7b6508cddade41fa0696c7a419ffb90f7b6569f00f6b5d2fe6e8a308cf6c129337977335feaa1069613e77d04476edcb034df87966c0c162ca3558c39a48c5e0def6a2ca3e4e5c27ffaf2126167c22f8af982261260cc68e213ba6acfd833bfbb178d0f996bb8b94c26fe09fd2f38664a18760ceea60c81ae620b6c39c174107c0432e27befa9b969bdd67e2853f30bd4feaae4e80bb4e321c902d9ac5bb3c0de802237ce22a267c407e5e99f2d0ec70318dfbb2b4505c0143bb3a0ae17e02c330994ce15b2753c288983c11e278c95155b09dfa8ca6e5bea3d4ba8a6a8be2268e41687e2b054dfd7163855c28668dbe9dfe9bd97ca230930118b6972110e9bf0caa5414022dd0b2cf07f84ee124acbb734d80a0f279c9900f5476b67c2886c6d430a0239b61ac4b3ffc741abd2af851591e6551567ad67009c4, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1a02d8d09b25d6484fe0ea28095876b8ddea5d9339b15cc4e59c9b37103b2ffc721a17ee667add3ff914a02b3d9179d472f764b1886c0e8fecc16ab5b2aa846198850245, 0x1d3950f6f392df1391aa9e47b1270cec612f13eaa249833f75b93d47a8fd26572d8f39c8096d90fa2f45d9d5dd45ae253f1db04ba062a5f6ddf1a950b42bd36caadacca885346e6b7a85d794a05de3e566ab1a6fbb48b8be9a6aee43b1c1b439ae385a39c3e95ce292fc0a1b512505273873051c4ad8e790e520058ee76a306fade5b7de1089ed1d5612b661e1600504, 0x15a01fea1ed929653366e7300e22c4ca35d7c9ce8dbd373a00e3a1f7e533f356b741574746e0b67c80b07cb732371fc718eb8fcba94f0701c7, 0x2bc8b0a45c41166538c0bafaf9338469643eeab6064e16e22e50c65544b1774e03a81e480eff35e8b93c430fff3ff6252692ff421014f703876fe15b954b91ab2d18dd377230fae3ab4f75a77692d8ab8b00ad71f60eb88d46e4f19d5fa7ad5fa36fda32c637df4c1dad1da8c640c8ac6c70587c5b6e1896d6f2028b49b45a37400465, 0x0, 0x160b56f44f44e4f843a3f5490e461e87640f5957a7e72786b801a005d191feee9ef5e5f5f8f9a6f40a3f3e37d4d018f878afbb5e2ca75af00c825d8a9eb8dcc6ccb944f065d679e41cf8f539290db7d2703419ca1f80503da36e81d3105d19384047ac103a5, 0x64348c3bca2fdc120ef3c750afb9fd0784af827e2ca0e809e064144dd3a59dfd4249331be2d5bd32d6dbed5d4a4ade20acb29f714b552853e5fb944cabae326b23fa23fe242d77e547d16bacb3a192d899c2ae1ff5936654f69c02c63787d75f0d102e9d3f724dbb4ed964c8760b14413051ba2da42010385, 0x0, 0x0, 0x691bcd96cce720ae51234b84024fa9849ad9ede402d409e68a766d02e7392ce5e2fe4c013d66ddc63ea755964ba2c1a7f9c185667171965c363419502db288c5050d7dce46529b75205e3f858166903f8e481ee135823e34bb53c9bcde93cf867cc6f884b9cf0fe1c01bb88cf108b6c9f997d764b794354d57d03841d9d113bb23803482dd6d940c6744c2ebdc229573a81037814d6da6bc94179cfb3a4981adc91eacaa7d3a3c7d516dbcf959009f21f9dc13f4394bd64994c9065256230f2cc8ceb544796b2028e23c927a25b1e9edd1340e9c50fb49596195afd3fb15f7389f39b9e7402bc6f11c44e2974834312c9d9cedce3136ac62671eec260439efe700f198c4d4afb6da1285235e17dd770ce51bc5be549e3500598608a7e467a29eae7cf8c2e93ede6b80c235ebf10be8d6a972e4deb949e41fbbf555d2a5023e38f25f2b3150e16355ce31e4bd5bf9e285b9f49250a67529344b19340537fb6f4815923921c157b54619564612fb8843a0c3a83fdf71f453c13e8bf3780a393c680b54cc8aad5897e32aa2eab91491eaff29eadfbebb3b4c6ad47eed62f64c7c7da8e2601d0eae6bb4f9ff5e85eb3359c69d08366f7aad88e6587a3e4433c826a1b6309ada6bf1042a2c4da8c8fe5b3afaac5d3a2f38ede862508d14dc62585e4df1ce2feace6d13928037b3a7ddfaa3a6107f3fef3522b75e50bb3468375f14f5386fa9930a0281d5c25f3a48114f92ed00c18f28eddb7e31473389fc1b5e5fd81f990a4ec298ed0bbaa35632b555a23e32b42051eb57936f3ee4b86e752d8f2b140e6512a3e5968dbacf0e8548d32fb3fe05225ae1b35c3b700d83, 0x0, 0x96e4626a731aaff34184482fe2433c787f9f64103806b3fc4477e09fd9140be929c77cc4e071f7e3e519c3be5c564161964d00e4d3a2429bbfcf52c67349987c8e752c5006fdfaf2f7bf1a951ab401d5ed28a8d7c72c5652bd8e8512348475ad9aa107905039f633c5b9d76a4e2a71b1304cc855d2bd7794436061f572ccdbdab82a5027e7fc7c86be8abe25ff12bd65060388e7475db4dcb74c348118f29f152f6e2c612f7ee7e1a0e356521beca7cd4de7a2df41001c903d2708174c0f45ca6ec83d6f3da8415226279c684279190b09f10300af1c7d544004cde42bbf0c691ad90dd4a05dcdbd1cf8c423fd14c04b0611651fceb3cf19a2fdfefa627e164d4791d10f35ac397d92bd8a87f8007d4f9fe2820bf39dbeea45992d326d918912165d52cdb8a18a0ca3c2f6475af444950341b54bf010a98e0d5e1ac9bef24ba87cfdfe71f01e6706bf98736847d1c7a7eb6071f998b19813920fc6d61275540868cda2dd5b7d2cd7d7d1df1f96ad75ce3545f8b0c417b5dd86c136805f9dddb06274ffd726669f335ffbd170293f92574aee3894bd78ddae429a69bd45fba1f41d86b3d6ba7caafa7fc3cf9a76720d43, 0x5e3b3e3acbd4f4ce4dd5b2932ed4065003bc9dccb9c22441d838acda23bafa3efde0a4b2bbc9aee806e1fec0d0fbc6cb7830bc607fc7a002755c52edef954292105d4a51e2e29656c1704e5bf5c983869007312a9e6b5abbaaf769165928a45f61a33a65444d16a4bee36837a1cd0affad6eb219b4dc2917f65edd84a7b1788778bd136432f1df3fc0386cca8589af5023580e30359dfe07c37741e4492ad1b1c28e0cedd9ad732f3a3f1e3c99626a9f45290ac1b6785a2a399219c5fa0e9f2bc96cbf05a2ea0ea7f3b4f0b5fbf832056cd790ff31d8ff234494daa08a74b8582d8585b962b95d4c68c77cb1810dc5ad4f6394a1707e17664c863d9a8afdd1205d09ea8c961c51b898bd3e82fcae2fbe1d20771f69e1ad2112ec206fbc7c9ec9acff0c061e9a22bf2fec663fe4babd06ece74f5927a0a2913b8e3ffc41b7f7c1e284f3326928d72bf9d5e68e28e3d0bc9b47ef2c5961f0af230f69f4b5ed08580b7af35f13f72557ec5ecb76a874e38c35daa457e81a892334f3a787759cb36884a2b9ef85ee472650badb804d972d9554db6e7ee5f9eaa9010b16f2cfb28bc2f51fd8c9894b88562a058228a57b983c62d281ae4fe95ff1c990e36e696a211e1d4e0ff35f59e4543fe1e45488fcd47a9bda480808c8e0f317c05042334029920568aa1b53c0b53496c019cbbe987e3d54fe00e9cd2b5266d3bd1bc91ee682646e5fddbe115d0cc99e63a02819e9c8062415a9f6c49e7337ee5052498350c4fd70df79ae01e5e003536287b0603b57479da20da7455790a4083e6c8a01003, 0x408118d62cc0c2bf784c873b7198a84cbe70be9c251384cb8f83a1d932bdd14213fdab071eaaeeadc431735e7eba62d1dac93fecf3d03967559e04aaff7e17705839806244502812b08790c0e57e6285a6592bee6741b65e3d43a00c0d82d01d892949add1ac77b0d59a42087a2872e588fb2022ce78a8287d3b39f01af6537f6c61b2837e995866b0ed864d873b29155b213a1575182d64839a7d5f37de88cf9ae0e120968d389097fe5602c14b41c8d8e979a844e525819d622eb613c60abc4b86845d569642a4d22f36a7660e37b08b96e900b890a81d68a17eed56543f5870235c2b3e186ce9152c969949c163fa2582aa89a27a7111f34b2dfcf842e28c4984d39f2e2c2e5768b8e8da32f3fff08d0505032ec3a5c1a3234778d0ef5a670d3b125b6ef3becb40539fd2c28c70c306555814dab251f1c79578a7741a480cab1eb16247016ff0f39ea8742067133c88c08bcda72922b0041e92299ca7f71b8ac6f9415d8382b2eecd0745d2d5dd899ca8c2c9eeb65da190c9213246abc5a7dfe4a780dbbbae5b2473fbb0563ce69272bfe9ebb9bf14a981d496156de75318cc1fde799096447de1db69a94d780cc85a6d53d56fa11795ca1ef5e85217c9d3ea8c78e312eb8591889515f514314d165e59001469d07e0256379aa847276f50a2700d82d76260a1dd3781b96b92339a4871113cf0ec993c8334042a2417c403939ed067783422b0e8772640cd71562ba92b73808e9fc7cd900a9c71c59ee80857b42beadde9b355fab7a07d367d8af49899fccb71ced0e78aac249b5dbf7e4719497cb9f64d8adad84bd107fe4b1bc81fc531eaea9f6df05f19a4c914cac15833f775b318e42a685057e69e02e948db6773b89c002a60c7f070de071cee80681321e8a61ef2168e13e2ab85d1d8935847f98d16e564293fb28eb16c1a447cdc2c381c9b537f6bb4291dc94d83055fe621bc9974a467b5a4ac9845d460135d3f6b14d9d7d7f9a9da60906244f65539a51c9a15b7468ba493cd4066c505f3e864bed0d3e04498f632cd1e39eef1bf79e810f2320f670bdb8ef8d7c51f9064c42281a13325c34a1974173322205756cf99dc48de960e7bea49e53d4ed57ee34efa48f167ccda69d6014f72bc3ac243f6911543eededf672396e917e6fb4d8fcc022dc7e49e495b73ea9ee5746cdf57574dda67c216307f586685e93f5c3703ffe9f01e09c4981a6b96a91224a19d50c33a75dc4ea96a336f6b79ccca330086d83b4a40ff7311f11dd5c96a0a19da7d27f0dfdc9b405b5d9102aee5ee809284d59b76cffe7b378b59081be2d55943fcd96b98a1782b801e3a1665df6754dcc6501b7aa2b76bdaf3aad2ef90482fbda9cf398b8bc21e40295fac58be35051f5f105314d89392eba142575ff3bd826583071785dff360f93fc4edfb6df4a858bf67e5a74f25084ef4b2d028c2bdb1acdb0a00dec78819836b8ba8ed7bc33147c36686e52c85b7051ae82ba57f7a2a62d9a61a799095ffe49a69ebe5b6d41455c95eb2cd5beb6d14c97e4cc14af3f660f33eda35f61a90a24410e8291dbcde5d38355a349bbb8b9263836d965e7c058d9f5d8589b35457dd0757f8617a1e7e7d269e3598b61862, 0x186fe7d0859b0c7a06d1c1bc176ad242f95a3428df1927e3df97cf312bff20448bfd9d36bc994cfdb6b07a3cfde6eda14bd71bf7aa8211f760ad93977275b3f0be9bac9228850d95cb293f34079fa107fdabb613b41190cf03ff279f9030c59c4cae7d5f5d7b8f78ae9023412b0bc88b4af7486eed58c2d5c9d015220c2b160a8c953942c6e697c4f6858cb35cde9c62cda7b2133b58b9aeea2a9f4e1b1c696ed0954356f381830c574bf4537fbd5eb3294aed28c7cf42db41cf1e125191803cce5cba45f5fa69ed23bc9bdb863de744b29498ebfdb51b9a7690d56caaf4163dea92a2c402a4df96db8b06bdafc99bd3de3fb487e66d8015fd220e2047a2cea63a513d8f14e77f4ed37a1812e3cf37062e29e9ed085d5840eeedd7ba69c5a4792c0cb72607387d1f374054fc69e0f6d353d09a07116b3cb2e57339add046ed0c7309e16d1232c6664bc2216fcbe619b40e34cb7e7672ae4f530446cbe000097c07c9a37d7b73beab86b7bab4cb7b00268d42ff1f3422ecf477428f0a7c7effb70fc8236b9936fc9d101aa0a83, 0x0, 0x0, 0x8d23cfc38288cc9c8cc89ca0f2c076171830ac2bdf2e1e489a77c2a814846a6bd04d5ff425ea088b4ff0c186d69974ef71604eabb846e7552fb528404b0e9e4780dde5e392e893e414a9f4a6d6cdcb26fb01192016467952a0e7ef4ad5b7b45332d95367ba93e476de3b858705aa1761ee01dbbd0882482570eaaf1ca42bf23db58d48132eec6827dccf271a16bc2e0b3b7f4be48c306741fb657c58000c06d8f76625e760c10525, 0x268b28089ce119563c34f7599d7734091b4321a70067622583e7862c29a39271605c2780d3f84843528a20293412b6ca8650a43d4d2449844bfd9daff2991270b3630b4fe5dfd1a93df468e3ede767eb7c910582efd9f0040306, 0x2a90c4bd42c29a52179afd045017b23fd450447d9fa171e5462047cf980427a1991a47c734bf934cdb3c40ffa562d1685a0b36eaa3ac0601521bb717f6114b7ac491d6da39a77238c1944347616c84ef7b11fbd8585bd6d165a1c1b68dbdfc59a4566134959cc9d102b771b2131ee2213238c1407683f5b021ad60c941b79020c59f0003c6, 0x0, 0x0, 0x0, 0xebcb4c3a1b276ac74e915aee249e10834077ed59a751705dd0ef8c19491cd022375bbe0ecb5c5f8fa4ff6bc58d123a02cbc812d3d090e69d685e79c91b1dd9147b254907f058303dd1749c75287a60b903e3a69693d9f0040326, 0x7bc53d07b723986e8ee31f8941c78dc7cf149ff292101274870f3fad013fa4fd46a603c94ad65392a9f00954f2e3c9265166101e3, 0x2065b403301b4756a637b993f0b18ecca95e3ac8a093559db88be0a7606099bf45b019946170bb291f084319abca8a2ec787676a93234c5a9cc6dad90c2a0ea4ea8db57e1e23b5e0e542771cd3ee9ebe6285d5006f746897654902ba4bcdd8106f18d225ee223aa3bca610f2b49b9c481f2769055c90f760ba66b7adb2e6b6b9b6385d35e3cacc90ace3238d8c4627a5f61530c9fc3c73cad2871143f901830202271711ba867305b1ea3505bdfeeaf059642e4da1e75435f9703ea1e4ca866646d853f74e500644, 0x31b8d515417c345e77a96f2d63d6b7e454ca693cbb57246b51dacb9206b186ee76c271b15732275882191653ca5f181c47ce4fcd4a92fec367e75a5a99b8d0df0eb41fdc66e4dfb0d7a395743a9392279af476d4c05ab939084592ee8de24f222b0926c56091a2b3a8d1e5e941ee1849aa0a82cb21ca306a6d010412140424, 0x3bcd0d5b710d3b4caa02c343d8741e52fe0e8d1a0517ed0fcae33344900b91d635095ed56baa10b2e1545972fe65116335cdaf3aae555c63405ff0cb19b3b5b2a3ed717a5304d6f2cfd4e39c1c8823bd6ed7d775adf2761e9241264534905733381c2c94f94e69ef6660c38bbcaf2128047c6bfb1bacf557d265ca846fe888a73377b25745cb0ef15bca6bbfc2eb6d8217e9a1141bec6af82e3be114d87590fb0baa5629bc058565dac0fc7f21c5e054df0910a3a96ff067ddb224a4856993c1239391f4207ec124512d70443f0eb31f8452d99a20f60f6dc6d396d47af653b2edac8ecb0c6757f2562e3492ca436f8ae203352d0eb98b157a9bf5f465b73bb853f23d775e031af4fb8dc2dd808f8627adabe75a54c7a1c3760acc4b560ca768f3071314088a7233c58056ef67ce8fa5adecd4fc2ade7b5ac77bce724c6dd02aa8bbd8530dd9254264330a4c0128a80f22ce01d6c799a5184334166b03f7a9afd48eb0a159929ccbdc51fb6a9613097177b6abf88119280a6d2063885aa9362e8b5e36638ec1f8ae7a1fe002ced9a1484c29a1a086284c1bf652cbef6ac326f6fe631f44e7fb43e65bd8b2ba3ca657149f6b5bbe38abce99440a280e7a71754707533a78a92d91ea3f4185313453e5d38a3a7d902e6068ef0378340f5770a1e57e36ec97a8c5ea229993c29214f8c9a577a4bc04bffcb3d3d6a89749266fa1917f55d70fa03be8ec72ab06152a4c249ebf21865cf2c92d757f8d36d1c4e9ecf25700ec3, 0x24d964879ebed74e51182cc5600ae73d5e69ab528123e9ecbd79388ca25705b697b93a9a53ef3435ad07eb4404ff1573eb4f5964f30123c3154c64fa4d75088f267f6ce00010170633a55bdc2ea74590332a14d2011bdd00a4d4a5695bcc861810386, 0x95a14a13278f0720325d6a19e56f145555b18d839548a13b2d08e91ecdee859d3ce14bd500b49b7214c8d6ca85fe1cc9598f6bc4d207512394a47da94445211e1ab28eddfce69f2e669c9f9e6e57bf27b06bde67770fb87c9f8a8233bf2dc2385cf69617b23e7c8e26ee2072f033e8927eb4f115090f82ed3e31ed8b20b406d7d9f00403e6, 0x1524b492e2b198c785079d020bbd604a8faaf19b1a7034675148d2ce0e454205f99e094ac30889ea8197f363fdc1957c5d079984204379d7a962a2ecbe1b0960f2364f5ac23679f46c7f17bfa536a1878e4c159fafd97ecb12a3d736fbbd6ec70cc17ed32628607c7485157b1a47669535e3ca586787a4f4f1f79f77a447b9e0c2ab517379dee2e645b3a77a1e063753153de75c5f85488248c6bb067401e9057b5daed17aa24f2e0946757ccb2715de2c3f4e750f45f14fdd63b82020229b6a95354b5f7a762d87f188be689f91c55b34def50194ddf6dbc5d5de5a4a11f5dab0dd89e0d6906769385e86fdd3b8c7fc55a8b7fc71f3b8750256077fb333b680f61a2f283db6f2f43b33fc15f561460a6d985faf2c285e555a749040f62c58248684c902b1a2b8e0980f1a70c152bc5c8203ae72f73b7b986c595858ba0715f8562df4ffe02a1e228ba1983c379d45b5a044626b91e02fd880a893649ccfcabcf45ec40f05a7c588fbc62493a56be325ce04bb39b330476f6d0cccb7d98853477311c72c33edc9fda3ba458a729a5adcc037682a69be039208c49136e2fdd626aa7cfcb67697be558cf153c417e37ea637a23ecac99362745572fca926ccc5a053c31b32f89d8fd2001bd9c26780097979a7e1bc90161f8f01d93dc6493c4dce9ccaecd3b708b603dc8ea0ac3d40653cbc31f06232ed2ddbff458613b9d470099d721c1e7f6abdac9d4d4ab64f7085f5d2a7c3749496959255e9bd1372da7935e02ba00ef12f1b4eb78dc43f80f355e280a3935a1b991ab8c2f7a3dd38df4e8c45cf0c411db21212ebd77d2c65bd826c67764073ef9904058a0f4a606aa5dda8277712e8ef172e61e2af24fe721764295f5d289764c925832c261bbb2090b039a80473a37ba18a40127d74cdd9e86ca4f58b743e9b8dd24f768a61e70921cc6714a71a93bf83bf0e0bae674333d82d0d6d2eb0fc428c91d966f6d3dd41d5e823cd22bc565482f3293cabdf78e24e9d3376f1390382cce0553bd7bde891726c2a18d9a55cb6a963dea383a187e125f2c86a14d24aea11dedbca068d5e7fd90bb1ecdc232a4a79fc78eb5dd085d695eaecb936e11af7f412e2e2019bbfd5a4ff3b1fd55c870904fa1502ce29953d81f16c7ef817df519c9b09ba691dc56cb7855bc9aaba488e08cb791200611828444afd5cc93bee686f7beb479ca3eb43a5b6c2c96d55e93a1c4120e6780a3a87f0a992174554e7a0cc9a6e867c093aadafd2f52d0a937dd3c894ae076ee6996d8665fe02119cafba78d363e6364d1704c9ae8744b678c011667a0cfe7ef62eb7a543dfecec9199f0fcbc62729dfd56fe334a4e04ad0b3c457b84cb8709763450c17adf37b00e9cf539834781b5ccf62a25b19b94bade18bdc12bc83933279f73e169628231dccc0a7cdc7251ebade13acc28b979059adad91dcd9ddd1f744ac2b5a3527374a3d9367b52dc1b4dd57edae19310cbb573f03e2ed6fb0248e8c2ec4a2ecd22556a9b9f4d26e5851551d846ef0263bd9f2d58a85a7ca9e9570836c99e29bd9aac75a9550aa1b2ecbe50892e69f18562b4ceda34dc710d49aec4fe999e60ace3a6ef2945eb5c95292068884ca3e13612fadcfee5e80ed90194a4c246ba22b34eb20a0df66fa172e3caa2b497b884ce58fc9f3a9add127dc21e1167cec714f27640d0fe513e071efdc9e962e530698f67bbdddcc3af17aed8905ed2a9417b8af80b9339d52d1ee8ac3a16cb461d006f9693a878c6199dc8bec4c23e36e0fe22db76d2f6895f0f837d0338e6b6c0e4e534f89b2df6189d74fde871e424ad1cc27048b198d1727ed29bab10ff2398dc34a8aef9f2b03258d86338720e3c4ae9779c1013cf6a2ffff09cd8c439e66dc5aa8069a3bce065b341805dc1ece7b00eeab22d672519b687c9ae2f1a7841954ee3c8e831dbff8e4f22836ab71b975865623bfcb2f5b43d8aadee21e429ed9e12304dde08a935cfc524ef413abe10187d90cbdea1dd84f5bdf72934110a926b88a6a6f72e3bab6fa99b443e9db019e0b0546b7e21cb90f0237c5592e8ff476bccac19f78f63459dab6213dc55168b0eee5c3c4d87656573cd7ded37d0b3a0e4f95eadf5b090ad8bafc95a45c6a001fb21f395214223cdfbddec62bae9f37ee3f879c012bb77bc48a1672544d11991afedba73f93a89c15af21f63c7304e34967817e49eb50092df19fa539a540f186c9c0e74ea2eeee25e33748046f20d1e21eeb2b705f172d2b98699889b89cb4db7900a0ad6a54e101bb6ca3e6095640399b9ff835c1dfbd042e00e0c5a881b2edf656c2821929a980e3236da6fb84dc35407255fc556d84b47a00d9f0b4af66c8a94e90159962e37e674f1fdc9079b6050e418b010f51d7dd338fc5b4548589ff17c3ad0c788d14fadd2968dc47a0d28cbd18166bc03efec7751fd1e0a55d5ff1b1e2951cf9cd037a21922137d66bd7d8c953b9d70f2a10edd74cb73bd0b5b4763e55bb8f038a4c2b6751bb3c9a97e1b59abaf05688c9f220e89034a10d20050753b056d53222140f1fe763322dfd3a21ec34559b6d2ba274e2a4008c9725dc4ba201841f0110283279896f14a94c65b9e1e282bcf1d03023be89c22afc2f20d11eff518ff7a653664e5386fce4c78d83082f1ec32d050e1b97f742a4a03ac6a92dd0e2dac2e66ed1757b2e35bee43514851313cf7d7e2436920d8d9bbd537ddddee6ecb75e95fa18a7138da455f3ecb9732c105d2eb0f68fc287462d7dedfc7fe7dcf19ca5f263eb4842ec05a71438163dafd9be3ffe5c67207a70401152c7e89cb8fbe0d907d82cbdf1ecd9517520996744960b96b3e71c45eaa28c9c953fecf1859810d756807281e989685eda47347af15315a1f72ecdaa5bf50233d021f69aee70dc8e846873c4abd50a88d5fcf0c1a2a056288f7c6eaa5ffa79bfa25e16c14003a37fea9a658f78697b46711b69f2dc3381e72d6890fb333377a0eb2bb6f3aebef8a3387ae03e8248b86536ffacade4a0a8d39b8b4556cb7147b055903e9fd0d606f2682d11530380475ccfe57e3d967fe180920a328652dc84b91587090c7673abb8bfd6a046161435f2cda61477088c493ddbcb2de226c0fd23c0f07495bda3f2dbc75b1a1c9c9f7a17e2e290557346d1e96d6a2cd302710be20a0d20a93f91ff0ab1635e708ba489123adc3859c8ff42401d83fff5b662e8aeb7ecb2c39acc0db0304cc1b329c004d48df699a0c03c282f4206ab80ce8b666ace0c076825efd663fb06fa80f8a0a954df2a2b0081caca44e1904aee77e3ce11d8fd27051a799687319730a27b72c8e8dce2d5363700cdd836067f5c1a6dc8eeefa343dd14c4f477bc2f2f6d636af38148378aaa3121, 0x1e8ed58d5afb2f918021f5b54cf6327c50c2423a97c37cbfadb42df90ea55798fa14fd500061aeb054cb484764d8940861412d1a6646110b873e7a58c4a893eb8b6ccdda4648ace94d3bad68a273e7c94758e2b0f24ce97a83c074b9042e9e2fe91d876042d41124b466aca0ab40837192d170d857229a981447bde784b016f815e78d84c12d35966d2f72f4c984385059898dc7a4993791dd76d90e1926aa98a60275053519b13bc06680522acbb1f575ff33d187b22616c990e5bba18905a3195a600584, 0x76b0592893ca13f7211278612d6f2e359e29d668184816d9607fd56e3825fe1df0a59de002628bcd631c372bc0971c54dbab2e71a5afecc35551ec2cb227cec3205cb3fcef8cd16810246, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1f4691573eb7a24f96efa9795f9435535ae2435938362e616c312955f6b539eaf9495b718bdc3c823f93509a57ad8a244a77d14dcd5d2cb2d1fa53184da7dbb9b36c7f062b47d5fdc8634c119c90b7cf9ce2e790800911f1fa95b03739cb0a056962f691fef589d455956dec7c758a6be934cdea037b621a2ce716e12b5daa45d8d111ecff1ee70c157b26f1a79d5f66b86b26ae44854f26b2833e38849b53e41c032956980c336921835522947f2a001a4665585520678ea5c005482bb21c582a860ccb219a5fb7a1ce0cc68d5d2e08bca33cfc444651280294c50deb714f019ec7b8e30cf01fb8315747bc9ccb4f7da76ba70d1f77a8baeabe20983, 0x90d04956c8a2f46a10f6acafd591e052cb497708310add2c308f727c07e233006218e75a62e9258458dd3726c7f86de1ba6baef211f43402ff2e1345574af31c376ec682a78c7b16636c15d5f97c51e426902e718a7aebff21d0b8a1ba9213dfa792529669817427851b2acac3d079dd0d7c34dfaa4425b9ae73f0debc43e1245a4842c4de3a8779b548161f6fdd5da65fc717c5f0b59f9acf936600d69581b614301e7cdd4e25955851c960ef7956a165974481d994f88c5717524a8d86153f9db5bb559704ed8a32f0a73ad50aeb15fe80bfa3ceefe4be3e05ea4805448a6795d8442768257fb1870ee4bd159c2ae33cf2e20a4b85956cb4677e0d37535ba198bca9aa76ee9f745a65abf0a8c122b4722a70412e3a5ff5e069aa6210d2326cb25d688ba3ee6c723e2af35eab9c445d506cd1cf498c3d532b343b771028413e43d98fb0125ea9124c365a0eac0b4e24bef2af5f9cd260f76005563449c7962177299ee828e72daff6c818975101a5ed96f3f14fb4ae4026b15f0da52aad7d577713fff8433da9505b6cb677ff2520f08bc4df3875126872afc042260fd21dd47709bf2a4a971ece5c619b0f48cc0fd821847821f8e201d016204dcb4e42eef4bb5d7b898c2f39b462b9003633ff0038b288cbdfc3a890b552c4575cfea147d901513cf50df33a0106246f126f30da18d097c9df5d4d775e5698083deb3fc1fddb4c42ac5c1486956058fb4979a039e72ada82c7ca989967de7c2d99b548a295ec37c00dcac10037dbea77bc50341d7a4115efa9c6e4a183669a2dda439daf5ebc1d62393ee43921651f7d4d822be69b7e4dfe1acc24c4b9102a6eeab7fd3dce522b7d6d955ebdf53e298bc9e859167389165e3c0ca1a2833cfd5630ad64e365e732a9c32a72b60225491021428668b3e79b0bcb73c4f9688b07e929e20bc3, 0x0, 0x0, 0x153a7c1c0deffd9f4702ac312c284cdf5ac6295cc0c1e812e26908f2d58585a7f6a6b7a5a5be2b7bef088278187a3d5aa6a0e62bd283cbc20880e21d5d88a98062f03f5e9c507ec2568ff5eeb40d721b82667b8729b9779aff35ecb23d817e5190ad8d0238fc1e95f5c00a0726eb4061ac17ae32469ffcb2c73fa7c12bccad23d0615d83d1760b64a94699b44561a3adff8edfdbd776bb29a97b1e1b10ade8b17391a686ddcc1317d9a0dc6bea039a6fb189d5122b74acdf33585d0fcf561f4e0dd5de15aeefb206f7700b32992bb848ae49f3a4b35e62139e7de5facee509471eb3c6b882d4a68cddc23a83a4c6e8ff3bdc52699916032562eb8e7ecdc1074aea60bc251717bfe933cc4ec9230b9591ae4f0599dbee4774e09c129cb6da90c768e88100419e44cf1b7e391b86804f9bffd38bddb1cb45a862a4dfc9940fcc4f4025f521bbd3459b9202ff88d1c1e921d77ce69a27663ff2f0d8f23bcce1e9bf54872fe8292ba084a91b06a664f80be1c956cb2662e09240e659a384ee5c240368bd11fd2a23f0f4799d00ff8a98a1ebe882ddbd8f4fa273ee9b1dbe361b82eb1c230a1f1da05c89c1aa52cd1f807770fbf29beb401279244fa7d9064679b001440451bae735cba358b3647c25b2baabd8b0d68cde4ea49523a078da233f51404c65977ec1af7b19ff8998c678cfdcb1382a3fdf7c2d07bc1517c203954ea5e761c8bfbf56da2184d0614cf1a35e382a166139898156067f1935d17f31a4679a44546dd0d2088e1302, 0xa7ed23a7143df178c252cb8f48396f0d24981ef8fd03fc36c60e49a3706e759e7806ed4db0e8ed387adc83a6ab30a41ba0bc4366ddfa8d58fb27b91d10dc09aee52bdb0bcc99c2f6594c2fe71ae3657925f2b6c694b880ac2adb422fa39850e442292af5762eb622adf4232801c75cd654be87b1ffd96cb1082652c3f4e94a1704575cbae16c2fa24b652fca2f88893661f52b6ccad9ca134ed7b0888faa8ab78353b1afa44042da7f56092464ae15206adb7477c5b29d728e9d3eab59715f66bedaed8fa6c1e07ed1a569d1c97fbaeb835b5c58a3c0f2340537a1c748280adb640172cdfe08bceceb0642789f394fb9f5a132d5c7dd351333d8df4c4e0caa2be81592abaf4167c70653423d95f95b92c7f89185f1092e0b6d905717db81bbe0e532d0a58c0991ed10a8ad0d1fb041610bb76df6ca58e98f6dd985924d56766f7cf2f8a88d70c79632db25c76bc6308029cef42071b757353d026508003529aa377671d38d1bdf402ba62dc19fcca5cc4ea740cc8cdf5f3248c403cd3bda773afa45270cfb30d739dc8c71df5ebcece19819381a8067daeb76cccd02f4bd00e9d84b392347adb3244af5128bb15c3f7b20b352b4f4c1d92f2437a3617f043fde9e558f83c63e6ee6a7240b4381ca6b45957aff216a8183c7b10e1e1c7276aeeb063fa880a9fd46466fae54aa876557d59f1052678de8aeeccd6c428602c27c1ae3f00c25e60f6c137eef01ed45758b4cb48ed1420e730f733c8e2869ff789803677389225059f3b8334691b793ca1a90b5b145791defc60631b6d01a2bf0a3bad05a0e4d5c11ebf1567bb8b91b172ec44e71dd8809d28d87e31118686a72d42172e295516f98395a9b8183fe516b95db8a2349bce7ce9738d1fc79b2648516fa228d15b1805ee052619f48b5846cf9a480d92ac9b0a97bba7ecbd7db06855d49296a27c80a2a45acaa1a34391fca39cc0eb7069ad0038af845e1592e5cca5ac7a597ac59a3d05f4e16f067ffd9fdacbbec61f88c7e79ae6536b54b3af8c08f200762c138d0165b2c32a323c24a817b4859708b68042c9a7f56fbd5d0ce31342, 0x74f76e145946d9e865a6b77ae5dc940a4a8639e212831da148c570ef1d53dc86f949b254730ab4544fc3b449ac6836bc62a326bcceb69ca79a6767b09f7f290cbc5becaabf4cf0a13367204ac2baa6a3f795b725691ac57b3ba8be523bd24c8568f275d121d1a29bff369c49a1ab0fd208e2ff91e696ac22ac068e36ba5ccacbed319d19cf4936ea72350de24fdea7f2e85955a4ea4a8a711638358176b8715624857d31bd249d3fff7237f29b18ba140e4fd934323086bb8463f2d260050ba48dbace14ee07f3a893dff13f938d019fe810d907ac4aed39be9b6a9e5694368ab59ee29c8bc2b3a683c3052ce2b041996bc3210a46bb6f4555b85b71e7289982cd5ee9e8e6271b4d515b054679eefd8106ce044008f63801aad14cbad7b5f85815f2b7e29503a36d6161ac9f866fef16c329254d282346d5b1ebdd40b0207edc9fa843869a32449ac5b34483f500726d6de3385c3d5e4ef629f560f4ef92af6642a652b7671fe1793776ec6ea686d04c362a7e71c1412856a8a6585b4a9114a09ee6bb25dc9eab2dc48c955f838860975ffbbbc6b77dcf66d46cb4c6731f513588116f412735d9058615338f1f9706e13c6d4a1f19928c6972761fae5127cfabf498bd2c0a4d5a51c2e395640cf7d8f0dae6d56bf288f6b63b2279994830e9ed4a1b542c5e35d0aa120ab7fdde9ccc2b867e9114b9e32244531ddcbcb3f2f4b8ede10c7bd78d3ecf82cca02cae525e8c5b1ee35693fa47402c3671e26e786bdd976b7a5eac614140d6894637d241a27236051f34501164bc83afbee2d19e6bcee212eaaa0cfe570ae4bbbacbe91d2fb6f3a8210a9935d84aa858da5f95d6803bf3e5e12cfec4c90fbb57f4f57ab8c4e6694dfb3f5150ab77c429846b88c1304d5a87f860b2963a7e7ae896192a39f054b448da8234ddd06694468ee59e052f2d6c452f17a797bf3ff32df1ebc0b71e656eb8bb86b5239d498f903aefbe9186912ff94ae4101afda2bff80ad977f42b78480fe2aa121ac7c13243d221b20cac4f1a9f37a7baa012af573fc8ff76b1fb604da32d62294c0144a6dfcc1a90fc7030f36b4e15ebffb51e14bcb257ab78a67dda0e91fc0e3e5d4b1281c4b8fdc0cae4ee6b619e36020875c6682849c2d0c87e50dbef35568b9828b7463af1e7889dcf8d79357c3bb6a64fe209d50155eee56f5d164ca0f9fbd9d1fec0040b8a52f96bdd2617c64822a27145d70c9c1d28e8b2ecea0f7c5328b0679e33c2d5d1476b38fe1d513417da7c82cd5129255ea2332f0e78a9dcb11e0742469ceac7ec0da8171a0901921e20d6b85df4d315f4265baeb91904a09963b59417906bef54e757952bc24adf93ae59d32dcdbd532628fcd0dc8e4c414c859226033f5f84631ec5257c1d1e5e7d31070e98f80a6c8082addaeb9753a33165b1cd97c59f3c21a531761e9f6c04c40bb14387a6103e59039b2f8bab153c7e581eff508d4df24c25b0af2b0f5c006b00cf5a6761a65956b6f22c8a21e2d38c8e2acd73f91572e7f3692ecfa44ed2bb3e95c6102753c21b150ca6bad63838ebc886a0e33a390d816c8f37b47253aaf9692bc1c5c6dd5951971c8be80ee04c534ca375fddba5113b91431ee13a70b921b586f3208decc697618dfafb3f517ce52d94cd23dce8eb72ad407ee8f5d93f71f4def5e6df43100423aff02f3b5a7a9a36e40702f556e4a596a194de357cd054a12f20be7cd1e08e1e803679e958cd73b6d3bb6cbfd07a445b1fe32207557743907ca7e0220356b620dd5af82b455e12c6cead81e82, 0x6c47a713790d6e721f3120edee8d703fbaefacfd92a234712a6973c47985d990b549e4d6a8c03322bec2273d8a9a408ccffa5f889689d9c7e7a4916a9fabe03ce382b43fe940485181f3442e90a32567191374f13f63a9c2073e6032947e445ebe07be59b64559a8c02d9adf8d1dfb6f00bba21735a61f5486ea6e600b8014173702b820c407d68b0c64b6a90ea1996a3f509ed990a8040db06865e5aeb9bda50a4c87762a461563d515d413cd3ee681f2c63f947944d0c132252930888042bb5af4f2429df230a9cacbe2fb225481f990c685f0a0ec722e6406b54de70c92c6f245abe79a0600f64ecd078eba6e8d49b6bbcb4ce688efd8a39294826240b4ce8c417411be2020905609189c01a5776c2825c6c64299dc89fba045103dd214ac1fc618c4d54e9f455f6db979bdb4d931699aa18fa809340651e648e426589897d7a9dc0ceb2039215e897ace8ff6aa4331ac75ba1ef101c635453495a08f64374e9fb6d21dbf5de874dc0c7953ef52931b02004ba6c53d0c03b10ba8be6b73a7daaea6ee8cefa667c74a6372d1d32ea8cd527dbcfbc140cee46ff28b4185a640629e1576d179940b844f8c8306bea9434d1be9a91c97f2ae17f826a2b57670cccf5a4ee94b23c1bfda06ac62d4d603df58b892d85ce5f4dc3141264a8d67875edfe970287e1827048f01f9ffe82b57c71331ba3e537c1b2ac67fa381c0bb3615f3c3e5f1b1bad0d9d21e1e061b6598839c464e1789d1020fc6180388614c7bf9fdd81e322305433c991477747382c61af55e1f88134d931c2f6f6a4ed37cc1556af686f1cfdea1f99f7e072e4cc090039a0d8b65d40dce034a307732b5b1a7eb7a5cc87e66a897cb8d536d074a9084667b124cb476d3563d072b960c1e415cfd474bb19dc2b2941c605832bc2bc50ac9532f4c67ba0fb3af08ad281022, 0x0, 0x1010191b66a6526590098dcca510d6720396e8fab48f923cd8e221c10d4ffe49c4cea195cae7e9ce0a84ea205869648b0c4f294fe825a15265e81cf55c568d23299beed9a36fcab7016b87d569f749cf15f3c12872e1ea13383bea11c104ea5d7551fb2a55b247e204b19a917d5ffee16f1b7c53d5841f91f6c8a69ced48e6aa87103a48335ba109c5e106b399b43fd6e32a53754be32734f311ad2d1e33a11117282b53c1a9210fc20afcf6a103d5696b480d87a90f56fe93f86a89e7c14b711aa0ef07aa2a9d968007989a2418da709b7e56603f5a167be01987706bbe810f95658f5e23a769b443d55de909e9440adb60016cca2fcd1e217250eb3abe764d0249e47b88db430dd9cb8664d159ea4d909e0e883b8f5d49f5aac0089d548f3374628753313feb7bfc09bb97079f9c1fc38747d36df98e9f150ebcf0f8f8dc557535d531ae40ef10f45d23c11be2eb3a66d79b3d2ef94aa9efa8d495fa04acb884e46cd8970750017127d291f611ed17f9a68d024b63f16eb108c4e86126e0ed00c2f8416240f97aaef35b49edf811224822ec1bb7b0008d64c4900e185bbbb337a5d969c574040907eefae0cdb82fb174072c7ca11ed6ef6b6d905fdf74446185e33577d2a35e780d7c65fd285d3016723e4faaa8a33a5cfeb4c1420bcc04cb653accd51aaaabd1ff1b8d33c6ffdf63cae7ebc1dbbbf5027787f4a3ce029eef88aca92e139255297bab1f66bf9b32fe10469211ec75b99baf83080541440cd12b6792d838c9083773195f25c7bc375d1ac64aadfdd7b28d8a35acb1417ee9657aa086e15018656712975a3dbad3dc0e9215c513c6e45e8370fa3872cc29ae2ba13a221669ac3ec4e4958154fdf46f6a08fa978126006cff79bbefe270c8bb861684defdb383807ce7cdc9571bbb0c87deca3e4192e38c86d4c491c25085e31f96da0b50552095bc50f2a00e2735886c6b4b6e2e55f566d5b609e9c85b8db23feff64c9ec22c75351d25cbcd4add0a275a4afeb6ae044928d96ea1a8c97e4e5496f29941522687e734c7acbfe56fd4cf42bfd0d34014f35f0c97043fb84d702f6a4f76efb6addb71ad8d9ea8adf6ffe1362, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x2e19919ea8c2af2188f10dd51b8dedc3e811f4cbcf5b253211a3c10d876b76e1bbce966cc3a5ccc3ecd6fa177cc875c1b189acbf0fdfbf6bc0dba034d211a828611e27e0ad413a9ce757fdc7102f1cb903be9a3c5af33c70135fb004fac82086985adda04efc4d75913a6c6f69d90067dae47a84d4590d067a1078a8c5a6d187ebc221feb86f03efe834edc7975342443c08a4a1fbb6cc481235183c27757cc1965d16ca23a1e274400d6b6c1c406459a71c4731a2289cd44b007e4, 0x137ef4e0ae22765aba94a41bd99f080ade5ff7d8e43dacfe9a078eee2cfda1a3f58804d53daac53bed5655d86b2d8e1244ce4c107711ff285edc346a5f1aaaa23dd247d5294c38370162c5e4cdbecb01669ecad292fcb5e47c1db1b71c69dc56f1784f0b608945a9474c93d7851753a743b972809c2945fcd9091b9616cc1418440e78713744e5ac400d3c57600d6a8b8bc1d8ccb4a6cee03cbf5c5799c3391d38f8bb3ac76aa599d4150452a056ddb6194bcf07f5c7e77ac7dd8f0087f9305ac118a74ad6f7ef3aae4bf29dd6526b7f428e306772eb3ed11cf4f1ef9eefa59703f9850209ea05d8683fa9743266a5222ec571981b6ac5f31c1b0fc5004368e551885b0df45ea1b8dfbee52209958c8b3a1726d8e1eb4679067c031d798dc5eae07cb28dc9a2365eb9b87cb7c016cb2464d9e426500edf62ae026a7bb753f1201114f363a49b2bd1acfa22cf07b136943baf928fb2448f00e50b4aee99278802f998d15e62e5a7a63970c66efe133f407ae0b3a94e7157a169ff86402f1978c9fc529d3d51fff79d50a173867d343f0d30c7e51a5c1ca90d8b7bc0d7fb697a88564ec3c7627ecc8101e1e84d8e0bc703cfbb5f469e25e851b9c127514051b9222e6daa014f569441ea96fe8db6a6c24e33dba579d2552a355fa8fc94dba07a8a01dbd50e3aad13ba625c9579a6f442949fdc7f94c6df1b02cccc2b966ae06dcc095b37c36f95e2f541dcb95f6a77ed935fc558af77a8bb195cdbcaa618c10b75378c8038c56a5d42537a4cebda077b11a6edd18642e5cdc9b3db6e533ba45630f01bda0ae5edc7447c66783fa95cd2455fd09fd37c7123c61937cec9524cb71088e4c8c15ab1fbbfe33f8d22a20cf900f9d419e9ca580ca43aa1697e863eb5f17d01a52dd66950469098e158a257982648700b9b690cdab60cef21696cf0a7551c8e2de0a289b83b0a6c4a9595a92cb644262382b3001737f2662b6870875c2369150e58048fce8418d8f8514aebf1b76ddeef7849b29588fe9e73d1dbeed9c5f1b209d0f3e93a91fb710a8d49de053a3aa2eb40ad92b601c3f50ca4b5be3b69f1469bb9971f67e1844bcbda4799b0e192a2f0541af39faedc8279b558df14c937a40053fd9b1911900f9b5c5f35832028fade3edb243a9f48e9249b5b2e4e5a802fd38582f962c8940b060778f4657a269391624652c244b389444b2d4eec31dfe4b9ac8dcbff341ac20c859ee8153b68a11be6411742c4fa2375d27a0bfde0cba9833f8b943bb0135e781072c3a6ad7957cbab71c538efcd6936b3988668b6fc4bdff518398d41d99aaf842b8b449610321a554340b8c3aa16e1c6dce7cdd94d93f701314cefc6b3bb47a61362b73010e3bd1600aca394c811fc408b8ba48cf088eaa32cb83d3b4cafe01b41, 0x0, 0x648822eab322c02f9c5c5cfb29408c35be69428aac30ea01b599d934af460ed71173d942c71b011e1dae86c0f03cf14ec637d7574d3b0da7de91c0794c009e8c64adfa843e33f302e1d158fe7e974e98d9ec91495edf8e2cf0c72170d714e728df9fb932995bd0e59e2dbc74104e310993bcee2c55e4fe75bff7d13bef1c927ff7948fe5fa0e9ec101630c57e93182806a44dcf1d81ce34649e45621c4a8115fa267e565bef9ce719ca4e30835449ef435a58364889aac978f2d6de34e03542ef6c0372a6dd16a408e535ac43e5bd57cad41153b86fc3a9685ae1c32c10e804e7c7720b433ca5c542e3592ab67261a045bbbf60e1144a7d3e6c736e928bed0de9cf2a22c0f8c71183d50e2239cca491852d3f5e8702ac837a7c1feba3e394856fc181e6b1f8e07d159e5fb606c49d72dd0d2cb4abd8c314e578859a5bbc07b7c7b7faf41d749f1da1797cea2dc44b5792bfa8bca96c2608426827ad2e98b30ec1b71c3d0f8d4d81ac6a8bcaea3f6dab96bd3ddfb15423b5e116b5ff8c8339a9247df7923de820364f46ae8e302923027f79672a25d02c8747191fa9decf453fc7783cc9fed1d011eea6ddb0ae83501b815afa090135b3bcceede658636d6bb0b409eec383c02b976a8534ae63bc1337739d90d6285b0193e56bd5e25d096ffb9f2529f9f8b8814f65737aca6889b18b09050f4f693f2dec5c9bdcbd3723c1cae0fdf960c7274d2589b9b436bb18f4790661fdb3de9054106ce3f295ee432711693eaa2ec48bbdef5b30a5e7db0a88e8649e8a3dfdbce999b96bf91769f9121cdbe4dceca2129fa6dca2f5a2fc49a250cd69726bfb57dfe7b9f9c5dad6429dbde1a4fd6ad35235518576cd1a469a4fc2ab971656e425c854d049a07cafc963cd60c1b8a0e3263b23398a98273731d6df45948aed5b8e2699088d0f95bad4be55e2807978f67d70737fb848f695687ce07ba1dd8cd2042300ad26e191be3013c46c9cd32b00d9095feaf5ecd3bab6d69084c32b23dbbd3822239c817e5d89d3e13cc1213c6e6965fa6f4bae5358f52045074eb8dabde402862474365e2d84b94674a2eacc0f80b96f6787901e79ab36909e5ce87ea17f602ceaa94ba291d8eafa04374169790b2eb11750dc6d9bf3b4fb179dd346bf1c3947c36ee72c2658623978d948ce7aa20ca173d41f9b53e7b8439adecab7fa5bd75825a8cce8122096fb7695e7ac3e4bdb3de69fbd7a1050ed1d904b029d610fa30ba0326bb526d75d3013ecebf133f2605b8e1e14eff3ca329d78af1049372d712efdf875b8d6e6dbc718e7238ab0ca906e814a13f9c95a82263b3543ef80e0581781ea485f77b24b68a04364fb6ecbff82ce875966ff5e30aea4c97edcfc04c49259a1dd56c04bf8b2b2d12b6b6f527611fda2673e1550543cd1c42a70f1c86ee7dfdefeddcbf686474c14098e21a92cab7fa6047bca3bb7d3a2de9595cf3cc1af97fab73a133745660b0d5591e321dcf0e23af73013550f6e20ed6f7f0da5b973464d2648dd6952e6b516a94e309034c4bf9323c738e97ce7a8e20f16b1512833b826566b08e896ba94307d01b611fe98a101f09c8c274fb0ed666aa4c3c51b59ae4cc3977089ae4a8e416f9503245b3c9947403bda9621a812234ad944570924691cf770e46b312aa7fe874949170f4b0862684fa041e150d8f6c8d76fc72909fac6753d87b3473eb5b7504659ff211b8e6a76d6bde4451d262209c0931d20d12b8f7f1d35a50effb357a56f958be74625f7d643cc29dff91e7bfdfa574d94aff6fde9388e841fae0e750390775a0b37b65c3186fbcb744cc465fa2f1b4032ed42352e7ba849444071407626d5f85b7e5681e0065b26afe380adf19ee219668cbec9cb18cef282e9684b8e48bb621ab676a214d1147a67a744aa2fc6e8b4e3688de12513a4f0a9b83c5e586ad9f4a6733e0efe4e517db48b92587d18cdb99f7d404bfaef0d3ceda44a7cbe13c630a35530da1a39ff50c53815cb5ea293f3984f948063297f7f0283ced469c2a485ef4b2d1b07a8e2ca46f501985786442e143d5420275e4f0d5c3e664f4577c02f1c86205d2310a4110ad9289d63697947854fbea55071dc1c5c19fba11825a8b473ab0a8e8754bbd8c599098ea0cb355d0252280df4825709506f8e77b5527ab188521080be7f21ad25420788432aca53c0251c88fe6cbab86e4ae080b743cb3c8a3722054ae88b8c409c306f8336a73326406081f1a4e5d04cce8c3dbe62d46790bad9023410f441aa5b17b134a2c09f69fdfddcbafa672bf1673fdad701db2f09fa3bf145baca189b0f1e67099519d5cede3b147bd526edd50635ea9a302aa625fb094a2b5b47757491579385d4dba347b84e8350e28c90b2fd523cb06763cfdc7752834ef63d94f0a7ffd7173039a124bcdc1e3eddc207671982eb6ead1303164a30b3922582838b93c96e60c92750323706e8824e1b218d6a9cd3a0a12ebe8175abe057612bbf5daaafb7b60b50722babdf7b966b433afa43546a6a25b6793ed0ce9cf103d2912d52e16243ba51959a335b0c49141a5c280d79aeeafd4f0ccd11cbc9926931f3eaedd7b66850cd99266ced03d30d8f21ab430dc175bd99cf1a051104080bff8158253bc4cb2d9bcb6f84363169575f8a12a0ad6c979686228132bdcc1f8082c13b3bd54570bc7cd19e971e0734899fd272fff18f72aae5bd7308d59bd8141cf1a04b962228216e42e52604845ff1cd0e59734afabe4849fab66c18c12cb1501c22763a342cf2d1ce0da616444362eaa3bea26135a81a733a767f4d4d3a93e382a8c0f862d8f1ef1b15161cd53240f211d4be146418481ef98a80b4062f7de21d4d3989738ce1556380736c12ab9ff00e87f8f482863ddbed1f52b29baf40594839dec9a1efd49d03ab3246ee54fb7e0ee7f2823ba8b318a655e804bfb82c2f5d4bbb10ccf0d9baeb154b22c51873ad3deacdc6b4fb96e6b5b33761c8924affdeb5e7fcfbdc03dbddb0eb74352f7cf0cd4181d7505a1891ad596186d82efc88b5811c1ff40dfe7603483ea8a9c4468ed886689bda4cc38657ea2ed1a134925a059f766c4c0a36931551b3348a51b03c6269deba68d691d3b8b8f1b1c3e89c3ec4984e9ffc5a2f24b62093a526c0ea5b535ead7e360add60d4ad5b7db2db6cefd46897e36554d84beecb278da3c37e715e2ba0969cb6b38fc0959258abe22d1e5deb5fa952bca6183a5cd18c8bf803e35657f9ea11e7b09ac2408c9dd9779685f3dbc13326bfe83d647af31999f136e0fd719f5bf674cf398ea6d5b09ee3ae998ad621bb264f76c2f52c4a938c382063b021b235bc871b9a038ebd6ace895674ce08f16e528db77569d8ee1cdce53fc727b0c69118ac68d4c48112c420e68b19b5699a1344df6eaa8fa593226a205f3c0b208c9f6e45020e610349f4344b5a05dd2e1fd7982bfe5c56820d613fc615c8e5bf9d5a7fe87043a9eaba7479a9e184d1e3e0e2833567f9f9bb8d00d03e3ea4ce8e2a90a16848f22460e279fe8bb3a5a17496c2f366259e84b6c7cb7e2d269270028b6d021747715b2656635efacfb6e8be7d9b2f103220905884d9b201ca82bbc05fb5abb2fd5f6a7305c94ffa962e48b01b697704f6ea57834211ee1082a37f7b344c80b9a06cb5913b8da7aaa8a33fc9132f554e1e527deb3da347583dd2273bdb47928781749005cff15732683e1c5835fa8041f12c9a5b4cf547a2d18978c74935c04204ae58e93a8b73a689008e9592ff44bdf5b82a1f89364498ffb0d5f81f3448a0bf074f1613aa21075f9272d200f82535f8b438cad1539bff288ff8a1fd1e59931fd7acc73d8fea1cb808c67b8964acae5ecd5913dda8000019d3254f939a526ef114bc7786a69492d50740de75a339d7d8455c074376eb83657a259c42149090e6d34f157af3ad74b93d01c97a94dad91acdc315fb690b3b4ca297afd1428c48a46b36522d595bcc39db8cd92ab5ac7e7ac70eb2a4bb03e8abb514970618401c83fb4ee56e282a7f91b39b058d2af4b7d1cbe589926d13c8ced66dfbe76d48652ed5803a8d1bdad7ed5d30fef5b0b14f94c96ab907dc22cb180147435b9e95a9fb9d0d700b271f42246f7a1ad82a25c3df8327be38df1e519d579fbec19318ffd4942a6cf49f51612a63b900a919ffb7cab882be83a0d7b90c5ba8e347734148bc7d7b6a30b857481a1544a13112bd03e44473488e67c93cfe37788b2fc0d9e6b3b9a74c2c1bb365e4a7935127dfe14b5e54aaeb82cc8ac155b4135121c3d22f4c9abc34e6f3972aaecf8e41fe01ce4edcd9fa7b51b1476182e0679e6c41d41efe2cbad4bb4318d0ec8cb64a4c364c8be5c2e9e1e722f744606d7d8a1ab7fe8ddf77abebd652b79a598eb8f334fce5c5f1f6b66a8afce27c7809c76826ac2beae9be63257da77430c6bf5b373b168ada304d6e92535988dc5ae6cb08f2e77f094b65eb221efaf942f55d30950bdd3a7ce7d350d74f9c8fadc25eb497570fb4a60d5e5a66beb27f1e3752bf72ea9228dda1c70cd17c42c18f2ed22badec1f91a2eec91e6e4ee10520296e01ddfc2048fd6eab649e245b94a8df2a57ffa27ab9ad4daa0e4f3959eb85044ff16392c5c3cf679ba61f570c28fa5e32ef6ba066f99b85ebc84afb76cd5202132c512eb22fc3f078513250a848167b8e351a2b399b14e05c792c505d4f94bdb9d9038b3323824e8f8989aa5e7ff8d27616cdf2319114ce908da37910350705d964225bd5a0bc07975002fc92af5f583ae4ec3681e140e7972eaa072b4f476bf7b30a2826e6fa14ca0c333dfd2e707bc8694cd417dca1215f91540ecc5267fc57387f8eb78c3333424880ea722089dac69a4ccd9a2c62f000720d98249f8262f3b571f1c90c2deace65c02d4147825ecfc3cb7870a4e4ff3e16ebd5185777b526b3b111acfe1080e507641e398b171c85f0c3775bb1bc055808046a4c9ee5ce00f1b70857f0688c9712ce49014e66917b6c3775e6aa8c79cb915cc2c8236f90efe8683eb260bf957d11d0e355e640e5352b29b9c8dbca433db86f01519b558a6e189061803ad531fb5e7e9d6bb868de865a3786363db86eeaf3935af68a40e67a77a77779bc099d852607c7b4a9f782f62b3245dffc90c68d6c6dab714966ad7c9ae4e2c74c70d61bd1f10e9115076330d2f7c0d10e758046f2ad7589cb36ae5a705739672e079538c1e62c74a90a586e166aba013f56d154996c3d3cb330f7fc208fdb55da774c8bfcba3cc584d04062f2d5f949e8f3c720d267c6784083db5854220048ef76e5a960e9f6870cf1c435d0006dbbb0f0ed91b4c7c6bae68acef92b89e949f4ed7778b91c886487d6e2f1a96a0fb2284d88901246acab1695f1b7c70beceacb13c8deadfaed4c9af12cda2ad8b0008ea1b7b95e52ed76f855897f1d6a87ff267aa6ecce978956ae5d24046f72f434b5c4ceb4019bcde81b92b0c0fc2a5717bca28c3eb18ed8dc53f8169e91cbd4804763a38a69add83baba24ccb38fc8f64b0ba274de4d3466a507c2f37fe6481bdec0c49339ffbab1874d90bc22505102c20762610b683fe30ca7bc680e678fe0a7ac3f8c370f07523725434b3b7336e47e2779d8722d429688f590c805b7c089f40fd14604c2ead8474fd18e0f1fb306d713c1eabe1fdb1e80bd8de4df307df804fe59eddf1ae2154d883b53c3ba2ca71c2030b149c59ac5b3a9238ab4cb46935616834bec6795aebbdcab574b63491f416c932390b502105587d595e0a633769c7e0112863ef2c91fc85700420a68352c94a2c13d13a9fb79944ddbe2bd83988626400ca33534cce2f50593aedc04bf32b1b5681ee74d92fcfd5abc4bd92ea61bf20666be1b83cff4e93d299bfe30b08542c56edfb8cdeb0cb3a022a052eba54c559115edf1db2cd7686c4e09491f57a77c9553e94df1db919e3fb1d4e2de48062691cd5ab70653fcedc9f06c2c8a92e346daaef7fe6664af0a16c363f8b29ae8a0afc1693a63e37092ddcb8ff438da16efad79530e32622192094f07a07b809b2596856de9191e9fac8973745f06d8f15265d3247aa1c352c62de8cfaa5b8a8ae08b39b7386d01dba8a35b48c636efe687a0ee30f1f3a42bceff5f2efa04915c83d67293cb6638ad4840c636284d836b680a0ffb1b4bd1e1392a7ca1d68f6a7f6e3fb841f3c10f43e4a6b78e610e3f3c7826552ba53ee9f500c6fabe6af10adda85f5175a36c9e4a480db22865cdb336dd8096ee2364519b1c319de8aef8a49f9ae239cfd0b1eb91b0ffc4a6274846abaa60cbf966992d50815e43ba90aefc5659fff8dbed5cb388e5e159ee04e4b070940f05a61b9933be655ea3bee6bda3fbf972276e0e9ec75df93c7ac48f37c38c0c3d6342d234a8b4b27bb142dca86d52637cab3d5daf5a07149e41fd4df21ec4b3f472ddcc6ffa00448e054e44bba27118544d03ef26d8705488363447073f84a497ac7786b5b4321a5ff313fbfa07f235cb70ff028916b9768889b27b4b96c9ad6fa78b4fa693e53285f02741d0f00eb7f16871351bbb6f9709b11267079e9e5aa212e80c70d68f8a915784d5da3e7580aa78c3a6de55499c8cd17e14050decc897bd67d0537f06e1e1a4eb4ca4e4a9f613a6f8191f7a7b1adf85f47e9c4ccf9af2d6119900f4d5ad42c376334b46b1c0b0653bceb6d2dd25a206d731cf670d0f544af8c308474eab8ccf211e8681dae8ad2b9578d20180f4bf4e9d8c2ef5949e4ce125d5e3266343b83a29d32487e9009f72cff314811e39ec84f7b7b3d663e52b5ac6ee743c0e666f771265bb18c710d97f9730ecef9a1b4f153a506f33084094860ca1268df9abefd1ca2d6f44d7f3000337fcf15e06d18d38fe12426a44d4b39c2af49095b266a234406daa7166fc95f66f1972cfae236c70c222cfd7d8b69cd9c69a0d4632ff588d7c10a12029db21a5a5ffddf4e24a1b835cab926b7dd1ab878b1919110bb2661c98a92154e87f765e4f17b57d815cf9943434873ffea190f5b49e6e8d252c078887c14c2dd6a05a92d7b93791bbc73f69457d0f6d9de9e437c06a72563dbdd1195b0b446fa07a2d12fb409eae56f10b98f3b0ea22f1c8dbfe6ac791a5ba2ee246589575c01511a452af73aa36bc5ff2303c5554f2c51e4dcbe944620c15c0dfe03bf851b1af62a477e9a6dd97378fd2476db1d147bfe16610c1cecf6925c8c4fafcbd396cc854f36ea2192ba59caead40a9df809e17328c971844786eb254cea6c2f9020402e56642dbbaa28f39b86e6d26de3a552e4549938790c3fe88b2a67e8b9d9fdbbe00ada732e8931dec04c24cf21ae127b37d7cc62c8953f9390e62a7981, 0x166f19d637dee1dd60afad27f6f3c0589053fe152c9e702e4968e0070d8be233efe8c21a8e3526aade965b87361a295d5e973216fea6e0b49c2a36d507ea5d06dc25eda99ae81fb284f9eeb943f9d2839f010144b0f4d1958b56a5d770f4d761d9495e67fd00ee4029c213249862defffa8b64330af7f3ad7c5d88b6acfd07cbe409e1f687dc2ed4b120664239977af59dc79e4397d70c8099d783a085cf6f841e0cd318b4b7821c8b1bc67ce7f48b0a1c7603eaf73b77c291d1a944f226efb6e94007e3, 0x4b53aa5a8fce7a73038778839ac1c279db7fdc6243de880f131f46e38bbd4eb5ccbd67f095c441eac02f162102682adfc226747f352b29a4588d9d58654870ea81f7d04edf41dd9c698ececb82eb20114c8d590c28af6caa58fa5943bf73d6b96153a64eb426bfb83932c260fa738f2e6a98825af077c4eb0e7b9baf4f40d8fdf87e2aff546e04b99e5264ce7699e96d447e43cc6c24fd716b9464fd1d2769d3b12ab3526ae0e0a8640dddd88c48353b3383dd7b5ad9c0abb4386e0c8b08544d60cb9800c944b7e7577ad9e4ac9fc1ab61afa1ea26b990e969d0f3f1544ff7600705, 0x0, 0x0, 0x0, 0xcad7d35436f7bbdeb32f587bd981ed1022491f6322bd2366a886b6195d39edcc4f14ea4deff2e602d5f3ddbeaf3378545d55f8067b055efc6814d23f5bd2e5d13edc61fc72db35714afe328fb2ce457408bfda21e7e45a02e6798c06f322048e1074500dd75ccb5c4c2b788d3b839e074b23fd369591b6e0e9d67bafbdfe1dc4728c316b333e357f5be5e8797d4cac57a14f897cd4808a076bc23482cfeb1a0c33816e738b44fd37eccfc780d3ea58160265d880e92c2d162a97e77bedfdba39d5821c10c533014aaabcba8170b4520398944bf2cd756f8b6cf686b36a483a20e267b260b2d946b367c5bac144b01f47e971b0a71f7736e8354d86b29ce195e648163c07b2d8b13da385a9879f1cdcfa1ce1879465f7afe32864d59617db9d5347cd90b33b7ba64c6d15d6afe064e27ec08191b066bb81a8724a402bab73ddf7b07071e0eaf9e1d9b7789dd207c98d0441e193ae7e368519db6fe9254b4674ab4685907be6f3258d621813e34c9ca1f56781a74e91f7c5579b0b99736c6fb5acb39e8f3d61e322bf57611b9389e473747968b8ee4d1701331344b386274834e6abd5a39c7dca2d1023517402305c68f5ba337d6efe1165cc2cb68b92a73f6d93ba657427fd8a156fca6da8e4d594758cd9692d6bf98046582cc7195ec87d760fd01f24d0dc28734f44fbd83d07d3127cba2573d6e2a82e3c7aac69b02eb7649ef8b3b4295919c418c2a5d25770cc1e31d712a51e5ff2ab7b25df4376b83eb69ecd5fff2f28cb82b36548cb474280410158a6c425c8d4420928f2684b742e6f0cf79cfcb158ab6a5e01242, 0x754cab97dfb6ae1a89ab933ca9372e3f252752c135cefd394253da05202b48efa15b64109a2d44c69dd42f69394a640710501c6, 0x0, 0x0, 0x0, 0x0, 0x2686b7accf84072b52f8eb8481a2d29f71fc5339345035b4b71683f51fce28caf8ff18fc39497be76c4c05dd7340265d59d6e89b6ef3c09bb79f1125a6532f2189550b2e3a78caf892108fe6a15b4a3a9220666a698da6175941fa1bd5fe3ffbc1f1128271494c4df119cbe212992769d9d2af2bb34fbe6d3dccdbf9bd2375666229d85488a7c2c49ee3dc0601a7969d2875500bd87b4ffe36b946c11fa86a40f0b0d94d4ed81ede8fb7cf80a56213f029971badb98ae763fa3bae47a1525046ab68b529507133ca1a1c7726e567d74732d2d1f45c2cc875704b55b5ccf65e7706c41767ee6f34c6920b3046a6b6e422425c33b25d843a09bce4f54e7ded7593d01f037782a96bfb49a2d105d10f86ba5f2f246460df16ac0ca3db3f9795038b68cd49d54088d3e7e780addaad019288b7382a4cfdedcc1f96ca533d2428aff7443c1e79aa776b29d2ba330822c6e2018a7d207dd47a20cdfa6f5298a52772ecc0488181bdc3eb0be98119229b86fd3ff0b69acc6bcdcbe97d4b4b98c0898d716791f45f17ee439c6055b1916098a408d016d5453c7a93721808d05d843262371aa7e1aef83b73fa82d77a03410db381cd468bb401a4d747cf7765827ea8f32a7b06ded68c79fa42b0d8617e833571c2e0732fb949267ea9fe5b39c32b95fd21f86870395bbf7d1d326661abdd378a00e64922a5fc47b8e206c42135e86baff724ace09cfb264cc6a7ec881a1ad039de5403e99912731b1983d34ee3369703d541f3896f8b16936571323773ea6b42a404eb5c8f3bcd447b022a7d7ec24c96a20c316c00fa3, 0x0, 0x0, 0x1678fef0953896a7176326c17658737d9cd416528962efcd6a780d42dde80c775738dbbc5c80762786a7df1f4ad9cbd5c4bbe55ce1988eefdf78ed6ca3022f83ef64ed7603c5f80524c6f9b008eff2fc51a931fa7b4bff3cecb9a5e80493614938c5dad0de37b61e9ff97851f2b147ac8a68e8e64f4c5fbc4745b03892dfced96fe3375dcbd4c0397babe5f57fae1d90fb65975dd320de7d8488e96c5b16883bc59df3efb27ab189dc42c825b90171e9141730b7d557d89c4287bf0f47712d29b270a59393988e4e67dd259f95855d0a6ae2990721e7cf2cc1371df7b52caf0499d85101ff486ec0ea7ad0d3716f9bd5ce5e54e2dadbbc6bb616ddf2a4596f5ac17faa30f730afcb7707c34c9053ff3596571511e4034173b28febf59cdddf902bed51005ecaab722b462bd9f71effa6f501cdb2ed5c273750448210cb435815d438ba382bb21b82b9fc6ce3ed025f3a3b72d859dd0a9d0407e31428d08d4567cd40c911ccf164a7a2c620bc458700335447f0c634bc76ad4a8bfdf6459aa87ebcd773c9f599aed89b2d67bc43918f0a2e360145476216910f515c390639232ea17e85d09d728ba27186d5f03b71f4fcf357aa249fd29fa3c2c604b4d60e6c6403a16c91be2fa9b0a0358c105ed2906f5545c8ede431326e4cc0be2fecbf83bc26f944e4a51bd8627b59497a31e726d266050abff1a147bd502493a7eea9a8cbb02c58f333bdfd897c17c9eba1c8d02eb3d980ba7c89e64ee39d5ea047dbf118e6a608bf5af24c7f246b3a76e390c0e08bf1b6abe36fac624e37562292c57223e18dc0b1d2e2749c48a2f16786cbd24451cb5aab08845432d9ae1fdf1a50d200177912d6724608a56aceba874596c782300b9f3d1ad2915901210402111052c01b8e9cdb64b1560134301db8fcdca0f56956d946ff19cc15ccb7fa661eb4516fe0ecf1e7aa1097d48767b2a78319f2d7ce8febd22f207d38b886300d129b2cd1b581702, 0x0, 0x0, 0x0, 0x7bddbf659b4db949284c764324d2cd852dfb08e4462529d1564cf23c32556ea23bca8b984054bb698162800e6a56a4a55edb0a49276b824a3cea20eb99e2b9acdd881b5a1c767ae1714f1a41e05cce60a44b916dc3cda54dae59b8fbdd9873bdb1327d63a9ae9d3e111122ce54c00325, 0x12e250862dc5672ac8b25cb89ac92d2fd2de8877fa618db1576b361696fbe71a25b703e30bb544b6d498d08721c80519176ce22f86660b0ab884ea902aa5b59020a393f646156a21beedea93ddb4311ee5069be3f904e59faff9b0007981783822b459d45b5f74026506f43e2c4faaa901fe919af89f076a4317de7c636908c9e340de9366e7483888ba95c149ed47635e89655ba738573c6f8df9cd6397a58fdf16e19045caacda294ae27367be0128e16836af21fb078c99de4cf449e93695bd55070da7f79c51635cab9e695544db984e1c82fe1f49d5199f2f6d47099b684a2d2c742fbde23393a0e4094983993be61941137cc811f8649fa1a9b24e5b2eeee56abd8fa6036bf85e80cb813aba52af3551f164e0f10ce2acc372cc7afa1819f75cb55f0fa2c31ec5dc8bf3ab4063f9cc0043ba68870b4d55a322f3ad9b79eb52719e09177576044fd2243d601d7d11ce241470a2c3c4de931431895bb779f36b58d76c1e4ebb623b2a0cc3fc2494f09409dc929cd62cbd1f67754250f371e2f21638017785e10d0938571882f6b62d81188dafade3f1b895b97699db76e9def7f14e742f2029dffb6f9b8479bb70e1c46f83d09f4a83ebbb77ffd58e6f3ab918299d630625dc04cdb885a753c665c8f83a5bdcde0d40102c778bde496d90e1a835f0c7296e4a5fffb82503b444a70311c0f053167b4882085cd301048d610a421812b1018ba12e2fc8eb86de6c804608c47c19791a435307398b5216237b8f24a84fa262589f5e7b2871570c5a20ea46b350de7b19e9f176550d19885311b56df9755b4a463fa0803d936330eb50d9df3b3e46c029034761da648c106a16451dc44de565e0e8fdc562f1c0e5c1321c89de18f71f153196ed3cae112937f89825e6616e2a86108777514619c3183bbdc5201711a85b2dea11b456501143, 0x469638ccf275babf1934af7b28024fa50d34240f671e1eb56c903a3d1843abb91f4cda170240185, 0x463b0b3fc4c5782cb5a685db0fb120f986a64845183c7ee6af6bbeb677481386532fb862ba36561061da4f5f14b3215d74e5df8ac39243a62bf3d224642ccf0a0b1ed97a366d6f62072e9ea3eb4b43e174f050ab2072d57140b924d65b0060b89949eb9c03334f4576fbf87b052ce9dce645a63c02410aefec323061758d48ebd147c16158caadb491476331e5bb79d5c2cc016ad640a01d8de70d32bd83733d1abde0615d59201b20328c1b1ebd469fbe81c855fd90dfba0ecf341722be1d0774badc38e4c3633b7f29e8258cc831fff0c733618f46e30f818b859e67798d98fc9c93c349346cb5a4badf1851088ed31e69c2b1e9ff5b185e27273940c2e855f57b2aef3628f8072e27b939ece84d723e4d4f87f5aa61c23ecf6f036d773f65d29f5393a30c3e24a3efaec67d3d454c1d344edad82fb498267e1cd9b0ad1cb43bae4d55658e653a3bc81de0f55e5cee8951af992361eed17ae60eabc0cacb0e3bf1f1c923bc8b67c4fc76e35347bd25d55230158a8c3430afe4df1f13327c96541e5cdd0e1962f9d31f994e8b487c1600577e101438c72aedaf6e8bd54292827668a0a818751c060c61a70f6aba3227f1f281b7fb6bc8e8df57cc272705743d2b39243e80bc2118c79b94ae5faebad4291c2b8eec834a4bc48254e4347cfa93ed1053ea0b708128e7a662aea7255db5e97d1682b08acf9238cfdd0c5e5813d61b6216a5ed4c69e807660c1182, 0x208dce5db71018a8afd60d9ea38c090ae038ab4de8914d4ed575ed65d37fd00af3b17462ea27ad066f0b2640744c40fa9e7b21c996c740f8724e30540c8988792add2242da6b108f1b3fa5d4f8dd79a44ac002e5, 0x0, 0x1eb6e844758725dc290f0daa050f3cbfd6adc2eb2c7161fb292060031a3acdfcd9cbca16fe33e9cbb7021bab460787293cd06118cf35e2697dedb440ddac44e623be61ed02de979ba6c8e3e05be7713fe93e12d0b003893a75defa1ccd2d1527a7aae2983fb4b1df0eec360418bdabe83e722e6e4ff01fea1829c4352568f14f8f0fb759734513838cc4b898e6952b37f60323df2e0dad517be4380e0451da52fe0e0a421cf0a0854d775c5dff5e0a71412724fb1ac1a0a4df35a3f51d8629a23b6b8939af37cd0a11b97cc92eab258ef2f836a30ef00175baff3c189e536e10738130f051d4704ddaae8f240602a2d76509910477d11c3b40a6a2b562b5f76a32b42ebb704756385060d8b65017172509c31925375fc9d2194df218ce21f3222b8cda92a40142415480da5d1cea34bebcb0588508d81901df403c4197a73afc8ce0afebc18e8799e241a134f17ecdfa5f481181939fb5305952283dbb793c3600be3, 0x0, 0x31484302799d29cc9b81ba16cb964c052da8f042280d68dc0b4cc6d646194d5151607b34af77c2641e316c34a43ce88055c16bf890dff9960a9393b5ca730dbb8695e5cee493aeefbbd95629823c19c82ba4da64fbce640a314528a665938d368c3b92fc8eb2df4201ee46e1f403b4f8a84dabab3d7f5b8938526726055d9c3dd9232cff16fca1d204c7352bf191cea48a75ab724983868e11bbad0c244317004f0c1c482b96b277fa8c22b77adb1b2019fbb3ce05d498935dea4656e8774b620f83ae1628326f16f54fddceb2233ea85db63cbbcb96283b0216fd215acfe8d29499ffb67ea66e76d8e541cb50f4947fa32dc263781c49d7a9f199ce87e601b05b999c0ae3b7a10e041929b3eb7a150897145a53803e43569f73c5c848dcb71d679e789907ce3fbb7a93667933c866b43eeb50b4f6155f2fbb1baf1b73925788f6259824228c330a8f840b97219cd5b09ff9385164e1506b7e420651fb92c863798299c4f62ab9cd747e1dfe23ee9856dbcad095724cbdb73d8e73b03dc96e9f967a7541a9d0cc15c236589759239b2458cb8b8c7d2ebcf2bd5a7b2b8e4fdc01221bceda7071df711c2f54be870801c7ab3e740676de97abf1c9104ea0f25abb43f6bd3412bac10d00b60a4b914e4896098c6ae215fe18660e048bdf2475ccc20b6700f63, 0x3eee415203936c8c9391fdc41d3fa333338abe348c1388a9edeeaa7e3885d841d66164561f2ad9f5b54f9bf2fcb1bd0bf2246a92d170fb78cd82a73eb68c4ea6f8f960dbd72eb8e3ba2977e6083bfb7b3b0b905c1fd868b557d1bc51741c9b2f6968bd64b78c2be6de2df804c3, 0x18d1a52517ab0fc815bbf69ca7fea14e0ef87bed5a9c05e07971c69d9a67aadb94c6dce817bc2578db6a593a7491d55345f3021e2f95d346f42674d6c2470f52d8996013cdfdcb2af554cc12bd0c24ff539f1f44f88ee0fbf6827ca85e86eb090be73266bb274988588d8f0c6855a58b8eaab381d683cdb25faf3f49dea1dbee44abaeae4f2e090fd426a658785eca9b19a94776f9776e4a5d9e2f7e519a3684d48cf934e93c271042e15ce856fca3b3e2368495d6501bf09d43ad71cdbfae9f0378004cb534a741f79e84dafa39c106022bcfabd3b81dfcd95db9dfb0667cd00a03, 0x4909aac6bccca80e1f1333bbe8080dc07f966f7f91b187ff27a9ad05e0ffccb6ec413da5a200885f86e45b78df70cb2edf520ddb9bc4e09c8d5e30664e6bbe9727c11930f2b29689a9be779a53e5c1e3c2a3f512e8efef31f4b1773d1cbdafb734088fa46ffd87567e3b803591c8f2a3764b5f52ff696b597ee7d5232bbecb547ce4b4fcc6b365094e438f759e01660e90a06d20dd1666e07d51f18541dedc9ba5199f9ce83cc6b1f6eb0f3022fef37dc9578d6cc30d9738e5409f48a55506f3034f29616e6c75fc7c21fd21559435a4026d0cca9561222da3870981486d8b798948f322e6d649b1f3bfe24bc9b485fe6ee42e338216ab66bb5ec97d165476f690932ff1593f9a25da0a54e1fba65b08ca105ccbe08b1b5763b1723b1a97557ca2488779248a04716dc3a57ce10b83c24667ba4c2c78e866544053440faf4749781729527d3544bab5646a041b5852a34ab7b5cc7c558e0a5afb37a3fe742dafb4846cb13fa613b6c5a95df124bd300396a1b2fff50ea93902335e6e64fe574a62b346ec27e8623bbd3adc9b94eb90e0951aa681acf659241de1c3a8cf7cbfc747e35b0e52c13007073ee3e48dc5f07342cc075b9dd30bda3b4e91d56aa3566ed4da4a0c1b9931fc8f52b03a62eb3718275b7564fb2a77266b3ccaab426e3031e82924c4ebf1cf8c2f89bb31c714a139b4e5cecb76844c62b2771cef1bae356f7ab5899e773a6fabae50946839e77d685bac669980b6f5b5b3cf92d0328f57f8f3d9ac0e5a0b65a38b367baedac4ac7034459ee1fc4adc725c43a3669a6d8cf45bd5da0b19e76bc48037f9c711fab39babf5d3622697acb1e3de8dd610da9c0ad03098078f6756ebb11e021d76b8d7aaf1d12b0265a7b15845e17e861672d63921081e22a3e691433c7392aef025db9a375b737c9f4f611a1b0b5b4c3f45228cb3df76841eeee49fa0e72129278ebfb198cf76cdd370a513a9cdb253498e6f85d9e123da00f872add173ee252885d1f7e0d619a8f8308b0a0be4a29c0892aaea7b093dfe4a97e45056b790f2e6679ecb9bb932821e45ce190b1a51e377dd39af38dd46f048fd5d415e80c46e008a29dc04f66a524e1bcb5b85e97406ae36a898f6362e5eeb277cb89d3d8ef4ec1fb9aba3473accb882f14910cc4561b69a5c8d4f40107a0a86faabaf26a5e81702, 0xc045d3f7efd3d2afacb182255ed436daf4d11d3c7776fd872851b755998dfda759e69897c1424161263febf97e9a4d4d9ac046b4add051a23f8caee37a4d071d481e7a1eabb2e5e0f6376c4ebc985ee9872eeee98267e442d85c9f1e806f9bc081984266a4bcec099c3e3ab955efd0a465159f03621116bfeb392f1f5960c5e10583, 0x0, 0x12e8c9465a437c20ab791ccb520934002954e231766f90c30286199667742184328f65faf75153a695414297d8e98627b6304127c6aa68e860bcae63801958c898aa6511275f5ffe019fb98d5f0001c7, 0x0, 0x0, 0x0, 0x0, 0x1dd52a8ab9dde57278838311f2d78801afc19c385a071e13192924700996e3d697b2e6187e8fc5eda611d8a4a50c8175f5d9b2a2f6c14bc65bf02ef324b38edc39cac5b776d105500e011def3bc398b5e6b159f759ef538651acf14c0e91e29fff2c1fe0db5b4bab33828e0ed483bd52a136483ae995b50d1a49a3fdbfe835ab02bc9bb58c9d4e309e7a1c86e4dfdde8c20895784efc4c21f7da0c1579528a6bc8d574ebcb3145d087300c5b44e73acd8eee0df171ecc23f8d7f8bfb2a6eb82c72a3d3019b1fd8d6e9c0820207c0e26996fb988adfbd6dc20842d195e8a1a340f60784571766ea7ed0d84f255ef0d97989396d0b4e5b451209531c1f44092ef85d0851c6ebf4be1e07bc8bddd84f240cd79766db3107e5e36e7a2108f10138745216ce5fc62d6cc89b8e57533a080c63, 0x0, 0xb6e6323003cc2749e2ed45e1e35df9db985d890d80bb0b7a109d968115af00a75f93a48a23bf607441b699da6f33535c5d127e02602ca25489936f5da8828d70fe2c3ce11a292768cbc2619d9de7121eeb4b404431c02dfc5e6aefc1a80f5ac05b9f06417e1c7c6d3731c4890fcd6959aa1d0edabe9444228d527468b37cb702e20136cf0be1a0e7723193c8f8fbe4c9188856ab3d9e98867763c5f1e049f0b0d0bf949f63f6da513f2aa2208d8bfabef754c2d09f7770572f5deeb4d571d9199734a3deaa092961cd75d19150503e919bfa45e148ccd2605131f515e587af12ca01e2d6f849ef7bdc8dbeb053e5ef904984b3ced8b960269b2784205d1b533a489694339ccdea895553e2b9989d58cfe22588bf69d2a0ed451c62eeb0fff7ba10094acdb61eab408b69a04a6269910e7820e8f42371026c729d6daeea065dc992d9e9e2b0bbd7272dbc08232a7a1c491006fce0b2514419d4b1669f999bb412715c5b6f74d2b9eb189d783230bf39e4315a013369619438d98d7ecd3aab8b4c0a8c1af7d03e6e23e7a260feb8caa294a281f367cc01fa5f6e7d071c67ac51f7aafbea07106b96d81339ee8f60e7886256773f2bd9af091010902a789e55ebfd0115a677f9398fb3c197f5e3bcbcfe4603e8bc78518d732ec98dc9e0f342047917dd7d9cffed09f3b247423ee77be4278fc12ec93c36fc4df79c8b2472aaf31016668fff6d2b2c4e1af7147412d65433c6231224c5549d941334b900a753528d921ecb82683dd8b7090a274ac26082908e5435393a475e62c0449552fa59120370b4b27e3cad966bc091b3cf6e9479e6bcc5077581e8cbac64f7ebd29132e2e9a5634e4f48aa92ca194cd5fcf14c307fb38590cb016e28f65c51c0e7cc8b5198e09463510683d98dc8c46c6b12b748490cb5a8e9fdb0537421e53f27ed08d50a8fc837d6deb662188a7522e3126542a00f3c567fdea890fb2480b3024a3e7546d4b678ad89a496c0412939065ac1a767aea2a30d7b889f083a9e8330a347b3a500b140222b493a57baa44a378c6a139ab2dbb32caa84d3d1a972a0768e6e65449f62166acf2670bc875c65739d26b247bdda6e9e020e76611b3e050ae2ba32435d2d9e577b5a1f52a21c8ca168acec3ab0f82fdd5d6b4e13c4f06e15d8e8f430eff38681c7d5c4ad8d8acb61957cb176fe7033fc8ba642e269079f9911cb6e129e3b24cf87580088ddfb29f5c2561b909d9bc33865cd78cbd4c0592908dcc368b73c23fd028e0085d9a403a7f9770ac7eba9c9025f65c86ead86f2d1d0eba9820cf31a5d98a49628e32b0ac9d2fe6a1822c0457763df7eb6c9825cb29fef98ca550f67542ad1f6e8ac4c4fb3c6c0718c0fc00d4602244d7e0164173e481be6f3bccc06f499cfbc3086de2d0c608f8d314e7e833b48dc82141, 0x0, 0x1d7e26ea48c08007efc05c4c34ffab756a9509abf87e2f2ab64150c80644381e3bbfe80b7594d7f34bc1c60832cf64ffdb8ecef07d207b54d8f7989879b446a41ea1d2dbac6257028e0caccbc79c7e4a9d3713fb0c78b2dd0aeb000954a8b6d16e02776583f24a82d8cfcefe0bb2ff1b7cbc7f78ab6577eed2d76d8025350dd15210a7c1a8711ccc3dc80b6593d03787642bb4646dea64c17224c79803f18bc07c06f5d91f451f3a8bc3c554422b05ce0f9066ced23319141f136b41ff9a085032c38fe32ee703e0de98c19b54ecbd7f19d890385c3a3268d7c1ea2bd8c457dcd7bd6641b6943a8e33a8a33d837f1f28a35e706759d09f504b72f4c02168937436d3aceff005bb6406ec8fbd6922407d0c96d2226ca490349dc61d3b3b9789364db7289199f89ebaf8013517f6adf11d546bee87a8993885839531f80cb30ae8fe0b0b4ecd6260f728b130c7136014a743d41b30ca35749f1c8840a80bccef887ebc7049dd475338daa563f10f5a26d48524a7ea4468a3f2eb1161d44738150ffee24a12f72a3c731e66b3473e1baae24079d3a8492583f6523d52c66ec9b99b829379fa55d20616e1681fb0a3cdc0232d1414296d8454065414355abf5977bc3156803102b8be5b1f930f60bcc48738a47f4d1b1330ba9806d0a89b6a395cf2c479e2cb10d2bd4cf5d8ce70747113a72eba9b8cb9d5756175a0d254c057598a8412c87a1df71fb275f28e08adabd2d8257727d1956f3ce5df2ecc3142e1bd8321d2996f071457941a74edb2bce24c2613c0ea94a59cd8a63c8190ce38fd148cdc4492ff0e51a546c2816cb00a787421690b13b94b180b605ad46f87d38ee5730836aa76be1fbf6e84a1986248fddb0fa704d0478b557ae6615b8a09a8183cc1867767f4efe4aeb10e69010219f36c623a6fa17ce4511edcb4c64cc66bbc480756a9ec5caa6375597b6f80101bc16e2, 0x0, 0x3fc4356848fcd9e164f27b50570c0e92d55472512524e82a06f039f18a0287a08468d5cbd7deac45e2cee3fa4eb07ca971d95774d75f1c945d11d4ff66fda9d5c9414520dadae58de43ced125453d45658086b99c8d2b310262cb0b1f095014bb3dd7664a2407839fba3767b71f7fae9be8967136ffa410d76e0ed6f69a1d9f6fc0dfc3da293c4c335a542d73064348fdb6fbcb4bd919f08ca9a7f4885344d2db3292ad0ce5c9b498f142d0231c605950dfe58793f6691840199bf699790107b5fbb6e296e7b572acf8eac77d70d8d64f816ba47b68a7842ecee846f3d7c7f077388674314e16735b56af229bf413baf88c45092d8df9b1fe641840932e4c0eac50dfd527fe66c96295904ca934c668542e32f127feb884ea3b38e5613b8883159e47c098a527346fe28130596cc3bad96a4854880bc69f0b1f6b250cbf64c01912542af8f68ad632eb8233e813bb9b800ae7fcf20fd954f8aad0bb64e52ff0f96e0b6a9d28f734c94361024dfd8e1939a460ffbb493383216b60271ab5f44465184e12a47fffdf5825235685956d2ec70098dea7ed4cbf6118bb607ab308572ead0ecd827cd39f260052644bd76df5ddde2fd1fe94317c49d5d3bf9c2ad3b2497bd5c10a7ab77c5fcae99b83817b45cc2eb9c9ec021516cf4181680395cb369e69ca30ec6a7a951ef6354f3c0816135b7267c78161321e1b4b0cc7f4eed6e16153be5baff9ed0ee199a11093764037f59ec5f945318acc772e8e7be346704b29697ce70678e520fe9ca4890958018c5270ab061ecaf98b8cfc5c7de823eced3ac59ab939eb7485adeaf068a5360645cc89e9cee3d11363b101b7c9b355f46d96723ca3d43a892614cf3205870ac2462c8b2f40afa3fee84d10e0bde20c075d31dced386099b5b72b6b3287b525a51de3ac63af064ddb50fdf2df3aefd24e9af992c39a5fb487a3d585e6af31c2fdb2fd5335d7f5b1b462203818a2, 0x0, 0x0, 0x297985fa2130647e9a44c32cffd65a386ca9599afd1841236a92c4d94533ebcdff673777b91d0e06a313f7f083046783bc7c7870548018d01fc98e0b653603467ad476ff04ba980be565f3eeedb901704e8bcd9a619b2a46112d516e978a7b4545cf0afd76097b4aa128354199f1c5e57a1a26a7c7fa8736a7f58ffc5bbd3bb43770c77cea5845e28870c540062ae34fccf14abda7319300ed0aeb1930dc7b7a1ed033780dda09e6f02bd52324177756353eec8526b247efcf8ead3a4a1f91826d1d165203fd4e818d054d0fd36714e59ddd7dcfd08a96776931e3fc658777aacbcfad1d9fcb8596e8127d2a81b37391b4a04934973cec91e066a66772a0947d30b998b851730bfdeb18246ab4be929154c573a05aa7c99eb0434e0342674ead90b6f461b0f702f33aa09d4545af5095b32766753b19a0db32ed55bf40dd2089d7f237a69d6d4617c0eba94577c82ba2e0b202c3e7066b7def5447c41b400baf0d25f935ba5f03f29d33b2a337a255f50a30ac0e85ebb505476610e53829cbbdb234b021f762ac4f851dd28f52a1814e2488a0ed8debe2cb8a80ffd3b3d5dde7dcaeff13e5eb5f69b51a44b1b9f1678da7bbd284d54e29dc97b8c2b394357a3327453ab9f12aada53427d01c28d55c6629891859515a1c6a366b6e74a9bff84b287271538758da5dc6ab88aa9ae5ce3cf237d77d60b9917f9c08720d30036a01c11363883e7238ae0a3228eb6af04a9ddf14ae637a2ab7f00f7b5157da0516ca6d58abcf17ebb724173e88be4e9f80432db9455df062920f9506017347cb4108c7dbad4386071e293b1301cbd1e111269c238bc4bd19df5cd14e6f027e62ff2c8011ac315ce4a7143af26fd847b2ed520a028fba360eb0a031a3a4e3c14e4181f71c2d4bd281a48e16803edd2b66278f5bbadc8af3e088e6f797f350fb622fbf89fa0b47db8ee148e6bcf9dfbb918778edde746417f2af1b39780226e64b9eea1a34df317514017af4adbf07b4cdcfbe55a96edcdc1bbd7c4b84355c2fb8697b87eae15f7fddcf2572797174369d6b50b84e71ef878721ee12a7c039bf2e24837df2e0a5e0c84c381a67a4012bedec84beffabf9b11d067ab7a9589dac42badd7cb53021a0ee82ebc48abef8f3273b656c8dbe8281b70f7818cfec3b8436e7415cba0f2b3144a1570d962a12ebcccac32552f56d37d004ab9e7a0d9f9b011bb526371606193eeb707c0ccaaa6246b69e8519eed34c9626b0a07e36dd9d0e862aef64aa4738198f719e7e3241e8a0168ecca32c1c3d1c27eb0bcb216898d80a115ee1c41b27acae63ed45441d93fac62d0632b72ef88742e4831e9357b9dec6074bb6ddf9cf96c1ae4ec8d5f52da68b73f72e1be86db4703c98a9c158ced40a467181b2fc17e7ddd39795c586179e16f314fc0084f7527c9f1bb70065cdd6fcf877b29c72a965b0ca53cba3ff6a1c98a4b86ed0b55bd3aa9abc0cc8acdab7e6d3f5211f1c757af4f050d8bb1fe6e0cc082fdff785f088ce6f93cf384932a6ab31b15d92f7508b3817ea991324a339f0536097a7ede78ccd0ec59297e480b402326fe576160d1aa12856e32a6b338fa1628e8f6eccb1762b6d857052ab0f8bb20207529c2c63ba5570a30e2050ce5cb00d1099d07c2ce07fe8cb0f07f4dfadf7d7e2330d72a0b6cd1a2e67f6ddede91f2390ee0492068dc2762ccb7389351fd42c93c95895c73d33d50b830b86b30a61369da3d24ad4c505e82e46141344e27eaa68e59929b4e1d63423890be07d97f1820824a40d826282f5c05c29fb9d116bdcd5b98c26c0e798af3346f9011319065f0e3e64fe733a54a707d638f7cc2ea7b9cac4c58357b411578d605de6b5749b867d4409dc9c76d7b839c7037357122488e7b107ab94109492a85a2aa2a1bc971e594c40b01656f520a75d34f9aa6e36be611642545fd07b7424af2fc7bc12447037cfaf314e33d925b7b4018bf4230ab76a86172d8e4994352f2f3921384c935c6e02e7e4b8135afed39db893d7dd41c86f1c1c9900dde9a69d23d315c8995748315e93427a8e142759e958dc288f27460156318ec7279c6f43e87a87ed36b5d96c423081bb2e7161e12a8aa004e4f0f0bcdaed0b999d656d1066be41bb98ea8bc0078a4c54cfcbbea68fe9cab3908e72c06170a0293b360eb7aa2b846d8bdaea1419f77aa7e6dc3c27ff8ee252bda3e53439621e96cbeb554498da32c25514d48716a155fcd25f33774426190353b0eccd48e9ea66073d9de241fe20efe1b5655f3384e0657ca638bb78e382757b909d3a167bd53895ef4331fdd8459ee4e63d6e6695b86e9fa192f322a990828cb0f4986ed989868ab7db63be0cbf977f3e4ca24059dc2c6c5cbe4c330fa946a6c21e421ceff24f1f8ba461847c77f484c3a093fbeaf7b7122aa49567bef9e7005177af9777870d9f8f9c4c7d9bde3e0030a4a268e1be9e4c90f6b258ea9fb8aed64ea57136ee5d5b70c02370628dac65a82dbd3bdbf2436bd3823d3a04b7d0eb0cd2ec613e28b324673764ea92e2927a9d1a139abba437412955bb6b7ced7fa03e8215acb87922992e8d08c20724bb0d879a00c9b685062f5c7db9ee8a3a0a86131e6d9367b062d66453293ce7a65a33ae843d59d2ae67d0f97729cc1260f5b24b61898fde9bc542726ddd8f8592a438b5f68d4af9213b01f016f2104e98c25af91f42c4358c0321b7e1e194069b28f2859e161d65c995027d9cf48979607a1d1a0ec257943d5a6065d10459125c6ea3a05100a48a9dccc45db0bc6313018564f3056689357cb1ca3ad2d307ad4496ae3a94e785499ad6732be8fabe425c2acfd4e3b82ff7d52a5faa705503144c8c504739a3dae0e6f6f39e1492c9c5ee349d5cb3afea08d01ea8439109bdbdfd8f64a6c95cd0d56878acb01a2fe6d25fb0e8f81b1851b6666b4e1252d66830840c290bba75ad03435c42a3ec4feaae1912cf07f9f80808b9637bf96b97ce30dbdc8886b5ba4e90633c2a2e3c68cd5920488302b0df335e568dab6573d804f47fc300c01cbca5703701, 0x0, 0x24f3558b5d7aa912a06d1071c53642abd5ad16c5c8fb424cd5b7c2b39e1f27fef65c44cb66f95e0c13d39a62dba2232cf758b4509c1a18ad27e8921984810b074308a8575632f67db5b363eb1d125c3f6e4c745d90fabd76c2a8b114ce58b6c9d43a95d5677a4860cb9b6ca022d91cb5f8119a406755d73e81438811dbac599f6e9238e9227974986856d076c79060ca8cf046d2463b301d817e414431a4011594e11159015e8b3065beec59b0a3a5849f10bd84ab94cb5161d1e2dda8874f48c41dfe3a6930069de60e9a380f9a14c0fe2d0d530f99214fe1295e1bfbe359544593b6f1c0cb6bdba2674cacbaafb8636300a44, 0x0, 0x0, 0xbe1dc4c0f93fbbcde343d995ab97cc67f2e96bd494ed51812ea59b0f8c84d7c4f26e21903b2b983e541e4332e3e6562bc51a149de87dea0f1eccefb64eafebaf87969b75c398daa4079101aaa6cbae673f15fb628eb81c0321e6202c2e620bb70ebe742aebddcb45ff68271fd6fe41024da221c59dba1cf3133b164787b065eaa06c22e4e7399eff3d6db9578c85696e6c24ac810f051f58ec72d37cd09d8899c08296dc0d5c476e74eb3eb9eda6175aa20bfb43f68a0989bcff268823722f13517bf5ff09bd1601f32331da580ef6a9b5173e50c2ae6e01154df588b8e4f06cff178bd09614dd6b5afd8d0d33c1c5149d4d4323816b0ac10a33554ead6c21b63cf69e80b12c551ac4a8a757b55e162fcdff681f80e126270f2e81ceb134c9576eaaf5134ac6232d56abb8a52daf94ec48b66fab4ad7bad3b23108c02ce80c82, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1830f6774b4091bfbd62e9aa471e52df127104b369b52901459eabf0fb334a0c9db089de9b3085fe4f26d370bc5e33b2a85979aacc216b60a8d8a89a42f128d1aae529cbacc0a474cb052ee03dca3482933563cf1a38a79f7b07e96288f9f4dc5279ed4181d365386aa095e5b01563d4c98c59890bb71ae706ed2b5de08c0cdb350d32c317a9ebb54c40b25871f8ffaa9fa3e0528d934ff80b96b5007dbd795a14f1d4e61fc44463e2f0870f583516bb86a44fe620c4c3b8c82de7c38ba2edfaf7c190a117462d6b0377e3d2e5393d298a4c288f82732272c14ab8c111c1985427e7b7a34493ee997f1d428187e45977a062709f5cfceed277c9689895a20108894cf43d1f7000f1fbfac61711c1a7f8e59d0febd7522eb73bf424f429d6b28201a1cafa4e2935cc25dfb1d9335b1a813bf6254caf0af2708a63d0108ce977ac671213d1c4b3dc3c23742a9a074edcd6755ae22da767eb40e0cffdc0ac6e5dd76c2d9e26562da7aaedc0d1321d6a5dc211e5098c842f0be7639fe69098dc5259f50d8c7dfdbe9ad263b07c3f023cdd4009f9d0a9e8d0463419b020ac3a73cba4e155660a291779c038a694eded030b43ac5e4385329959dd530871cb6c9b965c5ac831f56b9638209a893051ea906b9e2a0fa5851d74a0dc0ab1900be3, 0x0, 0x2f4848ab5ab816017b1012458d3ff4a1db5d80f284d5b7a05f23d7836d87ba2c068ef8d9f3508c443100b7ccc4f932f69071d3eb542331e3cb2d7fd091c700b5c904bfe100e5d44d02ffefc14b1765430e3599f52c18bedca6f77067f8abc8679b525a24346570be32d06dbb81c684d3620a536b009f5f2ff5e7194e880a7a649c9659496a7bc7f66a4fec42e3a14f2dc92f76ed92ee2783ebd76622c3a9e7e6d1f2ba96f768d21579c8fd9aac0a4d60a270204c0677db91388dacdddc1e8161112c25f978188e6895b80a798d28aa1b20bcf22ff961837588d03de3dc02ba432e36a06c6407506ec9bc89183da3e6c6667f2909ed66cbbb2f4e753edaae87b06239786544204619eb332a143ba182f8b23707b3ed3a86daa0ebaac6b6afaa00028fe8a134365d0b5f9d2cadc3776c209a4491ae6f14aa6d1ced8223e7e42d407a6bffc94e51563210bcc730485ba9b9e844d3025018f9203008a7fd699f60fe0f1190d499c820579ff93ba621b96d64c3c1e7440bf667b3cb6577cacf87b5c053452fff072fc1f5170c06fe30a015e326a48399c229fe462d28ffe5113ef31f13bbcaaedd40f5573b3f401ca8be76fc688005d32fc4e225c60a45829519f89c8b383d73f575e5c319d32e8e69bd78f969c8dada879c182c0ed21182126f5e9986539083f28e0bd7ec031e05ab2d2875797a6d7e47db10af1beb3546f8b27025b1a72fe1489f866365f56b5831d15f57c24c313ebe4bd6d190c376ff60c27b0d9a3db872e4914bbb0872dfc020ee526323aff0a7b0f06b9292a57f36f4a7c49c2fd1e3a54a251536a4943ee84544a11b53c7d9664fbb13ca3b997e148b9a3b59b1daa0922313a62bd1be11cbfde16639d58ce8ed6581e951c04aab3315d4f94f47c1177b99a572421d0b9c672b4ab01bcf9930ed424107387e35484128d50427169da8f87661cf43f2b11aa36c295c196cace3fc3049a89cc42f70e402c255329e438627bf096bc04bcdb9b68f9e6a09c33114e596da4939131e7680280621d36e7c5c1bc356e9772bafb9ef7c2fd191e0adca3e24e811e67b8e392605ae5b0f79a8d207bc259114ccad24eb354c0e15b27e85104953d21f837a89bd2ea2fc2c3107a9651ea74e998da2bfa6af16b74d1e65d46c09546a3332e340c21b9d4d840eb8643d969b80dcb6a8c395aa4ebbffbba969a482c086b980244a1390ad1d0404ee48e2f617e86884bea552ce18b9dc8f7c200ca4badb61930ca4f143e6399c47591a86cee2e74df649696cfe9a6115e3739105e784fedc5eec081850c0d69ffab5dfb7e1941602, 0x51f5036930ef81b6d4e354fc4b001d523459275a226d9dba0226c23a4e9c6acc3049c4c0ee3af795941eef53b20dda10fb0d4d6128fc73231b916eb7878ff1b30ca214b4cb4f64630e750fb36bae7fbef92ce84f1ab7297aafb18f472d52b6d0122c923df182430190ac2970b25f410484, 0x661e40af7663106cbf81a78857a9222636a5950c002903ac33b3a1abf3b7fd99eda0ebce66c17a8e45f4a0d0f65160dd6a895ac49f953051e93b43ab573c9e76c90b8fd12bfa8eaacabb7c88f73ab1faa93557bed81a6e8ab1b5bf376f2bd4ce26dd6ba249bc993eb6c140903930eaba223226aa84b7d1f0b36c8b53a75934d718c68de6c308796add69b22dc7fc95846e26bc00d032b1f36bfba22e4be010090e04dd77dd64d3a4b9f3addd72dd02da3ad67705e9a679388f17b2188734d8e83349485540da18982823cf3563aaabc27adb5c07a4054404410b60ef6afb7a4bdb35c081ceef1fc789965d1a3394c231be1e56d737f4642d4725c95280570f95835af869876f9863b7e9b99dd88c6fa29eee4937bfa1a5625492de38e235bce583e973c6573c3433138379f6eacc3425a5a3c55f5ff60bfa68c9b4ead74ded87dfe2b68eb979bba2286cfe1241816b89d2f53cd96db3e4e43bd0843f1346953dc78f8bd840c3a0df0d4dbe2f3d514f122e6eb1b982845d325c85c3c755cff4aabf8cb2aa63d4acdca1d585eafff1e6b297541f094c559b656a921e77e7601ac2cb508b6f44e5d281de3d099f33dfe667b6122156476ef77d9006cd0e0e80e0e247822969db84d5c34c3639390764e64b9852f44c6db7b53fbaa1a27a6611aa00e03, 0x1980d0f08c62bd515020c55e68f123cbfe2b6e1d497fceae03e93cb724536deacf288eea50e9e9284dc6b08b6a2677a2a00fb03067ea49994305103f184541299dc0ec46c47512ed893561d62d710bf258e6978145dc033771eda1dc9248e13fee73842909c0cc5b58507d2562704454d3213cac54a20fe0fbeaae6780c6232e8025f42cabfa2e68c1e218993b4694b4a863c8deacb7ecdd359992122606b2af2067c7fdc7d2281a43b6e56b3d2aa15873722c667469a3775642a80d8d425781057b405b827c8d2f1969b36bbdf227b49e01838fbab9cb0d93aa480af04838eef8b17ae79f63d77c0126f25f10b24c77073f09a59e2ff489a7098242a87d573137a5bd169370671852e1d6e99692f1bcb47bc160137fed9d8ad665ec8104d38bc19311b71a33c68346c3fb4dd49b0cac1c9c72dc53da81386163b1b63eb848774ca867efa9adb10388abe6effa77b9d5e5c262dd8c288ce71fcfb91448bf904242de8b0a13733ac19286fd82e4d33d6d1d61b1e96e83e48517d18a52ae9ebeacdd6c643f10d980f4662a442ebeca28f7df90a5797b69cb0f1007d77588fb1370012792561354618e4f89852d868f36d6a5b260d7de462b2586ec9d79a2ff542e6b12b6862a9b2ffdfb4e104ff26e3f5222545033b711f40ced592be34ee1a10c446f9d6453e856fc92b68a093e2305bc8e765ee105a75b1656c135a0783734ef73a56708378b246875f361ddec9fb97dadf7d30b578fb6d05f7550ba090a7d300d7f51176c209e4, 0x0, 0x0, 0x33e61d5485e6584b733119ed77ac9486e889ad08264e0cf99427d9c8a1aae61dd04ee492d17bee20846061e5f6a5ece87d964b08d8f10f1cdd1e4913376c6c5711b9e2fa291853b4bef1d07b8cbec9479068f3f6db6d3a1eb02a43a9a0dd3c2b7a78e3e16df42565967f643b8ae7fd6596733cb2597899cb4cba1f31ebde00aaabd3a590b40fdff9870e6f92a5311034c280422419aada4fa1601c7591945d8b67265cc845601226f0164a7b84c085d80225797d1be5d74c77a860281e82825b768a392d0e36d74e5d3d2153be5cc22a6184ee0fe28b635cb105005ba3db177b01eea0b397b2776642df5ce83170d0ec1caf8912fdd7c21763530d26884833e6cb8f92443c03839138a1e419d815b8cd987989c238c1cd2239d375590955bfbb438a51b44b4bceb39194df398b8fb96120d0f01ba4c7de921e71e1b2c2df5bdbe829f47b57cae50064bb66c55fffc1d496d31aa755a697404e46a1bfe35e546abb14b31777a08331419eb2e6eaf0278fff1b3c45da0ccfd01e9af4aad0f8cb40b64f937b91d89a069d051d49ed0107002864aaeb336b32bcf288462eeff1bab6355a805d593bd1f93fc053298cc4fe49e1bae73b356b7e35bd3ef6270a9534e971e104128a54bb82a6fcf3737f73a8bb15854e03e3e666e4b7c5a00d7b61b10892404d591c53dc7b1a84ed5cd216504f8932fd844a0fde943b71cc556c00f23, 0x1cc7a7c6b303c208cfb812a2aa2073b60439d641078788f80b97feffbe02ac8e46d9404601aacc8a9aaba0e6a349cd60dfbda89c04a301a1508874c37dc962a89abed2bf8a535208b1747f83e9b524f50aa2452a77f313eed5835e47273b72a0941a9a2072abd4a4ac41c2179cf47f28ada53d400e243e5f25e3fad6cfde0ad6e47ba9c0b0ca2165529e3a92f0bec439b7f040ff65e9120c82e92e0d236616218e11aac824e0a597bda112a1dcc630955e04916191a9817a38a5e7caad6f55495f1dff24e3eebfec0337882b2d2aa055b3d6e009754c570a1d37548d070a349a57b07983eff83e2b2ea32079a8f3786b45a4b687b0579e860eabce1531084db3a6e5e264275d16b2854e5e5b9e0ac07e99e8e4cc408f02aee0c1db836e57b1864dd7b83c77d57672e45f73c1762dd2898f6b91f930b86892d90e2b1c96e44bc174238ff84815e4c7128aa2148bb20248fb815701f30c0220031e8b285a471ed50c094973d1e454e28b2b57fc600076317aba2d2d86bb0fa72b0fc76b2e4ead04b2d0297a8708911d14744fa28408c3efb692dd3dd8dc867c954c44adcfcf18379cd4f9c29b51ce255bab7ba7fd69903295ec0b154aaa428e350a766c597c4f8bb1748e72837bd072e78959ebd567cd4a0dd10f78a47d4afd86424f13530d73d7af7077365921f0b043d239705d84530b82c8471b95f30e7dfa1a914e405f365b5374ad863360de204a5068fdee621d2b9774f1f8ac1d2fa4518604b1898710270ec915cb2628fc58838dbf3938a581068337d4f5c85d913ba0292e2d9cf2e58341dbe4588f122b042f7e00c04, 0x412b760d073e694670307574afe0b1dfd1af78247d7e947b703ae86f0ba7eae77c779e3913a00c0166, 0x4efd18a52b673b60552e49e7ae01d95cadeb296a2def846dccbf6a9c1fbabba79669ccf5318c2f2a2005be9da651ef60fdac2c5ccd60088d9025e1654a03442c6440e4046d5b891bc0401c3, 0x0, 0xafdeab621be49bd004bd4cb4b865e46ce447e9dc5970a5e886b9099a61eece1d8741902f0163, 0x8cecaec2e05d90fa2bfa52f0ef7d8f322b7acdf4950ccee41e8ddd7253cbeef7c85b01f99b24ead15d9d00aed8a6d8858eee24c6cb03563f06ba3a7f56b0958ac207bb32352ef544fcb1e1612a6c799aef47c9b040203, 0x0, 0x8fcf220a789c172aa24147c47ac58ca550a47cd3bcb59a368078c048b52e9112380997533109c5b763c8ed80b64c1d5d85ba7e09cc0b3c29fc6dae6b15eee9e73306205318af49b48cb1b0abbf4e041ca722e4a3a9e7a6875a7cfc073318e541b3010326, 0x132287ec6f85bf54e85c668b5d7750488f1fa247209f867eb29da2ad21da430a0dbf2318a3cb838cb531d46e20a139a07c39a772219b7ea1bbf53e9e3f9d1aeac99ccb4ac5bd8fee5f54ba0286295cd6ef4e8789cde00401e6, 0x6ac0d08f1078b8e592fdeb044ada45f89e67d3a2c162221bfd1a9e6074437a95657a57c8accaa0f975f7a4e9feb9ab836a117196e5bf2ab47ae9c3093d4c4a9f3982aa38b76cd4efadadd515f7c4c8efc6f6faa36e4e50b2b3d30659b822c02f5bc475812b3595615996711028f107fad78d967f25e5a693df685f21d0e3b4232d8ef1c3665cef3ed7976722e9763c26eb94252831f332137dccc6dd0175992b2e1eccd3e3ff302a7f7128320b7c14fc9044f5dfcd9bf4816adc5fd888eb8f12bb59e76a23a13af42b2759237803ab143f109b09cbb16582e7cd421e04f2ae33adf020b424a14d7cd22efa332ab83b1e8ac8db95d7331076963c0163821daf2a9e112e351bd5723b60b1a1326d9acbc2a181e3503158622b95a8f698c847ac7459a712a6a89e518b2df10bc4008bd383239d48437461661e9f5c710393fd36e1950bb25505debde7adf2474720adce4a5d73bb247ad75cf168fcd6a129c7778c3ba91c05f5ecd1ca1c166548d8e358ed9d1efff9ff82df6072db3924344193f6ec01989a97b3c0144e8bb5e64ce23d9f9a82fe93a53eccf094cbd230c6137024e2273795eeffddbf389682303ebfa378406369a19c63bf345e7012c49dde1b032b2e90ea43f8d82814a6e393f30da9aa3161fdf67bc373d2bc067dd37eeadfcabb7f7d6918ddbd8e31a203bf542453aa2ce661515f7cbbb27099dba1846929c2fe619b8369d53070b4a307162149b602090f74fd8ee237708897db58ffdb609fa22c50cd4f727895f772a2a576a6a49f7f2146ccfe0a3754fe1e10975b52aede1fe8fea574e1c8dc7c9e91dac10bfea76e40f36950f64242eb3f0b2ba2c2de8ee9a04c4e5d4b89e43709561f907a48c17851c422758d00e1e852d4e8463b7069e170b5079fd332d1214ce91b0c7e83f49171fb2841d9eef2c540257b4ab1f29d5794051e6d32b7761160733158b5aa004bd54f66d7907d6324ebd3d33dd60cbcfe009b0730825864950c116951c0d2b5896577712c43e9f8c87cd8ce2913d35917d340bafe6301e5157a48b5c8868d032da61f67efcafa723950220016d7baf905b7f8aba9719602e233479c88ec8193985a1aab64c7b13f46f00f83, 0xbde40572f0de649c43e44711ecdfd80183057a9b6bc185f2b261f20b752e1f5c59e02ba829c0dd766640e11e617dde9c1c2fa24d6d0b95f6b41485174dae0b1d98e67072c3e7aab3000266, 0x609d71b92af947c295e7a1f813a8648b298efd18f8074474a919d83d09a3012059e2716eee1f554e78db04eb3d7181a3362aa0e73a20006835a9416007e463806f719490d98d95f5c55d014407c92a55128c478d879a9da2c2357b6f6d5638398faa8738006ac0f0b98e629393cc1211eb35dc489b2eec1b07a1da45b637decb8008c7c7ec38cefd4fcc219b4d9920a29de366d41573641b366de0882d775d57929d15bb06ad79e601cf5b02ee8613a3887379401f064725445ba20a02c927f5e9a8bc0406e853c3c8348627e56456c631c7e091bbf69216007a4, 0x0, 0x104e38ff204e10e56ef2a6afbb4d68dd052fd65c930e9bb274e2ceb5dc1b1c418fbcebc429bbecf20b73b0668c7bb5154378fbcf4ef2e2c5cd83998920011e2f372f2fc3346f3af2a8af188a2b8007d2982f3db9c9cdc7d4bb9a0408fcac3e772b3000306, 0x67c70a3ec236ce8584a6ec29f64f36c820b3b3374c6c4adcf846865a77f583cf7f01edb5fdae12d52be66db0c116b95c5c6ead0b5742de1836714ce7043a29280236e1f6835da750dcf79262bb05dd07e8b3fdf1429ca1cd32998553d285490659e455eac7ab1959229109b5b50ab4df9ed46ca9d2d5cbcafc594ef3dc8c7f0f1d6e84e4ab41f8413ec2ad5606af11184d0be0ce004e4, 0x1bbb8a77ccef2bbbe20c5c644298c783c4dc6f1a6626f3c31e4fa42e336246a11686e4bd3ed8fd450a778530a44cb870a98ed53f9dbe8dc0e45259f38319c10c41c4ac452fde0641fc6e7349db2f065b1016e533b94095be45f02c7f384d4a0a06416c77dae89b2b49c39b004c3, 0xb213a807210578a0ab76b469a71b2dcbccb0d329b0104cd327873035ad18d381391de7cc0506d34e879723c50401a3, 0xaca2c7eb978ee671b0cfabdb2ada23f604d13764d5c793095be7104f5b7f006b41162104ee6559479f2dc1051802f0789a5519642f29ddc9afc40ca12ecb43e85d4e2dca4cfd8133ba5820f8b6d4c540f70fecb082436168c61373e9f92a59683c12aee1add9630df10415a7d068e9762b2b2de39ddbf249666cdca0bc264b015284ddbb88d6a92d85a263a37e48f13680c60f80274f56dc98f42148b3a1081b6cb2ff20fd950e462bd7c3b4dd7bd8629abe42fd310c6db6dbdd56cc08345c44c51aa1cbbd1c89eaee7c4e8dff81d5602fcc7b168af4e9dfdb68d04550bf601ecff7ae1b424b175aa2fb3d8e7b281ab6ddea4086ad2386c35efbae94f181025ebf8ed0046db743b9c8221512a2e782303a9fba945456f18780ef6c823edbb356ea17dc4ea6880ab166b2210a9be986afe2f3900dbefac54f0ef7b54291fd6ef38915292809f48ecd0d641d159b00b03, 0x8eda26be08e91e635966394eb3a0e356cf45f5c883cd6809cfa1d72d321a286b008e09cd2c3779f6eb576db8c39c69589b866d45e786f94742dfe7ecee21b90880d6cd4f269b935a7d8a10d2bcc1f504ab11c5ce6b667510e9526a55c2b4e7221bd8226148545f01703be428afb68932ca6c849ce4b2d2dbfc2c5d0eceec653b58b33dc683507e646fa0a28cbab737bb3da0c3587fb15b1443f41e488851a05871383537ae829eba5c88cbd82d66a50b926489e2ee2f3124f063f5ab8644160a1d464f2425e0bd0e7d6a294ca495fb4f70e07f6dc77ef97ed17007c4, 0x8adc8929df929e861e1432a19e25f81cdbf03a21fb5cf3d3ea97f641b7c773086fd306aff7784bc50b7020dfc96a5bf46896dbb19475db77c2b5d40d522c4faa8a8f6a4a9f8b8eacbe553fea64b65a16dba3bc5b52f37acb1889e171c615a45d0fa789438e099905ab24b11c814402a793e893f7a138dac97b086586a75eeb99c2dec434c99368b5def578feb3b1f16394779b76a1699cb3117f22be18a5c688e836633e5ac60d2c8679baf510e0f3d7504f72e81651d9735f6de85ff06a4dfcbbaeb2c77e5c4aab58517a13fa62998e3eb3b8c16b9c1bfacc6953419ef0d0a239ba5db90b4de8c00984, 0x28cb6879ac6ba5610700873f1b7e7428873d1e14a00688158500d21a9729def398e5b2ea1832dc94fffe26fca2076940f07e5826c49ce3733fc5d2904a5213335bfa918998e4383899205fc4bd33505fa69cc27e226679286d56f5c98d0345f7baa80a57a81d18cf058ed11fef38e16388225ba508c186ee5891db8890aea6032004f7a31c21a972a3f78dc932ff9b90d722382014a31ce9c649651bea8d3cd767dc19a0d507309c015261443d29473de3812016f2c676521eaa0e8e42b62e83063c63e8d61ccf6c4b9937248c1e49f709c02eb38022be96e1cd18462b99b8fd2a1ec5fd6e971db0d4e1e60c6650debdc5d4f474d1dd458d48e9ed26404779f9cb41cb0f9535575e18656887e469828c6cecefdcdd742a6d93c9fbd21b66c6057902df5dc6c90ba1d77f560bc9afbf7a44ebe78b05921714589e93568a80103af6b205a69860c9a6782d6302a0c13a83ccd88e248120aebdacc46825765c29450192b41fe28271578c334a1ed22d5c50995644dd9876ab66d0a667bb19a491bd670cae89d770f56dcd224a529f920c4e84bcc112f7728a03f6f7d857138a5dc77fcad95a705292535b6c397cc726d013468b63faef26b58b447b7487ac8437bc9532f0fd8021e229e2b58724cbce8f347b96df02edabca6e4091a72a6f87ca3696b4c17ddc07bff49ec79982577c6c0195eedce0904c65f654546ea9898de9b971443e5298eb527251375633b933e269d1971e987fa4b820aa43f2353eeb13f0455c5acbce1e9c6ccb5faf972a1df1cdcceb26c14fa60a36cf207758ee67e67c5e5492afe83f39244ef9e4b9c987759fca1ea04d32a5c3f570f5722964348b62f4d8eac03459a86075326db35d6adb32312969f2b006c12a6f6267a22eab5273a01499456f5b9b29534b0d45e3335ecd272a30e45abd00fa3, 0x237db0f9aaa18b923a56475e4b33d844cc07f9e6de2a489419d55ae3f2cd096de78d811b2bd927074d055b706d7e8e7fc70f3900e7bbdd1180a7c8bda0b13606f9bd2dc19843d4908baa5facf37ed3cfe4465bbe21e901989d6343fa4e1487270221cf206d93799da3b85b3ed6188c4147b18f9d472c91a32cfa0c62096bbec25b089d0f12432a717caeb31a6041607a35f98502df4e4c4aa05de4b3c4607c676bfb37b461fb59f72fe4601322f33ce434dd279ec7997d09edf4b087d058d23d89612598e528c4f3491b9276947e0cfb21b8e400864, 0x1e307cf09ec01e1698a3a1857368a37f4eaf632c217bcb1fb7a0027ea4e4ad1e45dc13b1eedbc9a7874fe2f56b9b6f6ca68dde4734cf9ef69ddf7cd4b6ab3e759e9e8aa9f199d465b7d449d2354ad665e8b625098fe30248c4fcd6d7c1372a353aac8b47f47f87a5c335877d34b9e4d05cebda614a63569ea9e7031af851a0c78c2cecf774f68f8d37f9a9afa4a2fccacc3b5f86bb1d42b84de465e41978456e5d357bc78d71d6067bc975948a938e1bddcd39c96f7149d5fa2eb77cae015f34a17c7c0d66c6978e1b9c58dc4a645ba1c1aa2021c0ca4746e569f54381dc98eba8efd82a4014c302c80b671cfc6b9f9970e59442bd5fcc205e6956117d3ff9d9605475e832e2ae74a53f5399d85e5beb7b4752439842c0d84e7753db981d29637e6f275198f64531f3f7426e7c2df70de3e3c08b59af6bb8d3bd168c8a21da5809b2b2f6cbb427951cef84ddc7a371e4b30c7925942d3cb453bf99ce3e653165ab583c51fb996b93d48f297e421c95518ba1825118da2c611ff72f83a2507d80556b71f38ae26f37f1c9f0c244089b79b37a84233457a682fb3ed30ede498e8c312ba85710d9dd8b12ae6fc48a4f77a87af83fd240dc5ebce065db30c1041d2b6f6b1f02aa7221b9da93d73fe8f92cb5fc220f3bf37968b2335ef4ee8bec9336b3b60761a12bd07a9922e9febbd48804f807903983dfdac47905509f15b40f3c964080743711c4d496f875293df434531d5c33d3c2dab4a572dd6b851bf30f4495ccc0df1143eae8fb88f6647d6c973ac989cc3ffcc87a240f967e93b4a1690bc2f70667c1e7469d368f2e2b415f0e4d8e59f2ef1053508c30a81eb9aea64f4a3e7d2114ba4b2fd8dda80b2d73931d48eb154ce90cebc1bc0bf42158ccc69365e35af9bfb3aeda51cc9c31796ab372bdd30975c1a1913063ab165bd18f2c0e18a69eb0778913c1422, 0x420d1f475fd01f5e8f236cad1ee208c121f5e52eab00a70ad92c409b2f46656f35c25d25f4091c8a595c8249a77d92dd61c96ee30a15e38bb6d71d824b70982fc158336104f76b318c272aa832649fbd1fee6b5a0882c4f3de534c8f6e6cde77938dd646e7a1f50380a9fd13a5d27f21f74c271b0fa5db411834f91fbfa78276146def2ba0f28caa7ead718287361bdaf7e37cdd335b50168107690e3b331e4c25c40263d5ecf10e28c044e1e9c333610094cb766b9226bca34b4d8bdabcba3ad0680b197268558fb7e79f888d20d91571da960f199eb846c48fff381f2c41fca138c20d9aabb5b8445d5da800773fe22bc735e25ef77e37ae6d1700904, 0xeea7084397f708afb7511d3fc71d1cb027ca415963a2bc7da655412c28adb984eda1cfd2c87cdc96ce93a02f01c3, 0x68923dbd5f24340d4502783f7ba01c6f10c6b5b8eacc3682b91a4fbd68cfdcffef88a0fb3bf2b3ea9d8e89f8c3bb2a354ae60ef16fc4ceb614ea154e0810282, 0x813eff9ed65f56f58693186e175387558d93465c34adc8eaa9e5411e7e2cc8bf410af2d0940af99649db10dc69fab76a4b01f321070348334cf3b68c1a2c084b02a2, 0x1befc3fc1e8761352a99feb7cf5480edec129163a0f857deaf075d7bd5979afe44619429a1cfd2c87cdc96ce93a02f01e3, 0x1ebe544ddd598f527319389aad415cf0bd4a8ba4f66ba327b28ec572d2cc43dfb9ed31286408a214afcd8b942faa952e38ce3bfaad410a40bc73a63d6cc859e6ffb5cbcbffaf15708174193ebddca4d8c64329e337655050326, 0x7700bd40cf2e47f93366174d4565d411f4166f19e73f75798ad66c03531c73e70f88956bd9baaeae8531203e86d6dc3ce10224, 0x0, 0x0, 0x1687bb1dc45b24ee818e16ca1a17fbfc33b9833d6c8259296af2d31d91e2ce5baccc3174809b0183, 0x16603994e142632801fa782fd7f7d403831beaaef9d521df205de15cc4be564773c1aed32eb98ca91dfd068f549560aa10e048fd2edb7ac3685bb563bf5d6a5783475ad0633c670bc765e9130aed03a2, 0x0, 0x16e136e30e2964a56a742b32aa219c8ca084f5b3ac7afb543543a8663b6d323e907949d10184, 0xfe7a4af6ba345607aa85164bdc8ce654a89014cd468f16af25d6fae78eb34ce28d496d8ba9580055d7c1edb43607c74fd0539c11325e9b5d76a61f67c1bf63c07b91e6eac204502c4, 0xa0dae42a2da3ed0e53c401760bb6faa503350a10fed375639933c09793db7b52936739add57386b0e6f2cd1e1e598d8b38338a13d3b2ae4604fffd0848c2226ef4b0e15ec8c531c233700102a6, 0x5f425018593a082853407184c1113cfb2a679ce6499c9c56f02a2196177ca18c98de0b77c90183, 0x1e4999a628333839f7ceb8a974b79576920cd8c8c242cd166e37d6f630d6cbf0c6ec4bb1f4f3622cd7d3d739f2d90ae4d963776987fd90e6d9398703e710255fa81ef0741b70fd96e47c8ff08c6bb95151f5c3d1964d9eabb9b6d7ca93e9ec165f52005f05ced79895bd9f456c746d8bbbe971d248192f5261fd2469b1255d9da910a020bcf2dcef3632fc299b8018f395ea4a7ed306a4e10524, 0x3de5fc54a86fc7d7d8430744a06e03369b583dd5c233a905db7dad45419a117f8b9484bce57e26349de92a80c8297afd5b99965a155fc9e0a43fd800206, 0x496608a48cdca3838b99dbdd4a68b52d985d11f27e8884ce35119270a7778ef88064be2ac68b8b82d6ba770016cdc095b0078cb0465b6ae0d36f65b7e2434d321e3cf8b9e0d15c3eb6e6f333d920ba06fa5a660ec3ade66de73451e15f81f3e04e9d513e68741294c293a338f82f5318138d0c452f4221e3ba655be589c5c835313fb2a530c4871cd10c32d2d64c7330f0568fd1e829e9d2f3f54846710d9f8d799f6b00723, 0x32142f6240c18efe424df32272956c9899c50554ba2b1b9f154453de10d0d4ab21ff8a277968e1dadf3d953539a4350100f1b2e880850d1f4c8c694c4e2898934c8102b38b5b15a01aa4bd2e5ef2a07f33e5c187569a543c2eacea293724dbd19c6fef623bafb0edd514cd482feae33041db62bbd3e51e173d7006236f8fafbcb7becd7761b011ad43c725b00663, 0x7747ef5f3189ba9711e5303985b346e3c120bbeb59bf6a9e9ed1ed9e5a0a92196d9509c04a5f4c29a130c43d680733359ff216f5853c363226f8a070c3863e4df74fdf4169a69fa2c3f29309395d77ae550408cdacea282567f1dadeefaac7936419eb7cedfce29046e3d5a71185033816e5f941e469edb109e06d566de02b851a34465f763243fbbce8a288195f8f1a7b69f4593bfb7ebc218064b9f88edb26dca7463176658d6551f1ffddae9662320a7aa5a1d484b0a6682b2ff64fd0f46b5f3a0d463a48ca3f8222476b19f788e166c8b7c21fa1d034607cdad60820b5b28461a97a2622b6cb30c013c015b0af9d5a9eb969b6d6f1301ae9f50eb7b558c4b4b11cc8c533ea3ef78f835c999046d12b751b7388fba5282aab936c47e8d40352fa1dff47e2be57ba0d74e7f52072f2a20dff6ec8a24eb8f2cc2ebde800e0fc1a0d2ae540f45861204d1c6490b84e4c5186702d2eec103535d8c37d2cb16a10038699f16104c7f906b194cb067fc03e12f02c3444fa962349344198d9c51b6b5520b3f6798eb209fa1b7eedea31162edbe4d1cb006060cee7b89c9adfcc3989051f082b7daf0030b3df5987bc4db9974daa274f2083700d94d772dfba7ca2f71af78dee866afcbefacad7c55189e93dbe22f3fc98211f731f986bf90415ef42543ba63c716ede2e2e23e1ad294ec2ca7bc91116d52d7e33d13909752119e4c640c55da3016c1628667b5cbe01b6c43e7144618d450c1a0a0e7abbddd6a04c4502749a6055e0eb2860aa0e5217d47ea3013a3084efe024e43cb5a898788217ffe28a9643bab9c56882958e9fac34e10a681b549e5d426ec8d9f2bdab7e60ee5bfb673479d163122caa887f3ff92a3a7a6a8d6dd6bf6d795817964768958bc564642d18560666f4e0c61760ff03a9963bd403f7fa2101dc7ed605d17acefb09b7bea94748e240cfebd3822df36abf7a1c5788190dc7f297bc518a42a54adaf9d379f019e9aaed13e6446d859989fb0620e10ecd4d25546c2ee2f81a962d5cf2a5eea1b081cd0539414eb652df67dff158667c10abb8a61bad567380fed8649132c0c67e875506eef1ab0d94b2a503e6611c82a6ad1bf8ac933fe6b582c0d9a17079a65d99f4b03aae62f2dd6dabb54cd4febf13051416f6a0d92e95b6096fe7995e1c3cb2a8b13d1f3cc0d810f4e6c7a4a6977a6a95a46c600509b881f5a9a805098560bcd25e4f7649187e3878efebab061c46db8298b1285ae95e48be1a3e01f5580bd0da8a21605f6b491afa42fe6c226f4e88f77edb8724ebafad51c21aae0acf7fbf5f4767b9b65edb13677ac3cb2ff5d9753c51112fd2bc7c15a29e244af87da3e7c115f4f42e7421478ea79f57e1e332201a02, 0x33415c953cb854b95c8672416bd2819f9bbc0dd4dc8fed7f5be9a12097de8ad0cb19a1a9415be9a3e35fdd6de0880f314e50bdc1463abc7f1000e4f10d5558fbdc46e167cd2a77f4d029d81e0589d372e4c176a60b84401edf8d6dcc3affac19052fa039500660383752d84178cfd4ede4d750a1c6fc9252ec7076515c9a3571e26a8046ca1d43fef6b00603, 0x2240840f570ea6dd3a719eaddbe8f49d4f5f59003e439894c79a70b0f158ba15aaf3c9e1260a0e7948e1e2a93fc02e62bc79384a3157c938a5d09094c8a0e60b38ba18387f83367d8684004a45fe5688ef20c8b03a506d6a820728cf227fd3798898da103c72d54e46b41525c0bc31e428f8a624178ad66ff4e560736cfc55d2cd2d12d46105607365f22febf809fad9cc3f8413b8ccc1088ee9a6fdfcb500ed7c136f835f018a03ded900220534cf8c22158e49540f62f1ad6afce93e70d21ab8f01765564b93930856f85a6f06b2cce630c866c0e65e7289f7375c6486ad21a0715e02c38ffefeaff4560af19b4eebc668d5216075bf06fcb8471513088b98cc8b45f9b9dfd4951c10c6db759a2f4f3ff3c4a0178c1e9310a472cd66048af267bf76c60a8b2d6d1eddc8c14985bb8e1dc2a51a6bba2e69a6ffddc2ebbdbc556ef15f2465b63f9f51efe173ad47167201fb8e9dee28b28e2a843bb8f3309e81e2a11d5fc16ad69e2698c9329d550c47ff62c00bfd30b0f03941bdf8ede8069cf8b9d17f8e3896a1982087155df4f10032f00e4632f2624fcc1fce06fc99dfc0171ae972d7913419bf030a833eaef89bc109ae402e7daf379ca83767e115f9aedfd92671da33b45c67193c9bdf35194d478de2b127f6e7e4c9d4a737ce16b134c75c96ccc77c2f2ea6c6956318eb55d522e8d128916d0eeeefa0642962a24fe2949757c0e38f666c98d67c00844a1d9ae522fee69a53c6eda5adf53b48187e12c66e74e6af86149ca69c0e32e070a0f0d82b2d4a75fdc428d3420a00853d5ff16dc6f4c2a2581b29a42312f4334a88437c9c0b4438559e7e8a563a416ee86497745162917f15980d0f1d36923fabb5ee80ca8192911b3720ad2a2e59679166c415c406debb835423f60b0c5cfcbf71f4931480bd3455867964b1d10b7fc8a1b8205387e7b0d508bac41f5648e8a8caf3b8c318b39b291557951a76bcbb04387142ae7e1ae108f8813dfc21bc178362509c038e36f5bc50674ab68c03a685064f4b67884903024d5a807c0d115d3e85cd30b42eb589fee086372d7e80d6dd9489fe92aeb2324093d27fc278931acf2d945af817a19e88b28bec47332d734e9251e8126465fa741d744092a6e25fa9397d74d744c3530046a4525f2c48c275e37d2186970e1f0f99005258bae577c2c9eda5169a6d0df31d1b90cfc474b20a8bebe9328c9cec8df7ffc12133dfafc7eb47e040b8031e414f331b808465a646ecaa0a844bd97ce9cf57b4854bd83e786d7541a100eecc1ca763c656b17c04e9cff533a0486556a8a87dba4c64083fe392d076135d48669f6c67ebdc6097dd632d38d5a7c19f97f6e20bd01f5be06ad2fdc8ed5db501742, 0x0, 0x0, 0x0, 0xa7b0cef68e1a9920dd6af2728b0ec79ee384b99dc1dbcb0c9d5fcfd3f0b1df1b90f1ef46ef6d0e60237f8b6a33937b8203cfecd04b7521035a9e7b6f73a94544d14b02c2, 0xfb14bf71a376703450b388f3737a555b57ffed7f2ef31f0af11f573e2eaa73c9658ce989d34fbc51017fe408d8df186dde67822eea07509a439c0cec891c171e38ead1556bb9632e245c337df521c60f2dc1fd66857a880b811338431a9b4c2abf21bd1679e546fcaefbccd99f67e2c7cb5a9af6a4ac8cc211e9d465078734badd6d1d22f67f8a52a45d9fbefa05bbc2055c95f734d1921446430fd6998a77ade7a4f08b6f7fb705feaf1b99f8ccdc55c43189984429464f67a83d5abe9f24ee6e040ba4a3367d8ba52d49d292c10f5f76fd3038a05d5f3954615111c34929555368fa1c4c9483dfadd98d28007a4, 0x52ca5496cdc49f9010bf4649aa4ef6080d287b1754c0af9dbacf79e87593ea4c7fc96a5aa74e6e43028290a4c458b3cca66c251e21660328d49f105ac203bd076c69465329f9fb828812d05d15f3f61f67177d6cd523000326, 0x16700fecf93b0857ef2ba4f6535dccbb8ad0fcb65ec4b2ebe49cee32096b558d3e99ed2d867f77ff8f7f0ed039c619dca66001fdae0297cada23b469d24e13a65e9a15b8fb8fbed37e26693eb1ea184e399f4acfbd2b955fb548ec2e5481336b29c42a74393a063b430ab96dda728284ef232fd96335281b91d676d56be9123c8b1164fe586fff8705ccdb0d7fea79cf33768f1290170f448c5e7a2ac79a50435db7b15a515073b9dad27a6a59c9c99247ca0b57a12ad05212d8da6dbb69548bf647aca2f89bfd09eec55d66056955f4c23c4a884cbff5e2cefd5986c61951117babb1f535b18c94b9de79f479f176e1bd21521e805bd6288693f983033bb912170a44b774a3f9f04808631b1b3c24ea6eb9c80462d74cd6d8d2adacaf153bf4c72828206d12997826ad3c7cd2e0aaddf936757cde025b81496285b26daaa96c887fb80a9f77853b42928dc6d51a1bb5321cbbd8cf8afaa25104d80fea6e4581e833cf2e2344a32735b00b43, 0x214defc3a9151685bd4d136b3a0721929a4c450263b8fb64534584111d44463bee72f8a9c954efbd93385180c5cc7f626b2c4e765f909c4c2a9190f09159b455eedde6dcbef0b9a1f7b18401a983a63a37a9745a95af0c705185873295add9c2eab7294255d54e7a5928a9744a9dfa12a1dde9cc07c3d579671f509825aef0de5a5cc96484ad67a4d0941105681c5ef7741c876dadeded2f36a4e98939275b5ad2a0343655007f355df907e65f9f6a760e901c2bbf5db02e697f7e23a30176d9bd2715f9aded0da64788f0781c1636fbc476f3cf339f0dcfe378865e986cb3f0a1b2918c57345c72c6bb50d18dd506458056bee9f145f36fc8dd0d1b4ccc93dcd59a6ba3643c14be0c53f36b1029240ade2ad98e3bfb4d040f7af6be0e5a8e44747b6a76f9d4757b6e7c9c096bf625a1ee4a182495cd24072f528427dd513ad890f86f46a9b8ad6e6c3003e2f41702e0f446d53d64b6514854a745939ca69d683365b0933845f61435fcfb4620722a7f4c0a29c5bae34ec08e77ff13bb14448554b58d684f713f4ae8d24b2b04bc538b015ff347ade4862972992c8061ed077f327cc8f559c6e389031df7db6d1762cc5d9a7a59e4073a429fd3d35b98b5a888db7dcc5840d02e17e73c567db7c9045bd339b7975f2542ab73c77dc2eb3921eed11312b8889e8bce11b4e088f6bd123d941ecff9ec26f9a418928e82a814e386d1fcc07d8f9e8d3776a9e6e05013f017fcf28e759bad55736e2c5116719496bac9208f772d3818df8df627dccd857b5f6b0944edc38e9e00e82e2065e80be2687ce760a6f1cb09d98bf8aa2d3a1d74480d3899f4101b4ba71345c9ea9679988e890996236f0653bfaddeaed70acccc8d638e222548c2223e6e6dee19e13f072a477333651f26637961e0caf0d475b1c1ee4d8dd0ff9b96fa9a8e2eafa10039056472936a819e9a1cef663564a74acc9853a5db46661fea49dd95a48a78a1bddd69bce0267c19d704c77e3e1f77c74fc5ffd1d47fc3c828f18b40bbef1a66abe923324a1ccf5fb5cf9b860723ceeeed99b5c88b86b3540242b10d9fe80f2a78f522323bddf670d0bddf4acae97d13c67eb0b77d6b0cb263cf7f2e50db106425d78d000fcdd04abce17822fef6ad100789e4d6c3393d6b493e7c3905c4331c6fa4d421a2300a6fa6ffe4b55980d68053038e6155249daa9f885871d720c857ba006398ef865d283b4e405c857780279c88c7808ce0e4d16d997b457a89708455d59f2caf42fc7461db0de7af6b14296dfe0669b0350b4c8fa174425c4b56e82100fca041ab6607e418a585e34d84dd6536fb9815a2, 0x5f86b71401e5b40b71e01d2a7b47851ee8e4a5bb61a1b5c9fd76e14c4a5cab2bf87de6df7be4e1cd476b398aaa65cff7316b2fd9148e73579c70269ffbcef2a038a671e3b7b039ccd21214a1ee078a8928217af5f2fecfe168d2945050366, 0x37f47327293d1d24dc3209eaac30fc233b4ca909880cc00285ea6833a8439f5088d268535d680725c33bd8ecad6eb73bf57f5d955dd1e5b72652ee11417d186ae399b639ce8acd9c48b36783827b120b0a7a0dd011af393d6308a2e675a12867c68175926d35fdb13aaffe4ab28ef6a42e9e9ecc6f228ba7f9162386adb41fa66f73591412de3e825a3d8f416d600624, 0x3f878d6adf945da2547224493fa2affcb9db0321c589a85ae61d015eadcc8579ecb6b4f3ba96b302c4da45b23bb87964b9ad9ec3aac863f156d013c9fd57e13cc1cb1d8d01168a5e4d5b6abe7fc946a847d79e7de9520b686ff52b295caba762b53af06bdd50858db92bdf062e78138e97f8d28914be2e59615fc582fb532d918c7a01fce3432b39aa0c98c722345d9ffaa9efd8963a3ba9b006a3, 0x64c025378e84ceb111662fc133f53caf7740e60e744ee5f3127471197608f766a4fbbd3927746bce9736380a04ed5f23a0e83c45b6af06373ce4aaae0181cea1c8cc39ed995485ad9d992b2a18499428e3aefaf04c16bb24162fd68c4ca81460f4181b38e7eea7f7dad4e9829a55f5fa6a7e4e0a85795056548b3a2a99735cfcb88ffb950a608d368f32d58e410fd93567990f56a232d0c465fdce120431ef3bc848123047f9eae36bb1200b7167d5bea5577c5f518cdc6744f1c8f40c0508e5166b5706e5c90481d11612effdf83e60dbff3c95e609154bd5939214ecaeccdf2313e631b60e5411478525b39d54c223401f4c33034f84ff499dbb4f35dd83611cd06aa9855186b1741a90b8496d5cf4806e3751d3726127ef27b07bf7c7490ca32297cf24af2e5b578cfedbf7a81dea4ed722e4f09c333cee17622b9313674902864c2ac185a1c3fc5dfc247578b2dbbecd83cad56506cf36a99ad5c00c956b57a9b2d3520da4436cc6330b15b315331f661381c36385302fed5c39f79a5a293d39ee60a08ea61f1094f6098f6dd3ba155882e8df3f624fcf2babfb3ae06042eb9f7a90072b3f5b54c967d0ea69b4974047a442d3648296a2a93c1bc4eda1524dfafbf0d02aabb358bba36a0b2d1d93f89087bca6418ed92bd624943e3e8cafd1f7c62a414938b08fad59d91ceb47f0eeddde4b7d2069aa55eb2fb4b281e7188ebd22a318d7e63e2217afc75dac001b0a03ab459b3d8c8bd6ad23206f516e1a02b353d5bfc4261b86992b01c8c2500a59c9340df9cf55acda13d278e409a6d725f8ae511e17075c1b9a8fbacdd68be190c783be1d9f227ab93750d1a0710c9007f4701a593b9af3b8de1bb4583111013bb502f996dda95bba81d7c382ceafd200af86372e40546941febf4de8710368be57e3912373e0533db8505792cd1609348def3f52ad73abe26b1faf918755c5f60b75046441687a6e88b8a8dcfafc5352a66bd44b2e7c39478eed3d40ed82cce48d3d15754455b828a4d5d47d142be5ea4c93191684cd20b32aaeaa5c0becc0566089d1c87110468b1c355d49eb90187d563505265517935814c2, 0x1fd617d4a6200772abcfc67d521558a7400ae02be042246a697e1b71164af083a46ae2ee40443a056c276a1dd1e574fd7064fd451cc079fef3bcab0397524328b023edbd3e76a213df481d623825dfa7277a883b7b75a934492c18876f9f48daacb152955b421920c98f45e09af53dd80c69f3ec29b4f7f33ef9c5b13558e5d9a90a2fe19413d1fd18fda81e4d32772349f64b9d38d7d28261fe9b7d4cb1f14c0d0496687cc87537a3ba9b00763, 0x34778297ebe0edb00f1ad2de93008cd11586307deac54d976d7880d7a5bb2d5b92cb0355837daa1a6b9352cff855ce9f6c9b62e73b56bc7a5e0ca998ec47b738cbb509c0fda3908484509f8975a33773347e060d1d9785aa1051188ca96446912d0a49192108850bd49c62b77a498c2342d2d1fcde6476c335964c58c6abb72d039a1de5facfe20ddbf9d3183d89e13ef670c666bcab633c1bd095688a7de00cc1d9adb08ee68c84c00587c8c2aa92bca609504fcb83aab3e814e7ccc47b36907890204b9c9b2cf50cec658b1bbc295738d07bb84b660734a11ab658bc14da3583c631bc7727102cde3ce50e329a2b730af72b869b00e96cf7bb16954365abd654b63ce03e92c9c7fb8062c3f7eea4a42bf0f393918e99dfe2b2171902ff419bfcb2bc354afe07a017e210ac63b646b952f458883069b5cd36ea0033d1c1bc059b829b72d85576e96577e47cef79cd45fb44eecfc4d5753580298c505e07c3beaef8156e58afd9b6f528560ddcb69dd7cf1e90f5699887d966ba13796c86208ff5894fde6629ea866e5257e305603eedd43819a06e93c142258576c3d204c19e8e8160ba6484d42fc44137055d049aab32cf7e940bbeadccd12737f9b7a0feea823a3558637e1a9ff2002bdb8ca99708153eb57790897aa6512d39d63b2c747d705a97386069833dad84ad40704d8997c41d127b5ca394687f5dcc61533484f8b108587b7bc4845714c5cc802b2e5a35f9638578d41ceefd7fd58fba8c2c6f721afbba474a84d41e1692fa0e0118312e39bcb0be673635dee11c3c62b74f09b4cb4323f16c05c8df23b95a03e5cbc5a1180ad4fa3d787991cb8c8459a58618659001dc27793808baf72c772dc5ed24d32c48877db6af58f50e05a95ac9aa514865075d32878c1b7767af792aae09347b465101b10bd14e0ca43abc07ddf1c090123cea8226b8117f91a72bc2e2a698e06bc1c86c45212f0cc340f38844ec3d6690aec436584957d11a3364860af51fad4a5864f5b985a83e070bf660d6b6d5ad1e8e2821bc1dc05b25e73b92d7e5f957142c7a7ccc7c99ef6873fac3f33320b0034cb0679d93cfcc08d69a21e519d8966d0d04ea7bd7df7750baeca71678d834a648e53398d1cb3c12e30bcf89002acf63ae5d2b9f695bc11b16ddc21209d15d8a8fa8c72bca1355dc3cf85f5b501462, 0x2d499610bb1b238900c0117bcfffc3aed98a2f449063ed02998480d1ce28a027d913862d323c3c088e20e958bf5e42005cabc3040aa7b8cfef1f5c6a98eeeb7e6b1f76dd9b74d6e2958c2df9bbee5ca61dfdde48740ebec7af928f51c6a95454a61aaa74c4accc2e0b335b9cf6ec2fdc60ea6193ec61dbf6ecf1db65f21ac9195b5be042ecbc863fafa72a71de57310623, 0x0, 0x1202e76641dc6472edfc7ed0a83092edc19ae1992b5a7a41dcd7dbbd372445a1b096c981d227235c8a4d51c10cf7b7761692e4ddb75395f17fe61502e674ab46bfc1aa28c32ef9998d0a8e5c243cbe22118ce20e15fd0cc2d67ad70197377fabe8cc167d5692c9cac10798037c17888c707af6859829a76410484, 0x7bb363c2c7a5be9402bc9367ae2861daa192515c0cfec90efbe94953f7fc4b8d436815b5232f5fb8de9293305fd9d9fb4d6f63ecbc1477a7bb82102705f87b0d22c38e2d9379908d9f0d948e5ef6eb144c364803e15c828fdc62f9f0bd3af51c3248ae47cea1bc2f2643582ae36c653c07ec5478ba5d4c73ed94912cb65f37422b3ef10268bb860c6a54324b5e737ef4d7688d1ebbc7e724d0d7df700fea8f81a09d6e3b9011e12f25e79f45c1cdf5618c373d39435fc02f334905c31f58c8e29fae2216200923bc1908bad12447c4ef75c8f9cbc192e89fdae1180495b16dcfa4a17d15a11e678a8e2e7847cfea33fbd759abc90bd9270bcbde126704b4b6535a83a2e59647a57948787135d6686d1d60bad5b2fb1ee9df2d37a3ac218ae45b877bc82123042ced0ab963cbcfe60008b29457a94ce06893f88240e71192496db9258d8e32ffec45993d70d2d4b4bc79d6e4612afe292aa37823ac6d48ceba272e957316022518f11be4478d363f2a2b4d4fb65f920b93de5caedb03273d07b97d0e71489be4b44e47eee90b3f5db2ddb916be5f0f05cb3aaf026620c2a216ccc0505bd5db0d72810c395278bd30662ca3253ee07eed9e0c46af1d5144824bcc6c38a53c6ec42a0590c1e2c76b8e564cab40857e80fb675f0996488bde41e4b9f2109cfde3d983fd481b66eb83570f133114508475849826e9b487f2af4e564ee5fb33baed65141c9b87dd36c1816c7416e1c47ef7a28eff7ed3c1fa2c85e3a09803f04dab5b7c2f82b82234be3d198ca7d23a8ae73832d3b617ee38e5eddbac8ffd2f644578848628c5f58c102c16755154f674ddb3bc97160db190cefe08c0a37d5191a0e83c75ebbf997bbdd0d158f4ebd509947cccdcc82b92de9e164f2be6d0abc47628e3f710f0bd800c145fa9740e6ac2a8364d2ecaf692abb7a1d8c53d4f45b4b6923ba1246aee6642fba0727d4996c3f997480a618fd65663b210a855906ba94c008c39b0344f67da526d41b3bd53ec6f563462335bd466b91c343400af172841dad44e029ed41ec4d7a760a0d9f52b66acc9bd771120e9f54b8f750370c7d175997ebe1c393c1cf61c787bc40e800d392e4e3b12e8c4368742fb71a53d419a014297e3bd2376c11fd5aec57b1ce7eeb52fe2b092ba225bc4f9abacf7040c40bc71a6992ab5b5e4624b728a0a17084034608fc97fd5fa37b3d743f2f0b8ba2f97ac40dda92665908bd5641e7fe72d0d792d6a3e3ebe7c062b1400a72ca137944b3dc8b07b64ce2ef4e29553b3fbbab9e10119e6a3c1d2986bd3d250917697d2be42582e656bd37eb7890cb81d58808461ff2cc4246b96ae6e0ca150f59b4bb9336fa342a111ffe5bfdb8729af4302475acca3ca306f1e14f64fe8b0ae7cd8f7cb0c93dfbb6c299a044eebef00ed344572f996c87e13e1c58e2d138af915b894c658a21bd4acd1204e45c1261e91c088681cbc14c2, 0x1519f129d267f83fbc9aa47e635ee5679c2a17cc8dbb14af30b5e216a77dc18b7b7f6b1b3274013f8253cc4b977fb5ed5ec6438e282ccbe07df2cfa91acb460a8ed4c7684bee7a8780427bfd8c41c0607c966e97913e9ff1b9fa3b341714f38850e545447d448c7a61609fd27c9e18b800b728f62be054cfa9014b7eff2a372ad477898edcd8802539f4d6fa62d14179af3a2df0813799006c109f39e6d415e00005ed8aba4076c1e6fd96f20848950941b079958ffbf78666e73bacd6905b312e21f91081f3680c61017e55d09d3f14f8021c6e0e9d43725c70a8a7abf5ab5b693abdffd0f3e68f0827c6f809ebce4fe2059165824ee080348881e13c5c702dc95a9af26fc8800a24, 0xee3a99d99c7dfa9b9e1cc0bc6c3b1e097f0a3c080c677c7e4682c31f2c8411cc5c3f1a7a46307ff50235190446c2bf76c623947c2f903bb4d783236812b9f4e7ac656426688d784f56d594bf049217fe5eaca43c2338c08131933a737b0f012ab557dad496ac30ffa0b1e3a2766142e69b8f211333bbfdc223b417f24b9cecd42430425a146df7853b595e6df58479fe9186236c2ccf4d952fe1310efdf31b961e0d51d4f7a62346b3f0b2b82da70b129ab115a33e6c32a76d7b54ec7a82ac2915c91ef0b265ab1a238c3ee9d8aca658b83a99587eafdb1087ce5efe8e5620e5724e5d22c600983, 0xf63d488ff1f0ae0345054921d5e2e92d8ae694b80e8f5a0e77a090b751086af373ed0f60fc331f594da218ef67da464e909dfbb42c227d1a716bc197100099d7161255b4eff96fb5c4e71324e86ba6aac9736a0503110c62e8af82c8feec4c9bb8bbb937f7992f3bfc6bff46d8724cc31c230e191d721b4eb5f64b19c9ba80e29a4e58be7d56b36a17717e08394fa061a6fa1c4c824891f78f74ac5374b72830bd2306cfaabe7992800e42014105d6ca869df937466128922121b7d399281cfccf7c3608f8620e73d72dd71921e19218d2f4e3688192239fce8aeb36c29799eacb55fba84283384695c553c08d42ecf6dd61342ba8ee5c63e262879b71fe36ff972133cf705054c9602ef4604cdde222dbbbf59ba704397997a16023af88fac1812de6afc4d3b7109d9965c93884c907298c085424bec1469643e4df2c4462e7f211d6c7adb29c0a805bcddde752c5b6b61d208a360fa51dfa2454caaa8882498129ec26249ac2ce0d2baf0dc2ae96c3ca2e435ca7ee0d451259d13d2bd1037b9eac41b83c73be54a0b318618f8b323b7942e93779e45260a70c67c75dc8304eeea0f5975f8054a781babbce275bfc230a02b39fb4259cf101f122d5520a3a6774bf44b26f971346a035912d0352b118618b9abfa5c15d30882df1a02cc3881c6ed810130077913001e58e9764f25c0a263cc122a48d2709843333428aa91d25801e17934100f21905cb94ada5e36708492954ef09cf871e1cda89b84b88861b9a10bf1fd097feb4b750e95eb33581ec3e51c11489f8f74e5c1a435303dee765601422267a5ee9a0ea9568ff9e2ad5e239cd8c558f0d5ae1774c5bcc69252da344975a457b12e29fe49d413ca78684ae648f11b75d02b706d21b22a5d5d14d9f623ff27ff60329449771d4c9cf1a761cacc23c41b2e61fb880af6a14b7ddd180cbdc8bed36aea3b36cb02b55695e23542e2aa6d591fe1e184fc8eb5598ca2a2c4325d587c626c97aa6dc24f7eb53b573359019858f1500f56fe1803535fbce802e7c5278d000ca21d5ad8a6771c817c586996c99b7d5edca75a0cbc32b86ec406f0ee6bd62b85004df8177a47575b1c654fe6ed7fe9387c26ed02fd3c50b918fc87e13dd30c521e4f6919ae1a1256e42f21c7ba2da6109eef544a57960d9d2d85d01b5b202eb9a101675fc07411150bbfb2b981d91a938dc0c7d856f1da50e9035cdb250e9c8ffdd1a42030f78cd775755bbf75dbb5a40d0862933d577090add59b67e46a9ae6ca73533aaaa049b4331d485e70db8e4938847ebdf3985a723e03fdbb195384e5ffd359447de0377692dab1d33bcfed67d51265d81d0badd7f811a763de89eeea08a80a9294800e812369e91e899f606f6d73263c7c14ba0c7c8b79f1562f390230fa336bd96b6a3dcc9f4ba650875ced40f0ecadd03c0fece56b5dbfed847ac754e399b30246f8c046c76746ebfc8ded6413b59394d4fbeae748b0c0cf4a229865489c4b60dbb0f380adeda2744ceee413ccd820a49a7321b734dc6f2b592e954d21ada33f8730f5cb319ffb9ff1f30c9a22850971969a5078a34f522427b22cbf96fd8a2181, 0x2bcdb44602934a47976f41afbd87e1d14a253125e3f6428a3bf506d140ca944ad7b84b7e0b32d3292d4fef01638dc97bf8ccf31d7a6082ba0d7847ffc3297a3fe0bb2712170c70274f6b17fcdca14df6d13afa1e2d4db25b6c281a513b1aae1aacda70d2dab41a2c6b302823697287e505df7a866098d5f5d0d84ef597571d8a92953f786d45c6d695c1da27bfbcf24fa7b246c52d167d950991dc48b9d616abb005ee25b8fbe0f89ce61a9686cf9461eaee1349cf15ddc70578b7c94a438e4fa3f6f43e8466b1aba16d075e9ee3eff46263d6cfcbefcc96261ae20a928a14858718ef6ff7e203d915497f159a61fa60c598ea27aa69f3aa2fe56290fe12e58b16aa84ac36a8c16e494ec44cca4f98af36331e3d9f7f6b9506042587adbb63a247e67f7e4443b089d966f1b0c8f5af61df656ce59f418ca86849e08ad7b094401d4713921f23638da31770072728195a6c52ef250032717e7278be8b1784a78ac16215a449878545e66a1d2c9d43b259c37604d211959d0333404da6c2bfa65cdac0a5b8de581f3d665cb15f6a6b24b9b3f81da9514d5c59360072c0a71a5b8d7f8dcb6f38ceeb36b6c2380baebbba34cf885e2850694441e9b1589f35e57933d91640e8e58c670f96699f1cafd17cd4060f9f4c8bdc2c767a27c53c3fafff6737e385bc5eca0024a12cf8a6ac41e2ed84c428be507a3f898bd4eea0c72d933edc9909c6672ac6a8495161f16c9108b1f1d1b8a353dc972a3c68060d4a2287b9328c0fe9254129d7abed01bec98161df7e10b1ede36f7a216e549b766c0cdcb39013da23e6f5069e2523c9d0169cf7fe402307dca57c94576cdd89a38b49576ad51794fed17594bd02f59cfc1129831c604c41d1d5fcd8e55dbd322aeeb0a6022a7f051153a072ba267d2692bb8c9431426487cbe5521228ce122667d8d826e0ef33ce70c43121ce7a681706c8bc5ab22e6b5086c3292c1ff0f79cab8c6a23bb721e7df215e74efc4db08a4edaf62824a884cd2709c8492658aadd913b07152bac900eeb5c02aae8c9206176442b37814bf2099f1c6f876350fff5df07ff4bda8f5d3f87ddb19423ba01678c2bbf8302deaa6582123c2205933605f1a7d0d9ac074058082d2e5a604cfec1649749d5f6ea69f9b681af0b50522f4e89169243c102a6e4e4c389c8e12b4bff81ec5bba206a5266f6d4220b59bc1151df03698c4bdd52728d6c700da96707b17b1ee62a0284f71ed0eb6c89480347fa433c82f933854d5dec1525daa2c8cacff7cf7acbec955ccf0436083140510a032b382d813db1986ee7467c8ce26497ce9d63e4cc9e63918f82cc65931d6b7d9bfa18802634c28932188e1d88639f7c730f277427c8e648ef595c5ad6300cdd92ec75fd8e9a69cd8cd95e2cb38e12af9e1c0938a306b1da5819ed148a5b80f564fe2ee20b1633e9dbcb99ce47f0d9d4e1ee97a2de368ba02c7df58eb2e6aea50168b8bfe7a0e24b4ebc1c5419e88d63179e7c94f56ff337863ef254ce32001c6853e647bd57ca96b35dc6768e4a4c4bc65114f50fede6016e221a659b3367bae69aea361b25c23bf07e39c30793f3499ec6fd57630f9ae65e7783b3d4a7613a2470fda35134af0dbaa7cfc214e0bd7cf715ee7497f85d038d790aecc8655bee2dcc34a9f16c747cc8467437cccbce5068c8620578a780137f32d7e5425e5aef916cc6909027ecc0e34c7045bee38d62b380228c892fe0d7663ecc65b4eeb29dd411cd37350961ebbbd7d7f9bd0f41beffa9fa7a221e1, 0x9ad7469ad25d01a732114cfc66a49f434fbb73ffb22f0834d644187beb19c1325f812a298c6bcbd071c30397175704f0678d902cd67306f636a5fa5d8aa916227f225fbe815d60c689c3c598914260d51b9ad5dc26b06f7bbbcfcb57d070896334ad8a3c34d53da5070598fdab3de1a31946d6cf837a10f9b6c84d62d76db17671be1fa4f76ae253a53dfb19571ce025b2c144387a1b685462153c7723fab5d283d866fe05d882fc11f1aa6d33eb87fd1fc0ee4274fc9d9c2e7addf7c578bba69393f16291d509a41352b77af78d44d6bf3fc143de562e5de19ab5d37952df17cdb4c9c83764ed7a1c0870c07b7d04bb57b98818d3b06fb01a097c56f115b5e1bb6125834564b26f84e3778d26a80c832111a982b44d1acb28cc49beb4bd920878a0e4c6f19e45bade580f6d7e1de0fe74fb8280887c743e2739c7499814ced2656873a2aa3352554f40c4acbb439099fa9612fdaca450b6896ca878ced14ff847d830f5e227bfbb9dcfd8a1f6831ddcc8ea5e66a3154e49d0c729c809225b2631c64cfeaef855a74fdea8cf7fe84f2094600f8ce29cd441606d57e1d014be73cf15e06d61fa1552ab3da4b902bbd65629b9089d9b53c8c4dc0fc0f702d5cd565ecbaf0b0f63b44f363e617c9187ddfa44a5102b6735470c1b360cb7db1c27f6050a4901427e3c1dfeba1af3f672bf7580d83af4f9c9a5c1bf456cdd50d21141f3de7c0c571911e7b837c7472939ed476655792a9520d8ed8599267822d196e72d66a35a42ec605dcfcd7ef482ce6a98750a0e3d41ee2a15744c60a24f0ba3c605bdf19fb2c01eccef5bea57eb65b0ad5721f5fdb4d993080d5411493bebbbd38af1453b52295624a015d3932fdb009f705d2a40288ff43da368f2b3cb526e48c09d3e8cc0ea0e087aef860f98e20dfba0468a958712a7b28514f830157ba93828dbef8896751ed649d5af3ab437cf9d06e9716ac5bb72cb12a0c2c92d5945ed504d2ff34ae17f0840c64428cf227d40d5f9cec38da37fadc1d61658538a37902ba1d12ff6f289307a4a373f575fc9ed910ae9e4362f8c0e9629a39734b0b4ec42e8ddf0fc2548adc4c70b56fa237e200925ed96abba157efb3e20675ee4cbd35367675bbf2030589a6dae8cf7136a77077870de8b601e16643ef30f9f0f5c3f4a693970eb0960de0efef7d404266785739ea93edb280526ed657c8e3369bec37cf5e3f5b61691cb5d484f9a740df46c808ae78a14a7912abfd8b3d2a432f11edf07ce89db7fdac37f33ec4b85fe91b5073ba50f83acc882c531630c5894a09f073ad9bb0c3f69d1ca03ac9c1a3d3980459475b8375693a2a47e27bfacfb885b9c4db87c315a6f957ab1999aac56753cf4b9c992f0075947159744afbb23fe9a8e78d0b42fe61f3ba5520cdd2ebe807adb8cca96894cabf3e3618980e67ea5cb23eb9a986e8933ddc85c1cdc1c200b677e6beb9ab8d463ea21610f54462fa5fad309e69f173164874f8c509d8d5cc1662bab9c47afdbf9a886fef8c381fac503f01e5746a00404f2dcfdd85384b6a02fa59b7cb7617eb1e3ab7c38292621faa2f03ae3fd5c1d0e41a46150e43a5bd1c91164feb7b576faaeda4e193484349adbf7cc7c75da78e4158764b81d08f48055f18c5de3c949e0e3ba0f72913533f4bbea33b8b9a9bf30ac5734321e07ede407e792c89b55c91c609aeb5cbd9ad5f6caafffaea3af9cd98ddd8ae58f47ce95446948ed13cf8c59b43bc2a304612a0f04bcaf53288ce28583d0eaa9c1233bb0c46eb88525be521b41ffea9e268ef88cc2814b18c7193c8052ee87dac4d95734cfdab7a53e83ce873694dadf4aa4928ed73af36b922e35773f90c1875b3f3b65a7a7000bdc2fe637f78330405b4efc80f98c64a3f9a2a1b2a0ad15a63e7a1ff9e3f19db601777a0a3d026640c414b287c689a2a6ad186d053f7c89044c52a690f7342d1fd39f1c3bc635871bfd0dc6df3cced55a393d43806be76bd654907443fab372e9d8e0682a806e0467e7f029486cb51f4d371304f68ab91af01303, 0x9cc6c6e9f770d14f9e0cb2c70db536ad76044dd0eba41aced85f17d1cf4bf3ed867aa50559359f212d73304213663b735179149d84398c94fb2b96cf5ba194e507af53179967ce98cc12efaf995f11b1dc745670bf253bd657cc5f7c010cce6d53180c5e6fc8429269dbc199754aa2cc66f197b4c43922d0d912dec8c758255d8dc5505ee3259422966cd25d0fa14aff64fc972bc78b089bf5730a69fe32dc4de5cc784b614f908dec520650052258e355b4398440647f6320fee0c8943384612bce7502d60cd7e13e427fe950ed080bcb7baef12836490dea8eca5b1abbb85da2b1020ed9c0cb738606683fb8676b2bde4b344174241f5308dc187b3febacfe493ca61cb0ba97ad32766a58864b66214d9d1f4a382f05afe879e21fb74194e39e0b63723f25bccb1c3c31d40674b71553cc0320636b5aa30803d2758507a05b44a8a5836c63ba847e66e3d0e2df445e821f5f6cbf18850afc0265907746ffd55b90b2b01314a1cd433b48f62c46a7bf2c190e450dba6de6930b1f4f83cc512fe651a43242bfc1946c6646e8ae3b62b3090a9b74893a246606d16b7a459022dacfe57eb19dac699171ac9de314c1e8fd1f36f8ac8a1d76fb35c1297827ce461f41177882a735232047158852817eaa1f46461e92f477413b546780c8135a5ecaf3d44e9ab5c7530bcf5d0ed21c576c12d7ed610b8904c5e0a3c260005e4f2b38c342571ce79c66f2f20c2340380a31f50941f92cb8b797c14bcd381d46fd3cf593144009587db034f7a7fe423f13bc80e69027356d8546f19ab598faccba6166f61b483b5f1763b674d04c838632465997fc080f5645a0df549d1240cbe63442f8ec753fa277446058f7557e9b2fd00f83, 0x21a02cfec8d46c5dc2a1586316979eb8e125bcac1f44d315b1e1abe0d6d5b7e80ae8879597a87ee359401a4, 0x168cc5c9e9adbb0fe395de02556821f506e85a5c6e5216dff91c66e302266aa5f7a5c61de7473852b11122d8a771d0b068bccbf9f0f35a9a49624ba605a33fc5b88fec66f50a318440271399688921b96a9261575ee44b1f09c1c806a810386, 0xeb5c574ddae6565a46d046446a65b2321d6209968b58bdb049a76cd42c9df631eb84c06420626124d9a01e1bb3967e3f7417e9b8430aa6785adf49683fe14aaa903de4b6da3007da58e3c7df889f10323, 0x0, 0x0, 0xd1943e0a251a1385c43b6ab02d0ca9df9861ce69f999af6a113da475a8966624a50a9fd7ed0488598e2363c47f6d0fbff99dbc8ac6967c57bd66bfcd617e7ba1b5db30218a54b78141625f72813f227d4bfdfd77a07b3b5a5e4089b4b2f7b808b1d934003a5, 0x9971cbb14f3ef43071aa3c6a4d3a8cff2917c0e18248e46282fc9d52a988afce7b6eb4f8841da0cd487ead98f0b634d86a16c206007cc8e5d992b45fa67ac76470b753be1839622f66915340c0343, 0x673cb00fc71578672bb8edf989735376858b8afdba2fd01b9f5a109f2a28454a68f018a73f42ff7d0afc42d0d8e5148e2e7098768e969fbad4dfdd1f82f0ccb1a54d68eef742fd189f18c42c1077d315aad333604bd95a67406dbedad0670854b8ef346c64197111d364dda7fea7d0543d8eea880bf6d287ac9d868c190e0b69c1ce8c7b49de6efd1b19d39c7727664f610663, 0x14b399ab1831d8db355eee3508c7d4fe09fad1d760957d948b9a5c026c24a9c25cd5eeab727fb201eabba0460fc8313c669b08ee28ac3fce4498fcbb93a06812007317728a2567a66ba36b7b07a262e749f9d38f1a56d4ac5fa1eda528ea961fe21793dc6fe8765ba94ca3926a7400484, 0x344e7ac687c25682da6f208e51a940e8165b8958433de2a74b1ed8e8ce30aef10aff733344b5afe70ead189b5735f05a9fcf6055e5a5d91d675fd9a9aa27d3cf28d17305566be8f04df3c145158ed4093c73cc78d2b9ae8a255587097b09a3229fa926fad3ef80b1aece1d59df84669cc8e747f372831ed5b71d982b60c13a36d517524ef2ed573c2f319fefa5322dcd19cf581d8183d9875b9ef357ce0368e6e191fc77c541e7197b04e38ad4bb1b1c9a0c5f048739bc760c1532ebc9748d96b91e98ec96262e390b399443b28f93765a363f959eb94fd9d0719f65817b5cee3725f35c07902b236e98dfee6f5f5a7d70c5e5bbb9fb4ed14c7d1f209405612858be8d77f3067ba77d477fba8bfb750cc536d88d7a15ad58a046105ba31250805c684881e840219186fe76fb0ee9f38deda02fea16467274304a47cf22bbe36a72377543afda270137da80ca35bc7bb8369567880261f8524dd7cf1d3545526c0f09da6aa20907bc1c4d807ab8837f04725d460b4622dc680ebdd3e7514a0cf090f5641f2684d30fc279391b34e872368b3863992349c11bbcc729eda65b5ef073658c3d5ae4aa1974e186c9464499d35d0e92ac9c05627b728ce9c31b499ef7689fe8b538374bd7bd7121f500c23, 0x1f04c393a4af44d6208762f0a6a8c6d83f5111d4e83619b9a39f9a0ad9e86b85b7032fdf7b72e2ccd52df5c3634d52d5df2c02debfb7d22a95e92eb7848487fcac89502d6fe2d069fe82172a3b3fb11710df3d6810759f0f10f9956a2bdbb54e84cfc98502f5d5dbf3fff13fced27a6f04b501f49cf4881e870a59c1c6c3447fdda23f37d59ef7bd10cdc2be46f254dc573b1656bdc445e131f4a7104bd442c933fcc22a4ec99cd5d3e0fb81f9c1b2b25361605a7cb019fa7b6ae04d628947c13553ebef7dd8ec9910846f5f455bbb3908aa69dc405cab81b023abc827f8a896a7bb815f0d248ed36ce28f5c950fbce7fe71a0c5d326e80600684, 0x0, 0x0, 0x10a7b78b0beffeecbebe32c2aeeb095993c3a1a6f2cdda9b57a8dcd77b2565197ae8def7041bd77c90bd403684e128a28d6bf2fc3586535c4c393b2def5e6b89a93e364ca7df27a8a415b65c074f53d5eef7bcf5ca721dc7d20affa4e4fc9f582bde6bf51f587918a5e3ce4a618be8ed1c471488b578a0361fbb3ea5a167f81ed36acc33afc0f4eda3a875a8370347330591c8254d289a7a0ac571cac07b5ed760d0fb0c298829ddd60482f424564d2714eac1f5ac34fb8eea73342f8e0599a6d72eea5eae01e06983fac01411ccb6c993f164f03ad7f302b70fe862139c20d9e07e4efd20c8d423f683bd4c00704, 0x256d9dc55959d1428a2e0678ab1b9bb5d919bcf2e9710947b49eeca49b3d490f484d577c886b210f9ec884d21a665a3d8efd35f7919213ee973ff3fdd00d52fb443ecee53f19646300f2828a90d94457af0cef73e70c07743ad120c3a61735906207a286c409bdbfcc21fef94a3bdee8f807f2f5710bd112c05760d1d93a2d245ed9e3e6daff3f0653d6757cdb0b82f4c1c8eeec068c9c0872db41e95087cf78e760d909e3b29ca03d3fd6f30d7e0fa61ce52a6bb23cea190928ee4aea9382bdf841fc90050490370dde9a5b4820c30f2558f806953853ed44c5c2a32e0fe679e4498ff34eec413077302165267d212a0b43a0933f8a8c1bb467d58acb53951af57e4ee2bad732fd43f6f979abca304e4e105f6b595aee22a76cff457001194d7e131376d73fa07af512aaad10cbae06f9160e85584118d62c06107343880d65acea11d28e25878120dd31b45d1366b636d17a34a84d4d1bcd73bfb3ddcb69268f985ec3c2e008c4, 0x0, 0xd902ecf488a324f2106e8f37d1f8ab6085cba9db4622e47f9cbad50c2befb336abca08bc0387484a6468af7e7fb979cc339ef6d5ac09d63445b248a30f4b6ad8f13ebb8ae7d3d458baa88ee49c5200325, 0x0, 0x67764769d765e689378c0cbcddf75ce836e9ea45f81f8daecbeed9ee1b6ef817643366b788d7114ac6058ab62c358676b69270fbda51ccdd6bd4a09206ef644e9793462cf61b1484d735ca7f25babc79496cd951b63f97c3fb13899f97e3cb86aeec3b4c0672754c247d1280d78d617c64af6deff74dac3006bef103bf6ab88b63e2df810763d4cf295c182d710ba974fae822741a446430366801ee97a93f74a493e0ad3adde8ac5b814d603d2e46472e5678147cff6ca44e23a7cbb33ec8dcabce0d3f5fa860ad8255425b9e461fea539d29e6a0f95b17ba9070085a40d155b5d0e40484266143db6cf0247431964f149fc6e402914f6488aa47ae259f16a0f28e107159b39e5b1c478f674cf3b4258ab1ecbb08886d6dc7a2fbb1b31307ae139d2adb92e10fedab4b755850225ea964122fac45bb5792d71c49daffac9deabe197ebe8ccaf5c310e9a71cc8700ec088d99e726987082b1d73ad462eac83a695313f0da70f015afe3e90a5858634f50e909bc7f484688fa7d3261a950aee034ff7d433fc721d423db440de7347539f6f508219712ef2d84759173fb64920a2985a2c1d210960d5bcb82dfb6cf3b8282436e6cfc1ac68f9c85ab0bf922c55ab70ee1d7470541a0af7844d98a3b2863fa2034376a4d8c1c4c18b9bee965c92a89f26d5d02f699854628bf6f462ebd915b1f1e24000ba4, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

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

theorem tf14 (a c : ℕ) (h : segR_filt Tb 14 6 67 72 L14 g14 a c = true) : Rng (fun G => 67 ≤ edgeSum 14 G → edgeSum 14 G ≤ 72 → NoCfg 14 6 G) L14 a (a + c) := segR_filt_sound (by norm_num) (by norm_num) h


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_checked : Cov 14 L14 ∧
    (∀ M ∈ L14, isTF 14 M = true) ∧
    (∀ M ∈ L14, 67 ≤ edgeSum 14 M → edgeSum 14 M ≤ 72 → NoCfg 14 6 M) :=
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
    ((tf14 45 15 (by decide +kernel)).trans
    ((tf14 60 15 (by decide +kernel)).trans
    ((tf14 75 15 (by decide +kernel)).trans
    ((tf14 90 15 (by decide +kernel)).trans
    ((tf14 105 15 (by decide +kernel)).trans
    ((tf14 120 15 (by decide +kernel)).trans
    ((tf14 135 8 (by decide +kernel)).trans
    ((tf14 143 15 (by decide +kernel)).trans
    ((tf14 158 10 (by decide +kernel)).trans
    ((tf14 168 4 (by decide +kernel)).trans
    ((tf14 172 2 (by decide +kernel)).trans
    ((tf14 174 1 (by decide +kernel)).trans
    ((tf14 175 15 (by decide +kernel)).trans
    ((tf14 190 1 (by decide +kernel)).trans
    ((tf14 191 15 (by decide +kernel)).trans
    ((tf14 206 14 (by decide +kernel)).trans
    ((tf14 220 15 (by decide +kernel)).trans
    ((tf14 235 15 (by decide +kernel)).trans
    ((tf14 250 6 (by decide +kernel)).trans
    ((tf14 256 4 (by decide +kernel)).trans
    ((tf14 260 15 (by decide +kernel)).trans
    ((tf14 275 15 (by decide +kernel)).trans
    ((tf14 290 15 (by decide +kernel)).trans
    ((tf14 305 12 (by decide +kernel)).trans
    ((tf14 317 8 (by decide +kernel)).trans
    ((tf14 325 2 (by decide +kernel)).trans
    ((tf14 327 1 (by decide +kernel)).trans
    ((tf14 328 1 (by decide +kernel)).trans
    ((tf14 329 15 (by decide +kernel)).trans
    ((tf14 344 15 (by decide +kernel)).trans
    (tf14 359 11 (by decide +kernel))))))))))))))))))))))))))))))))))) (by decide +kernel)⟩

end OpenTarget

open OpenTarget in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H3_R1.H2 := by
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
