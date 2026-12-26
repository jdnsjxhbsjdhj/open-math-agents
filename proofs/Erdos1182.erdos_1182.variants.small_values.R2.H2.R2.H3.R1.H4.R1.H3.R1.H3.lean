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
  0x731246058a9a1243607589024316758a9542136078a9312460758a9761243058a9524136078a9102436758a9712436058a9624130758a9762431058a9724316058a9832416075a9a9876543210824163075a9a2413607589,
  0xffff210290fffff64240fffff022d0fff6534380ffff210240ffff420290fffff43240fff6312310ffff721310ffff3013c0ffff420310fffff402d0ffff746240ffff4132b0fffff20290fffff642b0fffff122b0ffffff1250fffff462b0ffff60f3b0fff6304380fff4210300ffff210200ffff210220ffff5022b0ffff6542b0ffff502240fffff202b0fff6304360ffff6322b0fffff12240fffff04210ffffa9f3d0fffa91f300ffff50f340fff4210340fff4210360ffff213220ffff321220ffff413220ffff426220fffff21280ffff420270fffff20270ffffff3140ffffff31d0ffffff3100ffff4232b0ffff423280ffff602360fff7321300fff73013c0ffff423290fffff64260fffff23260ffffff22b0ffffff2240ffff420430fff765f421ffa865f470ff8730f410fff7301410ffff420400fff730f300fff6312360ffff210210ffff6342b0ffff410200fffff21230ffff420250fff6304310ffff632360ffffff1360ffff413240ffff612260ffff321200fffff40230ffff312260ffff304280fffff32240ffff4262d0fffff62260fffff212b0fffff202d0fffff02240fffff23240ffffff3160ffffff1160ffff304250ffff721240ffff634260fffff402b0fffff20260fffff12210fffff12260ffff410240ffff420210ffff423240fffff232b0ffff420280ffffff31b0fffff01380ffff813300fa9861f500fa9650f530f76530f510ffa987f4a0fff65024f0ff8730f400fff6502400ffff7314f0ffff420440ffff4254c0fffff134b0fff730f310fff6532340ffff410330fff7426320fff631f360ffff420350fff5304300fffff76350fffff133b0ffff420300ffff302360ffff413300ffffff1300ffff301210fffff02210fffff64210fffff21260fffff40240fffff21210ffff423200ffffff2260fffff20210ffffff3260fff7321340ffff301310fff4213360ffff301380fff4213300fff4210380fffff343b0ffff420360ffffff6360ffff7212b0ffff632260ffff423260ffff410210ffff426280ffff410260ffffff1200ffffff32b0ff6310f460ffa970f440ffa950f4d0ffa865f400fff630f340ffff721280ffff426290ffff721210fff6302360ffff726350ffff210380ffff426360fffff311b0ffffff1260fff765f340ffff410280fa9750f520f76543f521ffa875f400ffa865f4c0fff7301450fff750f440ffa730f400fff7301440ff6530f440fffa98f360fff871f310fff650f3b0ffff301360ffff4263b0ffffff7321ffff76f221ffff4262b0fffff452c0ffffff22d0ffffff1240fffa98f3e0fff65323e0fff870f310ffff4253c0fffff213f0fffff21360fffff212f0fffff20240fa9861f580fa9650f520ffa973f4a0fff530f340fff5304350fff5302340fff7426380fff730f340fff6304300ffff7313f0fff7426340fff7426360ffff410310fff7426300fffff10380ffff423390fffff67350fffff17370ffffff7340ffffff8310ffff413280ffff813210ffff301280fffff04240ffff413260ffff420240ffff304240ffff301260fff74263d0fff6532380fff5304340fff7301310ffff426390ffff420340ffffff5390ffffffa300ffff843240ffffff1210ffffff1280ffffff5290fffff25190fffff76150fffff131b0fffff67150ffff504340fff7301340ffff823230ffffff12b0fffff26260ffffff02d0fffff38130fffff10180fffff17170ffffff01d0ffffff5190ffffff6160ffffff7140fa9750f540ffa973f400ff65302400ff7654f421ffff76f321ffff813340fff65023b0fff8413300fff7301300fff765f321ffff6173a0fffff313b0fffff38330ffff413200ffff843210ffff726250fffff01280ffff7312f0ffff4252c0ffff6172a0fffff25290fffff76250fffff17270fffff38230fffff132b0fffff312b0fffff10280fffff67250ffffff6260ffffffa200ffffff8210ffffff7240ffffff7221ffffff8110ffffffa100ffffff7121fffff6f142fffff7f1c2fffff5f142fffff6f1b2fffff5f1b2fffffff102fffff4f102fffff0f142fffff7f142fffff6f102fffff5f1e2fffff0f1d2fffff0f102fffff5f172fffff9f102fffff8f102fffff7f102fffff8f112fffff5f102fffff1f1e2fffffff123fffff3f102fffff2f102fffff6f123,
  0x9f49e0be41449c09e0d21551911a50f105d1a11811420d80b71b10a01041354e90cc03a1061b41e10331850660865764950a54a00650030971951a81235d647d5751b31f10aa1a70f50774971734161f51991eb1de18809359f16b1774f60ed1e30b10d10d04eb1755771b556b1970b60730dd4481740990ad02c1220e11e203c1711c61000381211021d64760ab0e80e908a0c002a07a0c107105700b1c21631a007449b1760eb09a0ca1561d201e1611940820b01140050060680854941101b70d949d0fa02e0d50dc49f0ea0d64d61171364560b409109d07809b0e349604b06b05a05c0e00550c901807202b0d40430360490c819c03e01711504a0a80c208309804609219201908c16256304115403251609014108d07c1a31c10b90761724691430e20a301d01a0150560a204c06a04e08401c02801402004411600d0220290610540a10880520160940f601105806e0210810cb0b50a906905007e05e19606309509c09602300a03403006204208900e00c048060070012080040001009008002010004000,
  262,
  0x14521e1c6e1b04121d2cea1d1c6c1ba8ea1d486e1c1c56b34cea1d04101d1c501e0c0e22000a2c000c4a3c08e8d86c1b085621000c0428521e70d21e3c182158521e1c04e5c0566638681b3c16220c6026680c310c5643187a1d0c621e08061f0c521d000a1a080cbd111c1d7cc625006a18000812000410307a1db0062f001c183d182538521d00040e00121908541d4c7a1d3c9ab800000d1c0627b47a1d00101708069564301e080a1c1c9adc1c0e237c5c2218501e60ba1e18101d38501e906c1b087c1c70521e1c182100603d3c082104042400063e04025e086e1e0c6e1e54b21e286e1e4c6e1e3c60207c5e20387c1c009a3e3c46201c46203d601b54961e046a1e3c6a2318207f3c0a251c0a255d3a1e09741e701a1ef97c1e0000ce089a24786a240c141b581e1e047c1c84ea1e18181b19c81e30301e24301e20301e083c1c0c062468c61e00004b0c0c247c2024183a24006ae301170e6c1e1e18d21e600a1c1c04b80c7c1c540a1c3c08b7740a1c18521c00121a00661a30521d0136197c501d3c141b28161b005619702c1dec201d186a1d48201d10201d3d5afd0d5abb086e1b346afbd8d21b1ce81b001a18a5021b0000ed203a1b04d21e14741e1c12241c18250c60200c0225106a1e78621e140864881e1e1c521e8c1e1ee81e1e1c042314181e6c501e2c501e20501e040e22d0301ec0301e0c1621001829680e6bdc2e1ee42e1eb8301e3c9a271dc41edc501e95821d4d821d141224401e1f7c1e4468ea1dd0062f3c5824745424947a1d380e30607a1d1de4253c5643206a31ec5643bc5643102e1e040626e9101e0c042000083c0c6a250c181e3cea1e686e317c5c2544ba1e54ba1e3c202700a6194c301e1c042044301e040620b4ba1e003a181c56211c5c25787c1c1808e70c521e000034106e1e3c6c201c02201c6a1e7c6a250c6a1cfc642018d21b00082c758824283a1b501e1e005c3c115ac82010361c082501203c0000856c50241c04d8000a0478521dbc521d0c2c1d0c301e18301e00063d306a1d040a1c20685430041b441a1e1c08203c6a24200e1b1c1a1e0000080000490c5a1d18521d74ea1e186a240c08443c0a4400003a3c50240000b10d101e00005a000867082e1e1cd21b0000720000d7042c1d4c301d00283d681e1e58201d0c6e1b0c022418e81b341e1e281e1e1c10240000ff1c0c201c08e90000716c501dcc6e1b0c6a24780825a8941b10d21b0c161b180e1b700a1c6c542400521a74d0241c6c2000123e000a3c20041b00441a006e180c6a1e0c501e0c04dccc301ea81e1d20201d34201d04085b3c562b0000100c08cd00067b0006070000c264521d080c95040eb5ac1e1e086e1c70ba1e7c564374ba1e186a1c1c3c1c3c0624201e1e004c3c3c501d20681b286a1cec1e1e782c1d0008040008190008180000af0004020024180c08263d221b100a1c04086e040c250c04b801181969101e3c162b046e1e2d86241c6a2001163c0000e0bc501d0c1a1e0c44241c442400002d00101a00000c181224a4381b00004120463100a23e3c4424000081796c1e0000d00000353c56b3012218f81e1e10501e200831500a1c000619180821096c1e040c204c521d0c182900005f1c06441c042414082104161b006a2a00006d3c301e3c16210000da0000e100d21800085b386a24fc6a240c0425006c1800006a0000db18521e286a1d0c1224481e1e3c1e1e3c0a20081e1e1c0444306a1c0000c40000400000473c202400061a00141830521e00006900123c100e1b3c6a25000a19206a6bd8301e18ec243c604400000f011e190c082100005901183c0012d64c1e1e000039e4ba1e1c0a201c08b300563f00002c04521d1c08441c0821785424080e1b7c5024002219180424fc5e201c6a243c56210004425c1e1ecc7a1d0004181c2024101e1e1c6a25001e1a0000980044190000071c2a2000008614ec241c0c2400003300006700005b3c6a20756c1e0c082500000e00681800003800221a1c0e223c5e2000000b00201900009100005e0000a300203e7c4424000005001e1900161800002a00501a00201a000006006a3c000029006a1a0c0820000032000002000009000004000e18000001000028005019000000006a19)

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

def c7 : List ℕ := [0xd210021, 0x44d6122580000010001, 0x7542c0100010001, 0x4c5e000010001, 0x2b80b158f770400010001, 0x9814e5982a8c0500010001]

def c8 : List ℕ := [0x6ce6aa872f0000010001, 0xa8c0100010001, 0x17700000f010021, 0x300010001, 0x2755dcf17347dd5e6ae26115b325e56dc63ade906e6f8c6ef1c4d8a09ff500010001, 0x64669dee317b6c70defc8c71a4a0600010001, 0x2a1056628400010001, 0x138da9cb8f700010001, 0x62b07a6c4addf27875fc0c00010001]

def c9 : List ℕ := [0xce9d250041, 0x14650021, 0x14650021, 0x10001, 0x96788b679a6cecaeb32ed381ea7661cc63e62f67941690400010001, 0x6c40e32ac14c553dda2fb90f8c563368726dc227a362abdd9430b7a400010001, 0x4107a70e864bc07542ab66d868300010001, 0x2c228a3a80f2ae368f821ea500010001, 0xc00010001, 0x4e8fa346ba100010001, 0x289b29cac010e10021, 0x41eb1000010001, 0x1bae112aeb488cf378b5200010001, 0x53c49ba8127b6ffa185701500010001]

def c10 : List ℕ := [0x1d110021, 0x181dc520fd9794b628debf4679425716b2c2922275bf0906893300010001, 0xa5ff2fc905c237f13cea3f615836105158696d34800010001, 0x5020e3a73ce3e1e4337a398e3404e7695ab4b00010001, 0x79a531583cb308d9ba7ad336e9caefb800010001, 0xc10af907d821817d60b19987bb118d20f90f38300010001, 0x4ebc793e7eba1364333fe277970d5bdb1a740800010001, 0x3282cf06e6437dc9a6a2fe9f8466fdc13ed24b010700010001, 0x100e6fc5958c8ab9a910a00010001, 0xf267f1edabec4c43bd0c11106609753374cea87de7335a75727d9877350cf484780b82ed4c1000010001, 0x4090d41c3610dbeac0e801c210021, 0x13104e71d21376c01c210021, 0x2a310021, 0x4b010021, 0x9a7ec80251430010041, 0x1300010001, 0x10380f35078d7db663b3e7474888682b2b21400010001, 0x243f9a75ff8d760f117b80dac4200010001, 0x7636cfe7309c6221b6f88d130c51b5e91e1b0cad5e79c91c00010001, 0xd8de6c50b0845c238e53361e8de1b186e1c73782b00010001, 0x244141f00010001, 0x552db117f3b89e3eb064230f6fa952d44200010001, 0x14cbd96a5323a1d41194c8100010001, 0x6bb99026eac9fd5d07a30012c10021, 0x222f603d1db88ab25d20fe987d8fbd02500010001]

def c11 : List ℕ := [0x838656818a15262350dca33c881b150061, 0x463376c24fab7deb4c4de7abc09448254d0021, 0x358d3d161df4309e02c038532de7d3c77300fd20600010001, 0x242095a1bf6f8531007b6fa3dd824343b00700010001, 0x469c295362010a2bec261c8cc6250041, 0x146c054a836429528172bb54c8254d0021, 0x2c7eccf900de28254d0021, 0x91e1896906039e8e6b64618e1eaeb8c00010001, 0xab164c62ff9951e4954f80300010001, 0x8a5b053ea0d38254d0021, 0xdf1e36ff18d318d025f3275ab9ce00010001, 0x1a12aaa6d8d7866f4201a5f3a4600010001, 0x2cd5a074d8de31e9c6ae800010001, 0x17ba3d3c69aa7e429d03a8254d0021, 0x5938aa8078402c850021, 0xc06af31892902c850021, 0x4de913dc66baae91000010001, 0xf8774faaf7dfe25dbd07680e7613f4fde4abaa96d20e754c5145a2fbd7bc1200010001, 0x15dda2e84f24a8d2898904f96bbb0273195de10cdcbe5cf1c553faea7c9e28436c38d7224064388fecb8cb944399104d48461697b48d00010001, 0x2e690021, 0x1fb9e8b58a1c627f57d62b4f04fd325b0b82700010001, 0x103cc0f7ccd40788136b1100010001, 0x2d75160fb21ad43d5f2a0d7bda1b0129b07e5cbd00010001, 0xa4acf156ed6c4802e690021, 0x4591d60dca57a40f7ba0a60ca44702a00010001, 0x9071deaaa59c987ea3a7ef24d156f300010001, 0x9ae1e81397cb4594200bb7679063900010001, 0x31d3ac81d5697ab4a2cde6a765d00010001, 0x3a2b0d2a73d312a5616eb3cc6ac8db713f2131470907344694ecbcc09c7ba66d5f86f67ba07a4fd3cccf11cb8960e1612af2fd5f2ced6a95e44ac17501ae723e8a9a5d778509bdeb09ff7027580992d439307a6663c95a30827dd779d2b6d00010001, 0x275ce2a090f588926f2e1f281b700010001, 0x52810021, 0xc2b0764892502e105b49ed00ef0f4031f42b7a03b00010001, 0x188b7552f67a69ff839ad9f100010001, 0x118b9b384f2f87f20607821407c1be1a2ba4eceee11e803e00010001, 0x1969b324e47df0872205ced4a4e039fefd733c9c3b4aec519f100010001, 0x3c348c4e7435a1ecd050216541d48a2bd2f6d2cf0ab2d00010001, 0x437e5731c9a4ecb41f0531c2446519acf838ef6b5dea6b44918029410021, 0x12caee4896af22083b2317807fd3d5c2f333cde703585e0da98e921c05100010001, 0x117480ba592813c68b667e03016052810021, 0xd833646fa88fd92d642366e889c00787315eac5d60ccc8600010001, 0x2a0e40b9a10021, 0x39ad345689414da32ef0e95acea03de10021, 0xcf9575eb6cd69c9ff4dd8c010041, 0x2650985e00010001, 0x663b73c9c1b4f3a58b8f401060d7b2e54d06300010001, 0x9ce2a8a8eddb89d0b5300c60b7a0a00b80e8014a10021]

def c12 : List ℕ := [0x2f4fe1aecf0041, 0xc23ac1bcf0041, 0x4169b810041, 0x160a1b3acf0041, 0x88ff945af0042, 0x61216d5af0042, 0x2fa0d685313680024, 0x6e139f3cf0041, 0x2c4f40023, 0xf497d16a70042, 0x64521098b60043, 0x183680024, 0x2e810021, 0x81610021, 0x287580024, 0x2e850021, 0x40458337830a8006e3d40025, 0x10a4bcd39016fd012b21100010001, 0x68e2f0df4ae263bc300010001, 0x43ad6acc96039e8758a14fdb68c6757a299ed3030de90439167c7ba9d10041, 0x81d89677d177f16a9967fe33dc76cf9bb04329448b00010001, 0x7eaa9a6a1c5b1d71f9a2bea8ac81c0c85a54270431b8e6d86653448728610ad801c9a42405e2ebc3f405d5f154b0030910021, 0x241146eb395c4736f000010001, 0x324d740082cfcaf44a8856794a4ed312b0aa73f3a57aaef33945622a38d84397b356451968a0408da3e090872ad9bbbfb0a2aa8a8f7d5ce564e929c4df787b68ec0d00010001, 0x3491891ca79533d12310f697da54818f2b3f596884d6edca7420c1674030910021, 0xf118d106bbd12c6eb2e833c1500786d69337f9f5d00010001, 0xac6d3212d4950786d4aa04846aac5dbcb98ff4398008ffe0024, 0x49db530973f471fcdfa0647b067958b7609441bf7430ac85749b30ae4d435a765cf07793a868a542b6de4427d11eef8992be7577ace4030910021, 0x8ea33922100b17acf0bcef8c54cd521860fdd93c116abb482291234e3ee968a3365e26269cbd6d6d88283e00010001, 0x5718dd151d50d54ea59557e1f781a7a9ba055339f3065784277d19dea81140ad2a1d6a61b1b4ee51b11571b4d8bbb6c32dca16b73825652feed4230d2252be823649eba10a67c460d237a48826b028e00010001, 0xa83f4a6744f0413a07de334035bb60493e2a56683b21ddb71940b5c1d26b49ca01588577b5f98e016cdf43aab8e81253b6e1dd81100fe6b03ed4483918fc862951f809932bec1efc7eea73f2970d1969577425fb71ae7c48219ac6cf11f4ed27c56a6220e829898861bba04ad4d85adcb02e00010001, 0x3ed71d80114de2f84f0dfeadccd324c06662a7af9eec61ddf936f7370aee8406c8a83f6758da1f3e51553ba4ce20c1da3358a5127e152d36ce1a4470051ca1629d7d4efa07c00010001, 0x1ffb4bc161b6bedca7ea0319bda4b2a40c86f31035edeb762bf71516b7af406e1d4c3c2cef4fd1dccab9bb091cefe92edf44a5b176eb4feb0765707a8fdec84fde8a6829519d5eda75e955657d7efe00010001, 0xbe1e99cc3cd3b8d9019499b66acf2b59e6a575e0d7d0f25b4bdd1fbab53f461496f2eee24d86b304694e2ded66e243453326b6283515c92a5c9d7000010001, 0xc4798d78e0a4503445f9dd8e45ed851100010001, 0xf1669084ba2ab82648e4bf3d02c1a598cb9178accea90ef8216cfbc35b23d8fdf46121a3fedb393eb22ceea9b7e67b79448a1eeadced301c3100010001, 0x530dd2009255eb483ac89f563620bb9ff9e64799c73b036be211a84a1bb66e6a8ff2f983682024cfa9b531a3e5ff8ae4c698d3eacf49608dc6f6870820030910021, 0x82fcb2ba82c0047, 0x22b1861a9fcd2b8010048, 0x329f68e6157fe559754815c49bcda9ce805f3be2432c4340ee54043cd7be6c19f9f9020600010001, 0x9506af0fc014a64ff770044, 0x107520319061080044, 0x84e2249b86dd807481e80024, 0xd9a9453db0045, 0x250a44ff4eb95160430686a7b0045, 0x26b828a030f0a0ba91b5f546c8c69a3ed01c1d9aedb80f4cc7bd6c3a77c9b044acf6e2920c13235a6cb7d43b3944a92fb1643c1574851072607155188774ac416889b29eb5fabe5cf401576b7a9758ec104df79e2510ffa5856089be74bcd51841a9cf6e7ded8f90790d74abd7d85fe2e02731c204a029000010001, 0x2d1f29b02eeb76b206b00010001, 0x57c7ca6992251660e2ca483d8808f15345e07b0ddb4f6b542eacad4467958fa6fc8f448f6b72cfcffe562eadeda6dc1f7ae3c6b41ba91acf409bcfd334825be93ef70aa76ce0d1b6adbef5fd23338533abe338a2498f19bd73ffd6487f7b3e6e817083ba81b21121220ac18f24a37a89602aa0bf76392eb68a6b4b704ce841db293a0dd9dc4879964aa4f58c8b9870df43feb770a3a2f71df776e681200010001, 0x8f2a672260043, 0xe7d85fc8f0041, 0x46e70e4792c0046, 0x1515b4d04080048, 0x2568007289cd0029, 0x3df6a6860043, 0x28d7284f836d2680010069, 0x529a5601cf9c8ff0081, 0x6535e9a7b0045, 0xe8db3abe38bfd911a3f5d1d4123c3298a7aacd9c85aaa7c92ee0374d920313746b2c26872aa88ebc18acdcedc130d5b6b6db5451c2c584c95dd4e2e42ec9c3e1a0c8c28f5cc07cc5f3db4086267b00010001, 0x1a4d6dca40d43169a61a676284934be1b92ecceb2472fcad860906b8d06c6d4cb00010001, 0x9106a9f9c57c956e51bd6291eca3db009d810021, 0xc6e6f6cff64657e6dcc000d2b70024, 0x3f8af6a2efdeab7612774010044, 0x2008b28c9017e6474d33ccc332e99046c94892900010001, 0xdbd730352d95090010048, 0xb7ddc558fc4867f7bf0010047, 0x2877c971f2bc093d2c300529ab92970044, 0x2fc62a6960043, 0x1782501d96e454e48040fb1bbe0044, 0x3dfd66960043, 0x560d7b681e96fbee2976e6ec00072970024, 0x32a6ec0614b46fc968ff0010067, 0x928495e90575c51d2f2c0047, 0x67a2f6db71d2d498804ddeacb70044, 0x21c0cf585d0d7b460087310021, 0x79cc86b5bb748634ed47befeea59aaa013dab3895c49f5722facd67fc6e0003fb70024, 0x68b9f5405f8c7011bd4fae0044, 0x2314c3e4d3f714c1276800010001, 0x566e5c485a2e8bc4f6fad1940f800010001, 0x1afd5ed190c8e9b8307ff6c40a86222c055cd8a4ce2cf755daf4fe2eb23f7cc04ec10021, 0x126e822fb5c3eed6196a2f8a4f572d119ee70e3848c010041, 0x1bb53deb2645916f775fa9e5c486d14295fd405b76c6e2f3003f010021, 0x35cf59f80456e9e119065259724762fe6fda0a04c8546d609069bfef3a9786b89eb8966fbd0ddfc04c2f2d789000010001, 0x1527758a17e5e005099e417cd875e9dc1bf3cd5aa5e6dbeeded0d666bfdcd265009c425ffc2874a3a9708b34cda21ebe7e0d026ee37ab212b9b956e8b7ccc8e65689800010001, 0x2633427b1cc07c03fdfb61877355bc959af0606277d00dc89de37d7fd000010001, 0x334f15f77de74e1b15372319b5fc1f7681fc0dc58a4000010001, 0x32c8ae2132ea7fa956e75f610041, 0xfbe1d3d66ef0f22a3fff00c1, 0xdac56c8e753b7a07104d52828baeced810041, 0xdb9e8c7536c2e4000ec410021, 0x477e908c300c23e90566096818697acdd7640010061, 0x5047cd78f47e93d4698ef7c711cb54c51fda4f39f65ca8fa010041, 0x6d453fd3d8500a2351df53456dc4c9a1b6b7504b144076210021, 0x3c6c8e83750e207a7562b5e40010081, 0x5a010021, 0x16ef67f2bfbb002ee611295ea3db0010cb2dedbbdcd0b200010001, 0x1128e9fc6c2bac2a1c39fd005a010021, 0x274d40f461df03326ba38c7531cdd7583aef08604f0162ba00010001, 0x1c6c54974710392e116fdc2b40e31a7f5a8c7f0d2b9fc095a31ebe8b600010001, 0x147d678c8a3207c9f6c2cc5ecde3f8e905993bb162410000010001, 0x38b710b60401c3cb8e26443aa02d82ffc05db249058079c6bf1feebdf4b7607e8fbf0661dedf173a14c5600a9ee1c0ba3ae6e09097224dfd5405f59258bd241564b6cb5fba00017d60a19c800010001, 0x161f4c0121f245b0d7d864664488a17ff868b9aa79558948b5811c61558188350043810021, 0x6b9400ca810021, 0x27f8b506e79a4bf3e71230e2228c2e3cd100010001, 0x6c4e65de8a9729c7ef1c4852a27e00b564c0010041, 0x25cfaa1f601d7356c21732204d31249d7019e3e0b4fa143d2fec71aa2c58d98653b61100010001, 0x2c07ff130805491ef25cde350d7cf91ebff4dc8a60fd4d010041]

def c13 : List ℕ := [0x640b80024, 0x134e9632af0042, 0x7408e646ff79198c4336ad22b11a46bbf0083, 0x2d803eca80024, 0x3f662d560043, 0x5f4326af4f0041, 0xc8a39dbd40043, 0x49829c565d26ad28d37f06eefa8e4128af1e7e08ba072500a1, 0x37869fc74f0041, 0x15eee0380b140bd83f0081, 0xb7a10021, 0x34d822dc1ba05fe10ca07a00bb104d6c528f627d2ea3c9a17657c87ad83842050a3e24f117d09530344bb21ddeaefb8740545c738c341400e9, 0x3807728cf3b05fe6833ecdb5b3b7ce377865495e29fa12974009c4bb0874374ef35416f8a0a953db2410106, 0x134503a460e09b92c681ca7dbf8a9475b65aaa0ffb0b60fcd9be175f8ba8e4a3b7a1106912ddaad68a9080105, 0x130e49587c0baeae8b60075bc307ace77410bde9604ac0582386519f540045, 0x370ecbdda8f820e4d1a6a5554a29ef63d04f675cbf2e758a392f53c1600800a8, 0x1b988a60d09e6c21e80b7a10021, 0x3f77d6f4dbc437cfd5c8c838b4adbf50897a0030f7b386e035f63ba416a8d20100a9, 0x63a3d1d60a96540063, 0x14901869e3abb0b2ce480f0041, 0x2940870985ec70062, 0xc1e35e7401421bcc19c4f0b392b9663ba1a0100e6, 0xc28bf015cf5a7ef8f0081, 0x11c342894f0041, 0x278118f7be223b85843840087, 0x10f5923d4f0041, 0x1625c33c249887e00b8928fb460594f4ad59a85cc8abbd68ac3f8dde59901ce40800a9, 0x5fe487f540043, 0xf8d4815bf33540063, 0x5a338cabfc8a7975eb230a352781f1edae146ce00600e9, 0x257d6469f017be52f1dd2838e658c3c8b04bf0081, 0x16beb6f74f468bfd5fb0ac52d6e820691bec9737a348100e7, 0x240d0dc3820722a70042, 0x120487e10041, 0x7a6ff607f07337fef2a71791e725f4c4af0042, 0x3e7bcf33c04c5c98cb080045, 0x8e0ee9ffc9300b5be5f654eac8219e3995dfc202c0a88e4e3f87e96cdc20cd2f6bd32100e7, 0x310ae7940b5fb36444e96af51888f40043, 0x93cd69b03bb647e765f6dcccc4b7f67d1978928e1a6e786a225cd7eeadf23153768276fe7bfa82b719f0c2a870cdd86215c1abb255e20a4b77709898984a0a58f655a731ea71246104a5811eb39232cb270084, 0x3a80f97452b96c4056398d7faaa8900b327ee9f926eaafa77074f7ffb436211da2c5040618080108, 0x31984a798cb5f5295c9f6da4f3fcbee0ad7daa04d07853951338200b2b84c798e88a0503ba177f09291d53b6e882fe31940146, 0x2fc36af8f83167e4080049, 0x3322bbc070042, 0x5fe487f540043, 0x280a80024, 0x23f58c46953a007304575bc4b05eb095e1b7a4ecc6a1c9210062, 0x45f07d0c37616e73c0d90e4f9c2920bac1dd81258175119bddb59a5193e43b53b9d97f00e1, 0x2b1080024, 0xcd75342ed60ebcece624cc258e37e30d211faaf7ba19ffacf8641f597c23238226b34a4fe49efdf75b84fe331550c6c66e712cc48703bec43e8316cc33c444df44f1df1b72acc7f0141, 0x9d772e628897a8e850a005a34b4f297d56f4871d6542d4797294a3c0085e1e440107c070089, 0x1ef4191b15d80bd0ba71138b013adda9a6c9920b970992ba9998e20400e9, 0xf7c25a00133136ff73040084, 0x18effd4b13fe870062, 0x780f53ab75a89f3642168c993514f0081, 0xc3196ab14416ce1d4451b1dfd71e129affa904e48fa61992142f815db404f61c0f941a7f36fa656e1092a757f2187b799953dcf8d07a5229e024e8576220ca7ec00cab9d9144a8e3440100a7, 0x897fa03f0500c888d3934448475c29e1a4840293c03dcc8e8abffcc3fbeca44cd7d6bfbd9e316d48585c798810164, 0x396b4acff3871203c774f00a1, 0x68078e99b23bbab411dd0e9ff5990cf45f7f82c79f53cfa111842286eec255f5acfa23943d7893f2a55b13780fc0800a7, 0xce624bfc12196799e1a10453cf6b0ddc97b265cfee9622cf50a4b8c0750ee25fcbea8dd70843cc7fe103518073ce31906801400c9, 0x4393c5cbdc0571acc6c870302e966c2dfae3e41f8400a4, 0x1476ad82f0042, 0x159f24d194ca56383a4ebd03a3b0045, 0x38d0a289ea29496d275d90aaca0c18b0beba4b33242df8575ecbf3ac56baca998282ecd67e2fc8f38fc97aa5766865ef439fa78207aa705a29ff56b1400e6, 0x4ab4da6350720cb32288cf418e764a8598d53d69ef1f904acb66c70c34920e9ed97c41febd11378cb0193b1bbe7787db95a3a0ae4d4426a1e947f54ff3fe91f00e2, 0x8cc5661fc25db7dd05992d9d0b9eab4fe2584fc2dd0ab8ec45ad9818d8986f5150cf52d5295f0496c69d0e410063, 0x68ffd678cac90a747086b72b5ca2113e59996e048d09b069f891b79936d720f70ec9e141ef4c3b2d71cef03849c0c87da34f6bff7b99bc92a1eb60c84cc170251070148, 0x29c86bb25fd4e40caec8e639595c0f9bba601c6c0e4e3157a45349443568f741c080b31618c6a961b473fcc147b907a12034592166d8429318ef87f0241, 0x4ee12b04112472e4ae77d632312d5e615e073b86e7d20becb373682079d7a028c8b6c9f3bb8912fefa4daac31e9d3b7af179b3fc75599ac1a37f3c87317f01a1, 0x16b299fe343525b4e12fc7df32a7555466fa8eb8dc0e49d49e16e50f19bddbf375b557368a072a7de81dd220d1c85d55f4afbd5b1196f3a582880b57c44abd84460fba02968526d7712f287c0cdde02cfa3c4f1c9d76897017abcd6a5408d7827a5772dcbd9357f2c3a6402a9b035f0042, 0x2952e527cfa2223d2849480045, 0x5f33bd4b26f52005def7ba7ea4c4f66c7f42aea433025c79cebb31278cb8189f22ac8d7160409678f1d14dff0103, 0x18a0b7a9f7e11ebdfaf627624bdd1cf78d3cbeb5ed6b92613486af82d2e4f07463f9282545511212101e01d41945e993430d92af00a2, 0x24797aa2f38e64ee73f7f5bce11b1f55a06327cfc689e868ec600157a471652580d9ec8891b80eae1ad5cbb78803c210021, 0x1fec60374ba609872aba6afa855840b58b8a572100e1, 0x553243e6f6d8b9377c397806f93ef4400a5, 0x1f69fb29621ad45900f00a1, 0xd18c233b603cf9ac203c4a243d3881443e8cbdfa1b3d1a42400a4, 0x11e5ebc314681713721247884791e054836ed5bfaa38e65fdb464f0081, 0x36b53bdb6b31d5d0224d587fb48b4d14b5c369d50064581c0992e9a77a4b31f784d4bcd56d5eec90eb18a1499599ed3bd8c2b3ef03da1706cf43e3d3376d59a5a58baca3e660fe8609c7191b81d0aa5de7b9366a259409e070168, 0x45b328c85f4f8532d31c9adc70062, 0x34a4ec30aa89ab35d626edfe514da601bde217ffb46d0bad0d7e4a77c6b072d6b1babcb289049d8c8cb0a180b18e764f0d1bedf78c5f051f12c3f0716f7bf3e25dd50fc1ce4917b8923bdfc9cc9ca304fe132070148, 0x30995cbd06c168752b0f40042e40043, 0x4d9593e3c01525657a9ddd8f56052eacb35e4f8fe7b210101, 0xf1416266a11cb3418276471ed5b5bdae05cfe438529ca0c8c3f00c1, 0xf3cdc226052d76244d079cb68d75ff845e4177fbec875ca1113a6eef01e47eea761e9f9bb7469513e61f5bf15c3a43416a19f217b1a0101e6, 0xe9758037143389554fef0061, 0x5cedea5a586205b4167b851fd00ac62bf6e27410596e5a9fc635aef75adda5f040c4b046726a8fb1e8b04a5ae2cc17baf97c1f070106, 0x8d4804794be14e2913896cb91dd1aa00e2c61f84383407a3a3b666679de002073696a00010001, 0x602e65d992ead8046eca4b2153b0045, 0x288ccdf65ca49ccfd731b6be1210f537140cd7e354e4f98f85072de56d8d417b07670864302498988ebfcd1fe7ce83820683d8fafbd894cb6607fd8e9d4347e7bc089ba83d36d0bfd18be7a5fcf8be9a2be5ae814d1576ce36c3fff00c1, 0x1f570b8657fa892457e4b3dfc36f6dcbf59d6468b3e68482f8525a1a6f7b6af60083, 0x139638a4be58a0fda7bc0074dbcd0029, 0xf9be073046cd28ace3fe4d67343983ca61aa4b7ce5f80700a9, 0x1d54142469293d9c02019c69253979cf0041, 0x1d67ceb22bc7bd4ba77801fbdb032f379396876cca753cd6206b3f61c231db02dfb647d6b1e388f9d59a4927a14988eb504a1c2f37fd8f9f0082, 0x9f57a9cbaf3f0061, 0x532ebba1b5a77583c890100a2, 0x622fced889a1f5111cfca8037fd80024, 0x4217d669cc72dced52084b030157bf18baf0fd6882693761ea649f4b495336fbe2fc6231ec105b611bfe230794d9dc0ced1400a8, 0x2b8e33a4882cc508b91c8429558fe69570d98865cc06c4aa31f037855540faac0087, 0xb7a10021, 0x217d030e5008a210021, 0x27acb49d14a1973e8c30f0061, 0x91046ab2aa06c28dbb6b45a7f90f8dd7b23abc78b2f3dbe96d00bcca19003c210021, 0x1995739dea8eb4fafd853582ac8cb60100c6, 0x25f5a08004842fe0028, 0x28a080024, 0x5424d7bef0041, 0x2e6b4649e85ab6c8772071af0061, 0xcb0bd30b23bda4dbb6663a228f0cfd4e74fc0b0564fcf7bd7193d149e3581f4a111eba7d0ed1abb7ed1627b66b0f4842d796fafb77853f5d3391d57a26c91a6a8226187aff6d2a0cc6942fd347460280b6fc0753462c8fbbfeaf95e87947d65627f0141, 0x1c0cc91e020f16e83cd263d800d45cc1565729eefa8398762f5f7702907b0025, 0xde04fc0ac7d25d113741d938a7b113b90ab81535672f488e7500600c6, 0xba8e573310c7c4db0045, 0xc475612256aef7821bc160be634412a9ee3b41b8de9483ca1b0025, 0x33ee80024, 0xc57f35e9e3ad609fed2684360d99e2a1accddeb5f9910752fcf5ca9435916ea4131ac14eb5fb509b735257755a88c4a701cf14bb8ce245c1ea359bfeff87b0893fd8ab13b4f97f0341, 0x292080024, 0x2726ce4f870042, 0xacdc01b525b13880024, 0xdcf350a440043, 0x61cb6584f0041, 0xfc35eed870042, 0xf92734ac2faf0061, 0xc53c0023, 0x4cf3e0023, 0x235880024, 0x331ffc5410042, 0x338780024, 0xf0ce060f0041, 0x1f39910028, 0x819ec92b831339de60045, 0x16afc0023, 0x31681cf85b7961ecb250edaf8481f9997359700100a8, 0x10c62e370f0041, 0x1c9b1162b7d83f0061, 0xa646a657bb3d83e02c936586b23ee17ce06751df6d02c0049, 0x5bca682e469a534847c5a34111dce010062, 0x2212f58539b6f009a4b38a6180d07909349bf7191ad16c6157ece5cca7bb165c262660b03d89ea6fe8c30b2f64822fb824103b3daf799b041a1ddacbcfd01c9c1fccf6f584a14aa12a055510021, 0x27edd4a4a70042, 0x6185ca03ae0043, 0x1ffc0d470f0041, 0x3f5c1ac3a70042, 0x238ee022f0042, 0xd236c9ca44f11f4010084, 0x2033d8e2998c4be93929000010001, 0x4b00782df9560bb2ef39a020c536082fc70513f2f82538a71e72e57552e1b6a75eb1c72b7124e5e806760440100a8, 0x7cb4d5a7ec568ff584df6a9aee0cfc68289400010001, 0x1cbda1dc13e8ab1fccde00d3fbe5791c5f3c62118d8da1c6339824b2a266ae6f45ba3ed9717ed3b06ab7dbff2e875a11e029d34b5c386cbda376e3d945f688010068, 0x111915fc573084f8ec460de97357db2c853dd11990f21e00010001, 0x8d33181928c36ade6b156f7789376b4898417046fc1b6be547fa8551fcfc5a9c2af373e3158bf76aa2f32135482e1043f7e0cbf027da7a80eb3da6f53e4c5f382e280e42b70702832fba8ee293e69f1bee048f65dda964b62a3473df27e0200010001, 0x2b0e086d983990ce7863709e4e593c580081d8de0024, 0x185159c46dc8257b1e25a30d5e2ebab970aaa10021, 0x676fb191b055b7d7713b9b0b0d753053cef825765d96a7f3853d0dbc5e92045956a7f8b8bb0369458b586d4c600fbc692f6c0b12deda295f16db1b23b5aa581caef05b767f0141, 0x661804cdc42b575d5b9cab622efcfd162f8f5f23302961e6c54797657dc63881396745fef9ac842965aeb00d77c5ceeb744e64cbd55feaf9e189cf96f5c3a2b61aa7499a0d43847f42d34281f421d68c090f05334d4f819e364f843c3e142d83c154b5d05922c00e9, 0x13ba8a739fae763fc550d60043, 0x9237b2b99b3b113dbc1ed80ea31e6c2f89b61a7cb756f3cae8f282bc5f0a544d3fff00c1, 0x85e714a932866c8a393ea861e8b89203174ee50ccd2f171e8b0fbbab6ee817098d86b57d70142bece448f84fdcae5e20ebf8c7f01e1, 0x8531dd2e1083ab05679cae688933064486223170919b84c52b3ccffdf2a2cef689dd4451d3da8dae044a3626756554f659a1e4fa996ea70615177de9f1807dc444010067, 0x602bc487a5c74dcf2777a8f17d0d3a221eeb488cfe1a8d075f11bff96e00a5, 0x74e3e13af9d1bb72ca7e3d010048, 0x73416ac02ae280024, 0x20891750f7563900bf72af0042, 0x5695368c9c55051376fb9f308f0063, 0x12dcc3393bbbfcda086010048, 0xec6ee61b3b2a0ebd40b641bc34c83725533734e38d872d27e680bd4080069, 0x24d768d266b69a2660043, 0x2b36f3dd0f0041, 0x1b7423c20f0041, 0xe7b7894ee0043, 0xfb538e100f0041, 0x2a1ce23af0f0041, 0x2aa55c9c0f0041, 0xdbdd2c30f0041, 0x72b05a7ac5aef0061, 0x2a469c1d54a2ebf0061, 0x7ad1ec010041, 0x32ea7faadab6c0063, 0x2d58c68a80f0041, 0x1c9811a2faf8730f28fd5fa287012643e680190041, 0x7201d5b1f11b4dfea48a595010044, 0x25e446e3a6195652c41e90abe4ed4e412b02cd00010001, 0x29d2e044ee0043, 0x6200c17f6bd97b5206cb3ce6a8f4adb05297a1b25125e48f7870f07a2f2eb65badbf86e7347a5b684ede05759ec009f3d22af5bb1459d1222285f4d1a630010049, 0x46ff4c4ee0043, 0x69e34e0f55211820e61e0044, 0x3a632a00e0043, 0x9474e0c2a168949218ef711d354d8e0e1ef6fd6a301192e099579475b4f94a411958a022eb59daf27f029dd5c4002ff74a1d2dd11aa7970bf7567709bb19537d03c4a943cfd58a35e77f502d64ddd17a0c2fe1a870a6eb694073be24a22a5357c8e579da9bb99415cf2df42102d591eca80934869311c1d3dd6f96b90ecec1a3e3bc6a82e9c2febca0049, 0x63d7db9ebaebd6085c2c0048, 0xfc78287a47810fceb16a19010047, 0x15c73c7366970092790021, 0xef700f6437f8aae7ecaf140b1f83c16002ee6b4356214ddd8d5b199fe0044, 0x4c3d85048b621b60043, 0x646f17581dba268439f5b4de2e39b851d5ef7358640619eb6d6b8224d7fc8d6f216ef63cdb6554239cf08672a4fb68dc0c831f2a874152ea32a7f5871b20ebe537e4b24652e4148a2d624fad5417da032a15e74dff1d98358c618809972e5f7106374195ddd751f5a0f8cca65bebeb292ff0082, 0x5c11490e0043, 0x25eaa4ee8d3d92197cd4ce0064, 0xd5f51827ffd40f727b2d9a2b95c7873232dd2fd75978ce2daf2d5cf3c31536018b7ca5381367b6159edcbd97907ace28de9c564dd4f2ac0067, 0x408594c347de80378a458b0eaeb5f836478efe06bf93de0064, 0x139b191bcba7079170eb916354e9ef274c707c2cd65e39c74ec33fa028fa21268f1bb2e816e60eb1b98a93dc9647180eded7557c78c32185e85019be8034a75bb28a911556310aa28087f6fe0048, 0xdc8f9c882f632473ad873e3e3d611757b55aaa0af46f698205fa3e5e8e97ade9cf29377d39d9194d41f0d77c7a95081138e810041, 0xc1429cfe6985e50c0515f90d99217f4d6660028a068d7b45815c8b17e8acc4ec1c8de0dede44cd58fc34daa6c6e16e084ac1b9cfe48d516d2b6e61c1b48025085b5aa4059975aebfded949b40c8217787ff90021, 0x43231a769c3966277ada8bc9c7357fe5883a54fa2916859f7f9151bd563c909b16678a6b4d4ad071a05ccdb2a663369440358a730617609a97068ad484010061, 0xaa3c3eb6fbbea6a451b3f92f08d10fcbe4a2c3f626c600f6da8e610044, 0xe0090b5c311253cf60043, 0x656b39905bae7b59859135b63a5718873ebc3610a33c40010066, 0x1a5837f48bac6b2de0f148071df5b59998fa10041, 0x8df33ffc32d120ff3c0fff10021, 0x1e903c010c87d6125b929885e46f432f69600a10041, 0x1c9d15eea0395ed64a9bd4ae902c46f70568e206ca140d33c36da1b3190021, 0xdaa6958a9e9a7dafe25a201e2f2a05a983db7c1c5caf00010001, 0x11e25ac8fe91c11cf205312bb786d3fe2fca43466d582e8593d562b505782847fb471e5306cbcae7cbc013b11654874dbad30b9b7f485011eb61183ddf73f7acc584afca70bf33a10041, 0x6957d7ca59a818846850a15c2f3af123d15063b992a0718c00fe159c51371e630b1c764749c2dc2428402b664ac54934a896cd263a1c8da1c2f861655affd4c9839e223785c711d85ded7f41c6e2b3a200f3100010001, 0xd17f58b0061110f1980cbd105e9d3380079eda61615ec2609998fa10041, 0xbdc4fce0279b20ba6d077d1d92a2504010081, 0xbda6eeb41b732a6382ef2706a0ff8f61aa6a4820eddcad17fe90021, 0x6eead2695d38aa847eb97aa54dd5f3be76418f0c9316b6e758b777dec90f352bf0527718c7ee86446061850021, 0x6fd114af6b07010642cd1b3d9b48ab306180e3285da036ae33166b900010001, 0x7a21ed22da26fa4e0d56b859844ea4dfc696d10434791afc6c3c4c295302124c17d36abb1c5f4e6c21e3c6b7e31e4f17cb2582af3e37371f0ae1618184ca8318e627f2444c6ecadd00010001, 0xc9aa40db610021, 0x1dd06595b158da2dd09cf0e814ac5ff340db610021, 0x3c2eccf8a5259694a5e9eff7b1379ccbc6d76bb468b9852c090cfeccfa18dd2df0403fb55c77ce7955bd47b67fc15e7234410041, 0x108b3a09a2d32645b3c243440bd6c4351fe2984ddf09a733658792aa516675d109836a9cc010041]

def g14 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x288fa9042bb68da3e66ab591f69745a8a2aa4fe44294cf5a65e4582a67bce2f389c236194a9faa3ce08fc22ecfc40505713b5d4340806a40674256adfa82b20294689c89eb18fc36b133e4e426a473873c961889e94b4a48b3cea316a40273288336daa2710d1eea4968c30411d75423be998409574a9bf97a6be5ab36b59838aed16b6ee211c00b006061116a00a40c03e4d06035b7d6b51ddae5ddfad8c82ab2d8654fb5429d3f17feb0c6733347731623b5f4202ebd5d78d3682da23b75f8887f4056f09bb71f687741324ec62b7ab51e93d65f718cbaf3f029eb42cd9aac50a3fb35ef87596850f010971687287c50698f3dbd7c6a254132aa19ddd7ec4dfe9665d018c63cfcf4580c2d4a22f1b8b406949e8a40499949ae804e9b8319fc5a1b3e26644eadeaee2144565da30da0372c6eb6814ce66a7c10f87a7b212a6bd46b68ad2b7abc63cabb06339f7ac765ee8e5144840c79813db48ac3627566d8a3c85f18549a94bfcb2877ba56382676bc8a115bcfc2e5ab100a9725cd08b7769f8e05148206c4c23f1a1a3c25ab75891f249461d295915db3e932e797405c62f9df57ac7ad8328ccb96d5999c60539d4a0e077f37e33eaf4304cb0f6d98a2847f96a074065bc89bddf4eefe13b0825480f333052629194e60c37ef53bd7b2718f87b12bdec40c99c982c9741ce282bcf69efe38bc6a35bdec8ef9c3bdd1ec040d647147697ea18cefb98602f39107895e62d1fc96ddc9ba3d91c1b4e2d2f77ee5f1d373c4ac070f2dec3901f395e108b96a27790d8e26f4f5c93d5346125a9d7f06d3725d0ba793564e535339fcc01c8faf3ed12cee75efad9af663a640e33674cabee3c107138cd72ab5ee619ad38e8609df07c479909e4ddb0ff7c2ddab16fa708fa36ffeb74f21290896fba9db47e726c626755530efb6dd9119246bedeb69505bfde1c41153474beae3892a815281cb400769fdb06e429f7291488274be3776cb5d1a05b172168d1a788b2e1a970562dae127430a40e754e480ce788ea175c53766ff1b45af008d5147627d5b940bf860aa8cd2e2e24d12b31d765812280d37487bfd503ca2981f5386e37efb6abaeca6813b54c88597d1d00f97d271c1fdc481346c10296d365ba3ce5a9bab8c2a22e5c49651c3f3e781502bc2c916853f64e566074649a63dff4e14610566b435f912ea25384673dcd87c7ce309e3abfdffc41480f0ea31d2e443fae94f94c919c5db226371ddb7a414a20662922cc7d6f018b37ecf714064b7c6f6486bd54a3e36b26bac2bd3fe4a5e9606f8b9d84f507385244f9a76f7d60a0dc912a948640774816e0319a66371a5d4e2faf9160a208e442d4a2e2eb4462a002de4f1001ae3938f21bc863924bb18a3bf1307036a9fd0c906df16b6035ef64222f93761507c9825c04c0d1b64acd13f01663b8bb38c6e96c917f58015ebff798fb94578a96b7c345e930c2a42ab7c6827e5f66bfb31a7a7201fc1954d00aa91afe61e2573f1ab17b9b7010403138e331183, 0x0, 0x0, 0x184bb7ac355b44647d5b6c264b4e7377802e8b73d5029d69254a66d86c9785d6ac29bce7d8f4a767ae1f670ee5c4094f996ba3dfe8efd6a395b4a7b9ccfdb1a132cf0775d6700413c84f1c8975db3cc03677878c96fea50fe24265d289675efda1a8a4ef68a4aaa62a256368ad105f9469877693fc2b16c1e8a4f056587afbf85df25e6410cb3892bb349aab3d1b90a5c7cf3154aab69847de9b97fd29086d98355fa69ec587bb7be8650aabf8531436d56d8e0bbfaa6b26c8bd253ff7db2b8abc324966918cbc9368bd18a0d764414c5eb457d289f33f524f8a15777b7b9a8abf8c2e01c306ec9a94cf2690c08ff9ece17a5e9a1e7598b58ea8de23d57e7e78298f7fd69e26006a4, 0x457280349421eaa127ea8d167d309892ca292e6871d2e28bd5b554a81b9052500d377487196a3386f67150c88c65bde66984783012573079be09fb7bb9165c7e834581e1f34dadd30ea836ebabdf88c8675732ea5b1ab69a8e400bad869bf1de7dde1b00bbc1f19518614713241619d9bbdd19740c3f063a6e62230e1d34247837714855072d3b08524a4b8c9dfb92804dde3befeac114c1480c7fa36910a0da1573ed72fbb6fff8d6935ebd199abd5a7159f65e2de1c27b947a4729d19ee25691e3499c5bf3d93d310582366466225b7ddbbaf62b1656ed113a62686df26cd55bdcbb5afe6cabb9e86aa4188cd67541fc56f673d77db59daecf4beaa71df81ed9b86f3b3ce427a99f59a4346c51c41bcc6e106351a1e4824726bcc8537166d29de5f31a25f750dc51395de2a4f30bbbfaaf7435936941e65420c0898f65d81a25d5779653e038d2f21b7ceaa6145da308e08cda43b16b85c3d37f4878197bdcc99f8ebc80d56e1bb7b66cec4719b2b5ad9a4ebf9e5111684c0f874c95be7b314fb8f8d172507256d2dbfdcb26ba07c9c2ef4b7ba5f767e95b3a44f332b8afbecca4d0522367c68cf1035ed512025cd813fd7e8648ff8b17a54cafa94f458ffc64052ca9a3c550f5a42befd76d38d9f89864fc62aec325a10002dab0b215117afdd5c93282e1c8a8d51b84d48e7af41a795343eff3e2c8c5ef198bebb92232611a1fb11f868a9063b91aaa5b8d889ce4160e627e8556751417895a0edfaab290e83867ef2fd8ce639a1ef4fd7c5e6ce785326e14e8db7463144c20b55171e70ee192586cb21843cb1276265f4af55fdb125e46e1f98e0333009257d101dede04d4de47691ac62058240622233537ff579d61f7603582a456fdd3da0ccaabf423a828d1cb84a0f3d50564ff8cb2743c541cbb534c6499666443e76056dd00d31dd7283105d61c70740fc93149d479fc282a6aeacddf97e9ead72adf6991554e529c8e0fd8fe61da9e0a7c6846f8d2308bd532dbf220de4d30ff9f94ace7e9cc6ca29bd8ad003bdbf5b12ce9e9ab011a0c1270c5fabca72d1d75b915034bbad6ab5250f04a4c60426e26d715799947e2303d5a881b56a90ac2af90217c6ff1d370e56332707e7bad57ebd07f41298390d14095fdf7ccfb99a9c6e5eb09b9097c68fb35b5afbfa3705376f153edc4f6630ad47cea487da6ab038d9a96658e36154d4deea587a62ec94f9c3d91798121d68ad1b9ce609b9bf318e493e77deaa6d80a8ca918a19613c3c86cef555d3b5674acabce09c4b97558e3281042fa10cf661667157d44f9d8bfd1cc13bf5b5a8fbe07fd4c1021163, 0x0, 0x2138d057abceb57720298a434d66f6035bb9100c1f164caee0c3c1029e3a1f3f8515be88e13b689d240b6906cd98ce5c1b64b784ecf70af13e755881c28c2ac85689e835cc3f974856635a6e4a7a60c211926ea2441a04fd325c0ac4efa786d7ee8658e6dc3a80505bc056ca5721f145dd24902b2969ce1f053dd6c75863a30e9d461f74319a76cf76e2b07615ea58a3ec5e7b03dd30908618a06a40d0b2752b2e415d0055412f1c53f956cdaa84b1ba11556717fd8b50ef3b532e2c2b033601d98eb92852318549d042a0addeadcf812aebe5360c3d282a7504cbf13f4f6f07cd46a3bc304e7b8c13a5b029f877a20c9b75147c1b6f5b16400ce66f6a55173d911fd0f1f945e702e737544ccb8800654d1a352453726b425d2351855ddadfe31b80fed662ba09d38e1dc2c18f67640c5b925d4789576084865570e1c1c593330daf9c27ee601b90c6b884374d000e165776ddd4124e892ff7a58f2a60dfdb84db8b890f5ce857b8e378fb49e180d3c492383947060b8669b0660ffd692f4c60140fe0ac40ede4fce8f5abd8065116d7b2243bf9a435513cab6a3224bb46ba882ae665a9d48d057bf744a3ed4901cf6d639d4f35b83459cf90a3f2ddd52544c1bf7bebbd0acec36d5a189348374bf5ed1bcb116217214d9dd8c0c49c69c137da8a5d63cca769be3e4eeb373e7c16159810ee5dc29a6b81436b731ffe3afe16466ced9e3f67dc6e2d8813bf27051dc1f57f7bc62017c0dc78b9819c4027b683b00854689cd633cbf3eaf976dba2b7f15f7876fb758ddc46dd3ec3b79c2f64b4a67cf97baf751284fb50916b186ef7a5c49334631fe46ff842ad394abdeecdc144505876da863a814309e0214b9f2fbc8b33381135620e85c8000ac1febc9ec37b08a616db1ab8c0dfc577153e0ba2d7426577e331530a5114cc7f0d12d5ba5bb35de0729ad13782274fdb365be5dbe607920fa87b27458d9a2b84443480359e9b55b43d7f40b12d7c03236987631dc2640a75d96eabaa95e941bb4e46fc46542bbbb352f1870cc9494b45d74a38c50936b8f53ba63a4ac7e87a7433a8fddb82db63dca7888a0378d5ceed6f93c580d943b8056434f8441e636c6b39c64cd8d2bb4fdd93ebea6f19faebc8814828ec3605e8289c5daa906316813e1cb98b83f4ff839c8a951f20e3bd717b5a6c24f280750b675097cc440820f119625a3f6b8c08425c2e8a2ab58157ef8ade1d2d194889031091d26a2700e07ccf70eb6c503823ba4d5dadf13053a45009db5f84e94162517bfb0802d77087fb64ce4df4c1ad921c6af9c5b4cec621a9545b8d418335bc33e7d10abb41b7a77262d72c5be6b6b9ca428f8262563f20a50c86df9366ebe777595ccb52cee7d095c533c9aec2c52b737e87669cc4e7e87628fd3cccc09fe5aa6aff914fbff73f4e192c03c0f550c93b430c8168e383d7a3b1f476f94ab5f4e15ad2bab694c2f1723aa8b481c98440c151953a2dc66985f6725a25a594fe0140e64c01f82b6059c67a8c54b439379cd77ff5194b734a84d979fe6bbc193333328a130ee915c972af41786c95ad67b0aa2425fd19ed54618d1ff4819d84cdd4feadeede03701b7f7afe708ecc2b1f4cf113b992ce8d51e3c096b155335e13485b86190811bf8ea4b010ff5ce0a7887fcaba09ba6013c22381d09795f4fb914fce9af7fa70765242e2bac7d283059415798d4338fbfb55a1760449cb609b5b35919778d819ad7d70f9be119e1d4e476c6a16be12e78b18c05788deff0ae6b39f9b74c41b56d5f5bf84bddeadf8ff37aa7954f9db7b79239b984af26af363aa3227d89144b7f3c0408db4a0b7bc40d94e7134c6ad799f2d632f399610150bf7d977ef5a0d56dc3edff503b86345678b5117b914ab241a864f1999aeb3b5d46dc7a12e83ac459d2739cf048504db012e5712301ccfd5c013c22361883f79c48d279539e80f198e20413cc23e19e5903192c57c2947fe1cbb8405b935fe72aea57e4567d08127b19b1156a6d172853171a9ef04e4dc409d4dc1ea2a569c362d76b95f7aea55f56699e9b8921814f1a8636ca1b618567afe9a9977aa57b2601a4fe04d1b958f50dd923f9551707609156a5b3ec5ca5843ba0650292b956a5070105d575a9d76b96cb3ab6270eccc9dad177bf4072daabd530b4f9f31350a15c69abc0cf2e2a7ae757f4eb4d87701d13c33b10c437049879d7897acb73eb3a5481bc1f9416801ad6355e7bb5e51170fdc2252ef4a00e7bff9575274ddcd2d746f75cdf3e0d0ba8b9c6e5b4b13358eb4703266854e5c1280304a752051d0defc49cb7d14211f36a919ca44a46e0f2d76ddb9508aa95502ebfc0cd66993898ab58e346093b2589ef0934ad8a561e6761a8e4939cd6ee89352ceb6b06476fd108e4e58c1c8ef8ae13bf8e9e30138de09cdb80f1b01052dc254a4389107d69e9d23ec1f699f2c03065080dfb0291557c2a3be52e725e55d56528ecad1501c903ec0c097d6e9c1f84070b926fd8e63a7f5dbfb3136b521372e4ef7501ad3529c5c6948e088540e075a1a38d72ed3c6323ad75c8f733cda29aa29f58af0f7a9f58c7216080c09a5fed0deaf4f923401d0023234d525db3aea9795debfa4845bd1a641fdaaf8fed9236f7f09d3996a3e0759fa521be1a98a173b6576c486a06e0525d90731769f822b1e5b81af0fff11a6d98a930fb9e203c5ecd48bf825d4cf03cafc141fb05cadcea28d6c9bb4064c90ae37f3d0a28067ab6e6ee398cbbb8af6abdcd56d1add85b31446095c791ffa29e027b5c2aa74271bf8dada97adf7f4efcb1cb13e61b8ff79714b69fe60bc2d1ebf363483f1fb5d1d2a2a1781d742c6c28e5cd249de7da3722db61f5e7671eda67945186031aa328969224bc67d128c5083f5e698f937423169ce6e0f5b61aad85be06ae9664a04895577fadc7a2bd1b04e37e359a98c8ebd67f74779dea2236acdd1352d48a5bcb797a5779a22546cdd021d4e8faaa906fddd16ee9d1d7975b53f17d30401aa1927720e1f144286b820acc74f51d2e51cfc5faab0fc9a735af7f8d88d2a33e87824c28a37f51a751a4e48a329be893534670f86403309395e9e1fbce225b72bb62f309c6e19ab5b3658716aa77979b365d7130bd9f23df9a7b93538b2879ba300f6e28c133aba66df8f6599f812e9df9e1f36b71e737e069bdc9302adeea9ac73b80eb0f3878c2b535fbeb6b852e05e83279b628fbf310f94706189fd415c65cc3bed5f94cad6a3a6ef17fa77dee96e44e97d166a7b8fd7e4751babb0cd87fa05f6763796a1cdf234d07d8903081233b4f89efcb709620492f62ecc0e364c28886df0c9127ef69e2683817c1ccd195a915ced36dd440f20f32e0c3c030d403a8bd1136ce3650abc32054b34da12e8da90972889376a12c873b691365bab86f8398d8da9c3a704a2f5c8dfa7f38fa1a448de62ebc04e821c2a3c278610e7f8342f050c25025ef51c374c4689de3539093d74995be61350c00968212a2ba58d74e24cb93d9f273ebc3d1554beaaa23fd242f984ca1101934c1bfd74492199095009e6a741c84d812ed79d8e0641ffd1be83d69428fdc5bdebce82942619861f3455c3cc5722a2bd698575fcc211f00500dfaf99eb14fabb5c75d8499ba6ee31b342e25241c07fef256f86aa06d967e9fc23cc2e503481da1602373ec87b04c087980a2e677ba28213e35ed4015636c4a7dde5faf91f7fa577b168370201e2b7a146ab7c15905a4b4a9581b38492d030d4e24f359724899b3b19392d1154c18898ba3069d71c0765dd4f9bd53599c8ef34ed0086e730de6552c166e9cbdba963e398456adaae63bf6a04f3289cf6724ae694de362c121b30a8837a0a88353ab8a49fe46e21e8add8c9eeb29027867ac15a8cd4df5a73af106d5836983291b845b1e1312d532d491a5c4cc260c62aea0af9fb2181, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x361103454fd1e36480b5e5697a97d598b765a55d75bba19a547f5042bfe888bcd243530a2fe167cc2b250e4865fed55e366d904fdb4fb3dcb5856a0b3df788d589f001f8faf766c3fdbf7acbc7c8067c02c33e44dd85e2e895f6eb45534b504cae20b7a9009968641dc5f94f78b584fe6e581f1eabfb263231729d90e1b1333dfb863cd80c3d6776190e475ac1411586d0edb3ead8fae0b0ff8f6906b2f8b33679ffae058dd5bd88cc65c9d0e50839509704a8fb571b9b9c33eba2abb7883e1506c3fd12801f91f8c9cb4e1690f9cf324fdf97c913f5754011f0e146b2fcc2f0f4bc58871fe0dc15453dfd914c91f162eaeafa5e5e4bd66beafbce32cd088bd2d8b1e44ad754698a6fcffb4996ade2652f3c53d89a25b296be54dda5bf2f99f298c0ca97e8c246c5245e54b300fb493bc92cfd0cf47be94e288ec1dc9469a5776e9ca661ec96f94abc0a70bd5953a60b9b49a0452d3f93bb5aff603c3d1c999a654d409fed39a031b448e4c3ffe81dd7dd189e5722d3421527de5a88f9129451e97a148886993abcd8038d55e2367376828bb4c786b65616e3f3ee1ca0ffca036229d1aac7c47514fca3b68da0fd02b4256ed9588ac9f9a2e057fe4b1335c2b95e4f4514c5c7ca61b978666cd74f708a090d7f8ba369ef4a7d7fae198cff203f3d290b5c21e268c232120eb8d7ce2674e4495314696f7c50cafab967d0380f86fb6ab31c11f337bc7b2e466d57853e29a6e8bb732275db79654e309fd56ad343e9ecd5e8ff7e80cc9589439493c8aff83b3f7e4ce1f6dcd62d60eabaa6b416ae109cf35a6130d65abbcf689d9444fe9173120478f21d0201b362df33fc4223deb6d42c9db84198b4d14609b3e325ac684c8e6add5d174facbe3a119dfd521be8099762dadeed866a80089f99f5f0703c98548f0816ece4df685836cedb4a5bf02ca787b3464feb47650a1198eb85ae899743121b76930496e751df043714d2f9007b6fb81a1e4a92145db57c3106519c70bc587c58735093c886b1db9b0cb1914bd985018cc4b937c06c0ee9a469c0f4c2ca9366fa5960113b6be864e3dd67baba8b64bea4a63308746eb9b5497536d7114df2dc827665a7ec9f3829a4000f21937da9dc3e82e11e72d006243b3522207cea345454563c8e0d8c5be28a797a064467dd68d45ee149e1d758cae9f06ac856c6b9b90f691ab3ea95544b866f7e4aa761e009e0ee724abfedcfcab94269be78039b05d0fb4b959c32859f3c3d04ec436bca3b67a9732caa18e518fcfe7895b2587723e6389175d624a381eb88ff90fa200679fec12be7a6ba4f2b00abde3e185aee6c37a6ec0d243bd1679e901536aabe62da78bff4313c2139cfad1b42f150490a42ba97f035682dd10874e1ed961965a364bc468c41a30d4dfe989afcb8df27caee1f8e11b81b064ab8ba2a906add329901a3a1c5e9ac7d87ab7da4e380647fd211abccdc1719230ed8305857378add19f5111f3c8c2e9838b6e4ee63a9fb7a24e65a13ae6f16c2dbc3c7b67a3b9d92763330a4d49d445f257c2ac49021c57bb3b7ed86e4e6a481553eb9005117f0e0155a791b2d32b447d123e654f20a3dbe217557ddc1351ca9a7264a0924620d6fbd35bc67ef42807f075d0a717742334a0d5c499e7d7b9eadd0f8b9afc0fd460551ddec08f1eb111348a9befc638e0af057049ecfd86bef6092aa954dfacf2fea940b3d520ec90b41f0c523edddc62e9f9c1ce95023454eed24f4c3cdffceb35ae6ac94267fbe0b6fde98de73b39f85f8b9c1bc54067bd177f7e23c343a920af6c5868baeeae502a3139d3af5dd408735a58bac9d796fbfba19260aab60f05646f6599f33b78ba25ce72d82c9ea8fab278ae20c31eb12e5b11fe62c6f90e176eb4bb09a7d086df312c6a525c53efe1582, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xae4f1c2e9b23b7de878ec69f12599a8dd43e15570cb47dbc7ebba25fe2e148412fec1aab80c1c8cffa48301b40c6f3a0d2275aa42355e045f19a2aba1dd46bad9329fbae71e9292d4707871c5d52213f15a6b38b18583c4813a02ed1bf02d46a75999504eae2100dbf34ef7ce8907f94bf0dbf517edf6b7bc0aaad114379a5e1c18b679888e5ce8f725055b8ffcbae65bf54d62889596f9324a8082bce9c04d15abb020cf416fb3772b73078fcd7351e5590a51150b0bfe04a1b34874195c84713afb1b44c4d351883e4f10c2f12edf1173cb2579914cc72bd93ccb7b84b96f9ded7c6a53ab3c171edf568b16e806a0bd4b28bdcdca937fe98be70306196533b8ae2fd398d06b016ec9a72953e9d34da8b309df69deb041375266fae9a1aac5ec7266625e8a2fe655303ff1fda56ca0cd1ea5a222fe54d09e68da7980ecc1b8d999c470106c4330bdc58add26a80b6e59d19d787f662ca997e67de165dca4c3cabb16bcffbb19807ff2836ae8d799f4f94f7bf3a17e1e5db90a5d0b550163adf03c837eaa8dd8e9277ab8c1867c6f226b2f8783fa14fb75f8110dd9e6a630d20b689f65157efdb3e2fc9ea826e2d0a7c06c759e606eecb102951b7276198113e76fb1b44b65f6233d8c6b2c05eb1b93e33c016b607161729f71fa38184792c5b1db45261f4428e749d4c559a966eb793bca49b9766b0d93c2950ee493cf1820648eeb69c77129d95dd9bcc444784394b9af61e036baf36e76aecc4408d14b29ccac408d5b489289f01922b9df14af84ebbb04d3763c51524b722752c614b65ecf7e8fb2774e091a9454cad7416aceaa6c37832e6147799130606cf72431984554600fb65895371307d988fcdb2cd5a81c33114e504b6b5b37c969244f25be9ef49ffc453c0873f8a3f53e4a3133b7ee1ef31b7dc8175ea7e5be03b2401d2b87de762a8826855e8a02ed6e9794f904b0c9a51aff146948a45c95257195eadf605d6df257ef4d65ded202f5b14c2f0e060a72e5f756b8c9bfe8275b092fcce8a89a6466614c94cc33c000c37bfe8640b3a4d2df6cc10789d8b26b2b972d0b43781d57f00098c6e45f6647a4dad028c1a92741361798568a1e93893aee2ca9efe7a2291c6d4fff042417832980968d9a9f3d511185d9f2ed0d35d30abe66fc1a896ede680f3dd250ef708295a55eedad6f6dfed9924ffb8dfaf221c6f090f322550205ed4bdd9dc800fd119cc6fee706a6ccf995617a4c65e072a706493581bbb27f3d8cff3351995311ae14f93aa41c182bc837fb78a63bbf9cb0052da797cd8d104527c93838644e70f20ba0f98e79d5b5256e422c37423e21f152e35bb468b16547304297e60c2ae73c895db16a39bb377a44f7d41730b21508ca2ec9ffb43e3b871bca8761e881b4d5de8fe096cf0337cfe9cae6a1eba7f45bdbe7872fea1421a800119023f3ed08df942941ee3f7f9469aa2a30c236237f79765de5884c65ad13d0404184345e3ed0f5d97d4080fbaf9c728f20e00d10310747e59e265740bd945092bb6b44a8998413ee115c81831f80215f5f45eee8d723f544fc3ad0680db8509da294757d76a9e1cb8cb79d1c7e0532c0ac3c436c32b87ccd43ccb507b75778dc05db2ca153ccdff4156b03037ab0367ef679721e3dc3660abee555088cae5600dd1aae4071fc9d23f6cf6ce142c663dd38c62dc337a6f4babe776afa55a54d5f16a70812b7295de3918b4178554add0429d089b6ae7154dff8a58bc01a7affa3ed3e99dc3d4b88276d78933fd6007b9ab53c9e597e1ccf9ba76aedfa81370290df0df43c034aebb1208875868c6f98101b314261f8cfda23ebe70e6bbc70cff25ae15e470dcb1834e9754f968e61419d629249d86b1060dc45c1ed53e0d30a22b1c5797adc37dc55424234b4451bc5ab55f2f56b0701e562218c92a565c8c55943791513192343e171efb2be584b9a8c98e8c83dfb4435296896f96d5b644fc98f120aac63bd716130c5d856c89d0ba774025c3a47b5a2ee3f141dc9fbe940716b3857b3e4f4b34b3698e14c8e4ba40baab1838b6983a7e2f40bf0b4c765517d7bfe07ba45a7b6f7e7dcc03f8cb1f54b9be10201dfa7a58b93f367ed92e033d536413271bd4477c2b7fcd2ee8ca9abbb2f89c55f8cbb2378c079e905a3f9641fdf0e4b55a551a4b9107c989e952bf1569ffec0bd66dbf522691f742958b0e397e2bebc65fe4677f22da597c7e71f47f14a990137a4b608946ece6a7de110ef874a184963307b96294e46349cbb4aa400f1eae59d4564e97034dfa9857de9423993717153415b559135866e25b3e1b3840a8e26eb7dcd6720790f8c04905060f84045e1ab086679ae3cb7c00b894162ef0b2f9fbb07e8f4610787e3d1025ccf5176381c5fd76680a0811c8f6607310f71652de3bb0ab17bbb0e5b2c905376778542ecb2234b99d26aa58b03ef5f077433d0e19a96068c8009c325e19ac9de0e3bc4c90189397fc9964a4c79252115bdc46da1f72a8844341113e7eece480a87fa64b5938d82c6ac93818d1e047699ddcedc5a0afc37a1d0b33ab54218fd53a71fe3b25af1eadb0b77fd6c095373b32a3c3631ca7c5cdb206cf28db036f628b1a88113f9dd496513f412cc305237e97e51b60ea816bdc60f190100936c6def7c2cb936712cdc00a0e08ab3084e835f09869e1de31513a517a9b4c231faf5404a32019bd4419175c774d9c7d666654e37807d9b668cecf679d9e558c69a1a48bf8195ca9a21e7be52c4d33dcbe6469d451231b82c4da79eec1d0e4f78fabffbea55fb6054f6e689ba9fd3cbc58b32cc4bfd4f13c0bd558d2a57b02a1fe013494a34f39e56ef79b4151dc87f0bd4bdf2ac76d164d5d1912704214c157df23e591a44f282ddef65d9d8471c018da13233bf38837b042e77402add371a80985363876cfda32110925cf4243afc8842c41b65f6c4459a0557cd16dde5727adc56a715f020a970e228e5e24ef907d72abb91b994e9ca41341c194e15895cbf130dcfa6f6c63f99642d4c494855d31a6e4b3682590af8aa08671b30411dc22248073d49884f94c12f3adb86e86062a9cfbf778434fac0b6f46d34cc47b5f0c4be5ea1dbf16e9897e17ae01147ceb146908caa351bcc8547eafb0924b1ac186fbde93691494f2511e404559b0f51caa8f0abb96d8d328e260089b7427f093e493bdbd86aa461d2a8f4ec34dd2ce4101c1fa4d7f17c158015285d64aeca0d9467d7a44ebcb1cc0876196b41f1cabe8e2afb14dddf2c041c765bb66a25cd53ceed1ca5edf6d4858fccf692633d6bde58787cd77f9adecbe9f1f0d31ec183ca3440a2e8af8313d0d7be8a29004f488579c64620e55399085fffe892d7c0c83e7915dd6f88d2b6fc15e4b476a1895a881743a51a64ab2361, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x685bc92dd67a38337b5427b333879699f61bc4e14cea6d2cc363d9848dd03041a61d55a5b5761dde8d7dc8eb6eda08959b067b716c6ccb0a470aaeef5c221cb0a67e15527fd2ff2961e55209eedf699f76e95cf92a4f0317693646827a360e416726e16865b8daa7461437140e92cd76c1c720bf886c998ce6749825280b1c6b3cb757b2801c991a04ddce4dea9e8097355ae32605efa78bb884e5cc5ce4f35e5f2a56d1225a976dfc7ba011cd3caf7a2b47679f3cfbfd68788797259ba8f36d5a723c4b67ae7ee67ed8c62c544ce02fa43b9867016c159b47e60ed2c39f9191fe38958218b561cf7b66932e52e88000625, 0x0, 0x0, 0x17fc855f200f84c3822adbfda548ee33c1675e55c25d99c60da1129c3d81707797618fe405a12d4bc1cb956e0acf429f9c5429ab5cb229049603a7e5979c9d6b7f3ad8b5ac75137831cb578e215ce910152a6f571a55e4d01197c0d29ff8fcec1bd4d8535064598160820485d109b3ee6880f33f170dd0407b8f3660470d33f49e20b9e9be264d3ba59c286ae357a964fb25a0cdcaa79f92e08832afbbf293ea59efe221ae57b0ed39afb831b01e044d8727651fadcab97e6f1e91f500a703da32b73ecc42dfc9f939673138a7cf9cedcd3bc3cc52bd76ef16366e334a553664a30ce3742b2b4c4a140a46fe27a1d6ab862d3e053c158c87cbed244cb6f50c5b5d94896dc4d4134dbaf6dbd47ecb0db5b38ef6ff25ab4f140e2db1bc81e7217007888da972e6b15d487a07c8b7ee1112bb394316bd9af61903eedc53b7f04806ab8f615c29d617f20ce632a0007e4, 0x0, 0x0, 0x0, 0x0, 0x0, 0x17718470339875bb299ddb6f1b4f57c92f81dfdb0d21580419e2c27ef205cfb9dc2c9052233001d2d0bef8efcf71fb6baf3ec42f0f0b81dcecbc01b5749e71ea1599ce7624373f482303fbe95aca30fd05fedd9c18a40d0f5fe883b37c1dfd30eb5c3910ac8a389b504f49efa2d8015282048437f361f9f105b10b6a92f289bafff16eb00200e2fdcaeac354f68cacada9663c36d169eaaef3d06fc6d7abf30b65265ef3ed5ce9f72982b73bf107f0a4a573303465b68578657c05da5d25d00744, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf01d2aefa64e0383a6408fa9f2fbb1c17561c57efc3f829fedcf217dca12379dc2254d1e75a225eacd3a4d7da6cc0ed840c376c23b28875477e39dc523ab496090dbe1da66e9f7ae03d12c1987f1baa74d1b6606d43d3ab9781d0e07a31fe09efe584f3309300299eddc3d147d5c9fb1ae2e7d66e4e73aad5f3c49ea64bcb9b6f9bf0b7d5e80e6813f1910080b1b945568f46b968ded71cf2776a12c7c4fd638b80acec990aed118867e7619b45bffc6fb8776a004273d8020cdeb1fe457cee0d5119a3826004d0d0d2f2cc4d3207891808b97b871c57a8deabe2ea19fbf6b7983fde1cd21feb12b28443ba59b612a493adfe203a496be9db0a31ddb23cb8ae877938669093ded367c2e07f8ab873695afb6455dfe843daecd1ae283f33de46ae2e740fd6c1d4626d593e28c8f8691a3e918eabbc542b9e0054a875c3bed313e2034a3f437307bc815404b8b586774f812386c4bd19237d8ebb8d355419a2deb0da153f7ee379a0a014032dd04a0b09c5cbe3ae5e5565f799651bf2efb7d7724d8b0afae4a367bf0c05c8e7db0c770833eab1f82ca25de15d7227d715376d6ec4679b26298657ff85883c1daf111e45a8f6c1e709e3701c33c50b9ec5b7de0c6746f741b0696ad16950e70c5ac01be0e911cecb1521bb245c673761a33dca3e0738c7d1f146e8c13297f9f6965dbfb51ac9768dcec6f42d1756c8558e3ea28e1b88bf511a8d6571a48ae7ee60bac741ef23cddf9f8000964, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x2b2e61070c9e338410804581500db8b34751db94a546eb261c02adfdb4eaa52f03a393db6372bed44e4b41335beeb905ccf20cbea5181e08d548b0097d66750aa9c7a77763b434f43784c1bbe544df5073d0bef642c812ba46f052dfd1def655cf08989e3395129377528f8a05d76a2e660e2b5522cc22fa646248f25f60a3acf76eb656e5bc9e203e45e5e76c73b180779b9acdb80efa6541829e61a38218563944d5f8fae6e3c1d61a4220c69de654439b3e61fc7a402250ea0f90bb90b342886ea2fcf4c4ec3550159b03e0989b9ebdc023acd11c57e05be176be82b94f18733b1e7e53b9e6c8419bf4761b4a4684981f710c06c0c6ca4a53f023c3d760ec950ec98ad4f6b519bc11b181a37ff6ff3ebaa5b641e213ccfa4826f8f72708fcd982cd0c3641f88501666d1408d987cade9b612cc468d9bec38766e8bf87884942d9049d5f68e8dd4d0830e1eb3bba71abc8b71f1a31570df5b2fa9746315d9b766e50c74bbef32b2f25c52dfb8f9e3d3bdd7845406830f8a30d03d3147ee43d37ea1591a09706c9b6b72b0bc521806899ad3dffa2e913782c5125f9f80008c4, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x76c363a7da1c07922c87bed24229e1bc8d6e0208ca104e4c38021778161c82a4e0db588cbe8524bd939950decf721fe2eb08914f61be857f8ea944825bd3a701485a6abc03efd59a44b14a7692046edd7588d8c9a08f28cec5c38cb72a24cd272830d405d26856a4835e36ba3ff1f3524f85cce0f0b7f025c9b3c739f0c2724792702dee9006bd4b0a31b6ee3958428858021e33a6632e08ed9b51f68b089a152db55caa73c01cc66c74ee20225455f815a15301a759f22b1210d21cbd8904d6ce38622a5e196986e684aff5aac0f872d2a1c9975f45609d205159de8cdbe13e402adf366921513e156b1965985d7b5d336f01071cf8ac325edc37ae226d8bdf965da2af32b7553f2d31a878b767ba5c0874b8ae8c35e6c985e037a88a1d6d459a5c5d6501437264b54d7aaf99401b49c718cd70e113f04405adbe3b58582281485c756d91c9c2f47cb0b92537bf191e8f29736ecd580f441d9f2052b98378a9a13b30acafa08c214a256137ebaac89a468510d84a39f355632d25a6e9e7c06f4e2e8dc58847612b3e8396ffc54c010f9892d8b377bb43b1baceb4e9c6de7eff8a5122c2f9c9b813147e0638395d8fd8c3fae26a1dc5abba588c10603128dfc38ab2951c4374843f96bd3c8c7566d52ca690f11a6e988d0369f3eb386b1e22a3d2b65472bbf59834871dd01fb3dbf1061f55027cca16fb2adc9fbc75c629826961b15c38fd6fd5eb9a144158ea869d9ef8f0fe1399078ab6fe9267d58900e46a1d5fa1cb27aef807f03251a1c7c13bc0b48c1f7dcf9e714f7cae7339c50ec4489fa8872036a158ed90939851d3c72fbb19056bb6d5d6f821ef36f6c03d14b367e71deb3847c752c943ba635f60cb06f82395f8bd64ec059fa37d2c79e278057fbc89c0a1a2c433171eb981deec99df43774e487bc5c218aa01c854d31d5cf408c3a7f79aa5ed9700bb326fb1c00e5b5f8b4b320dffa89ca12fc9a6935982a799a9a9ccd7c680233edea4cb675fc0d2ccdd3a5cd59405e19f244363e2deaeda6a612bcc31edafd6ef5cad36152ea35035604f306501835147ba2fe8306fcf6f5496d9907ce0e30b4aff29250aea67ac47f87a35a625799a4a50c28bd610c2, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x15b246acaec8df4100d538f2cf6763649dc6d5af5370e8486a9a9357517cf5ede527b4bf8fb7a3604797aa548695a5415ac1b81fd1222fc8f4536b3d7cd5f31e5bf8c2b49abc8227cac8f073a7cebe6fc758bfc2f9f5079363429d2143a7ea81f745b1db2f854826f3fb8330b261ca9a900d342dcd2b6130a5ceb522c08607f3dbf71f0c38da43404e13bb5d17ce54e1a3a865782e55b453f65f2a0b99afdb651d06cc7e77c3681145676df794e552030863c35956cfa50fb9fd3549e55680c4db0dc204c5, 0xc3ac72573961406789f637ade561d6da61f645cfaa3bfbc9342d4f7d8b121c2ee794b081704234c3cadc5ac378e4bd07933ee0b1d32aee5b840737aa90e8b4c0992e43f1f7217a11ecfd8a98354157065d756094ca7d01fb71778d095aebd51cd7ca43d6637e8727e6515d6fc7f584f1d0ce78e6d21e634210651182c30ebd2ceb0213b64dd60054fa0b54cd02ff03a75a7762950ea170e1423dd006c47652c5b7ab535087ff6a3a5d64ca064ea74b90f49bc5c2d8d7f6a78ce8bc57155dcb8d8aa9bf9a7225335e8bb87399b46b6f83d8b2829bdc5c3b25c1c9bb3cb68457b11e1dd2d3461f515516deba2f66905fc9a17cd0180a750c18d643c2bf824afae18556d30a3ed6884688384dcd197e3cf08aa232016e44d8fcc3090b965a007213f488927ee9d6c7ec544c23dba05af5b68b29318dd096c15633b003a25e9bc736da9c4c5aaa48b3558d6c5e461756bc5adc7610a3f8ec419ce30ccfa76c88d26cd5572e57ae0e394a9f07285ae93ad38995dbfdc382cbb8e927617c8036c19cb6b266e9c1094ca0299a5cb72384ec5ee494d6184470a6649e3f45c50099cef933f79c2a58ccbb2f919ef0c541284ba0988e8d01b2682ceacf4daec620e7df8b68c2f8aa2042ac1e42012f26c6d01876ac852b6757af898a84d1f236fe120b8d637a7524ffc12661e05bfd6b81b95d4b3bb199e62cdda70940f27e74aed5785ce2ba576f991dd43b65a7b6bf419117e776183185adfc8a77e13fa49119eafceb33ff43f2b5fe3ebcea6d8cc58fa1b0db2e4c27a75abf8014611a7c084dc299d14cb02b7e75b3726587167efcd44445e057db340bd58c4a65b25838feb6129941d655a59b011293685e300c8810df8a479a2858e68edc5ad1dbc75a4ebf6076e0e1469ca416415dd9ffe2a4e13f9befea24413fb1bd62104debba3531e8593dbba82e5ca073348624b9598674066ad1561993748c2e85b289a6564ef25d1800848b533be0da27e75cb04b40700b583f8d37284d1e2431efefd53c1b2249d52cd88251924e8f74d3b362734417e441f9292d8fbe96eb452651e4a1badefc672bb99bd13facaa1d7199314ffedda3a88958e5c4987c44a54a0709b163a8ec04a9711a93e9940eb619ab2fe4ff60d39c0bfca9825699fbc4e19c4462f634c1b804cc007aa2169645bc1c7fffb862733a337572d698ed1f453a9dec4256cfc500f7225e777e43e64b59df5badd9ab731761a13db39c79bdd6f20df84a80079262d8d7ee164bf97c1d01b47afc1811be51b89149635c48724bd514966947b3b03f8cfa772e9c60277c0e85d7a692311978e6b3e994e0f5edf4de7bcc0b63f827aca570e7c3060bca2ecf0299aae9954aa978226c3448a57d1c9c6ff281bbcc43cab0ce736ec9c72d391726f36734c56fb2c75c60d88c9529423cc0803789b438e02dd20c162ddd7942e380031fe15336ee157f6d539fa150935195cb898f2a2bc47b612a054d8811168775668277bd3d77889f99d576fc80d1ddea0f5868363a052dec97f8970357bf333da29b8c17e4e07b053d2a392fb046b2b276262ab14bad2b1cb2857c934df3790db57249e655fc6f35a0890dab1fcbf63c61a3716f2e98cdbc02cb42cc71b30466106c37fe8fdd3eee397b93dc03820d3f74bc1d08f91c677281f31fd2008383dc2179f638b196d798a20b1c8dcf3227705f90cd0a4e84ca2cf34685fbb8d183695d50991df00ae0e6edd22b3d69ab2f1eb46e2021eaa28e115b58d167ea8ba891e011a3, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1ef334f34ddf94b5bdb1ffa26340ed6bc471d4e1eb7820c9ed060e49d470c76cbd342ee3fb4bad856cacf457112d7d98025b7575ca6d29eae77ec61620abf553c7539ca83cf634f67ac0737b7c2778f1a27a141cb01dae137178d64f9e7240038bf83a986781a816c316e056ead5aa815e31c670100f64eb1cc1424d8ca33e1f0cdc498af50cf2fd7fc134d8caadad3200eeef1a928a31cb5ab90b833d2c1fc2f120a002ee977dfe70eacad0885325bce837caf1e19d6b3dc98ba0657eee7be0d2b62db511856e390551af2f0eb832486744b1d18d41f91099cd3f19069bb0044448c98507a192a7591ed81dd70e85a4998549ea87162c8fef9064a279c1118aa05ceaea521ae7c4d67608e182662225f7b8950d57cbab453764e5ce7f71b09d1be26be98f18e16334bc7cde7a91f13ca122c53a32400664, 0x1a5f0e772a92e98cf8d95aef215b184a0822e4f7f424af9621b8f82138c9e9eb12b4801845e2a44fda6bb8981f415512422f9bededa55a7aea10605a5405e388feee01663dfbf5ed7f58d30f7cd3466a2ddc78e54106192ee5ba5fe5a4929ca21eb364e1a7579f91a7a953095ffde2b4b01852b936bcea4778fd707ff5811963aebbab0a08d977f851847d7494c6ece69a6ff410820eac2e7222364d44b6850fc0da2a2de7dfc82ce71ae4f8ddde275deeec121f7f2654a9022d590f28f183128e404e40ab14f4738c6a9fcbde44ec7fe7fa3f2dce25b312e311e97d7893d4ff50f4fd19094ffb52814136e41847c8fddbc70bd4c812ff4d193f23f124973290221d1527e74380ecd8cf463d6d39332bbbb8e2c69ffdfe9b0b3e119979deb2a76fbd778b342a88cdb888903257a56ffbe89072deb88ca249ce41277b66c7c5b7fcc0f15cf04bb5f648fc43be1792e00a9d73b8a8416979bb70ae4d53cc88cc9518e7e845a872a3af0df2081ec2736bfc3023fe901aae7c9df79085af868c4372cc66bfc4fe55a3789dfac20665a248c3fb9f7381ddb62ab863d711e04031f47dbcee35341c3891d3473fc276657d9cd337324377770e5b0d325a036d80c37569504717197b76ac410df184dc9d363dda9b127f2a3e3531aab7651b18ee647a11576cceff78fe278f0c7f861e434f741547e533586d0567431ae731e32b12bdf52097777244c5a07e700f63, 0x0, 0x26959b3a0566418784a6c5ab0fe0bbbaad4e72ad3c9d592f7ffce5c842448f549b93fa6c32f5fae7c96d01c783acfe775835579e6aa4503267aaf6d6871c68e28bbe3433aa82e32a578fc2ef534414cbe029e0730bfdaa37911108dd52142c47f2343afa4ca14febf71c20d61796d2f4e2bee4a459f398a50ad89f305ada979c1a27551e50aba47dac9a6f5bbe4b0241d7fac959a93908ef8ac3be18269c400d1709543991b713ad4683aa28e1c77f0dbe0c84e12031ca01e8288009792d2caa4ebbdb4981d4c05cf33dd77034a18e874f52947479c47bea8d8b82798f5321fd8d63258d75103771201e5ce9a623cefaf8026664f467142d0033ef17345b1c04c5ab185ee9b2b26781e99c11b5e415ffce770e6144b6392f6d9bd99fa099cff3cbdcf1d477abdefa8f8e460f086908899fc98c37d1cc9ac1342cb1eb457529a29123a053dccdea32bef93c7ab0e1ad219d65d4344f8c373f329c06b0f42dba3f27d136bc4f18a87c8414eb85cf5cf5d99673fa9b46cf889a2164ddc4ef48f830d897346758f2e489d77cd30b40019b21d765c481653347b8a72d511fda7983f2be42866919a5c4eea2f8ddaab689569ecb8b45ff4cb35d94d8a21ba1d08703f05dcb8beb46af20bfb2d133d0cefa7cde4cfe2d132d224f995782a907c2e03a859f9f9da3c903c28de7c458b6358581b921c3fd56daef13bf165477daa7344b1ef16a00a04, 0x1c50c026fa0d3d76c66c753603aeeb44e8e7225b00ab31ab7bf706d02f48ed01ddc572ea0f13cff6139cd200a6602eda7fe778460ff39c282956f64c4e130018f573221dd99ae347d1c6be44e565feb0eedca70b04d3a9085ef7f6849fb410424c977d0dec12e15c73f9683f097e03d62e0456768d2e9c6f961fecf5c02e845cda6b010804f65cda1d967f92ed6d01cdd89477f43a7b5a59c7f9a1f6e6702390c80ab70883a3bfbfa4cb5fcad6ca192100d0ab21a47c99336aabbf15706794e9e8556cae9f8f764bce0bb786d95162e34cd6a5eaffc30226fb3a44ac4d2319460557697b1183bddac9cf866d61613777eaebc16f66a0fc464b6aa6f0aba30ae13d83387ca837528b2941b819a189469a5e9ae27086423d3389ca578470385d4f50db3ba8e8d9adc57e388d42f4f4e6d134beda35844fdc8f853b3c9e0b7e89e87b4e680ca116b6f4c07a4ec1eba97ff43852eab83e43d993215acc72d9c4aab796057867a38ef705a338527d5a6dddb33abb840ba40ad0efb6fac45770b6e6f5d2aee2285990915f964b1eabd1f357b2db86d55bddad6263db7d10b86c63ee33801472fbc12c1facbd7bb85673f9ecf26bc7c5e364a731e23a2285f2f48e45f86055239a837e703ab01bcd26f556513dc544b70b149cc0f014657a61c23b0dce03cff8774ccbd10bf066b8315329dca9934175e59874e7456d57e27773babc4fb605b47ec9b195e24d4cfbff0c8bc36bc5a2d2b9405b4dff10ba2c64a4a573263dad4e0bf75731828a9ef8040d73d2cd2dd804ad7f209426b1ddff409316a5dc405d7a168d1ba02575e97fd63c75a14395c569d5ec8f60f1c4e103387bd3827e482e46753db89303e2522130f83ce00f69277136cc8e8777b1fbd61f42d34d222e9bfb84b60080464cbb69d96e4a811f17104025b8cfe9cd9c1d78c4cff4205b2135b6d0fa026e65fb5f9d4cfaff310fff76178f708c73ae4ca21252bd2968959f3c66358f0da90379212541c1b831067f0eb2b2676386f04df6af4f4cc68428c6b766269afea7e0ab371b4d58eb33d07165b6896bf41418c2ef384904aa24d0e8c81a538f5fbe90ed2537433c582e875338e7d88d5fee73f346d782c51ccc54db767cd9f327ff9a0a187ac3e8a67f75b44e018c3c778d0c69c2f2568ef82703d68fadbc3c9b3d3efd663f8ab6c6b40b11e6731de39f45488cb2d1c93203af778badcd5ccd767128c5eeb4166d72165bc51d4902034b060523a8c47e10cc80f127313856c1fd143fe8ffe3fac6f2d213612dfad86414b0df4c04de125f5916c716c360bc887b0b98c881b51d28a6a3f0bb35060f0ebb8c365c640d0ebee8b594a0716b1d59347d7dc0e594b4930c6732c26494a4f61c08c0b1a7d498e73aaa8cc3753f99b1458a223a82ae00f513495c9b6d96c788de4c0e325991bc87c6dd6d9ad96a04117512e3dc523f8a02eaebba2810cd627e296762ebf5d392e0e36ae0533c9e23e57b0b821ca4148277a6e723874d3d3852ee46e52056fafa3da012a4bc0dcb295dbee5d436d78c80d21da711494e5047526a09002c224af2be9dbb116ddd7125ec43e2f0d8c7ec67c48b462032741853c99d7b7c6abff5dd0c890876c372043cc7b43a39b29b78a6a7caae507c156e92d1c170fcbd448c1e4643e97d71efec0bda3cc7f179ecbd65315e6929a7559b1ab75e659167fb75fac0feae3acfe9bf44f770d54970fea635578c3dc6a3c90e3530d4be8df68a626fe5c656f46e7ee533fa5b4cb07db7c1481da3711d8434fe4db1191c0e09767c0517713899b0936f77eba3ef78cff76b4ae4063e5de22fc2c9eb6e1c9ae2feb2bbacfc377b570368576517ae0f17619cfb7309fc0de008aef2de986ba2f2629d94e9b628142e1c407efea476d36a2daf6657ad13174c913165b2fa983139066a1a29fc416e348d442f019594bd445414d039849981bc6446c1421b70594c0108e26ca3100833ed0e693c1715fb8b6b2adf89f9c25cebbacc701c47cc5da733d577c3814a2, 0x17381a9f40f8166496b6f0b1f93b2e44f0b845924702faceb698a30b973238cdb7c1a59d12b26c9d9d8971f3786196d79737036159a7825d125d53fa14327710ca3e714268a688b657add105ddc0e889d2545491cee8eeb1cf7d15485eb68d472f542db92a9b5a87188db43430c304eb1ab709a2077fbfb86049c5afe32caafafce6491a7653de21b2368e9b20359aff9f064ffb4a60a0d29d891457dca7014f580409df585adbbfedfc1eb47faaf69ed6e9d2fa048a1283e1b691f0cf50ce025210b9760cc0efcd810faa3c735cf12d0cc7e6851080208f5258e16d1a3c9fcd74c61179a20dbf1855db5e4d6599b7a13b76e3fbddb3d11f9e92fd348f8c0554713d103621f346b9df5fb349168199fcabcb864349c5b979a49b3407bb96ea74f28a84a27ca600b1d95f9484d872ab55d7ea9a58c2db63bbd0949c923b213eed50d6fe14674ec39db07d0feac607b2777aa18e98184871744cbc2fc47a9a0969554524ad1a21021c521e9625f2fef622c24db4f238540f5b95b0a0bdd9e77ea41412031e24ffe8efb298d39304e6e3110f96c60e6fba59a4c348f1dbf284445c96c926299ada5b636b588535241f4db287cfb31bf630a17ded18b8507d2deef12a08056bfd4f5adbec2bfefd62a774f942b2d6c381c89a56cdd4b12da8323c182fbece22653a9c250d622895d9b6b7b5f7983d6d2e3ae8a625459e79d0bed4cf076f93ecd79deec29e8d9c3791b456bffdd86d02d009392347cac429ef0c4fe14c87d94839a52c02f51b536c1f271ead16fdbee09417deab66e2a9f6da13494d63f57dfb371f96c3bb9e2f1e4043f6cb78ec8b6742d48e3f3b192990b61657617805a8d0566bca81e1f28cd33bf3b5b9b8a146dd96f87ff73ae3571daefe85936dd42a50b38a6d7ed23dd888ff80ff08a82f06bc5c88e11e7fa14e4d54512595d3b8d995b9f50caec3aa6de1aa6c0386fd0428d7a6a65ca30056d85c6280a5b62c55d377b6c592dd5819b1c4e5f92d08ad7d720884deee4d7d7517a0f54aead7386481c8fdf98b4cad2e8794b04b0ff2d5f9b3daa292779a568c112fcf455a3836e2b47c0272a5bbd2a93e018ab1dbd775812e59f3690928fdd7dbe70e1f362921df313a7ed9ce573f3fa88ac6a00324247ca1b80a3fbf8a90da5528df4438af1e0e86ffd642dab2f6b964adf27bebfe3bcb7c31264b293303298dc474739f49d5e149dd456ab43ecbc516926dd635470243c2cce01a499c2b7c6cf1030e5ae9bde92cb90475103e5c65c448184a19bbdf2bbecb395642bf3cd858f9cef80104d751ea89ea02aac91b2aeae9e1ca971d066115d38b871cd51c49d882febb69d944ce2de6080ff2d38daff926a0c7c526757bb00c9c6231f7c5d2c15fb2ed9263f943efbc4c22de78e861ab72889816017336c17e15ad60f3c26a3d1bc032d79d74f59d680232f319566f51474e0bbfcc2d6a4f45a9fd97dc4ad460bf2eaa940dc6840e51a85f033e4528b1ac6ea590ab4f45cc8a7ec9314dfb49a0adb48be04076cc94fe2e1da09b7f970a5539e1cd110f0fd7ac75a16e79272dd5d3e365b1c41854c6f6ab1527fc336a36bba65f63adb3a650ea0024d61039aa3393877cef7a04ed52fcdeadeeee735c6cce44da67c3b969aa680cbf76e15a9e0e028afab83c7d16545e69f5574274a41cce6e61d2a61ae6c23543c8a3863de5862b9fe8547491ba97b20ecac2bdfe5471afd6176be5f268f35a9ba190725a6438dd7d52bc705426481442, 0x0, 0x0, 0x190240c64e6df4ffca5a94532179a2cbb08b98d08e279426e44e0f945014d2163553441136b3c6c340dd1d880c6415d600cb81eb7bd5bf21da5fc45455dd5663e3d673303c8a532436693d3216bbed8ccd9fcf3355c3ac4df5ab16ddd3cc05e713d092e747483686e895b286ddbfa107321ef43385278a224591eef21c0e2335969d1ce7af8689f01bf9f5ef6ccadc13133f9e7ba862b75e700d3078d6aef6f8fac7c091421dcd6910aa0760c8ec2a39892e42ffd2c0ff50097504d409f02eff8a00fe98242e9c9084b9abd58ce3f17f9529f843888f6846eeee7737430e6315af165790d9feec5869b09b2b1e484da17091df7a7a2277605a9da76fd7b8c4f97ed4197a7c7bb6eb940c8eeaa2c1d1fa4a7ca9098760edb77cb7a50c9ab78376ddc3ca7964d38f1f8f76dcd81a85041a37f83c028231612e4bd3a3f85bffaacb755bf5c5ad6c0857c8fd5c45fe24423fdfc9e33501e2efa56c71baaec93d32300944, 0x1670057c0c0d14bd70778fdf3ecfa6905fb137b9487a997284ba5c96d493d9db5ae5a2e659b1bfd09857ae53a76e6d21d4bc453c40b13a360ceff1d7a58440b5d8a9e1a9cb42d34d57341e97b3176730c0f5f2f6c342a01928a296fd9814bdc1dc7b6d793a913db6823fcadbde61d24bc805f0b75ee43642aee7a593109a2a4311ebe8fa8d4f194b9820eb72bb0bcc4ef6b7f659c0bb1639c601c545beafb8f6431e120190df8e28bcbc3288905872be5ad0819e3e55ba7dd82f3b1d018244e6d35a183853d7a8c772297db6635497a21e07de87a554e5f6a18a619445e0bea6b97fb9df9352cecc5ce2145712e6dafa8d3a2e722d9e8b32c7dcdae4b01d0eb6f48f0b40ea8a49c1695bd16b3e0cdaeea122b427e94d6c0b17ce7d24aea65351d5861dd2cb1bad839997c5cb96ee5073d7f84e5c1855035e6f63404df709354b7432fbecfff2037ddfe0b5350aca77f9671ba45a93b142aa312b52dc1d3a0946384658e4d1f9fa8fc13deb8b1a5d2acc6d3553411a239e7b518c108c83326544708c80ec1c22877b3de67164def2e643134cc17ab5f85fcdfceed6ba2b83de55ab0f89066872c4f1c8edc5ade6cb73bc65d4b237bcb3d69d54b75d69f9dc1756d3aae55b66bb6e4b701cfa362ee2db39d24679a59f626d9a4543669acfea51e6ee7c920bda8f2f65bea2c49002100fa7d0d683bc0142a3ebd3cc9e9607dae8752f149cfab86c321726770df4db77168b47ba22a11c3527a5e336d9e1ef9355ab3fbd961cc57ea639f4aa12268cce8ff81bc05117a2a5768589a535d915a670748154a5a4f685c0b410612c7ec0e6cc04fd15277ff7e31a1b3a3aec6a9a961ada9fd51f5d350639598ead75cdb46e8585a41553635f55eb20b78d676cd19c896c3049e2786024796dda51f923068a4387f96eb46dbfc34806ac524b115211758ad65503f0e68f0a397edc999bc829cf25680d23, 0x1bca2cc64815f3cc70a5fa3b9440bf8bac8fc84cfd8d061b36727ee404319e5cb7c8b67a410c3069a042340b8b7388e5afad174451a491d3349190bb580ba3b5764c55eadf6e7807f63e9217fa5f36112ea3490b8f28a4816e650e1a351a5b570918287f1c49fd60332e8fbc0541568764da6c1892e6449588ceddce172fdfc37b134bfbc943ca855af0dfb5ff374ce760cf652f27e7ba79b968b86eb38c0e017900f1d906ed1873baf9f4a1341bad108664368d15bc2c6f03778b674786599288641d146e6a774e8993fdd8bb853e20b26b506d8d8cf627f8857329c0e997c891abdbbef0ec3dd44571d78b54ba0bd8910130a9402f9f69376f22f46adff59a344d8730e648d32a71ee4056a3255256c347da7e96cef4d7885d7889142e2d7231ab9eef4afc429533df0f14e010aab6193381f8471d33703872748f603fbc4661a2dd3829b0d0574f40605e7d152e7f500465ae3d5825699dd5790a7bacfc57e1d775722facde4231769d226fb29e983e23b7b31e83f706feb5b8c8143572c2a17fa1934c75bc39f057b9454e40ffbd90fa730eee47869da3ea367a8163b57292485171e5bd6518c26d0cdd847a27e7c34137d88e7da2c5be3d802cece2da62b62ac41e741fc311cb3518f9d369987270c7b91415e0709db9079cb72904de8c54eb8fdd11b890e717c907a06bec726b0ba184668cefe348ee3644c188ec3c91e373ffa7b95d740c9898915724fea4d8092f8695bd4fbcdef9127917357fd2563676eaa0653fddc7721969a64fc32e38ce09a5d25b7c2b60c2db655b6743935ce495256a5a45b2a61aee660281dc0be6ef284c1214bb90ab558f125aded1371c52969ca384256985f7b3e8dbd2731c71cde2706d8f139bfe0e9facfed3afce4ef6e05eb52702fea1314f05709b1ba12e1325c94e4ebcac4aa6c9645930761a056f029bbf7ecd5bb16af378d5e471e403e5c7ef51229cf7d0d840a010c036caebf17f485e5b930b5cbaf72854404b724d9ed7fab394d6595c9c5d1a338a87dde561ebd80f77bd2195f0145c02602c58ef86ab8cf1baafd9b67b136c7a96b0669500bc02a7659652467260165fb4892bab466c9363c7e2dc249f8bc124d26c0ef1b206c929d4e14bd2ffe8d8a4e8f98535d8c24f60389d21444c0d27a0fe5d790d9511d675862c8a1af0b990108a13d4ceb9ad3404fd04b2e69d45bc4d16ec1c4c9ecdc8787dff8d43eb5061fe777c7b58e3cec9db9a523b8f9bf1c554060d875d9f1cfcc58341c83cb4a4677eb8b81214a9e0a7b2f37be47f604432ab6c7b9dfe1bb4453834b36e959417c928afc4ba3d0345c32239f4adeda37818d327ac93ca5612f87f76b4c21e144d9a02c3324b9f407d52ae233d67a954a391d7753de95fb68ca5e98c86ecca54d9a3f5fae8e753438910fa8258037a72cef05d8396254eff170504cdb2b54efba5c077c6a4f9f32e3874b014044dfaa576276857ca3405e245d335398c719be776f1d511e03d7c4b4b9d68ea325cb35690ed9171197bdf3e5c789ab91a25f5e886cc7e5250a6804a74a00ec4407a8021ca5da177fe485b67922391f71a30f9b103d7192ccf9767cb20c1f83fb324ff417e6f1d08177930944f54763924634fb4d79b67164faa4f0d7c207cae6e1bb79771092b7d23f28f0d46ce7b3f8b143215c2e56d61684ea4156274ca36b9bf3c099abbe576e591385092db2ad8c09a2b91e034fd6bb2a1f69fbbc49074598c2e427a1089dac2b21b5ea0552fbad8e9e5b690565669228675984d4b607aa47a171ca7de63030bb6ced920da118761eb9b74eba3acc7ceb4862f86ae3ed89d6ca39fdb59940d89875d6d893bdc79b579f2f759b823eb2fae5b94301ccdc14eb8985a072406d01c601c7b5da93e847cfe4f3d18bf9b0dd16096d3c7a514f0dd1c3855088a3f903ed3395b85a640df9f128bf79c129edeb2aac0f58545108f4caab361cddcdbc80e8d4af83a5392fe3746eae87cb819bbb81ee638648b001eff8a415d38f9e7c0649bab336d7c1230eb0b58647faf5a6028a45a38350f77d78d5c8a51537adaa6ab3c525885d9ec57aeef0b9208e5486321f2a2e09b4bd44daf88690ac1b19311c05b72e067d017f54c0453401156b034b7788c9f9e8da97699cbfb633d22adc55aa93154b220e19cb3d29926d1b9c66d9ed0317452147bc86c249d554b58ab71e6d6dd9ccb98f6742a413e53cf34a0aa744b33a6bb494b7114d81ddda5504fad19059b96036865d4f1891180747d66af79f13a4800023bfc1ed75174f6e2976d00a9fbae2bb8b2e44aa09c9352fdc9c9119a96cd2a239d597a2967db3144ec3459d53c0c9e1622af6c3a2c20cefe7247a66199e3748425c8bcf171f564d310f439e0950028dd1e2587bb8710a1ff47baabb1d38493d132b96d4294cabd30aff3e9d8619485f49305ce6f7fbbd3c531526c8ed3e1f90fa889ccf09730d12167f496f014e80c05716345cc8fd9cc07d56bad7b61c0c5d316ba7dfab0d795d0ea3735114c2bfe616c10ada13c2d6029f8358a87f2afd5c39feebe2c68b87bcf183bbe68be1f43e52942da602e5e5b54b24db500a522c95e59518aee47a641d37b7c240809d671e2c1b884fd67162e21f8371f3eebf7193a9ecd568475b7846e0d2f6da1c653b680217247873f824e138b10876c4a035ecda1bbd3c5f56b3af1119c17df103ac8af8847cd2fb322b8335d5b2dc21f0b83291ca6ea047470f5ce996471afeb57e435e7a6260e0f4ca98027cc58ac2db1fe0e3c06fd014c4c30c5b6daad6f573f26ca613a55583e3e43fcf2dfe49fe39bdd6fe86f0cfa423e7165ee42f9106f51154b6218f287fafa60c5c063b499034450240dfc834e09369caeed2aa79868ac1d47ebd71573fd1f1535f2d339475b333555d2c3612963e2085e9ecd33f830189b50c5d6db7a5eb3aec0b2237d22f96d5af2938999554e49505d1e4ec99b248ff88e14cd70c85a120533b382d55943f33512819a68ed640ccd673f620a2aaf0425a93ed78ef5cfc2814be042e0bf2d20dbeb3e6ecb6568485374c4a59ffc87363d58fd33a404ad7585bf8a86ebcc42f5df0ab67a5d80e2687571b4340fd2f0fafe64fa7d67d64663663d0aaa7d42999e443bfbc407884d40fca837d45b302eface23b74e4aeb05cdc063e7b9a34325786510f0865938e57266105115806fb76dba1ae17d23f768aff090a2b6325105b3d40bf7a3660e8e8339df81d33ad9cc91dbe8f19c80cc7223e38ec51a222aaa27497c388559593179d67bceebbfe1060f45efdebbed1e2e2549e0ae066c31c20e12f7ef2e703ee6d7e079e611f33d3378a2108fd0073918fd0a4eb54422a2db3705242170d52137c6ae719de18aacf40b5d30706e0ceb107201c76612ecea6e3548d09d906aa784827eb57e81234dd7fbede0b87f2d063dc7a7d282954c91aba6c755b458fdcb6a1f471a7cc3c032fceb9ffabbf095fea8f3c949e62793a554e7363a2afca4636b813704b4ec27a9786f53547d942810f969ed08bcc22ae8500684dced8304a1f1c3b031652ce1381dffc5ba1367b64a28e21dd6a0235f014b9df2e1135cd4cd672cb7fd54325db4fea98f243bfed16ebc661afe05e410a35230afda9adfcd33875d51310bd68a8629de07a36f85a8e49d356c5c7aea15ddd04900d66aecdfe87d818ca52ee87df42df24987e02891c8ea2ee5744ce7c12bbb09c301a89d0d33e50f359212c088cc5b9858629557a39af9cd6b9433a334dd12dfc37a18b18d132ee9dd441ee9d4e778a9b4653ad41c21ca0f7fc50ceb450906ef54d3d33fe678448e508f2f1d160f9e0632227f4bf97c3b0d6d03fe55509409d0e7a061f5357340ddeae9ac36809d8f8956aeea0f67d5d201b8a04da08d0bc452b13ccb522068900e1171ae4773f16a3084fe94a3fcf02b160e5da4512bdeab44072d3e2775a21e1, 0x1ecd9b15ecc5cb043e6e20214de8fe677e58ca800f8e33241ad6b332e25a354b3e789ea510b15b0b1de50d86357c3dbb426ad966f4cc8e582f9665a8d25cef1bc556f86d737c00f976b2c17ec540e731b18057293255b242c7cf116cd21de36c090f93a07daae754bad99052d1dbad85c5c99cabbb4bccf5f98aed4527494124c4fd14e911bec718ab68731dd0ce7ae6fd5c46456095605297e5d2f60896517fed190da81891d0383b2b12f77a5d2bdb196465e3f86e84c28b70b46d976bc9ab1213b87629b8ec9f103dfe12451ec94fe49176744012dcd93629fb734ef92ee6b01f154d50130efd433a005fa2d58beca1e8a9f3c09cb189f3b581ea8dd522852e2c50238d88cd856158f5cee6522a0625052a98d3b9eb562d0637fc644288b8e8dfeb18e61ef298dfb142a38327dcd45b250bb9dbc4c11a9c24bd893198d16bd405e7d96b89300f46aafb7f6af7925d5cf898e6204f63b94e5c4153831bdc531e390067f7b72cf3159464429b2c893dbd5de4b21112ffc002b526c3560995c3444fcc3b4796f139c9123dc55a5e30f36eae91d55849609d8e272cbba4955bd64807c8a59bea113a4383e77c806c1b2d4acffd7dbbdea9c772151c520a3521c5540311a2ed4baad8883e2e764657a69199dd60402aaf4edd989c5657aea79ccc3f6e2db9309f9bb1c78b05574e1356b6bf455e05055c4431fee1b643d868d9d2e5229a661866164537eff42eaaec24e4b7af9fcea37d28427c34a11f7ac8f6afc4c14a017c19e0fad1dd44efb30dd1676329bf7d406d2081de8a995a517f6db121873285ac522c2e44c24093855fe95ebe7798647e2bb20adbc97e76a753f1e35f83ce0a520018215771313ae222187bb43f507ed439537a8c2af1ef20c693483d0a070fe76594fd9178eb77da8518da27b669a681af0e82421ddd1d19db4a62d298eb4f644a056754a3028da96272c41a64cb52b7b5035c3a0c29ea3ae6db0d85d100d6dcf399268d46b68dfad20be2e22e5ea0a8a8c4bb7b465cc3e295c675edc036770244880c0b3f00b6c0c1a96f82a9b0521ad69ba2132abd81773d96ba2546254625a711c84f4fcd0b1ec5cd8032a7eb8f5e97e6202f7597cbaf6b1a3630de735f4a8a8ef4a063457fe88806dd756e8ba7b944ec8103ccad4722e7d91871fd0f818b61316a41771d139c6f359ea3185902c211da52f19199800dc6d52b12056cf09f400dd13bc5c01e6b9dbf4f8d474df16145dfd6da4ea2802f969066d1d6e3c72729c82d86a9777e360b8d3353fed29d039ac2f65a313de12fe00e83, 0x9204a98f39fb1628c4079d009e9633d6f362b3469e6ee0f3740978359bbc764c13e0664b7336fdafe6702b466613faf4ec02a4cb5737335ee6ed777a8252cdd2970103d509980058d46c9efc81939822dd0de2a8a1e54fc6f43c48ec840624b45f4dbfbb62fb0e6d880eab54dfb908dd196bafd4cc12acfe7288e9a604b1db99251901cfe1e82573549263cf4ecdbc51e1cba3b222812588676be65367ed16f722554f04c6e552d5f272ededa9cc94c12642b1d39c75a431fa6b2c83200f852744451dbcfb8ac5e4984f85314efddc38209b494f7aad0366d0984361029e05686e32f0b80daa6c3258ea6b2c142c8ad2ed1fcd45494e9a2f1397f96e590bab6cdd76e4aab07ab8f869ff5df9b1213e6ea66b5a1feb55639b6cfa908fca2ff16526601616232aa15edbf1c2a6e8609b7fc105adf16c0f4a1dbd26cc5e85a9f1350bac076408bd5573ba725d13760e2821831b0b5798c7c712e1e00d1ec5dea68a34b3d3945e3671d8077dd772223e4ebc457370d88976fe10ddcf5a707b7991c1aa490cefe116e1caadb05909567fef2352a988fedec9f38a397302183fa85f4c19bd0ea5f0c0003da2b9493dc9374f6e627a2d08da1b8e1076c3cbbbb4dd5b5ef1bff6de24c4ab01ab62a966a6fe545d1883e85db69e3adb51899570f2f555c8bb1224e620f53e9aa80a5f86df2dcf41f48b2226cf854a89e49a6569e592791d14c547a3a3201a97152a39818b4bfd492dfa04c9b8def1d0436b492c81d4b88f45a5afb7e6da065f477fb38f5f8e0b75254a2fb2501e35c8525330848e9cd10b26102a5c8c13ef100748e5c6c606e16ac7153f8e357563d5d729eb4190c09ebca5b8b7790ce2470a42f8d02f21577ed008611f27fdce6b30cf6f1422a3be2acc7753d39cd3bdc156bb7454e3cef7f80871e0d1c581541fbf4b7646bc55a9f232578c64b6e18238634afe45eab2c837382096ad36702b511a4792c8b767c0b2542d66bca8c86b222b635c394d3b636f65fff1c3ba4b359fe6c9d0a440a8d3cf70c6eee004e6fc3bf468a8e45a3ecefe904f1f75797a920642a233e225defe38f54d86aa0cded934f68f759597af89fd3b1c1a8d4ec8b0174fab610bded8169161aad19ce9038934f155514fe175256266c82d63a16b51ce36143f11382522cbfa34b88e78dccbda663dceb6f79c92061ecabf4631982bbca646e5b0fa89841c9a5da91c8409c044537a37afa3621557e3a31e3c754d72544c5dcdec644ea85959cdb4c3dfe55729c22cbdca07742b1d22f040e3cc6d06585536722255f9ad74fd0deb494e08fe243972619e8a0cdcf4ce9988a98f5881f02714bdcac6e89b47387118ceee2837323a70c3a17dfe9bd08b5c7406cf079093ee9a6854e5060a5cad3c85ae9ccc0700e43, 0x11b68cd6739e9be3fcfe1138b9de7bad996bf0906f876ae15486f562e2ddb913f8d48364e4f9a533dbd4bae550862373e9b5cb6e4f036751b49763c879239e5ea051f5bdb1e8dc969ab54c419ebd46634f4cb0a3e4bf656acab388b6f1014cdd326ddc917c5a64383c9abe3b3f6e90b4f68c96335c9c8541c47f803a014c28619e97bdb3ad929fa0a9587dcddb4adc2660a6c4b0d42e589cee38ba485f17ca03904a0576981b16293d313cbcec7eba45bcea6abccd0d7343352fa614d19dd05cbeb59a3c1feed94cc45571ba1d967d876c1df5e69a860df3e6b3214c2287c4ec9218966edc5667b676e8d8fbf39e14b3d88a17f993c9607e19a0f708d7ec66f061b3dfc488db6c6960693f0b7b56e85f9c2415b7368e77453cd33aed35aa77bac6bafc473e57f4fd283a1d80d008c099e7b599d215d895ddea3ef8972d86184c1e98d894b562883aa401cc2ea61126f0c3d1114b0a2cbf01d36313d7a4440eb944ead6103893c4f88f4baa5cb28f54c109a890d84c26842c05dac95e2c8c90f2d9be39ddc6999a2b17d055d9d0994ac2c9bd5e502e6d8a9572cb6d6e8505f6d7ba7b229ca50758372207dbea0ed37a74a666b37e4e788e06d064cddb7603f0bcb2ce71e71df66fa78ed5097a2464bdd81ab14c394434814bd48ee3c5777867b974499413d78c1c855a694ebbc37f566ecb53b29d163f370ac6ccc2f2584547be5d7021b0ea1ecd23c63cc31e578ff700e5a928384f2cc017c30a6cb82046a227ed501e6bee1a01d9b14b0c19b0a365a51364b1c84f13f0bae03ec3beb2bae70befaf4198063eeae865229405270ff09b52ef9dd6dd1bbd2fd3e87d9896a7c625aff7fa27ae613de3281045d347017269f74a27fac66cb73dc220cc1f3111c9796f9e369067edaa2f101a35c6ac49f5c0f4619d34e6134b87f849cce93cad95ee15929316722ed409d70cfbf1ed92ad1e2eb0693da39544092de7a631a0bb2378fb293ced6b5c64000dc3, 0x2518ed7d033382c92280f228dfc5af3c7be3333ce012854612cf2d520a5ef082ca26c28c9e50bca5f025e0d623b1b7768b0d1f97a17e5cefd41ab6754e98a8f16320447141eaf84cff76f6c6d1307416cedbfb58f04e13b1d2f17e15496278f6a40be9ebee07158bfdc71ab261636003bff33767e9d2de237154b0e915e5a4dedc0ad37f5e64d063d815d7ab68055eddd56bc28f482c1b0b8e1a333826be1bb672d2952e9aa82d9c4010df25420db15e1585174fb6a78803ff5f1bfb8982f4f021918514b8dcd1e0fd93d1d585375ffbda4ee8b1931ad8b042c1faf93cdcf134b22aec862a6390070aa7239843e952201e1fad17c7d316b90dad4753d9d8d68267623ceb0b7762c626c2668c27d7b7bb5157d8ee47842e70554bef0f81cf13c6393e3bbd4be60d9f8cae9bd16535f0198515cb7d30019c9940964a01ff660ca9011a4125e9431eb8d8aff213c885dbe0874ac065e48b6efc7790d032647376f996deed5741e20c984f6a641f70f4b7a2319e2d031423c44867f8fc67282a64b8963cb62e5932880f5947d949b4465a6dfee956eba075c6b17f37ee6d6503f41ea9e9d0d4d0b656baa11c03fc950a34b0b51f42cf4ba8cb951753553f68e1eef995d88132079686d9c1410770d702b2c0d82a75289d59b65ea046b8fbc8df1cc367bba21bafe6b543ec4441fea2a21bfc15d1969906e6f1af83fc4381bf52748f57d7253f5d9cede70919210e47a9417c66eafff653d2b159d326b96eb4330e0c2c6ec9de9a40024fec1af91f62031d962d3cefef98f03fa97bae9277f6b32ae6bf25f2b94b23114ff3795c4e793a6cfd97aecb891a47fb30a5e26c8d8f24cacdc7ed7c586d65e4f06d24cb76a0fc300df73ce7daa04cb77bc7bedf096ffa6b8f4f8a0cd3deb99e42c993b982bd40c8668cb3ca0f54009eca899c51492137d4d386c6482513feedea307cef5f659ee49b63b959ffb0c397e1ac722985545208b7fe4031b12105434049baa0fa29a10d108a49fd9f5bd0b98995fef1e01677b5a97950cf25f9a7d369c2873116c6daf6f6e543e352cfae3ecbdb60c25e67e62628a3e80b374d6d60e4b04bd5959281ffa9a449dbb1edbc259f44844c68f037626670ec097386c0f625dbc25de23fa6f980b1dd1a12e8451fa797a92426b8886871562ce8fcaaad3f7f19c6bb639df0050b1dc10ba5ef9330893056d8ba77c494879e296546554c8890f4838ec4c65ca864e5263ebffaab1e350eea87f22a586bad2f692c13cd035ec60c1a42fa21ea81b3e77fa31675100d357b4940b46a7702a5b2fb1adc417e91fadf0578e27a07261a6637c02e7b92e0a5db754a1469cc93c5b5c841a3322be1b205ce7a09df0d8726025bb3e6a942cddcbff10943276cf2175083e8dafc65456f2b1836f728d4e9a52e8b5b7726e2d2c5b2962ef86fccc24b930ea053597a19cb4e79316e469133923ca266c4e057664454bfa15d63910187dcda779c1e0ae67d81a37456b636580349ee63f58d8557ff43e1a99b95974ea8a7be64b724322752675b1a90036db50cadcbcdf332beb7c83318da0c227277a01499eb071301056df10767155dcde595f6fbb8d70c683b4050d46027753fe96cf7de31b8f23481a50435af9616de151345ab7aeeea7e32ae3e9a8a3cc314748aa463e580b1c83f3e0f935a7be4adfddaba019d0065a1cfcd1bf70b61ef476826ae65e0f8531a803f8267da5f6eb7d48963c83dfb7f257a7e68ad6c07d4db496b6fc7a20fdecf1011b41eb7836d27530eb65418a9edeb064d99f8db51c1d1add44f8461d4f208218a0ca566faa5c54e867a4245edfa6a0558952cf17e0f35d13d927c997594eee1f8fad5b68f28da1842c6ed47d6a7af4fb09c77305d5265594eb322b76a91c449e675f854498604bc8ac07d1c8bb198d0b33b6a014228ab96ac1408450f7a9b3124842da7b7dc17ebf5aa84778663668dc64ede9483c3b9c044de0fb6260894fcc3f7b9385463cd588c0f4902552d363b54b475d7b4d056df30420d712bc73ae18c6932c817c2a134fe5bc13d89b9ac13bec3773239a78f70f84ce5518f1471d92a3edf78268f8d1dfe03784bb08ba12fa5bdb97df067d87d032087169a5a4bc84d7d885462d55eae9ba64d4898c311efb8e18640cbf4812b118b700deab9d89d452baee0be5aa9e6b714805c851bff027ad655c2f5bb7028c15b631eb27de3ff8bd2f1de42c7df7357c50ad5143e724bcced2fcab69f3876adb134c6e24ddb18136fc5bc1b5e2e55c31d43f067eeb95768651298d55179e5c116d590c166e6e93b4948ec98f28dd6a33da62cb8d65368f505bd241ae6591de281e6822c30d439c08e9b6cafff5e5f9005041c781f7a100dbf233980f8aa7bacabdbde5cdd6bc99cc0e58acbf69b6975eacd73a37523aa1d56fbe9b9898e74a9850e949b91b96688c23cd346315eaaa0c1056ee78afe69882b57a78a7612105283e4bcd170ded78fcb3da1098fd5839efedf33318640c2c93d4c0e73c7c5daf19d110cf57edfcb55b3f18b22f0e89623fde16459345d1d9d8e895fd0bcd233aa2b481acb8d32021210b9438eeb953d9c09194942658a6d5a77da23475075a2eb9bbe62cd05efee36c171f05489a1c0ca2c14097ef5cf21a604e5cfaa232d2c826730288b8e728f38252678f1482afacb1e3218e83848170f7bf21fa009a3df6f88f384c2e8601cf93eb0c174d1f9daeb658cc7a3546396530c780f42ccb49338361b9109dbdf2ba1c28b678b0f704aa7ddde99d135ccda27572cf78b569873081e876b781656ba2ad356fc01415a2, 0x933405ebf23d07d78caac69cdc77c25a295b36971882d957825c4173ffaaf7ad2302c7ac8ecaa8f7b79faf7464fcc494a58519fc842345c8755513245a154a58686d6bfdb7717dd814e86e76c8610b9b3bdf7e43221536ff7013c53c41a0c7afe262e986e962aac9827c2c487fd578e081d6d9b7de843d3afdb40290e314549545737f24f4bf5ada62edbae759332898752317568ea6d3dbd6183710d1f6c52ed9fac8c784454dc40cf1794ed0cbf15fb265715e0de66ad566dc91c78e2652924d1b741c9256fdc9e85b8a60817e6681f5d47478d54d907b717f08d9b1aa0c2140be6e5f7f2bd9630177a9bbd5a32f3a95e00e9c7ee543d064b3cfb5653e131a95550870104c0dcb46253ed6957fb060b95da25fb82fbf5a9dfbfb6e2f23ba6932076ece5a45c44824a357711d215ffe97100ef0a6b3b9ec3bc0956bc93449f4ee2ddc497e8fd819dead60aa764fdfc9daa5938b42fedcc9ef81e6252f8d2a0812d60f95c1745b2027a2a0e5bb67a74f863ed914e6dd2d61f54fb79b5a2a448a69196450134686c555c1ddc5aa0c41b31c386aa27e66760d9291d22cdfdb561d84bc3251c2fa3f5cdcf2be739d7ce9bd2d48c60a621e24aa224f2662526b9ccd8c1b0fe8ac9fed78273ba003b64a3323fe0b6c6ce1f386e2ff06d5bb1f72c7252470da0cd7dd89e38b7945828a7ee33b7a79ab0791369b3b27264c67e738bcffdad7f3b15519fc25a5d9643b2430f8341f94cdc6ece3b1f783142ac77c90faea0500ec009b79a460621bcb90388ed6accb15f648622579664e5ceba8e1d392920ca1ffb9a97fa84e85c8174cac4186478621b84f331787bf48664b9e694395743c92ba295e3c299d9f0752478b9b187cacf2bf6a4dd9fb3fbf1d6d613ef6b056fb6c90124ca6d6016996916b457b3db3757d4d81aba57b659a8d00dfc67fe5ddb156e8519297ef4bcf1b5321ddedc9e18d23a87125e7784e34741d6a771290e8a917fa2fd5c9806250fd8fb61b6cfe36fbae7333bc55ca74b39c16f09245d11bf5b8ccd5ed7af67020bc46900192f0760edae7c1de84f4413a46ca0acd72fbfd423aebf266bed98a253aed9f36445282f8ddd0213659cf7e40b5b7fcaf8e4beb040a80c8edee0e1d2e00de3, 0x3c150d9fd43baf604a55cc530dd66b2d115de9636bec8e940f0e44bdf5f794cd9388d307b01a548b4b9c725168e4f8f2bbef6b7b80471fc0c66c24ba9795be2de5fd8091fe7b101ebb934f625019de37f15bb0a9437c5652f282f4039515573fb795a5b0d736b85dfa09d039e81867a4ea6b431a9fb66bcb42c594b27e568c43a5c8f90355710e5b074aa87e11b0f7450f00315b23b4c35e4e8604b5d8b4da336eec52ecab92b212f46800d4cf198d80d42ee1b27120f94dc12acfecc44141528e5e566de43c775b0da6bacfd72a2ea6571262af2cb289041dbffa6f9b684c51a086e359a4525c8aa33ae81102ed4c7c96488dff90301d535eb293b7daa278ed6b8324ac2627f5aa870b312c8ea1a771839c0cb3aef4a9730e1f8f4f76b80ab5614b570b8030811d873297282889adeb1419130a9f7f04cc73daaff2899c3011e93d18846c15c2f235af10b4ceb2b8f3ec7c1a9bee677396408a6d76947bf1b4f067314d358c602659d6285fdc2b58bf3b47ea748dd3f0f321b8026aad34c82a6becc8aededb652f2b42e490c7401397c6f7e3b3a6b8cfe8e1e8bc244e738fecc4869b8bdf5deffebf7c923fdb3dcc2053721eba450f8264e50e3990e5a72bdaeeb95bdae7d5ab7b55bf46b2e59fba02cc11e9ee4127d0a37dae41ae652e84e071cada596654099d615fc231e4a2f1cd284f65c659a8eb6d9fede3f20addbbf909499e9b3a8343ff28fbe298282dac5e5334b28089d8191cce31ae0a1a91cd48e795a1d46b4436e3836c20bb354f3f8e206d101623b4dde5eb070c38f6bc5dc8e4d9d4ff0965e7a2663e7d825b788982e1ff54522d33f10e2b01c80d7568139b1f08f2e16febc476b37b78e68b0102c14842ec499586e21e9165cef37a8fe9ab61e057bb2e6bc1974a48ab0c62f91977ea3c9e96092ba8181c4d3095560899d66470077474bcc262ab4615986da32a45f4a2070e374d9d8ecdfb5f07fb2562f29d2a6c937c0b220a437502a17dc1eb64eb5b904647f02fb791f6968a05940a0472e662713524fc8288a686d56d9941edf3da511d8f244ffecd3df1a0d1ce61541cee7d109978fd8d09fd9f9dd7610e147f8fef0786b07e9b4e8550e95c8b3356d7770db4f7e1b84187bdf17e5cc95367a6ecc05868779c849cd10e06d912170206faf78402e0e885d1a8e4d06653ba15d5a28bb2cd1434e7805422e80d8e8121a2850f88709b154854474eecf2b49819a25b5ffadf41be26db6de7626dfd80429929acde0b10308ce05afebe4b2105f5ab706869db54674026cb1bebc8f99f11411602c3d5e0c2f5e1b928062c201023]

def ch_14_345 : List (List ℕ × ℕ) := [([13588, 13584, 13480, 13472, 13332, 12472, 12464, 12458, 7344, 7336, 7328, 7316, 7312, 7189, 6328], 0x95084d11cd691b506a943086add46769de61fc336ded89868108f63b312822cf431a90fe7a6764061bbd0be44d4b5c73e2a90955c940b5461f0d0b2ee36e99fb94b0ffb5ac8280c03a6feef561fcfb4d8725c2e1d9f7fc5d07e90a163d986f756370a92dea706420abeab83432901b3a73c5c8184e866ed18102967c06456cb8e3b8cba46f20bee29a439dc2e91c87a79157553de5c8988d3c0e6eadcb922092b8ceb1e24ef15aef766708388f45437b146149d1ab80d64c473b077b0709ed16159118ecb5d44d7f9bf89cc3466a298ec88e62d09cc5eccef2c46f324194d87ea7a9935b4c05287e006676ee24b11cf85d9c901841a5d2f8198e0480f04b75452f6af55b4b6fc41fb66d16fa2a8cf2698b9996160f20cac863f951af34f5e59cf01127bdaf9cb8cdae39a799a3b6d67ac26b24afe440df019dd9f9bb3ce9ca968d24ebe7976f632d2ee421f1b3a2ea752b681febee7294fc679f83cc7c7df3ea8091d2e965856bd4967657c41dd3764d6995611930a0687d6007e3a7d949d903bf7cbe56aae751b965d14df43f3e797f2736cff068082f825510ebad65570985cabd4f47e1ad636d15cd15fe8349007d4d79d0354af8b16c4074d00032cffe12a4b86f8f3e29d31bef5ee24acff8976440ee9060181ecda81c75be1c03e453e060b010f5ec69656dd0816cf740b9fb992f6fa01702e2fc1a1d0392b36879fa64632f47e7b5993e703364074de22137aa583a1f3583f84234f5f35c87802cf47f45d50437d59521f13934835b811d9675bc1ac866d512276df67fe02f669a4dfe6a356a42a07a3bd44dda545469656e8f402e3a55614fb104990fe5c8185e275a4f9276877a6028bd7eee327eae62321fdb664b337b9b6ba015a35305821416fdaed1e4e7cb57ccdfa59cac477b1125e3901aa9d4f05315d2d339ba9dbe2223b6233930622eb40c0627f85d14586ac7de4880776eed472da127dbae481437f89b2134568447eecbc7b24be3ec0be2b408cd0f2933df61084b7ad286570d1066d2e7edaa6312f845c4a659b5b32665f804bbb595e966306cb8275a16ab98d72aef6dd432331196561ddb52d33c90592111d5b7711ae0f3db91d2000ec5a165240259219d684bf418815714f614258ac049ee93d08addf68414687588c2fd1f22f13e286f7b536749a73e5f6e8f5aabe520e2845e2a71bc1c5a5ec18f216cf272c57174295b9427816cd045d6fa4c1f54ccb76729e8375a37f2e14d43caec87e71183ff42da83b4b29d5972f91fe9ed845018f87ac2e77e47f8bbc1c5f34641a597200dbbc02db20af962cf726584ad74f634104aa17fe42425efe53246aafe070fd08dbffff859351cf82b5ab1d24db97187480143540359a940d15716bf1a2c0581abb56f55deb8974718747a2aa606cee7b80692fa50848a88178ddbf2d1968d3ea6aecc6a4c567918fe82c8a6693e956b75bf3d747033153ea91bb804e67f0c5d2960a4455bab3ef5749e14d2079dd6b410f5015b7aefda018964e8637c934c19a06cb64fa226cc4e9d456ad95e3e4ab0161acb97982cc675d6490516c0f616f696e6e3c9484318082af2e7829631b29e8700f0e762ad06b312f3b1552da210b77210711a7a72624b5c0929d5356b9157ceb807db356a28ffc58032024799772912b12a72531ef0ead4ee4cbeb049d269380a1d09d2023276fdc44e12958fe49167aa65c37f9aee33cab02175a74e2f401597d453e9ffadaae5e4b4fc60afc629e145facb5434b3e78f456573b9f892f39830918f1c60a02d37c356b158c6039e122cb3a89a4e35c5b421b4af34789fdfe6d9419113ea7ee9eb3b310f863288d065608789e2fed542eb5963ae20e64420afed5e1f665ff1df68063a5eb558db7ae1e660b0705e2b8c12f546a6e6caa717c4720f975a3291576650603d543c6c99c2b93e64706a8a96bbc4d5f81e8b212bb758b5d6fa3f575fff16b86ae3a4bc78cbf70e3a85e954f4078d7177d6d6823ffbc23ce80f7d7f0b41e822696b55fde88a867ce06244055a9b1e0aa885efa1d5fdb3c5c08167daaaddf54c1f5aeef5c4950935a8c35f803836bd1be56f81c900d0d85ab28b8b707e6300c9ac5440a311dfd66629f91dd5b79773e132cc6fb4ea011cbf675d2b234db1555fe3b85897af7f433af8c88f0b47ca2fd2f01f84919215399badfa6552ebd13161d2712510b3342786fb8466657864b0b0403e57b2291827a0810621cd6d71d5e4b6c439178a977176875cdab7b741b6c194da755e398d362b53704b46fd62d75de18cfb5c94f117511c28195c8da71806afb12e53c7aca98d6c4d30dc328d59d9a3b6ba7065d1260d3e996d94ddb97da0b15a1202dfd559d88daf14b426412c43c4647c49a27dab7d1f28ccad325325c4d05918807c820b86ecbfead1fbfd1f1b1767ba64ebbba975ee74643fe2320c76b4f1fef6b1f416dce29cc48b0fb46482bd401f112236064b50aa1747fa9128a931b351c61cf5e9856af572f6e251da3cf209b54f667d07e4918bdfe585f61af47857f05b26dda94435636c7afd2bf525bfb054f88bdc5ee6515d0d44ce87a392afeb1dca7362837ab1ac17f625cf5593451c61d53fc588d4b8da2b74f5dbd75f53b4e352e68ef5e7673b3507e1f84822f732ac2f2ffa9a5b2b4a53b63eb77f0c11ac6d021bcaa3109a83e932a6e6615d83f1da7e0aba491db340e81dbaba6a4ac4d7d31c87ac6f4ab204abb98165de7e7e42cad871bf7758a23fd6552c0d772f9964993db14638ccbd8170d361951ab53e15233d4d20e5bed4b088af32e93241c2277202d7a3a3c229993183db59f583750b6b8e461f3576df9a523c6898f03b251f85cdcf42b7f1125b7d412ef9b64dfc095b411b73ac1e5b7878cef32931df20520f88b272da999c7199cba23c78fdf64201c92c8acfb4ec5ca30f837252796bb2203369e539edccbe811e149d636cf77db61b2aba0ec87cbf06a7d856e5cb9191ca3b87ab1e4a75ff363e8d782fd4c25c7e3df21d5325234544ccde095fc3005213785ef94d811787de4a17fbee5484c3ee933f3a6b715a2818cead6f6548d10112a54e3aca37a948d19421a888406f70b52606ac71116307826b3d56af4c0682845a8b4c9dd9af4a95d3cd95f28c8c9dbde60d8298b8fd0675aaefbf2c5645189d35616248f8ea823daa9ff8ab7d1d3160a531cdea4e3eaa58cb793320934a9a00289d20d49e91db6253f0f6a62b24f8a5054c590250a013ed1c8e22b1d3a83b5c268a93ddb1ec37b2d38c74420c0da744ab05056157d162d1b26575f9f7e12c35cee0e6a4db195fe05f4f77c3710a9b4624a9261d3b898c561a68adee317ea71491879e46351732864e25bf5e815e26c9241be1031403088a77245c0c46f7c469fd3ce4bad62518e33e33a66c3461dd13bd78334f8552580c5bff4c8156eedb3821ac89ef66327e8c219bd42039fae238bd25edf246c0808fd958d44e29522855c4e6acbce7dea3ab9967499f562626894fa0586f9a361e6b17a1259e589d2955b2b1834d744cc453db2abd5d4305e0990233649302f1bd9b2df03de70a086650f9c63d2420d600c91c0f35c04f280aa22f45639943d8f8d8830278a397e98e645a4b2daa75fd77202c01a30d4e8414dfdfd600ff71ea687d6482466f9502efae80be70130b71d4415f587b0eeacbc4eb5d6557b61c771da6a6cb89f148091dff5a71f38ab929767678499486b68940a3745907b916a6ca4c4c3c537cda3832e5e1d4cc71978723bb620a848dd9973d4c102b4224572e175a0b7ad4918e72320edc6f919dcf372f313f2c629f2780f59c90f6dae6c2d2939176751c32bd09ba8e6c2e589d88674ddb1a9e37140e207e641ad799943bdebdccc66b23767546fc4dc3096a36a2bee71f0b222edaa6c743c345bfc5a4de7f025e83399928cb0040248200ea6fdd6abbe213186a14393cae78c12c3a3a5903f1b1b16d6d80d1e8b9d0dfab11257314ec168cd9b7f5af1d998473ce09ff32419e9175a9b91f8a97fba5857340c92e4b4fc1a7781c850b0c9d1c584c0d4e60d3955e201cd5dacd60786acbf902c55d7c2b6be58422ae07ed0e8afebae2ada9873c29a2df22314b5185e61f348a9da091914cf625e90aaa81bc036a85f1a5e65a1cf54568aa2893d3e449b82a86386867f5d869fa227a54523f63c48b66168fc3cc18e9e25e4ffa5434a5d655103e58100279509d085c686de5c246661a3235089ecd438cacb93074e9aa033f48ffaead29e3637c7678e4df202ce90d52ed6025e7f4ff96f2a903080c87e8b4b53d0dc8ab39305fdb3c917cfa6d31aefbd25b5f2a912de2868093da9c915c7e27a5148939d612e00311b8d723c048ff15d9984f0f5ac0100fb51d1a22d271cbb8304faea88457a9bc366f687e41dc047d449b39ef7e1cd8f379e7e95502553deca39dd56428cfd624f83a5d314a6451680794438916d1ff8d73a327b4dfc3d27841528bcde57c4644d2a3d81b6e267ed0f57f87fd969df461f04f4b30ed6312799b9ce20cb9cbe7be1ea52a01059e0192564867dd6a57a2ee7000daaa35ffba1bedab8793915df6e35d50e542bbde9d1b9c58facc010e341fab210188235a9884cfcbe09b2e81), ([6324, 6320, 6314, 6293], 0x17bacc4d98e1aafa97dc01528e81f322042dcfeacf074af37808ce8351c792af018ade62fa0044bab2fcf071e79e589c70931b5bf42c3d011e65946e4bf624c7f18f6039c19bb661edf31a0cd67a82ce59642f42aaa018b3b3fc0933b6e5a7b1a58eb1d2830f1272ca33b981ec78b5a0479a3c94ca183975cea44c98a05e0b6f40989a1a8c968fd9f1bee8497178ce1988a025568e573effc57348955708969ab5a5797a08dce9f60171e5730c301cb5dfeee4e8c5964a739944412df6542dc707eca324a840f124653fc27564753e52cad7298258f5f59f53bbc08f457eceb62ece308e13ce764a6b30e8252a2ecb4829692f72847483bddddefabfa731addcf6ad264921912fc1ddea1d072119ed52a4cc5a5994a629525c579f8efd0aff2902aab16d2093d8bb69ba1f25aafdad7899fb2b652471e3b551d16ad3d1a399fdc21eadb206f874418a052e21dadf2f21be38ba6a3f9b4167d3f749742a1bccc2577743f3277ab642a7cca075fc76fe416705b4e4a58622a7c179a692475e6e6e7b5d5e3d08da9e129e506a0356805a45a5d6cdd3fe1c7db531a1c432da8ef3d73831fe9b192398534506d1e00a0e652e0f162741503a3d7677971e9e3e6b21be5b37dabcdde3d67c3f620f0b2866fece8db636f629dafa33e3f09fa56fce397a39c6e24804fc1f14cfac5ce78b23425d01d134d08bdb7e3f9eef460f921d9d847b95365fa5dac986548c6b462b4f4de8e660b581c27944f00233fe26fbaa1c17e7b4b4853f55eccc46044182d68d3c388d02e03c6422da6efd2ea8d071338b24c4cb392ce5c32d7855b131a79631c708bbbde1e80fa97928d10e86266186a347ac46d159ea2741467ddfee90460a365e23819bb8728b4b55a28d3df436ab7b8cc5ec127cb9c6725a9ef65578f83740739720ff702a78d91b25a3732e888dc556743864d5381a55f7e3eb9cc34938966fb977833fa123506d6ef84f8ca5c8ee22d7259347f160e33e9be1cc5f95ba6f52ebcd3a408ad71def8dedb3070e1ab4c45f38ea13d9427c07f8b8f1a63bd0c1383710a2f16361f907aa87393c750af6dc9a2e36ab76f579b710ae49a3c19ebbb95d271c96abc39fb744348526bbf0b1554f1a5e31c00fc060ebbd4b2a3d98d8061409b374f65318d667630bb4b0693941acd65d4d5e5cfb897e0d77fab3463172c1d344034c3ab5fd2250ad1b9e8a2b6260917c196c62eff0d1defe119be299f64cad002f265bd5c0ac9d1c4796401f22c373624404970d304515620a38b930f09a6a503786b57ea5d5ca07d282fe63c4e48fda841bc17b3cb29be42e3385304758b3ac70e35949341d25b00b94c21fe273e606a27b9695b90827595b87279989232be40790be3b794c75c6bb1947961a2a5652472df3db731ad55bd8253543bf9ad426b6de5110605cdbf15ba0f7833d19da01f5fecc0e9d4aede4ac13605933b56f932dbe27b43d579a529dd7872df16c95ff03824a25b88e9dcaa77265050b71d6fa0b29556eee617044466ebc3aa2436da26481d4c25734d9d9ccbf0194d6555c601a16e4d00aced5143e87227e8ee42a361358d4e0888f899705070ca5a119da8122e60552fb1fa1e1f29abfe4746a6307f65896b4dbd7d33a0367486fc840418b99a8c8915bfb4f9bd5ba4304db22efa04cf11f584569cf40b9953c235a6824be30a0c7e43df2a05d4a11eec1e1744e936c7e9ae969d0aa0327bc0f5ea650d679a46057d4e70b1cae7c877a108b640c2f7adc4f18974a52fc8916852bdbf2d82f33f72184baa9a8aabee3fb9a1db176bb1c8fe0a25c2a02a27a4075673eeb199c60ff4891c872cb8d1a30f3450df0167199a4331c2c7b0a786738641e00c192a941dad888c83e9ea2f71f9275329fb96bb92d7557d4377bc56390199601af4489a425d9fb57ef6187d8065e9c974d991cfd9fb5e006d22d3e6c08a44a772d7df6e90cbff0330ab07506b9d5f34eaac5b2e5139fc0cbaac33ec1c07e7f4e9f5be49a9bbe525f7b22af3993559370a07ea244719fc64cf9e6147c3be24ef4b5c90b6a5b64c05fbc171176fd84496b54d414f42566f760a1b331841299896008ec2ebb92afb6182098e46446ffd979256de96c5cd3947806a70ab2b480f0e495a95fa3c18d1504fe0231c2562c8cbe7a2f1f35ffc337ea2f1a9ff8330c4322bb8bffe8e70039ca5db2be9ee41579a2acdf79f7e57977b76f4ecac573d0b6bfd9fad2e3be7cd3e68564fcbc05e3094964ace43b46cc8bee1b58a8ee14b0eaa429b8abae13c57061856b44ad15aefbf239464218d7a10176ee5d38dc2772c38d8192a79cb955a239b160bf6d9918f282da7505bb1ad87fe80dc397c48b82e8ccd3f334373940988cdea89ee0095cef298b12d94be8ab51e80efd679950d7da5645ad31c072c79512019bd7bbf6d1ef1a9d5f1d7874de49fba205784102319fd7996c4b9e787f3a7df8e42eeda433e979d8a88abc90146a710646fba8d3394244a022b8ec975cf59a6b74429d1b32706d7f61f09188b8eebae359a2d8aa003044508faae7f57063a12fe569a94f05f0b8db7991d7b53a1098a034e02ab12d4d912041d359c4f883f21516f8970d11d260b2eedd1b2b2acf10dda67d0c2efd2ec7de1b7d37082029615e7e608e977d79d61163816cf2c0b38122702bae3444c76be145e46c1890855463654ad5c81ef85da721eb8e45253b86e54cb21e7c4397ff56fde46e7001fc4f5265475a53f4a8eabfd1416cd42e87d95f38dd9612728496c8e0ab5ca9f985b2e0dce311fe7d86bc5620e66d4262402de780dcafbd7929e114331b4a9fb2ca219f034ed42a3cb288ed5bd938c920dbd26a4c899830e0a4e0c67d63c35ed61f7df091712da9384bf71b0f7b98c074c775e71be9b44eec2da10fed821536cce2fdc4fddd005a835b9eb19984636eb0038a3c56e5f5a51ba57854ca9f0cb30445c80ca58783e511b67548739585cc7fc76c0b038c338774d8f04bb46cb3a2ee41fc7d52601cf0b3aa18a197b29742798765bf1f43bf67819bf775a20510e5910feb08862a9a84ee33c99a8fd394722115375cd395f1cdd0acef02255acc0009a7fc3c433324499f4ff28761dab6edeefa749fba28fbe3d0b172ba9840b774e1e448c889742c3c1f278e4a7aae0c6724c1cbd3de75d6e114314bf70dcbbc4e6e49d7e2a72fd93ad61acd9ab91296340e4e4da9d1615be3802c021dd8b33d5637010b7f5c6a328061ad68f440dda75a3873bb32c7c59b3974c118626a8c6ef51b1b997a6ea1ef8b1ec91a588a54663827291d43cea26b4472c21db2da1ffe66552e320600b3b4507b1a72a5c14d55bb64d814ac0e69bb3def38983ab051096e68c9d4b05621d4b6d0fb76f13982a585f413c3ac74aa2bd398a064ff181147058cb12ca484c7b137787574db66317c6c93bc643e3c4ab3adbc010cb38703a51d8c7470cb8b5676e3bc7dc445106e39f58e12f5994cb409d51448a42b7d7bcb38b95645de936bf88fb3eecd52302ed5b3a084080fb30ee2e316739b54313bad81d381f24e008f9df5f25c04aebac3d9203915df6e35d50e542bbde9d1b9c58facc010e341fab210188235a9884cfcbe09b2c21), ([], 0x38ac2e0496008744e22f9741d402fc908bed10829e94d81eea86ea794678e3561d0ae534f1cd62dc1fb113f13369bb293adb4971f927d2a13636bf9a715c3c264ee5f7163345ac5b7434f4c7317ea420978f1da11e12e79400371b1f533c31ec298532a9a7fb05bf32560f36f044e7ab129a489444f8839056d083f186a5ee19643258cad2bacb39af67fcc2424e9c5b0bb319343c84f16896ad661b53cfbb9b726285142ffe3c45048b460cfa3e80a77c34a5948d67b6a2d76597b87012162a773c2023712d5d529415b3c6bf75e961ace917cf3876175ce0298895ce49451fe9e0546d31733427102e8b46e399736ae8aa0a6d35f07ea32a9471593d9b5dac5e88f7617a65a8de20be41368e27ba5f65b733d291e8f9c65b73b68bfdf04edf60229aec26a54a7084f24e3c6e7123d80e2727ccec63e8997615ec67461f3ed816905fb590f5eae445c1deea3749958e373732a87dd02b71b9d335c438b4eb78bca736adfb27cc9e2941809d4adc106c2237ec6b4d0623897f42e9390436f15fd6716a2e7a5eb11a1b1e445d7c9ccb3f23519ab6ea7268dc9a62d9a2ffb7050686928ff34ef4eedddc8c97e8720e24cecb32f1f174fec0eb40f392e7292a36d913c29a0dc7908b90058a783e6faa7098ef129d1a3865260a9d5ec8929021b5bbec58e4503d2743613337e14070cb3cedb3a1f404992f133844645ed90347ddc46809afac5539126aef7802b2d157f670c685000bc887f50fe5b521f56cf6b03b2ff41b800976d1dc7c4c2ca93f94b5340059b7ab26ea78ea531fee4c256ed8de27c5ec72bd15465aa65499d17e6855beb23cb9292c51150dad16d814b624fe78b1dc03f3049b0cbbe542dd444357ea81df8f89c10c59704a650f53645cca95c5ab6f82431eeb40a8d5ae1534c0ddf5e65d2a396b5b1fa4e1acb908ec71f33b7c4f73b05fa9bd47f78db935576c36028f7d44220169a995ea219792914f9586a1d88d8b615c7039592c199f96c274a7662318cfac7b5075e4f4a5f045c194efb81fe97203af3884e3345aeecafce41741f67c0afacb89dfa7848ae2ad333a5560f70b37e75ddabefdd52c9e4d185f73c4e8da48f7bdad1e23ea9634ee5480b82e8392420e14fa7c01afa93f0478c59e0ee39d9ce6afdf4fb1d4487eca0078c30f8e676812bc51793e25e91e6111a526a45dd967b3840ea1756297d1db0db4dafbb17ba6c40667e6b2d00da6809154d27afa3c57c9590068c133e8016ab7da755dded72ac4339cc428629c522c711ec35fafa92404f1e3c349b546c6734bc8e0ceb7fe78c0b86c5f6632909ba0d50afa0e67b1a1154c4639251266dd724c0039138f811318885676225e86e270c54a6702228717fd64e1ad787a829ee09f7f5e68fc29f2e66afb085ac9c46be1031d6f48c0ee123291a9165e552e436dfc1635e621c5b78727c8174d8b9b6d68a52f1e9f9038c36964181bbd6aa7f951f071b6b73dd420b170d2919e9b2bcec1d119e0b24054e400dad709bc03dfd1719dfc499f82ebd393b209f0bb29d71f55bc3b8a158be46a442107c7299ed77474b487962f212791151104ca3a15141ee17885204d08224c1de76170fcf823ce4ebfabac2e8992c8a4393f944582f4ad31b14ecaae76d700bd4b80b7c238a20c00385625ada4f1ae4f0aa31b8b10bdf645a48e2b38a22485611d2904564be5e1f4513edaddb5bf49482df62c82629f94da5955a2cefb23091b7c2aefad2b2ddc7f9ae1147b173a304bf8c46833cc4aa195754b04dcd3ec5a438700604bab0916973c41acd9f686443b5ec8563294a7506277db55eae6ce64a87ae64d621a974a5452f0523dc6bf9f2007b885d85aea3dca6aaaf280661657f0cc744dc410f079b8ddcc98c084a46536c9a9b1c1deb2846a2bba1d4e7a2bff9594cd4fb61449341877fd5aea4aedbc85805d4b2a98048cad7eb9438366c1d735ca2f8f41003b15ff6e9064fa898863c0b8fd97723cf5bb5751598aa0048396232d84aca4675430c70a7e38bb20ba1cd06c3fdc4f2e4de77e7dda7ec04c39a23fe144e068fc270b59c2bb733be1281153dcdf77727adc7f3b3733196a97bf7e734ebcc0be03b783b5b8ff4d97e4aa55872476dc22d36847109f79270e0e346f4f6329dfa6636805cfe00404c0b8ba3182109f3603595a8383aa645f98625b89e7ea004cb73b0a9ecfb21fadac4c3a3e501f913adf929b7bbaba563e1f9c8e3ffe6ee0bb7131d7b09bf510d2fe398ed0b91fa4a7e72fe8593ce9a20a86376f01d4da0f93e7836b20ee00019aea52e80ac46fde05ff1914e9d85f6971316df03b0c1a693d37b2dec24ee6ffddffe637040aecdbd49982307c19c48492ecab17160c33c63cc977348f4d5defa3df3f0788be413e6391b13e529505ed6270392ccfdd137206c032b160774f63bccb80de9ac38b4961a16b1a7328ccbec43a1b701a3b6faeaafe9b5a3b315b03017c35a130d3aa5a8c1e7127e8a719be0c90cffece37a3d57f7845437a6ce95e48e357dac16f73d44bd718b84988b9a7dde6dc9523526a005a0134ea68d72894da8b66d5b8712420d231057d276712d4daff240a1dc14cd9c812a85e868cfd4a5fb4cfbcae974b8081914e610eed246530f9ad550e3af35e83ce06b110dddb0d9d52b222aaddcaa2fbd7274747cac6f0b5608fc169e39c096cac0f92092ad0e9287f52e1f953773a69c147b34c6d591f82f49e7acb60f1f1c34ad2d1394e127aef0b663c44709c177d024f6b52044f910b187932c894416ad9265341c640d7cba29ac9ef23257d876aa8cffeeaa94c3811f0543c999e743619db59127c0ab99609efa2a86d4bdd5da71e95b954e8439b9a11728c903539d109f2a1d1f0798ef519d36c5f6346a9edb2a212f356c10097d8b056407535f8a3a8d7c973d89927cb9f61ec43096b1bf1217bcd4b7f81ca92be99795d25f030e9537d179c61dc2a833641d141da3988cc24ecf5f22e670514237b6aaafc096f44f5b74d84ba7ad75adb2c1378b64fb5e253b3e8842ca1f33c2c67770b8f4415bbb8a1b00dddeb5c2c78c238a57806a61683f8e62f0e94912e5cd53ab1a17b169cd811aebf33912b9cb97fbe9dd85086745cc5c3d3e2751ea7b6d75a433639e1778cfb4fb39f267182f6b9004b3489541ed3529ec1f998d8bcec7037770a3770fd6424fd8650d3f57da2d16824a2c786802e86e283537ec412130347b424598239a7deda7c003bcf289438575e384dc39ff32d87d1b7a9d9fb84e91c75734af69cc3699f1b832182156bf910a412368e96c83004eb3b42aefae5c7b9557550e2f34d362bd772758d48810188235a9884cfcbe09b2bc1)]

def ch_14_355 : List (List ℕ × ℕ) := [([11872, 11840], 0x14b13dc4ed58230125cdd72af8c80311e1ef5900724ef3b41d27522bb27cecc57623d90063f34fcdb19fff7981d558f245e3be20b9af506e1a870cf494e109fd831dd67a23ae7369b14e68fde559378015216fd9728287a7a5448da3af0ef4565e51b452f2dd688d281fa88e2520ec8e15fd393253d07c1823bc7ddfb5b931dac63306fff002b3180e5632b1c0f990b096acfac45d5692a3e16a21147efcf8e55ba1af62274c1fdc794234b8a32bd5138a1e43ce0e9bc9f97c8beb903a9383e96667f9b9fb7a1d4c640778cb3e9bdd6066d8682c715dc63679c3fb745f1af0e04ec10bda60a4debd8f1ce56e5bc1aad05542618a344701e6bd8933a219a88de1e5373fad736510c411d696a873aa572923d768e565b1fcc8e90d78f3415b76f9fc11c21f9901aa67ff5a62c31a691437290e7ba8d92008e4), ([11816], 0x9b0276767e08016278e57da21553f31a0289da5a6f24a97848ac31c0118b7b8dbe959a722734d37a0f55d12b593bc64d6abee3f1f3cbd7a33e581ee9f7437ba610d437fe8d40a6225fb87d564270511250445a3e69542a676db5e3073819d44c00b029b9a7aba9ef79d0122da30cc0b91c9704d380f44d947b10a866fa50ecf1821c1966fa46f107947196a56f3ff68a7760e564d65d75b8dda809149f97000f9bdf9ca7258b5c345bd5da5a14b6fda9c99b2e2a08d6b35a0fcb9e4c866d28d89a03cd4f2537b59cb1b3965876bc8d6624cd15ea7bb8ffa1433ae4300b2ad316022150567e4c5c495441b3d7cbc66925e8d854b233ea863ea0c29bfff5dd2b41874bf88ffaced2621164b35ef3709223007dae7ef3d8e39ac2f6e3b617775960a8fad420d70b8db8b9f4b6aa604903bbbcb36f15d50e67a8755c2b6a2064b316200db1385280056ca3e812d6434b29c5747321f2156cde6e11b0f7e587b4f02e035d77eaa19de50ab8ca44e3e959a8499f7b85e486d49790e086d0451824e03544fb9ff80525770912f9145d8a39985ca8a6f1bad8ec7b91dd67af1936e62e973907d54b35a8504276172cdd3afa1c885fce5169ab02f4e81326d54ea9cc06e6394bb4777fc854f09475fa817b0864b74486a9208c78f3830498c9cc6b2ad79b7cdc20d639e07353f3d8f554457efd35a253bd5a05b974140e9fdbff79e60687a89a76b33d57b703014e113975631b443902dfbdfa46580d643a12622682a5509cfbceef45f13dbe84bf4de75a61eca0142c689a32da6b859cbd214f5eb1a5747c9ab8ca9470e72e6c82db0b141d12237a60d7bd78202064bf013917552e64ebdf8b48d67561994078fb73c3c2354c91266531240517428fba4e96ca40eefbe163c57e9d790610cdcc7a5c9ff5c2c3e4d61b26074bc67fd0bca73c1ec5f327f90a9576bb18343a99b2cef5ca03b525981a51dc38f5329dd2a44d157b8fded8dbf8ed9cabe902672ead3d0442a92942cad8898e59b7f259f6e2bacaa6417036241bec12b4ad56aaadf2d034cff1aeca6fc3bc4374389d7267a3f8d92be4f7341c57be2a48a8be9f5d7f0b5971973c1ab1cfed4bd70c542e95391c8687c4bd6d9c8ed47471c72ee88a115e5380079162b1f10ce760bfa25f2ce241b384a0ee7725b03c05ef9bbdf5d93c621b8c4fd53fecaa922923bf7136bbbb6ea2f34093e255430be36f5e397efbbad5723b13d72654cc0907a301eeb004e7c074861617cbdaa409f8071920b6e4a30ef4573e5dec1be8b6c8fee778f8c16d360eb5fe2d4d70fd4aaf0dfc4add322a8569a43e9ee51bc3e8fb94a6fc6a3ed073a181bdba55717f0b7ee98b141df3aff08d5a510dd5d74732e969c29bd04524de90db40db0b7b2f77ec2f5b322dedae77cb700360d26451e1b4389c8bb0bc78b690bc432a36eb58fdf921fca50eda8738f4a089d41c68197da643efed7596bafd895fcde1d190a43c80c4a778c606ca43f1fe6a44bc6cf6d6ebb1e1aafcfd4caf2917b43f373a91a8e2c81b1f650dea3342763dbf0f1483db5b3a954ac6c4b65e142b27e1951c8bcf00bff64ef75aea712e4f4856e4e6e6b38264a8ffcefa96c6cc4430258724fa11a60c14b5599527128876abd72d089f5bf2973d458aa62a3e4e3eca9698b4e88d7f7299bb01c8f885d1b91baf6731f22283c9922edf8a643e9d1b47e7c629f130cd8259c26556a136c074a9e74f6a38b33e9b94228236103179f9fe166a4418011bd41e0efce8b981f57943988f96b94da633b51d995e49e1150e15ae801a20206a8270d244c65160870ea115ead6f75a09b84e194a754e22ee091e5759d653bffec5b86dcde9e5d57d151a77753dc4aa0fd5f034edeb193e45e2b1425053928a168dd813f183e86b27f809b6197459fe56a588b9ecb124c86251041bf082fcf8105136822421e3304db4191c5744b08fe3cac718850a71217d698a3a8897306d6c45da8d230ea495e1b4bbcaaca791d5417e934a8c27d4d52fe6d37b2c8a1db91a16c4471a9679df0a995a9e5590ba87308bcb5f85245d1b539fc04957f58e4e702b3165b626205272abd015911c02fa07aaa4aad384b3ab88f248fd871c348e8327a3ed1f1d3bc6dba6afcc3a78190481a72c4f545c14a3d80350cbffb144d37d88badb25d5959a2f63c9768138f2e44cfe4ffbdd0ac763bf048e20d756e0ae8d9c59c19507351249d63ff212caf87b273cb51e59eb65dd926bcd7559d52dbc36867137be65e5eaf5b1c8d10083b0a1c7bec0a218fa091f3e501278ab4192af024c13accdf9231e59ffd063ada7a9411acb77363cb0cb3d37583fced174e541dcfc1d05d2d63b1e47841749ff564295c5b76c2d79ed23561dd808573b38475008d91102681564085cbc010a8873a9254814ea0985526ed08eb5c0ed3f5a7e3a6a64f818a19c11aa0caf74916ba8b54f47e51ea2601e68abf2213a17f562c24fa83591facc736b54b11662acea27da67e94c3c90ac6600e78939af38ab7b5264c944a3f4f349904d19ef1960e5267ff5a62c31a691437290e7ba8d9200864), ([], 0x2972bcf25e0299bfd2517cb8e9a435a8956e972fdad19bd5f9224758e835ef45a02898a3696be880653a1c686749e5085d9a9173f7a322c72fd763482632bd6bc71fa7fe825fe6a53e301915600910e022f2b57de43a48ee268a5244a3edce8839c4d642b4a4987f6f0ace63a9fa08010edb50501c4b06e271fcf6889ab66158cfba795fcc2fa4edd2960380961bccb53194d86474229d3eb597c06369c3ca182997f2d66209772c894d8a00431add45ee8253bea1579cd4769b339cb8bb2da6f8ea16ba591c89fd67b9d67e9d2d0aee5fef2a602ece628a88afe78cb8f8bc0150bf4421540edf946c4379ab665b44435c46985cf8917f42442a414e32e3657f2b45c5607511d5a44e400aa928e0eee81697928da62ed6f5f394f17fcecd2da440638c35dc18b940cd3c2fbce671057c48028050bf04a393b33c586982ac6688defc7fdb3a807e619ca2814e088c63415b76f9fc11c21f9901aa67ff5a62c31a691437290e7ba8d9200984)]

def ch_14_359 : List (List ℕ × ℕ) := [([12528, 12520], 0x51a3925f122df9bd1694659948975fcf92fd89d7edd5eba4f8d5dfc01b028ca4c3ebd48eee8e8d459421636bd599a71e95d77208c224ad437311274087095ae9bad8c17f9420c1088fd5714b41eb2518ae92daef45a2cf65bc489fd83f6398f2720b31327fa9ce2cb61f3d50ca68ab294fab5a4043bcdb4552fb1098911130ad7685c8817d27e11880f7b0a5c2d7cf5a2fa2d85bd4d59defadd038fbe420e5bdb05bfa2d5f18de646f1800cc3a3781309a02a8a37999a84a3cb19e3aa8c317cb1f3da835fe0bbc480b05e57fcd322e3ffd38685c97b062b3f9d027162d4ca153f3335098be8cb9ae1297952e448a8a414b1f8904341e7c47375e9a8b860000fc689dc144b6fb7217f8ed40eb4fceb36d78651be59337ee4854b2838884f947f73db3065db91bad69a0e60e25a0f3363a160a7d97794396e1caab33c23109182a450658a0194b48454c745a7aa2cb03cad59c64658fec18520f90f7f19d6eae81326ae64a741790bf58a52a8eaff882e9bacf78c931365075a9328afd6260d8832fcf14b51ef14d81123f44c1c1c7d424afbca02a213da5b7399d4d0fc42c1f12b47d7f1b4f332aa0ec0a9cdc49ef73b72e52e664805af03d027fabd2141f7d7fcd2e516bce1d61dd2b829520aa0446b31daaa2d38aab0772d610e89c6e010e6b737bafe7eb31f5d22d1dabe12127ffce822ac52f18ab2adc568982c4966a236199e0f81464b0dd5b933112f0f63e308b8e650fc4748e8816dfef013beaefee275a680192dcaefcd40d7fcb62655ce45722bb63a231ef72f1e61955f262f667028a4d02939a821d9aae97972728f2d410130fb3d3f588a3baa0d4fdea7c9a1fd8ef6bf25df25b9ae18682835f7f281a279085e4926c4ce2c051eec75508357f0566fc1fd8db7a126889ce8ca5a6af4819ab4a37b5961846545983e06f4800bf28b2462d52f8ea5fb99cbdec19a29d8347bf9bb5f44397467f3f4d85db8656f43fe2dc880005d93c6c2066e6ce86679e0314fac40c874e77817486b7e02b3a60e4bf4919f3f2bdcf680e0c8cd5b5c3d39f15e9b3d564f6a593bc77e9d87c285544a6ce2cb3e2c0cc943ffc91b87a80a6380960b623a4de070d4a5b5147c5048bca60490783d50cff9a3f3cf07ecc92f4d5856146204c5c6e0ec9bad3f77f6036f2f13e0046eaa3e9fe7c6f8dfffcb2cd9ea7364eb798f163f935e2df9499cd8477c6bc241be03c7eb2831451090ac21febf9b4c6f40e6fa6948f8cd1ea16cfd55c402c53b9913a0bb1490b81a894fbc556099c1c49b080e701bf2f31658015267f9b054fc7b7baf2d304c7ce6973462fbbf5470a74c105e3d502ecb7cea19d36aed79f29d8f2b058a2f793fa296f2a3325fe34b6682fa53f78b5eeec1fac977a56552bd360aa1d92e2c7e662739ad35144f9f1dadcb6c51600f8466fb22c66fe9b88481f39c5df97723504b2b22bf9981b56bbcdc8e1d5c69706a22a4a6187a2eeb8e9082d052e6e752978a9cb920df07bc2018670265ec30ee74afaa580b7b5c3de2b75a4351e36260877e56e5c86d378f78d6814ecfcd2e6d9f2f43dd25864ea9151bd7d44921bcc4f16e4180207ccd9a8e13bddc1db55f354b2e209ba4ef2a6017180964d0f51c0b1bf9884b5ea687a3352565753b7158ecbcdbddfe92c4bb9deb5edc4662f9b1fc25d15b81e6c516598be06e69b914d695852421d2265abbaf67efc535c7abab45e7f8996f2c3233c494dd28236cbb06c13075192e9a660e6aa9f716a30031aa332e60810852c80ac7381a2c5e724f4b538e487d6972be99ba8c84860dcffc0366c61d7648a445534e2ff51d27dda2946b8b4db1c1413b99da86fec287475a57186c4a88019ee9f69cc64b27dd0cf26eae1b5c167ca5495faf286635940b6f25a6fc7c34a4c67e7e5dfa1168394d2ec74790c1e48a2c2b754f68f45eb72a507c887ccc5b50cdfd087e149bd5ac6a64f31e0694f27c1cc6645d78b46c73fc0680e8fc6f2924af8a330664d84e4382b61d7237d279090ea0cd795ef546dc1b916373592937e6af6026c69c9906ec6203fa87feeecc8f6797196fa498b290f3ecc145a5a80eff89a05dfddbbd5b96fb13cb1754dd31c6da1992a412bae3d47aba7566983cc350b5e35870a79e43d68512006a06dc211c2d8fa3ef4ebf1ac27a691f8394f43402277e7d4ad5ee4fe068ebc7ddffbec413eb2b1d68b56545de2530ef02a2d4555819c0297f0f04f19c51bbe4d7ad7e80656345e2376a5e456c2b2a96f7d7c72d0a85d423f4f2ba27265e522a5aee66dfa41880e36b22e0b84849282049a21aa4c92f5a86cc520f1bd2935d3ec8539a003a632ad68dd69b6432778a7ec7a400f02c6fb6625cd942e6c0b0542d9f787d1598f3016c375280fc79cb5eea925b4c22668c8bb9c7ed34b48e162adb86f4ea4e97f1b088522767d38bbbde77ea27b8575fa36e1a4e47125c5e82f783ee21853983606bfd48f1842b5bd74ec513e18dc76e4190c38df7b1e06bb7190ba5bc0ca10e8554a85990a4cbf294373f764c83c0ac47723346bd8722adcc0fe60546bd8fbad381f1d77dff91c49d03906482ba4b81e3e9967078f49edf74551eb5890cc0cb248c7a68ee9bbc7823cfaf1aed907f4f6ab7a6c8052ba4bb31748420d7ec9c450e15d3c9fad24902354b9993d222b49661b0f9dbbb25ad4e6a222080019acfef0d03462d2b08adcfc6d945730ae3069745d6a02dd3bab75d6314ca0f6993cd02d8383cfec02395830921219e397425de8ca8e06263616a4efa2f686b7b59a797b322cf7ce76ac66c6f438c577453df016a3cd9058ed19226a3593e18e90c9891050ecc57b0e927f9389b40fc30d52fb32621), ([12512, 12500], 0x65fa14092ff62c708e7bdb281f3378e168d5ca1d1a66e8068d2dbc0d625875ccb7cb9ca4de14978e929c0f97e8e23bd1a07723e085a5f7d2d7fbf56595e0b8662d5cb99e20bf038d5ac4c19d27950c81dc39347d700cf24b4194cf4dc2871a64190e99a889ca62227b962d4ff1923f8fd3e98d9a4c3ca4c83b9c6c18807a00d9b823f601cb5fb8822ceb12c34fe8935af4eea5d827e0e60699d0d80bbb90eb0c04ca6a5589e1a7ee6cd7cab732234899bbbb189de82d315579083e80dd396dcf263996bceef08fb4f4a856db0e130c2de53ca4df995bbbce1ee67c1d886d2c69e9b80f4e2c83a5005c2537a0dc1208f3ebb8619955a4735cc6345a9591cf08431ff7b163e8bbf2bada20d1667fc55885093732b15c16da2952c23ddaaba225aff6b5faf8337e5b99c495fc6f93f372b487aaa3b93909f8fe9c6f83dff228932d15c709a6064f420cfcfc3871c4a8ad764b9f39a18395c13b7d4d39b0b7d68d2676fc75852dd6a586470d16f3e4157f2e638bbcaa1aad404ac2de9e0363d33cd524109176f540977bc82912b3c68a42ac426ba6f6b61ad56b53b82284e34994a0b7243a17125b4f9167b79effca43cb8569701a03b3e744df56824745b4c29383112cdc694c3662f29c5711fb8f60b27830c3937f283c614f385888d482637dad6db241e9f94adbeb6829520148e7ff926e6f092bb5db164aa1accdf3f11762f5abe77c1da693d845f626756eaef5a37a1b46c3f6fd047c64ffcb3e6ed8fc6b17c47a351edcc5f857eb73385891de0210e2e8b058b804febde5182cc1cba6c74b3807c29310965e51d3ae014aacb41287ac5d891eb288905291668ecf05f5d88a328f06de376436d0aefc3efb4c3f7968234116c6086941190dbaa8cafe29928048580c1e5fc4cb06ba9e2a6d6b5f0b84b73ae6af933de88fa82d16adb3556411d7c430ccd2675e4f3dc969435f5700e489af52548d1d007d1245b222ddf27fb3a9ef07a5d6aec30d5b71aab10aaa8195df1cf95fc8c7833a8246c30de0b2a7f5be9abe20695faf96a9d8d94dc143312a92f62568f77ebc005c5f20e9601d466e6480cbacddaf2631a95d94d49523080d617413048f1a5eed94e961b778e4446c3baea7d4b55029ed8e2d7e925a37e86564a5324b9c5fc1747d46cba6105afb9e254ae86db68d121538dd9522751970e4d2f6d0c88f3977e1aa6a41ddc78b1bbce9a59582023da96bf22e026aa3e21b0698fb60e5e70faaa30730d7cdd8bf97c1f136f59559e528f23108cb12c7f8d2e47ebbadc8b10cdfb6309158cd70f25504ba91d9d41e1a881e8d8dbcf94734d9ec82cdea7dac168efff879f14c0c6e9cd68d7a68ab78ef80e7132e286a341053a2ec123e2f0b75bd02385c2fd9645c7c13fd08b5431d98a6c978c9e4494f788c6f44b5d15a606559d69663665be7e9f77bfa1be192a85e5574e1ac15c2116c9286c64a4fe82039b3088d20a2e29fb93516bbaf6b9ac110216ed8effe6cfd400a78d3f34ec9bc4c1af74d5a1a7852bd7057c557ab2b7067d3cd2b9115cffb751c8b635db7dafc8b1ddaef3ffdd18f40770043cd030d9773d315e1d875ddd2e599bc13c555b6c60629bb72d553427b7e6a977f5112a7ab6255b49cb6d1af879818c78d277e921efff20d84ff5ba1af5beac8ab9793f8ecd5053aed2d944f4bce03483974611438ae952f4664ba769f38fee34bdafbf81eabc3d72301dcf33097ec47318b4c248892cfd573327aa24d81b6a19c50875df2e46b57f687bca9726a99939090d0dc9d9026e3341c7557d7c6cea37fe94870fc35d27952af2d3ecf728ed5b3ddb1db730596abae99c46940c173b0230b7cf744362c2e9a477632854544caaa7dc22e1d1b1a8b3e32b2083fcc4f30f4beca7d6c038dd15c64fcefabfed792be557308306db806633ad1e7aba15e32319cd57706685072ab7bb14541c5793f371924212c3a94e24fc544261708dc65f3667132e271cd7584de2ded16bf8d77e1c3961e8582308d7263025b3f67d0cc227e2721594e3c4e0b43468d34d2625012b72d2a0dcae44c1f12670a4e0f6c962e5990450201633b3533778f0fc9ef43cccf5bca51a1d4c6da19ed9d69bffa8c38da22585b87c8069920f0f90015891b475fba3498f5602e8aa6f9f6e9ae46c9a2b4ba8df06efd0f2031d4c68d8c39e3cf6bab8247838a06d0d3be800cdc152c07b7c4528709740d2b934f816cfdcd83ea425725c5d5f004ea8fd42c1df4f7ef13ae980cd4105dea7fa27eda3555a5d0ee6d588c0df8226c95d0f2f913b3fad4ce40419be8270346be2f9a4dfb6de9079ac4c1d586f9060f9ed9c70f5d8d9ce5f9951f9fc3d2773ce508ac3ce716040b2518a37b08c1a48216cae66f92ffcdb6ee88de5e427dec321caa58e2ee1721266d6b0ef10d30ceb252683bf89d01a3f3a5991f667d531d6bc4af6480d0ad698482b2fbc15d4f9dc4ac2be4263481c332683cd43df677047b9860c4c8702a1c01ca0f22fb671a2ebdb9858e817e9d266ecbac7904b35ae761f1e17ea991c8c1b1c1401d8f6bbb352ac15b054a5e083d03f6871f927bf14ea3435c4e283d76b553ea170625721dc7095063b13d3e439fb846a4ed12475bc0ab0259373ec494cc2d2fb25b2aa7d2c5b42c1fa6d694fb4a8f1e77982f77e4ab6c14499bbf7c476b5e771bd2de28b52641cc5fd1ee301723b17dae8f49fb8ae5cf0255d7eb3b34740e903ea802642c6aa0ee2165811321a23628262907e0013cc355404910b866c4dfef73e320d9e3eb9331c7e42abdb0d9f800ecc8eec5e59165bb8700f306d81df613149f5f9b3044792270b56a2517f8d6b8700b8b4f0862860dcf3adbe14cc851f3740fa7442c942f23412fbe09a93197b74222b186e2779c3e0d0d4a24789951124344fa0fc3f66d7f8e5a63b775efb4624c8b98f8c72ed88b83b3cdb5dc57731b19efb9de34a8cfd4a89f95ece5e75d01652b37b92d9f504f40c0d65e7b16d5dbba4d213739f303427d55408e223e2b2c0efda698a90cdcd87e14fdcb38296f50c3b603bd90722470955f6b07ef0a0e25dd6416cc5db4a748e73fdc432a0ee044528b9058ed19226a3593e18e90c9891050ecc57b0e927f9389b40fc30d52fb32801), ([], 0x21d3ed44650a50da930e9b09fecd16f93ae5da20a1afd66388bffdcfb897c7e9d69c4d1b0008cf65a0341bf3d2e6f7702375e16996f03ba3504254948944059f67e90f871880c357f8945f50fa6dc298734a041ec9095a42efd27c79537a54de80c64d584b1bd31a1a7559a8c42a9f5a17507006700b37164bbfb0358c2f479a469793313b2190b246662bc041908ff8c48daf5bf46915b20da49c0b08bda3fc995cb9a5fb53f8c9e8c7f5e96ddca88ee876f49e4e19e9e35209278ec0b0b9870db44c2bcdfef90bcf40b427287671c6ce27662d6a07c5611ef9dcbf2e7e2370b6bc121f00b910d8f8a50deeb936006539a67b37304982ae085428687424ba2b626dbdf0aacc2d28dc26e360d8fce563834eef588e358495cb48c159af54c831132279e1176002fe050bad13142841840af7f0f6eae9d897ed37c44068addc027b8ebfb82aa958393eb30f51d53b7439bb556bbfb2670fbc647d36daa47520cad6d425a66739c868c6e380c6a9c6971c5c3681e327e751c826b759ac4aa13fa13841f569432fe4811287c02c0c490a14f18901cf19b642cd333a5a4af49a166b1c8f62d2281f757fca9490f70cf75cab6634310ce28cdbb8958b150290126b904820a4b5e165ae86f031a400fc90e73ab291dc112866213c6e291c7a977c73c706ca28b65e0fb465e7f4aaf4431a40d289a9459ebfae29456a8f139e818804f487ad9d89b470129130d59fd87905502251ea2bf1e49d53d24f7cb6b32f53cfdc4720fc6ec3fcc4842e65e4efaf6dca8f3293327c2bb7f0b63aad334e566225c1e1ad69cfd0320895c66193024094ab6c20c2ada12f2c8b510a6f3643fe9ec3699d0c6b18d755e55113e4735f00441912193ff2a047d561d39671d96e9dfd20dfd53bab1a7703b696883b590cb4afce0ad6b56c323a2c4cc738f6530f0f50343a503fa8e487db3ffb166d0e652af2508afa68cb26d34850ed344754209de48cb5f0182e480fa9383f7e514b0a89ec5517f2d349622e0746c745ae575f0d89f3fc0e3a8887fddf3ecd66168d570fde13c8b34a301a48dbf0cabffbee624d1a3b61a4b5fbbde0dda21bb8395135f0e0444e1a133b08eee6cedd18f6b68d4cc36c466e09551f55fb8453e3b395a51bdaa23750e94a931f7e084f50df8f58fcbd38dca8d6a40b849bfe26580d88113ef49a64a7b51a7af27d61a0fbc00982e9d4958be4e297fe02836dced0ed8d9ed4937ca59d402f4ee526d50373fa2f9eca90213ca20b26b11391f8b4dea44ee82f29dea34006e5926b4b1e708a317e0d904da67ad841c1cfa8c3b645ac1b9fd925d5e6bc4f38726c5d72dbec51a43de0d9779e1a7818f6fe91e5d3c049fdaf4b6708a09e4b208bd981745848ddb02c97ead27cd4872484ee7c8e70668485f1a96a167bde87ab6ab3942a2a1b75a44cbab13f641e8917d725e67df12128724af7b3fa815a37353899a909085eb673137c0dbad8f78c0f5b16ea58db96c3da82f9ad1fb49c8e79c9c6bdcf3e1fe8e3af1fd97cd005218ed7761e7abbee65f0098242616078f2377337886274ac8e4550e8a9944493feabc420a47948f041cef9bb560e1bc6136c99759334a1331114b3bd327b2309e3a660b93db9e4c340456a3ae57c0be72d8c4c92b584a14ed41fac91077e48f19824dad8e7376ffbf5ea4a47a1aa65462ad792e5726443d1d85102d01b2563eb8bfa2a7fdd7b2629a2d8e87217a0038842609b428d7ed581592546acbf6bfb8b705d1c3c0c3f333e8853430f78988f0e389e2c9a15487090c8b76a997f0c856f1b4db3a3da5999f11cfcd37db0d7d959b031b54d836e94a8f6104f4c29411640acc711baca96fdf828f669ac98fe17fa50fb2dee1022aec7fce73c72160b407c6a51ccb9c5490a9d6b880fe1ff84b796f5c26effbc3d0e8bdb0fea429a25cad3fa8276fda63e5c312b0fed6b5033a922add462d7d725c53bec284c506250bd4cede4755a4c4024784b4955b67a360d7890eeddaa08e2978c3a5067d2d681c88fd19d493ab2eb59a756f9b5a4a72b61ae5dccda2b70c69a1223e9ce5313b817c13adc64f0faae2fe922f6da79325b31310aca2109931955229b663ae1b994d5772fda8e5c8fa97a89171ae85006eda3a17695021a410254461270f6d81c188b500c0fb517902dd467e323e08bbc5ddce4f77b1c040566c6ffb3fe9aeb16ae060297c95f048cd7b3d88877e3e5e45219f2ef51229fbfe1665ec9aa7c1add23804c349685c04e91105058d0c71b354a581a047f00dd6926ac411bf150e19a7c832815afaa2a1d1f6a49f88bc5b50b0e7f7d2ac1c7316431dd7eedbad397edbd0c0c7f94fe570c7d3da4f0910048b2851a2d4722b4724f0212ff2e5f7ac838eefcb775eb5b41ab537c0a15f66a6328c6cd6124bac4a342f9009ce8c346e07155cc37f75033963a43f04e45354e0cc07866223ce4c643d84a30fdbfbe6498b2cfa66f41bf86b42de4adf8e202c73e4dca6db2bd47942b10c043d49b81929e4f1fa53e062c9369024c1d2ce818bfafd44f10d637caca1d213856fac1b4900019eaff02734c96c7daf024014e9670695c4bc495902946264a5a0465a0b9bcbd792e4c9e9cbefa690c3c4235940133776b3f760d9e58dde00a434a5e6a33efac666bc094a55a6db7c87c4af4fa26c6f9aa1d89df44aea84c558198362e23113a61912b51d22d72768826274ab07ea6d1ebf020f1e13d9a2cf88006fc0bb94c0dbc5cb376e2c8500b3cc1a79620e9cbe5a703dc65671f2abb8af3f7bd83f6c23c82f9a7eb01c0912c9ec5b572b6c0ee1ae902d33c68208d75fd5cedfc9771eac14219c8154cc6b8e62c8a3f48836a5c4adda41633a7c7bea61048ba571bf51e460386df1d4b7f67360a5db7e0f529c6384d0953ed736bf35d6ad22c28569c5d780e5cad4949b6f4d03e1895275d2e713d8b2b022385a7c4790f267d2dd5a933d3484f54c5179744de958fadc691805c850ea5086ab1eb85726126243786efed197139dd3dc396f8b0770e7b556eb9bafcf4e9617b0ae8da947f1a814410183bc21ea18ce76ddbc527d167f9389b40fc30d52fb326a1)]

def ch_14_360 : List (List ℕ × ℕ) := [([11048, 11040, 10664, 10656, 10580, 10576, 10538, 10536, 8660, 8656, 8616, 8564, 8560, 8533, 8490, 4032, 4000, 3968, 3936, 3904, 3872, 3552, 3520, 3424], 0x2180842480cf127f1fd31ac38bd323405573cb5240c0b4f28a9365ae20cefe077a03d88e7edef52d2fabde66891001531c108f42cadc34c0e0a36978b5722db9eb9cbf77fb03d6c0d9804c85d2f9edd2801f952f48734fa58f862ca9951142ce76da85fb1897858fa1ea71b3e0a885968369bd8a9bda43e4d74a2d068959469caec019af3ac1e55ce7e08a47835c4f09e27b75261f3f8222fd580a3810aafe3c99629404d67bf482fb4fe2dc942718223c4f31fbc00908d4c07a3b5525f9e3b5d6da1487510f1f07aee88488055393c442cdc02c0dc1d514723c83a1753098389f909d7a0a58d348d660f21690f152e8fd2c5e8da35f97066aa2da40e564c6d9ce90b6cd8106873ac85e8f80047d598680d3ebd496974c9afb6617678fc607b2d619b7a76edb7e17b6f8c42a04bde921b1459c516233783425e0606ccb472b70ac57ef9ec5a47080da2833ad7a864e7054c4f05a61b3c62ecf73f03e5f42d1ecea1ada9a8017b90a8ebe838001fbf5f8a4b0dbc3315f89af499c8d24cb0eb9cc131add147f1476c156da220ae92d15847dfd7f4dcc5b4e927c9b8e8197288f39af47be7d84db78274333b2382818f378d6b21c96a68ad4a6d138cbacd1a0f15e516b3367bedc5354dcf0e695cf6e8918ec739ed86705a94851ee3f1e3d5b4e6f727ac0522fc1e6dd237f8e425bd36828fe8bf36afed310761ec3a8fb7f27e15778cb930dded1965817cbf60e43be161b52f5e7e48b2fa548add35f126ec64b056afcb21916af2af54b4d3665364de37565976da0b140edbbe01b7efcce7b85f4964bcc80fb732164a6612aa70229e4599a68030b5418451a10acc3e07fb97fc772f0745adddb919fbbb88ccd905bd10b23aa4a4e849ebe66328fd44e3ce2e247f1c8203795055b1fb6b43c13e9d8b5ccb10fa2a65b382f699f55ccb62e548b15e0b9547ab35a2649a370dc2d74b3b26fc546f7189a885575b2b22b8377d4355d7654f71724b1cce70d4a0c2dfde7fa017904b6561768dc4c2577e42f3fc4005af58ff62c737ae7eaf6c3ed6c171f65f49909f05a6b8af340fac0c27dd4411df8aba4eab53cb7996a5ccafb7bf6c8a7db0c356c46c2d914a83c51df76b06bf1c88c040eea5a88545c0ec3ca5e851c45e198040662ed959b4bb558be22ee5e610f6c5673835629546c39943f4ed8a3db7c27766d890a7f6241ea8d2d7cad42dd173639dc372c6a2ef80686e5c3552265e422983b5583650980027067f4bcc717d87c2643696d2d9b847b204b2dc1146668dc6cb0e2b78fa25ee5797fe38380a239baa4900f0aad29b880854b9d4024967044afe481d3226a49784b3183de20f4288c17dedc8847b30e28382befbd1ffce7c45a7fabe5eb538552808bdee3ca3981e203afa50f51c93d10d814a531f423f038581be4eeef2e7bcb50961f80370f241fac410bee2cfc6985de145a8e75f9de37bf94b4561b42a408e34fa3ed47e1ada47c43a13c81d0254697f2ff1bc36680e4f8ca77b5436c9dfcd7f6741ac2f71c76a4e72483848ca812fb203b60177fcecc3e1aeba5a02f6b857f9c89c349ead5d83ebe012456402970896b8ec63839a019cc487cc5d8816b10bc3bf8278f0fcc8aa4798e6427134d47641c81efe314964bbdc36e5c350e9e7fb3de7ec9b29e19bd06289b46c68817fde92c055837a36314ffcddef08185dcc2165f191840247c42bd8769fdace42b66cd75258a6959123970ad8cd93f30ac9c2a8d02ff02b8bbe20ac694f24ba07282dc646915c07c6f20bb10d3c635be93b68a74d3796afa357660cdba3311f59db1043f8bfb9ca55765b81482), ([3412], 0x2b433cc7cd56dd009eaf0861c0407a99a09cc2f0fe7a47b7557c4da4e83fe57f2d1fc92f6f175c39965a16f9824e81648e6f4de3782a231139f0c4a4b5f4f2e52994352bae21d344038c0d1eae4284d5e927e9ac7e9f94af14a40493330ea4662442db97e9af28cc90b7908d2a9a3672d19fc012ac0159bf0d8437512d69345f40072694c00a81c64f849191c18207b6b5ddea943f470e12f4658ae5e858d6113c113007f90687dccb321dc68a0bf291c96d7bf59fbf9cea3545d8826ae7f33021e9ff01ede8fb8604cfe028ef26567fed0428a784cace98b9fcb30e3ad906596e51a09e2a0e6298145b4ad9abe14674ddced7a96ed2895475828c9ca7ef0f74309e7e0597a6f94201c992b42aa34aa9df01afda045cc6cec6ad7df2ddb8b78274c0a62cf1d2120c37a3402112b5af9911da2d03dad5bcebdf963b6c4d50f5611e6478eb0c155d4a9cc2f07f2ee004589a5aa42f0223daa5c43589c5d8dece0213f3bc024752be200c1875f41eeb4e11e962016d5b7dc3cc0446e244a321c2baa3aab70e234480c5cafb3a695acde5a497c8d7aa7ae929660b5be4841f0f79d0f0b0dc14e6d694263eace72d667812ded9b3913f53c23fba8fc423d821c636ce4598c6b26661ae295fcc123307a1b48bf8f590a3aa2dfcb0c1bfa589534515a9aa46ff3bb02d2c6e6ed18a9992f64a489523f1a5c48318e5d2c88390b1869f3d130e2cd1b722cd216f060564caac8d24b3f44d5b63f67b1fd5de10092fe37b446e81046fd009dedb42a6a36a3ed62e6e541e33024525f96f8caa13cd7d57f1a71cb10ec90e91c33bbc3766290e11ba7eea4e7b6cb0f09476bfa9ade43aae4fdb7899fdd117700b7d4c1c668ee15f67aa770ccb78995253ab0fffa1e8a9ca6e4307f8c44ee361d69405517de6a0ba092071a8b0aebcdfcf2bd45174d39abd7e2e6f37d098f357d3113beef973145debb3b37186b2c3722aeb0f43d57cf18c4d0d8397dd3a5df1cf259c2f547a35b675d53fc069fcd4f4dd839442b82c5cf24d4c1c5be0107da43ba0545d525f4d7f9d1447a59b70285d78e134c86e03f6abf4260ecd645a12e66e74b3901cd197ca8df75074ce0024bb0279a92f9237e6b995847348aa87c5d0040ede2050a6e54f754840fd31448a9b9738d20744b614035c8cedf30449dab1efd80b4dfbc258b58ea78bc09afd4bdb2a6155c267fe83ac026f1e8085a4be6d06620b0cf577c66367ef54b67763bc952abae7c4c1482ab6fd82b2132a023e17ee866ee8efa359935bf947aa1d08549064715447264597287cf42a23a17b2a8e334391371d4bf73b39e9ee63f28cb6457723367c06af8e970df4af7850635b49102da41f116e7d36342ad3b643a1b3d73fadb118b000508803c9da337b8bbd7032c2c3cea50466a40b355f864bd1dff0aabf7f5f760732905c3119593ac9c4c640e63124d6af6eae1dcc1a518984e34b8d586ee2e47da5d7c45f05e959a025e48f03446fe7fcf9cc94912a444a109e80c93a26275199ba87b49846900a4a959171e902f5c046de9e5892c5d0a3f60fde943ff948f438e6fba6b1eec6cb39f081094ec554db69c98f99e089709f32ad4595fe4630e3dbe75077862ae8a7e42bfc8af5b9b4a0f51b0a8177509aee51e5890948422d8d261909a6bed1e592d18899f653b83214e4911b01bfb25679a34fd0593ea09456842233646c26ba330f8158b3559536a5e65ffa7f1dc02ff43800a29876da2a37af48a72f66eac20a9a9e6c938c21c1b5f0c6d308f047484e01771468a24a348f9f49efe37f9300cdf5044113da23a778b502e8e9b433681771edffb2868ecce73f8563efceb179d252b1560a60af3678af2645cf54e5609fd57d228b319f13069a37fd75f5bcb710ea16df28ae6c3f56f047f836847a2bc7e45eb534c7324a42081f6e2d86c6dcff95b4ff4dc26f451e7e9e78e9dc8a9a6478f5598cedd002d87449ae23dfb8b013a2cf6e77b22214617041125b6a9e1d47b68c84262f2e9f3cb2bb3add781bdf7ac8e413f75a45889206d774b66a9156db848cd40c3ac8adc0d84395b0e220ebf23d2b0239bf0dfac8ef6255de0fa866946dc39665d44cb9ae9b926a2350ac30203231dafff7e186d48bfac1f8fe56b190bf2af77ed55ad85c78ed3949fd03ae8e1fed23e2788e5b902da79211f8281a88925b00e98ea201f6af317bfc92d0a8dd0544161738e67ba76e252982ab40d719dc23a6571a7ae93d8e626d3bf49c32bc2619e2c321bbf15f6d103abe92237387f6e6842a453342a1df689ff69786cdaec41c4be659d9ac6285f61fbdb0ac5d98ae225f6e8a864856653229b700d43), ([], 0x28884e60fc3a3e8e95f141e54b3b3c2e80ca20cb0fff84b9bab1335b72bc4b94d94d2d4f029c21a0edd7ed4789a63d6c2379da036c081d446a4cad984173c3d645690989df775eeb7c663c0850d8202b273bb88f1fd9381f4b4012c2d48d5a69b2e7cd81b4c3abcd25795d9f7b066a5fbc361612b4260e63c430829da2fe4db8b49bf1a679c3fba5742a2cee02d65e90295ad08fbe82856bbcd873ba461f7ef58816f8a4d2cc1ce55018d1b66b6357de999d79c4424ac6db83e384c43d7ba92b58a7f5a9c9073a0260a218977e31bf79dec69847e410f17c8352807fb4e8f642c9c16da40a89ea546fabcb77b0389b89e9ef1d9c481259f9a8cebe05eb8c0e78b46f4beb81383b55d501ec4f61fe4562c1e0035fd56d8d310b09b325fe8706074ae6f749d0d04398735ca9008e6fbf60b984e548ba55bf11b117ccc7db1a9793943183e5a0c33dea3f8a78f18418d07a068e9c451c7437d76ce881ac00cf93ddca1c262fb436f88a8d9d14ee4b3fb974448b8aac621df1dcdaa3395046bb2be157d55f4a7bcfec42ba517dba0b0b37493136f599ad32d6bb5037cbda0ccf42124c05c531296dbff3f0eb27ce6ad0d2d3bc529297d09167ad1aaabb1f39306f0c0ac06d742c02451537d337da04d75beaa194eb4a23302a77392f3264b53e8ad4c908a81b4566d4508d487f0cbc172b121c9a6e29c20acd69dc1ab018225d65c076ac341f2e860660adbdec16e160d810d821a18c08799bc933fea20092a72ce65776fe7d4ce588e5fab887720fa2bde56605df7dbf6a095b37e212f981d1feb28bc819b4f992a19cf627df034a151f9aa54d854247f407b5795db2d6b5b98496bae6838154656caf0844734c649a9dbb5e9fa1f5e33b5401f8b1d2d0f3815c79899059f93b6713d2691e380c0018ce273cd49c8ebc10d18739abdff6c8688e0b12a403e73cf5aa2a392d8db9c90fc9653545b30687695f2e551e44b6ab8be9134a635230df47e3122e9cf6a582b1212509529ff39f0315d5f9919462fcf3056051feadbcc342efd80ab4f537fbaa6199b361ebb660c5b0c6594e95e22e52f4174dd3f91c08ad6f6e0930780b349fd900b9227d767e875ca8aa9bab83be620daa776beb0701ebf02266d584ed8380e11d2f6332bbd906a8a4917131e96b7f37e0da392aeb13fee3129a5647c4b8280c23eababb6abacd651c72286584872f1b04c8ca87fc4097f42c7a8cf7262bb6639c7fec0b97335a4c4f66e6732784de9c5db751c0fc6285f61fbdb0ac5d98ae225f6e8a864856653229b701263)]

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

theorem tf14 (a c : ℕ) (h : segR_filt Tb 14 6 73 999 L14 g14 a c = true) : Rng (fun G => 73 ≤ edgeSum 14 G → edgeSum 14 G ≤ 999 → NoCfg 14 6 G) L14 a (a + c) := segR_filt_sound (by norm_num) (by norm_num) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chain_14_345 : Rng (fun G => 73 ≤ edgeSum 14 G → edgeSum 14 G ≤ 999 → NoCfg 14 6 G) L14 345 346 :=
  rng_one rfl (fun _ _ => chain_done (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 345 0) (N := 0x95084d11cd691b506a943086add46769de61fc336ded89868108f63b312822cf431a90fe7a6764061bbd0be44d4b5c73e2a90955c940b5461f0d0b2ee36e99fb94b0ffb5ac8280c03a6feef561fcfb4d8725c2e1d9f7fc5d07e90a163d986f756370a92dea706420abeab83432901b3a73c5c8184e866ed18102967c06456cb8e3b8cba46f20bee29a439dc2e91c87a79157553de5c8988d3c0e6eadcb922092b8ceb1e24ef15aef766708388f45437b146149d1ab80d64c473b077b0709ed16159118ecb5d44d7f9bf89cc3466a298ec88e62d09cc5eccef2c46f324194d87ea7a9935b4c05287e006676ee24b11cf85d9c901841a5d2f8198e0480f04b75452f6af55b4b6fc41fb66d16fa2a8cf2698b9996160f20cac863f951af34f5e59cf01127bdaf9cb8cdae39a799a3b6d67ac26b24afe440df019dd9f9bb3ce9ca968d24ebe7976f632d2ee421f1b3a2ea752b681febee7294fc679f83cc7c7df3ea8091d2e965856bd4967657c41dd3764d6995611930a0687d6007e3a7d949d903bf7cbe56aae751b965d14df43f3e797f2736cff068082f825510ebad65570985cabd4f47e1ad636d15cd15fe8349007d4d79d0354af8b16c4074d00032cffe12a4b86f8f3e29d31bef5ee24acff8976440ee9060181ecda81c75be1c03e453e060b010f5ec69656dd0816cf740b9fb992f6fa01702e2fc1a1d0392b36879fa64632f47e7b5993e703364074de22137aa583a1f3583f84234f5f35c87802cf47f45d50437d59521f13934835b811d9675bc1ac866d512276df67fe02f669a4dfe6a356a42a07a3bd44dda545469656e8f402e3a55614fb104990fe5c8185e275a4f9276877a6028bd7eee327eae62321fdb664b337b9b6ba015a35305821416fdaed1e4e7cb57ccdfa59cac477b1125e3901aa9d4f05315d2d339ba9dbe2223b6233930622eb40c0627f85d14586ac7de4880776eed472da127dbae481437f89b2134568447eecbc7b24be3ec0be2b408cd0f2933df61084b7ad286570d1066d2e7edaa6312f845c4a659b5b32665f804bbb595e966306cb8275a16ab98d72aef6dd432331196561ddb52d33c90592111d5b7711ae0f3db91d2000ec5a165240259219d684bf418815714f614258ac049ee93d08addf68414687588c2fd1f22f13e286f7b536749a73e5f6e8f5aabe520e2845e2a71bc1c5a5ec18f216cf272c57174295b9427816cd045d6fa4c1f54ccb76729e8375a37f2e14d43caec87e71183ff42da83b4b29d5972f91fe9ed845018f87ac2e77e47f8bbc1c5f34641a597200dbbc02db20af962cf726584ad74f634104aa17fe42425efe53246aafe070fd08dbffff859351cf82b5ab1d24db97187480143540359a940d15716bf1a2c0581abb56f55deb8974718747a2aa606cee7b80692fa50848a88178ddbf2d1968d3ea6aecc6a4c567918fe82c8a6693e956b75bf3d747033153ea91bb804e67f0c5d2960a4455bab3ef5749e14d2079dd6b410f5015b7aefda018964e8637c934c19a06cb64fa226cc4e9d456ad95e3e4ab0161acb97982cc675d6490516c0f616f696e6e3c9484318082af2e7829631b29e8700f0e762ad06b312f3b1552da210b77210711a7a72624b5c0929d5356b9157ceb807db356a28ffc58032024799772912b12a72531ef0ead4ee4cbeb049d269380a1d09d2023276fdc44e12958fe49167aa65c37f9aee33cab02175a74e2f401597d453e9ffadaae5e4b4fc60afc629e145facb5434b3e78f456573b9f892f39830918f1c60a02d37c356b158c6039e122cb3a89a4e35c5b421b4af34789fdfe6d9419113ea7ee9eb3b310f863288d065608789e2fed542eb5963ae20e64420afed5e1f665ff1df68063a5eb558db7ae1e660b0705e2b8c12f546a6e6caa717c4720f975a3291576650603d543c6c99c2b93e64706a8a96bbc4d5f81e8b212bb758b5d6fa3f575fff16b86ae3a4bc78cbf70e3a85e954f4078d7177d6d6823ffbc23ce80f7d7f0b41e822696b55fde88a867ce06244055a9b1e0aa885efa1d5fdb3c5c08167daaaddf54c1f5aeef5c4950935a8c35f803836bd1be56f81c900d0d85ab28b8b707e6300c9ac5440a311dfd66629f91dd5b79773e132cc6fb4ea011cbf675d2b234db1555fe3b85897af7f433af8c88f0b47ca2fd2f01f84919215399badfa6552ebd13161d2712510b3342786fb8466657864b0b0403e57b2291827a0810621cd6d71d5e4b6c439178a977176875cdab7b741b6c194da755e398d362b53704b46fd62d75de18cfb5c94f117511c28195c8da71806afb12e53c7aca98d6c4d30dc328d59d9a3b6ba7065d1260d3e996d94ddb97da0b15a1202dfd559d88daf14b426412c43c4647c49a27dab7d1f28ccad325325c4d05918807c820b86ecbfead1fbfd1f1b1767ba64ebbba975ee74643fe2320c76b4f1fef6b1f416dce29cc48b0fb46482bd401f112236064b50aa1747fa9128a931b351c61cf5e9856af572f6e251da3cf209b54f667d07e4918bdfe585f61af47857f05b26dda94435636c7afd2bf525bfb054f88bdc5ee6515d0d44ce87a392afeb1dca7362837ab1ac17f625cf5593451c61d53fc588d4b8da2b74f5dbd75f53b4e352e68ef5e7673b3507e1f84822f732ac2f2ffa9a5b2b4a53b63eb77f0c11ac6d021bcaa3109a83e932a6e6615d83f1da7e0aba491db340e81dbaba6a4ac4d7d31c87ac6f4ab204abb98165de7e7e42cad871bf7758a23fd6552c0d772f9964993db14638ccbd8170d361951ab53e15233d4d20e5bed4b088af32e93241c2277202d7a3a3c229993183db59f583750b6b8e461f3576df9a523c6898f03b251f85cdcf42b7f1125b7d412ef9b64dfc095b411b73ac1e5b7878cef32931df20520f88b272da999c7199cba23c78fdf64201c92c8acfb4ec5ca30f837252796bb2203369e539edccbe811e149d636cf77db61b2aba0ec87cbf06a7d856e5cb9191ca3b87ab1e4a75ff363e8d782fd4c25c7e3df21d5325234544ccde095fc3005213785ef94d811787de4a17fbee5484c3ee933f3a6b715a2818cead6f6548d10112a54e3aca37a948d19421a888406f70b52606ac71116307826b3d56af4c0682845a8b4c9dd9af4a95d3cd95f28c8c9dbde60d8298b8fd0675aaefbf2c5645189d35616248f8ea823daa9ff8ab7d1d3160a531cdea4e3eaa58cb793320934a9a00289d20d49e91db6253f0f6a62b24f8a5054c590250a013ed1c8e22b1d3a83b5c268a93ddb1ec37b2d38c74420c0da744ab05056157d162d1b26575f9f7e12c35cee0e6a4db195fe05f4f77c3710a9b4624a9261d3b898c561a68adee317ea71491879e46351732864e25bf5e815e26c9241be1031403088a77245c0c46f7c469fd3ce4bad62518e33e33a66c3461dd13bd78334f8552580c5bff4c8156eedb3821ac89ef66327e8c219bd42039fae238bd25edf246c0808fd958d44e29522855c4e6acbce7dea3ab9967499f562626894fa0586f9a361e6b17a1259e589d2955b2b1834d744cc453db2abd5d4305e0990233649302f1bd9b2df03de70a086650f9c63d2420d600c91c0f35c04f280aa22f45639943d8f8d8830278a397e98e645a4b2daa75fd77202c01a30d4e8414dfdfd600ff71ea687d6482466f9502efae80be70130b71d4415f587b0eeacbc4eb5d6557b61c771da6a6cb89f148091dff5a71f38ab929767678499486b68940a3745907b916a6ca4c4c3c537cda3832e5e1d4cc71978723bb620a848dd9973d4c102b4224572e175a0b7ad4918e72320edc6f919dcf372f313f2c629f2780f59c90f6dae6c2d2939176751c32bd09ba8e6c2e589d88674ddb1a9e37140e207e641ad799943bdebdccc66b23767546fc4dc3096a36a2bee71f0b222edaa6c743c345bfc5a4de7f025e83399928cb0040248200ea6fdd6abbe213186a14393cae78c12c3a3a5903f1b1b16d6d80d1e8b9d0dfab11257314ec168cd9b7f5af1d998473ce09ff32419e9175a9b91f8a97fba5857340c92e4b4fc1a7781c850b0c9d1c584c0d4e60d3955e201cd5dacd60786acbf902c55d7c2b6be58422ae07ed0e8afebae2ada9873c29a2df22314b5185e61f348a9da091914cf625e90aaa81bc036a85f1a5e65a1cf54568aa2893d3e449b82a86386867f5d869fa227a54523f63c48b66168fc3cc18e9e25e4ffa5434a5d655103e58100279509d085c686de5c246661a3235089ecd438cacb93074e9aa033f48ffaead29e3637c7678e4df202ce90d52ed6025e7f4ff96f2a903080c87e8b4b53d0dc8ab39305fdb3c917cfa6d31aefbd25b5f2a912de2868093da9c915c7e27a5148939d612e00311b8d723c048ff15d9984f0f5ac0100fb51d1a22d271cbb8304faea88457a9bc366f687e41dc047d449b39ef7e1cd8f379e7e95502553deca39dd56428cfd624f83a5d314a6451680794438916d1ff8d73a327b4dfc3d27841528bcde57c4644d2a3d81b6e267ed0f57f87fd969df461f04f4b30ed6312799b9ce20cb9cbe7be1ea52a01059e0192564867dd6a57a2ee7000daaa35ffba1bedab8793915df6e35d50e542bbde9d1b9c58facc010e341fab210188235a9884cfcbe09b2e81) (ex := []) (ks := [13588, 13584, 13480, 13472, 13332, 12472, 12464, 12458, 7344, 7336, 7328, 7316, 7312, 7189, 6328]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 345 0) (N := 0x17bacc4d98e1aafa97dc01528e81f322042dcfeacf074af37808ce8351c792af018ade62fa0044bab2fcf071e79e589c70931b5bf42c3d011e65946e4bf624c7f18f6039c19bb661edf31a0cd67a82ce59642f42aaa018b3b3fc0933b6e5a7b1a58eb1d2830f1272ca33b981ec78b5a0479a3c94ca183975cea44c98a05e0b6f40989a1a8c968fd9f1bee8497178ce1988a025568e573effc57348955708969ab5a5797a08dce9f60171e5730c301cb5dfeee4e8c5964a739944412df6542dc707eca324a840f124653fc27564753e52cad7298258f5f59f53bbc08f457eceb62ece308e13ce764a6b30e8252a2ecb4829692f72847483bddddefabfa731addcf6ad264921912fc1ddea1d072119ed52a4cc5a5994a629525c579f8efd0aff2902aab16d2093d8bb69ba1f25aafdad7899fb2b652471e3b551d16ad3d1a399fdc21eadb206f874418a052e21dadf2f21be38ba6a3f9b4167d3f749742a1bccc2577743f3277ab642a7cca075fc76fe416705b4e4a58622a7c179a692475e6e6e7b5d5e3d08da9e129e506a0356805a45a5d6cdd3fe1c7db531a1c432da8ef3d73831fe9b192398534506d1e00a0e652e0f162741503a3d7677971e9e3e6b21be5b37dabcdde3d67c3f620f0b2866fece8db636f629dafa33e3f09fa56fce397a39c6e24804fc1f14cfac5ce78b23425d01d134d08bdb7e3f9eef460f921d9d847b95365fa5dac986548c6b462b4f4de8e660b581c27944f00233fe26fbaa1c17e7b4b4853f55eccc46044182d68d3c388d02e03c6422da6efd2ea8d071338b24c4cb392ce5c32d7855b131a79631c708bbbde1e80fa97928d10e86266186a347ac46d159ea2741467ddfee90460a365e23819bb8728b4b55a28d3df436ab7b8cc5ec127cb9c6725a9ef65578f83740739720ff702a78d91b25a3732e888dc556743864d5381a55f7e3eb9cc34938966fb977833fa123506d6ef84f8ca5c8ee22d7259347f160e33e9be1cc5f95ba6f52ebcd3a408ad71def8dedb3070e1ab4c45f38ea13d9427c07f8b8f1a63bd0c1383710a2f16361f907aa87393c750af6dc9a2e36ab76f579b710ae49a3c19ebbb95d271c96abc39fb744348526bbf0b1554f1a5e31c00fc060ebbd4b2a3d98d8061409b374f65318d667630bb4b0693941acd65d4d5e5cfb897e0d77fab3463172c1d344034c3ab5fd2250ad1b9e8a2b6260917c196c62eff0d1defe119be299f64cad002f265bd5c0ac9d1c4796401f22c373624404970d304515620a38b930f09a6a503786b57ea5d5ca07d282fe63c4e48fda841bc17b3cb29be42e3385304758b3ac70e35949341d25b00b94c21fe273e606a27b9695b90827595b87279989232be40790be3b794c75c6bb1947961a2a5652472df3db731ad55bd8253543bf9ad426b6de5110605cdbf15ba0f7833d19da01f5fecc0e9d4aede4ac13605933b56f932dbe27b43d579a529dd7872df16c95ff03824a25b88e9dcaa77265050b71d6fa0b29556eee617044466ebc3aa2436da26481d4c25734d9d9ccbf0194d6555c601a16e4d00aced5143e87227e8ee42a361358d4e0888f899705070ca5a119da8122e60552fb1fa1e1f29abfe4746a6307f65896b4dbd7d33a0367486fc840418b99a8c8915bfb4f9bd5ba4304db22efa04cf11f584569cf40b9953c235a6824be30a0c7e43df2a05d4a11eec1e1744e936c7e9ae969d0aa0327bc0f5ea650d679a46057d4e70b1cae7c877a108b640c2f7adc4f18974a52fc8916852bdbf2d82f33f72184baa9a8aabee3fb9a1db176bb1c8fe0a25c2a02a27a4075673eeb199c60ff4891c872cb8d1a30f3450df0167199a4331c2c7b0a786738641e00c192a941dad888c83e9ea2f71f9275329fb96bb92d7557d4377bc56390199601af4489a425d9fb57ef6187d8065e9c974d991cfd9fb5e006d22d3e6c08a44a772d7df6e90cbff0330ab07506b9d5f34eaac5b2e5139fc0cbaac33ec1c07e7f4e9f5be49a9bbe525f7b22af3993559370a07ea244719fc64cf9e6147c3be24ef4b5c90b6a5b64c05fbc171176fd84496b54d414f42566f760a1b331841299896008ec2ebb92afb6182098e46446ffd979256de96c5cd3947806a70ab2b480f0e495a95fa3c18d1504fe0231c2562c8cbe7a2f1f35ffc337ea2f1a9ff8330c4322bb8bffe8e70039ca5db2be9ee41579a2acdf79f7e57977b76f4ecac573d0b6bfd9fad2e3be7cd3e68564fcbc05e3094964ace43b46cc8bee1b58a8ee14b0eaa429b8abae13c57061856b44ad15aefbf239464218d7a10176ee5d38dc2772c38d8192a79cb955a239b160bf6d9918f282da7505bb1ad87fe80dc397c48b82e8ccd3f334373940988cdea89ee0095cef298b12d94be8ab51e80efd679950d7da5645ad31c072c79512019bd7bbf6d1ef1a9d5f1d7874de49fba205784102319fd7996c4b9e787f3a7df8e42eeda433e979d8a88abc90146a710646fba8d3394244a022b8ec975cf59a6b74429d1b32706d7f61f09188b8eebae359a2d8aa003044508faae7f57063a12fe569a94f05f0b8db7991d7b53a1098a034e02ab12d4d912041d359c4f883f21516f8970d11d260b2eedd1b2b2acf10dda67d0c2efd2ec7de1b7d37082029615e7e608e977d79d61163816cf2c0b38122702bae3444c76be145e46c1890855463654ad5c81ef85da721eb8e45253b86e54cb21e7c4397ff56fde46e7001fc4f5265475a53f4a8eabfd1416cd42e87d95f38dd9612728496c8e0ab5ca9f985b2e0dce311fe7d86bc5620e66d4262402de780dcafbd7929e114331b4a9fb2ca219f034ed42a3cb288ed5bd938c920dbd26a4c899830e0a4e0c67d63c35ed61f7df091712da9384bf71b0f7b98c074c775e71be9b44eec2da10fed821536cce2fdc4fddd005a835b9eb19984636eb0038a3c56e5f5a51ba57854ca9f0cb30445c80ca58783e511b67548739585cc7fc76c0b038c338774d8f04bb46cb3a2ee41fc7d52601cf0b3aa18a197b29742798765bf1f43bf67819bf775a20510e5910feb08862a9a84ee33c99a8fd394722115375cd395f1cdd0acef02255acc0009a7fc3c433324499f4ff28761dab6edeefa749fba28fbe3d0b172ba9840b774e1e448c889742c3c1f278e4a7aae0c6724c1cbd3de75d6e114314bf70dcbbc4e6e49d7e2a72fd93ad61acd9ab91296340e4e4da9d1615be3802c021dd8b33d5637010b7f5c6a328061ad68f440dda75a3873bb32c7c59b3974c118626a8c6ef51b1b997a6ea1ef8b1ec91a588a54663827291d43cea26b4472c21db2da1ffe66552e320600b3b4507b1a72a5c14d55bb64d814ac0e69bb3def38983ab051096e68c9d4b05621d4b6d0fb76f13982a585f413c3ac74aa2bd398a064ff181147058cb12ca484c7b137787574db66317c6c93bc643e3c4ab3adbc010cb38703a51d8c7470cb8b5676e3bc7dc445106e39f58e12f5994cb409d51448a42b7d7bcb38b95645de936bf88fb3eecd52302ed5b3a084080fb30ee2e316739b54313bad81d381f24e008f9df5f25c04aebac3d9203915df6e35d50e542bbde9d1b9c58facc010e341fab210188235a9884cfcbe09b2c21) (ex := [13588, 13584, 13480, 13472, 13332, 12472, 12464, 12458, 7344, 7336, 7328, 7316, 7312, 7189, 6328]) (ks := [6324, 6320, 6314, 6293]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_last (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 345 0) (N := 0x38ac2e0496008744e22f9741d402fc908bed10829e94d81eea86ea794678e3561d0ae534f1cd62dc1fb113f13369bb293adb4971f927d2a13636bf9a715c3c264ee5f7163345ac5b7434f4c7317ea420978f1da11e12e79400371b1f533c31ec298532a9a7fb05bf32560f36f044e7ab129a489444f8839056d083f186a5ee19643258cad2bacb39af67fcc2424e9c5b0bb319343c84f16896ad661b53cfbb9b726285142ffe3c45048b460cfa3e80a77c34a5948d67b6a2d76597b87012162a773c2023712d5d529415b3c6bf75e961ace917cf3876175ce0298895ce49451fe9e0546d31733427102e8b46e399736ae8aa0a6d35f07ea32a9471593d9b5dac5e88f7617a65a8de20be41368e27ba5f65b733d291e8f9c65b73b68bfdf04edf60229aec26a54a7084f24e3c6e7123d80e2727ccec63e8997615ec67461f3ed816905fb590f5eae445c1deea3749958e373732a87dd02b71b9d335c438b4eb78bca736adfb27cc9e2941809d4adc106c2237ec6b4d0623897f42e9390436f15fd6716a2e7a5eb11a1b1e445d7c9ccb3f23519ab6ea7268dc9a62d9a2ffb7050686928ff34ef4eedddc8c97e8720e24cecb32f1f174fec0eb40f392e7292a36d913c29a0dc7908b90058a783e6faa7098ef129d1a3865260a9d5ec8929021b5bbec58e4503d2743613337e14070cb3cedb3a1f404992f133844645ed90347ddc46809afac5539126aef7802b2d157f670c685000bc887f50fe5b521f56cf6b03b2ff41b800976d1dc7c4c2ca93f94b5340059b7ab26ea78ea531fee4c256ed8de27c5ec72bd15465aa65499d17e6855beb23cb9292c51150dad16d814b624fe78b1dc03f3049b0cbbe542dd444357ea81df8f89c10c59704a650f53645cca95c5ab6f82431eeb40a8d5ae1534c0ddf5e65d2a396b5b1fa4e1acb908ec71f33b7c4f73b05fa9bd47f78db935576c36028f7d44220169a995ea219792914f9586a1d88d8b615c7039592c199f96c274a7662318cfac7b5075e4f4a5f045c194efb81fe97203af3884e3345aeecafce41741f67c0afacb89dfa7848ae2ad333a5560f70b37e75ddabefdd52c9e4d185f73c4e8da48f7bdad1e23ea9634ee5480b82e8392420e14fa7c01afa93f0478c59e0ee39d9ce6afdf4fb1d4487eca0078c30f8e676812bc51793e25e91e6111a526a45dd967b3840ea1756297d1db0db4dafbb17ba6c40667e6b2d00da6809154d27afa3c57c9590068c133e8016ab7da755dded72ac4339cc428629c522c711ec35fafa92404f1e3c349b546c6734bc8e0ceb7fe78c0b86c5f6632909ba0d50afa0e67b1a1154c4639251266dd724c0039138f811318885676225e86e270c54a6702228717fd64e1ad787a829ee09f7f5e68fc29f2e66afb085ac9c46be1031d6f48c0ee123291a9165e552e436dfc1635e621c5b78727c8174d8b9b6d68a52f1e9f9038c36964181bbd6aa7f951f071b6b73dd420b170d2919e9b2bcec1d119e0b24054e400dad709bc03dfd1719dfc499f82ebd393b209f0bb29d71f55bc3b8a158be46a442107c7299ed77474b487962f212791151104ca3a15141ee17885204d08224c1de76170fcf823ce4ebfabac2e8992c8a4393f944582f4ad31b14ecaae76d700bd4b80b7c238a20c00385625ada4f1ae4f0aa31b8b10bdf645a48e2b38a22485611d2904564be5e1f4513edaddb5bf49482df62c82629f94da5955a2cefb23091b7c2aefad2b2ddc7f9ae1147b173a304bf8c46833cc4aa195754b04dcd3ec5a438700604bab0916973c41acd9f686443b5ec8563294a7506277db55eae6ce64a87ae64d621a974a5452f0523dc6bf9f2007b885d85aea3dca6aaaf280661657f0cc744dc410f079b8ddcc98c084a46536c9a9b1c1deb2846a2bba1d4e7a2bff9594cd4fb61449341877fd5aea4aedbc85805d4b2a98048cad7eb9438366c1d735ca2f8f41003b15ff6e9064fa898863c0b8fd97723cf5bb5751598aa0048396232d84aca4675430c70a7e38bb20ba1cd06c3fdc4f2e4de77e7dda7ec04c39a23fe144e068fc270b59c2bb733be1281153dcdf77727adc7f3b3733196a97bf7e734ebcc0be03b783b5b8ff4d97e4aa55872476dc22d36847109f79270e0e346f4f6329dfa6636805cfe00404c0b8ba3182109f3603595a8383aa645f98625b89e7ea004cb73b0a9ecfb21fadac4c3a3e501f913adf929b7bbaba563e1f9c8e3ffe6ee0bb7131d7b09bf510d2fe398ed0b91fa4a7e72fe8593ce9a20a86376f01d4da0f93e7836b20ee00019aea52e80ac46fde05ff1914e9d85f6971316df03b0c1a693d37b2dec24ee6ffddffe637040aecdbd49982307c19c48492ecab17160c33c63cc977348f4d5defa3df3f0788be413e6391b13e529505ed6270392ccfdd137206c032b160774f63bccb80de9ac38b4961a16b1a7328ccbec43a1b701a3b6faeaafe9b5a3b315b03017c35a130d3aa5a8c1e7127e8a719be0c90cffece37a3d57f7845437a6ce95e48e357dac16f73d44bd718b84988b9a7dde6dc9523526a005a0134ea68d72894da8b66d5b8712420d231057d276712d4daff240a1dc14cd9c812a85e868cfd4a5fb4cfbcae974b8081914e610eed246530f9ad550e3af35e83ce06b110dddb0d9d52b222aaddcaa2fbd7274747cac6f0b5608fc169e39c096cac0f92092ad0e9287f52e1f953773a69c147b34c6d591f82f49e7acb60f1f1c34ad2d1394e127aef0b663c44709c177d024f6b52044f910b187932c894416ad9265341c640d7cba29ac9ef23257d876aa8cffeeaa94c3811f0543c999e743619db59127c0ab99609efa2a86d4bdd5da71e95b954e8439b9a11728c903539d109f2a1d1f0798ef519d36c5f6346a9edb2a212f356c10097d8b056407535f8a3a8d7c973d89927cb9f61ec43096b1bf1217bcd4b7f81ca92be99795d25f030e9537d179c61dc2a833641d141da3988cc24ecf5f22e670514237b6aaafc096f44f5b74d84ba7ad75adb2c1378b64fb5e253b3e8842ca1f33c2c67770b8f4415bbb8a1b00dddeb5c2c78c238a57806a61683f8e62f0e94912e5cd53ab1a17b169cd811aebf33912b9cb97fbe9dd85086745cc5c3d3e2751ea7b6d75a433639e1778cfb4fb39f267182f6b9004b3489541ed3529ec1f998d8bcec7037770a3770fd6424fd8650d3f57da2d16824a2c786802e86e283537ec412130347b424598239a7deda7c003bcf289438575e384dc39ff32d87d1b7a9d9fb84e91c75734af69cc3699f1b832182156bf910a412368e96c83004eb3b42aefae5c7b9557550e2f34d362bd772758d48810188235a9884cfcbe09b2bc1) (ex := [13588, 13584, 13480, 13472, 13332, 12472, 12464, 12458, 7344, 7336, 7328, 7316, 7312, 7189, 6328, 6324, 6320, 6314, 6293]) (by norm_num) (by norm_num) (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chain_14_355 : Rng (fun G => 73 ≤ edgeSum 14 G → edgeSum 14 G ≤ 999 → NoCfg 14 6 G) L14 355 356 :=
  rng_one rfl (fun _ _ => chain_done (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 355 0) (N := 0x14b13dc4ed58230125cdd72af8c80311e1ef5900724ef3b41d27522bb27cecc57623d90063f34fcdb19fff7981d558f245e3be20b9af506e1a870cf494e109fd831dd67a23ae7369b14e68fde559378015216fd9728287a7a5448da3af0ef4565e51b452f2dd688d281fa88e2520ec8e15fd393253d07c1823bc7ddfb5b931dac63306fff002b3180e5632b1c0f990b096acfac45d5692a3e16a21147efcf8e55ba1af62274c1fdc794234b8a32bd5138a1e43ce0e9bc9f97c8beb903a9383e96667f9b9fb7a1d4c640778cb3e9bdd6066d8682c715dc63679c3fb745f1af0e04ec10bda60a4debd8f1ce56e5bc1aad05542618a344701e6bd8933a219a88de1e5373fad736510c411d696a873aa572923d768e565b1fcc8e90d78f3415b76f9fc11c21f9901aa67ff5a62c31a691437290e7ba8d92008e4) (ex := []) (ks := [11872, 11840]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 355 0) (N := 0x9b0276767e08016278e57da21553f31a0289da5a6f24a97848ac31c0118b7b8dbe959a722734d37a0f55d12b593bc64d6abee3f1f3cbd7a33e581ee9f7437ba610d437fe8d40a6225fb87d564270511250445a3e69542a676db5e3073819d44c00b029b9a7aba9ef79d0122da30cc0b91c9704d380f44d947b10a866fa50ecf1821c1966fa46f107947196a56f3ff68a7760e564d65d75b8dda809149f97000f9bdf9ca7258b5c345bd5da5a14b6fda9c99b2e2a08d6b35a0fcb9e4c866d28d89a03cd4f2537b59cb1b3965876bc8d6624cd15ea7bb8ffa1433ae4300b2ad316022150567e4c5c495441b3d7cbc66925e8d854b233ea863ea0c29bfff5dd2b41874bf88ffaced2621164b35ef3709223007dae7ef3d8e39ac2f6e3b617775960a8fad420d70b8db8b9f4b6aa604903bbbcb36f15d50e67a8755c2b6a2064b316200db1385280056ca3e812d6434b29c5747321f2156cde6e11b0f7e587b4f02e035d77eaa19de50ab8ca44e3e959a8499f7b85e486d49790e086d0451824e03544fb9ff80525770912f9145d8a39985ca8a6f1bad8ec7b91dd67af1936e62e973907d54b35a8504276172cdd3afa1c885fce5169ab02f4e81326d54ea9cc06e6394bb4777fc854f09475fa817b0864b74486a9208c78f3830498c9cc6b2ad79b7cdc20d639e07353f3d8f554457efd35a253bd5a05b974140e9fdbff79e60687a89a76b33d57b703014e113975631b443902dfbdfa46580d643a12622682a5509cfbceef45f13dbe84bf4de75a61eca0142c689a32da6b859cbd214f5eb1a5747c9ab8ca9470e72e6c82db0b141d12237a60d7bd78202064bf013917552e64ebdf8b48d67561994078fb73c3c2354c91266531240517428fba4e96ca40eefbe163c57e9d790610cdcc7a5c9ff5c2c3e4d61b26074bc67fd0bca73c1ec5f327f90a9576bb18343a99b2cef5ca03b525981a51dc38f5329dd2a44d157b8fded8dbf8ed9cabe902672ead3d0442a92942cad8898e59b7f259f6e2bacaa6417036241bec12b4ad56aaadf2d034cff1aeca6fc3bc4374389d7267a3f8d92be4f7341c57be2a48a8be9f5d7f0b5971973c1ab1cfed4bd70c542e95391c8687c4bd6d9c8ed47471c72ee88a115e5380079162b1f10ce760bfa25f2ce241b384a0ee7725b03c05ef9bbdf5d93c621b8c4fd53fecaa922923bf7136bbbb6ea2f34093e255430be36f5e397efbbad5723b13d72654cc0907a301eeb004e7c074861617cbdaa409f8071920b6e4a30ef4573e5dec1be8b6c8fee778f8c16d360eb5fe2d4d70fd4aaf0dfc4add322a8569a43e9ee51bc3e8fb94a6fc6a3ed073a181bdba55717f0b7ee98b141df3aff08d5a510dd5d74732e969c29bd04524de90db40db0b7b2f77ec2f5b322dedae77cb700360d26451e1b4389c8bb0bc78b690bc432a36eb58fdf921fca50eda8738f4a089d41c68197da643efed7596bafd895fcde1d190a43c80c4a778c606ca43f1fe6a44bc6cf6d6ebb1e1aafcfd4caf2917b43f373a91a8e2c81b1f650dea3342763dbf0f1483db5b3a954ac6c4b65e142b27e1951c8bcf00bff64ef75aea712e4f4856e4e6e6b38264a8ffcefa96c6cc4430258724fa11a60c14b5599527128876abd72d089f5bf2973d458aa62a3e4e3eca9698b4e88d7f7299bb01c8f885d1b91baf6731f22283c9922edf8a643e9d1b47e7c629f130cd8259c26556a136c074a9e74f6a38b33e9b94228236103179f9fe166a4418011bd41e0efce8b981f57943988f96b94da633b51d995e49e1150e15ae801a20206a8270d244c65160870ea115ead6f75a09b84e194a754e22ee091e5759d653bffec5b86dcde9e5d57d151a77753dc4aa0fd5f034edeb193e45e2b1425053928a168dd813f183e86b27f809b6197459fe56a588b9ecb124c86251041bf082fcf8105136822421e3304db4191c5744b08fe3cac718850a71217d698a3a8897306d6c45da8d230ea495e1b4bbcaaca791d5417e934a8c27d4d52fe6d37b2c8a1db91a16c4471a9679df0a995a9e5590ba87308bcb5f85245d1b539fc04957f58e4e702b3165b626205272abd015911c02fa07aaa4aad384b3ab88f248fd871c348e8327a3ed1f1d3bc6dba6afcc3a78190481a72c4f545c14a3d80350cbffb144d37d88badb25d5959a2f63c9768138f2e44cfe4ffbdd0ac763bf048e20d756e0ae8d9c59c19507351249d63ff212caf87b273cb51e59eb65dd926bcd7559d52dbc36867137be65e5eaf5b1c8d10083b0a1c7bec0a218fa091f3e501278ab4192af024c13accdf9231e59ffd063ada7a9411acb77363cb0cb3d37583fced174e541dcfc1d05d2d63b1e47841749ff564295c5b76c2d79ed23561dd808573b38475008d91102681564085cbc010a8873a9254814ea0985526ed08eb5c0ed3f5a7e3a6a64f818a19c11aa0caf74916ba8b54f47e51ea2601e68abf2213a17f562c24fa83591facc736b54b11662acea27da67e94c3c90ac6600e78939af38ab7b5264c944a3f4f349904d19ef1960e5267ff5a62c31a691437290e7ba8d9200864) (ex := [11872, 11840]) (ks := [11816]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_last (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 355 0) (N := 0x2972bcf25e0299bfd2517cb8e9a435a8956e972fdad19bd5f9224758e835ef45a02898a3696be880653a1c686749e5085d9a9173f7a322c72fd763482632bd6bc71fa7fe825fe6a53e301915600910e022f2b57de43a48ee268a5244a3edce8839c4d642b4a4987f6f0ace63a9fa08010edb50501c4b06e271fcf6889ab66158cfba795fcc2fa4edd2960380961bccb53194d86474229d3eb597c06369c3ca182997f2d66209772c894d8a00431add45ee8253bea1579cd4769b339cb8bb2da6f8ea16ba591c89fd67b9d67e9d2d0aee5fef2a602ece628a88afe78cb8f8bc0150bf4421540edf946c4379ab665b44435c46985cf8917f42442a414e32e3657f2b45c5607511d5a44e400aa928e0eee81697928da62ed6f5f394f17fcecd2da440638c35dc18b940cd3c2fbce671057c48028050bf04a393b33c586982ac6688defc7fdb3a807e619ca2814e088c63415b76f9fc11c21f9901aa67ff5a62c31a691437290e7ba8d9200984) (ex := [11872, 11840, 11816]) (by norm_num) (by norm_num) (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chain_14_359 : Rng (fun G => 73 ≤ edgeSum 14 G → edgeSum 14 G ≤ 999 → NoCfg 14 6 G) L14 359 360 :=
  rng_one rfl (fun _ _ => chain_done (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 359 0) (N := 0x51a3925f122df9bd1694659948975fcf92fd89d7edd5eba4f8d5dfc01b028ca4c3ebd48eee8e8d459421636bd599a71e95d77208c224ad437311274087095ae9bad8c17f9420c1088fd5714b41eb2518ae92daef45a2cf65bc489fd83f6398f2720b31327fa9ce2cb61f3d50ca68ab294fab5a4043bcdb4552fb1098911130ad7685c8817d27e11880f7b0a5c2d7cf5a2fa2d85bd4d59defadd038fbe420e5bdb05bfa2d5f18de646f1800cc3a3781309a02a8a37999a84a3cb19e3aa8c317cb1f3da835fe0bbc480b05e57fcd322e3ffd38685c97b062b3f9d027162d4ca153f3335098be8cb9ae1297952e448a8a414b1f8904341e7c47375e9a8b860000fc689dc144b6fb7217f8ed40eb4fceb36d78651be59337ee4854b2838884f947f73db3065db91bad69a0e60e25a0f3363a160a7d97794396e1caab33c23109182a450658a0194b48454c745a7aa2cb03cad59c64658fec18520f90f7f19d6eae81326ae64a741790bf58a52a8eaff882e9bacf78c931365075a9328afd6260d8832fcf14b51ef14d81123f44c1c1c7d424afbca02a213da5b7399d4d0fc42c1f12b47d7f1b4f332aa0ec0a9cdc49ef73b72e52e664805af03d027fabd2141f7d7fcd2e516bce1d61dd2b829520aa0446b31daaa2d38aab0772d610e89c6e010e6b737bafe7eb31f5d22d1dabe12127ffce822ac52f18ab2adc568982c4966a236199e0f81464b0dd5b933112f0f63e308b8e650fc4748e8816dfef013beaefee275a680192dcaefcd40d7fcb62655ce45722bb63a231ef72f1e61955f262f667028a4d02939a821d9aae97972728f2d410130fb3d3f588a3baa0d4fdea7c9a1fd8ef6bf25df25b9ae18682835f7f281a279085e4926c4ce2c051eec75508357f0566fc1fd8db7a126889ce8ca5a6af4819ab4a37b5961846545983e06f4800bf28b2462d52f8ea5fb99cbdec19a29d8347bf9bb5f44397467f3f4d85db8656f43fe2dc880005d93c6c2066e6ce86679e0314fac40c874e77817486b7e02b3a60e4bf4919f3f2bdcf680e0c8cd5b5c3d39f15e9b3d564f6a593bc77e9d87c285544a6ce2cb3e2c0cc943ffc91b87a80a6380960b623a4de070d4a5b5147c5048bca60490783d50cff9a3f3cf07ecc92f4d5856146204c5c6e0ec9bad3f77f6036f2f13e0046eaa3e9fe7c6f8dfffcb2cd9ea7364eb798f163f935e2df9499cd8477c6bc241be03c7eb2831451090ac21febf9b4c6f40e6fa6948f8cd1ea16cfd55c402c53b9913a0bb1490b81a894fbc556099c1c49b080e701bf2f31658015267f9b054fc7b7baf2d304c7ce6973462fbbf5470a74c105e3d502ecb7cea19d36aed79f29d8f2b058a2f793fa296f2a3325fe34b6682fa53f78b5eeec1fac977a56552bd360aa1d92e2c7e662739ad35144f9f1dadcb6c51600f8466fb22c66fe9b88481f39c5df97723504b2b22bf9981b56bbcdc8e1d5c69706a22a4a6187a2eeb8e9082d052e6e752978a9cb920df07bc2018670265ec30ee74afaa580b7b5c3de2b75a4351e36260877e56e5c86d378f78d6814ecfcd2e6d9f2f43dd25864ea9151bd7d44921bcc4f16e4180207ccd9a8e13bddc1db55f354b2e209ba4ef2a6017180964d0f51c0b1bf9884b5ea687a3352565753b7158ecbcdbddfe92c4bb9deb5edc4662f9b1fc25d15b81e6c516598be06e69b914d695852421d2265abbaf67efc535c7abab45e7f8996f2c3233c494dd28236cbb06c13075192e9a660e6aa9f716a30031aa332e60810852c80ac7381a2c5e724f4b538e487d6972be99ba8c84860dcffc0366c61d7648a445534e2ff51d27dda2946b8b4db1c1413b99da86fec287475a57186c4a88019ee9f69cc64b27dd0cf26eae1b5c167ca5495faf286635940b6f25a6fc7c34a4c67e7e5dfa1168394d2ec74790c1e48a2c2b754f68f45eb72a507c887ccc5b50cdfd087e149bd5ac6a64f31e0694f27c1cc6645d78b46c73fc0680e8fc6f2924af8a330664d84e4382b61d7237d279090ea0cd795ef546dc1b916373592937e6af6026c69c9906ec6203fa87feeecc8f6797196fa498b290f3ecc145a5a80eff89a05dfddbbd5b96fb13cb1754dd31c6da1992a412bae3d47aba7566983cc350b5e35870a79e43d68512006a06dc211c2d8fa3ef4ebf1ac27a691f8394f43402277e7d4ad5ee4fe068ebc7ddffbec413eb2b1d68b56545de2530ef02a2d4555819c0297f0f04f19c51bbe4d7ad7e80656345e2376a5e456c2b2a96f7d7c72d0a85d423f4f2ba27265e522a5aee66dfa41880e36b22e0b84849282049a21aa4c92f5a86cc520f1bd2935d3ec8539a003a632ad68dd69b6432778a7ec7a400f02c6fb6625cd942e6c0b0542d9f787d1598f3016c375280fc79cb5eea925b4c22668c8bb9c7ed34b48e162adb86f4ea4e97f1b088522767d38bbbde77ea27b8575fa36e1a4e47125c5e82f783ee21853983606bfd48f1842b5bd74ec513e18dc76e4190c38df7b1e06bb7190ba5bc0ca10e8554a85990a4cbf294373f764c83c0ac47723346bd8722adcc0fe60546bd8fbad381f1d77dff91c49d03906482ba4b81e3e9967078f49edf74551eb5890cc0cb248c7a68ee9bbc7823cfaf1aed907f4f6ab7a6c8052ba4bb31748420d7ec9c450e15d3c9fad24902354b9993d222b49661b0f9dbbb25ad4e6a222080019acfef0d03462d2b08adcfc6d945730ae3069745d6a02dd3bab75d6314ca0f6993cd02d8383cfec02395830921219e397425de8ca8e06263616a4efa2f686b7b59a797b322cf7ce76ac66c6f438c577453df016a3cd9058ed19226a3593e18e90c9891050ecc57b0e927f9389b40fc30d52fb32621) (ex := []) (ks := [12528, 12520]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 359 0) (N := 0x65fa14092ff62c708e7bdb281f3378e168d5ca1d1a66e8068d2dbc0d625875ccb7cb9ca4de14978e929c0f97e8e23bd1a07723e085a5f7d2d7fbf56595e0b8662d5cb99e20bf038d5ac4c19d27950c81dc39347d700cf24b4194cf4dc2871a64190e99a889ca62227b962d4ff1923f8fd3e98d9a4c3ca4c83b9c6c18807a00d9b823f601cb5fb8822ceb12c34fe8935af4eea5d827e0e60699d0d80bbb90eb0c04ca6a5589e1a7ee6cd7cab732234899bbbb189de82d315579083e80dd396dcf263996bceef08fb4f4a856db0e130c2de53ca4df995bbbce1ee67c1d886d2c69e9b80f4e2c83a5005c2537a0dc1208f3ebb8619955a4735cc6345a9591cf08431ff7b163e8bbf2bada20d1667fc55885093732b15c16da2952c23ddaaba225aff6b5faf8337e5b99c495fc6f93f372b487aaa3b93909f8fe9c6f83dff228932d15c709a6064f420cfcfc3871c4a8ad764b9f39a18395c13b7d4d39b0b7d68d2676fc75852dd6a586470d16f3e4157f2e638bbcaa1aad404ac2de9e0363d33cd524109176f540977bc82912b3c68a42ac426ba6f6b61ad56b53b82284e34994a0b7243a17125b4f9167b79effca43cb8569701a03b3e744df56824745b4c29383112cdc694c3662f29c5711fb8f60b27830c3937f283c614f385888d482637dad6db241e9f94adbeb6829520148e7ff926e6f092bb5db164aa1accdf3f11762f5abe77c1da693d845f626756eaef5a37a1b46c3f6fd047c64ffcb3e6ed8fc6b17c47a351edcc5f857eb73385891de0210e2e8b058b804febde5182cc1cba6c74b3807c29310965e51d3ae014aacb41287ac5d891eb288905291668ecf05f5d88a328f06de376436d0aefc3efb4c3f7968234116c6086941190dbaa8cafe29928048580c1e5fc4cb06ba9e2a6d6b5f0b84b73ae6af933de88fa82d16adb3556411d7c430ccd2675e4f3dc969435f5700e489af52548d1d007d1245b222ddf27fb3a9ef07a5d6aec30d5b71aab10aaa8195df1cf95fc8c7833a8246c30de0b2a7f5be9abe20695faf96a9d8d94dc143312a92f62568f77ebc005c5f20e9601d466e6480cbacddaf2631a95d94d49523080d617413048f1a5eed94e961b778e4446c3baea7d4b55029ed8e2d7e925a37e86564a5324b9c5fc1747d46cba6105afb9e254ae86db68d121538dd9522751970e4d2f6d0c88f3977e1aa6a41ddc78b1bbce9a59582023da96bf22e026aa3e21b0698fb60e5e70faaa30730d7cdd8bf97c1f136f59559e528f23108cb12c7f8d2e47ebbadc8b10cdfb6309158cd70f25504ba91d9d41e1a881e8d8dbcf94734d9ec82cdea7dac168efff879f14c0c6e9cd68d7a68ab78ef80e7132e286a341053a2ec123e2f0b75bd02385c2fd9645c7c13fd08b5431d98a6c978c9e4494f788c6f44b5d15a606559d69663665be7e9f77bfa1be192a85e5574e1ac15c2116c9286c64a4fe82039b3088d20a2e29fb93516bbaf6b9ac110216ed8effe6cfd400a78d3f34ec9bc4c1af74d5a1a7852bd7057c557ab2b7067d3cd2b9115cffb751c8b635db7dafc8b1ddaef3ffdd18f40770043cd030d9773d315e1d875ddd2e599bc13c555b6c60629bb72d553427b7e6a977f5112a7ab6255b49cb6d1af879818c78d277e921efff20d84ff5ba1af5beac8ab9793f8ecd5053aed2d944f4bce03483974611438ae952f4664ba769f38fee34bdafbf81eabc3d72301dcf33097ec47318b4c248892cfd573327aa24d81b6a19c50875df2e46b57f687bca9726a99939090d0dc9d9026e3341c7557d7c6cea37fe94870fc35d27952af2d3ecf728ed5b3ddb1db730596abae99c46940c173b0230b7cf744362c2e9a477632854544caaa7dc22e1d1b1a8b3e32b2083fcc4f30f4beca7d6c038dd15c64fcefabfed792be557308306db806633ad1e7aba15e32319cd57706685072ab7bb14541c5793f371924212c3a94e24fc544261708dc65f3667132e271cd7584de2ded16bf8d77e1c3961e8582308d7263025b3f67d0cc227e2721594e3c4e0b43468d34d2625012b72d2a0dcae44c1f12670a4e0f6c962e5990450201633b3533778f0fc9ef43cccf5bca51a1d4c6da19ed9d69bffa8c38da22585b87c8069920f0f90015891b475fba3498f5602e8aa6f9f6e9ae46c9a2b4ba8df06efd0f2031d4c68d8c39e3cf6bab8247838a06d0d3be800cdc152c07b7c4528709740d2b934f816cfdcd83ea425725c5d5f004ea8fd42c1df4f7ef13ae980cd4105dea7fa27eda3555a5d0ee6d588c0df8226c95d0f2f913b3fad4ce40419be8270346be2f9a4dfb6de9079ac4c1d586f9060f9ed9c70f5d8d9ce5f9951f9fc3d2773ce508ac3ce716040b2518a37b08c1a48216cae66f92ffcdb6ee88de5e427dec321caa58e2ee1721266d6b0ef10d30ceb252683bf89d01a3f3a5991f667d531d6bc4af6480d0ad698482b2fbc15d4f9dc4ac2be4263481c332683cd43df677047b9860c4c8702a1c01ca0f22fb671a2ebdb9858e817e9d266ecbac7904b35ae761f1e17ea991c8c1b1c1401d8f6bbb352ac15b054a5e083d03f6871f927bf14ea3435c4e283d76b553ea170625721dc7095063b13d3e439fb846a4ed12475bc0ab0259373ec494cc2d2fb25b2aa7d2c5b42c1fa6d694fb4a8f1e77982f77e4ab6c14499bbf7c476b5e771bd2de28b52641cc5fd1ee301723b17dae8f49fb8ae5cf0255d7eb3b34740e903ea802642c6aa0ee2165811321a23628262907e0013cc355404910b866c4dfef73e320d9e3eb9331c7e42abdb0d9f800ecc8eec5e59165bb8700f306d81df613149f5f9b3044792270b56a2517f8d6b8700b8b4f0862860dcf3adbe14cc851f3740fa7442c942f23412fbe09a93197b74222b186e2779c3e0d0d4a24789951124344fa0fc3f66d7f8e5a63b775efb4624c8b98f8c72ed88b83b3cdb5dc57731b19efb9de34a8cfd4a89f95ece5e75d01652b37b92d9f504f40c0d65e7b16d5dbba4d213739f303427d55408e223e2b2c0efda698a90cdcd87e14fdcb38296f50c3b603bd90722470955f6b07ef0a0e25dd6416cc5db4a748e73fdc432a0ee044528b9058ed19226a3593e18e90c9891050ecc57b0e927f9389b40fc30d52fb32801) (ex := [12528, 12520]) (ks := [12512, 12500]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_last (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 359 0) (N := 0x21d3ed44650a50da930e9b09fecd16f93ae5da20a1afd66388bffdcfb897c7e9d69c4d1b0008cf65a0341bf3d2e6f7702375e16996f03ba3504254948944059f67e90f871880c357f8945f50fa6dc298734a041ec9095a42efd27c79537a54de80c64d584b1bd31a1a7559a8c42a9f5a17507006700b37164bbfb0358c2f479a469793313b2190b246662bc041908ff8c48daf5bf46915b20da49c0b08bda3fc995cb9a5fb53f8c9e8c7f5e96ddca88ee876f49e4e19e9e35209278ec0b0b9870db44c2bcdfef90bcf40b427287671c6ce27662d6a07c5611ef9dcbf2e7e2370b6bc121f00b910d8f8a50deeb936006539a67b37304982ae085428687424ba2b626dbdf0aacc2d28dc26e360d8fce563834eef588e358495cb48c159af54c831132279e1176002fe050bad13142841840af7f0f6eae9d897ed37c44068addc027b8ebfb82aa958393eb30f51d53b7439bb556bbfb2670fbc647d36daa47520cad6d425a66739c868c6e380c6a9c6971c5c3681e327e751c826b759ac4aa13fa13841f569432fe4811287c02c0c490a14f18901cf19b642cd333a5a4af49a166b1c8f62d2281f757fca9490f70cf75cab6634310ce28cdbb8958b150290126b904820a4b5e165ae86f031a400fc90e73ab291dc112866213c6e291c7a977c73c706ca28b65e0fb465e7f4aaf4431a40d289a9459ebfae29456a8f139e818804f487ad9d89b470129130d59fd87905502251ea2bf1e49d53d24f7cb6b32f53cfdc4720fc6ec3fcc4842e65e4efaf6dca8f3293327c2bb7f0b63aad334e566225c1e1ad69cfd0320895c66193024094ab6c20c2ada12f2c8b510a6f3643fe9ec3699d0c6b18d755e55113e4735f00441912193ff2a047d561d39671d96e9dfd20dfd53bab1a7703b696883b590cb4afce0ad6b56c323a2c4cc738f6530f0f50343a503fa8e487db3ffb166d0e652af2508afa68cb26d34850ed344754209de48cb5f0182e480fa9383f7e514b0a89ec5517f2d349622e0746c745ae575f0d89f3fc0e3a8887fddf3ecd66168d570fde13c8b34a301a48dbf0cabffbee624d1a3b61a4b5fbbde0dda21bb8395135f0e0444e1a133b08eee6cedd18f6b68d4cc36c466e09551f55fb8453e3b395a51bdaa23750e94a931f7e084f50df8f58fcbd38dca8d6a40b849bfe26580d88113ef49a64a7b51a7af27d61a0fbc00982e9d4958be4e297fe02836dced0ed8d9ed4937ca59d402f4ee526d50373fa2f9eca90213ca20b26b11391f8b4dea44ee82f29dea34006e5926b4b1e708a317e0d904da67ad841c1cfa8c3b645ac1b9fd925d5e6bc4f38726c5d72dbec51a43de0d9779e1a7818f6fe91e5d3c049fdaf4b6708a09e4b208bd981745848ddb02c97ead27cd4872484ee7c8e70668485f1a96a167bde87ab6ab3942a2a1b75a44cbab13f641e8917d725e67df12128724af7b3fa815a37353899a909085eb673137c0dbad8f78c0f5b16ea58db96c3da82f9ad1fb49c8e79c9c6bdcf3e1fe8e3af1fd97cd005218ed7761e7abbee65f0098242616078f2377337886274ac8e4550e8a9944493feabc420a47948f041cef9bb560e1bc6136c99759334a1331114b3bd327b2309e3a660b93db9e4c340456a3ae57c0be72d8c4c92b584a14ed41fac91077e48f19824dad8e7376ffbf5ea4a47a1aa65462ad792e5726443d1d85102d01b2563eb8bfa2a7fdd7b2629a2d8e87217a0038842609b428d7ed581592546acbf6bfb8b705d1c3c0c3f333e8853430f78988f0e389e2c9a15487090c8b76a997f0c856f1b4db3a3da5999f11cfcd37db0d7d959b031b54d836e94a8f6104f4c29411640acc711baca96fdf828f669ac98fe17fa50fb2dee1022aec7fce73c72160b407c6a51ccb9c5490a9d6b880fe1ff84b796f5c26effbc3d0e8bdb0fea429a25cad3fa8276fda63e5c312b0fed6b5033a922add462d7d725c53bec284c506250bd4cede4755a4c4024784b4955b67a360d7890eeddaa08e2978c3a5067d2d681c88fd19d493ab2eb59a756f9b5a4a72b61ae5dccda2b70c69a1223e9ce5313b817c13adc64f0faae2fe922f6da79325b31310aca2109931955229b663ae1b994d5772fda8e5c8fa97a89171ae85006eda3a17695021a410254461270f6d81c188b500c0fb517902dd467e323e08bbc5ddce4f77b1c040566c6ffb3fe9aeb16ae060297c95f048cd7b3d88877e3e5e45219f2ef51229fbfe1665ec9aa7c1add23804c349685c04e91105058d0c71b354a581a047f00dd6926ac411bf150e19a7c832815afaa2a1d1f6a49f88bc5b50b0e7f7d2ac1c7316431dd7eedbad397edbd0c0c7f94fe570c7d3da4f0910048b2851a2d4722b4724f0212ff2e5f7ac838eefcb775eb5b41ab537c0a15f66a6328c6cd6124bac4a342f9009ce8c346e07155cc37f75033963a43f04e45354e0cc07866223ce4c643d84a30fdbfbe6498b2cfa66f41bf86b42de4adf8e202c73e4dca6db2bd47942b10c043d49b81929e4f1fa53e062c9369024c1d2ce818bfafd44f10d637caca1d213856fac1b4900019eaff02734c96c7daf024014e9670695c4bc495902946264a5a0465a0b9bcbd792e4c9e9cbefa690c3c4235940133776b3f760d9e58dde00a434a5e6a33efac666bc094a55a6db7c87c4af4fa26c6f9aa1d89df44aea84c558198362e23113a61912b51d22d72768826274ab07ea6d1ebf020f1e13d9a2cf88006fc0bb94c0dbc5cb376e2c8500b3cc1a79620e9cbe5a703dc65671f2abb8af3f7bd83f6c23c82f9a7eb01c0912c9ec5b572b6c0ee1ae902d33c68208d75fd5cedfc9771eac14219c8154cc6b8e62c8a3f48836a5c4adda41633a7c7bea61048ba571bf51e460386df1d4b7f67360a5db7e0f529c6384d0953ed736bf35d6ad22c28569c5d780e5cad4949b6f4d03e1895275d2e713d8b2b022385a7c4790f267d2dd5a933d3484f54c5179744de958fadc691805c850ea5086ab1eb85726126243786efed197139dd3dc396f8b0770e7b556eb9bafcf4e9617b0ae8da947f1a814410183bc21ea18ce76ddbc527d167f9389b40fc30d52fb326a1) (ex := [12528, 12520, 12512, 12500]) (by norm_num) (by norm_num) (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chain_14_360 : Rng (fun G => 73 ≤ edgeSum 14 G → edgeSum 14 G ≤ 999 → NoCfg 14 6 G) L14 360 361 :=
  rng_one rfl (fun _ _ => chain_done (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 360 0) (N := 0x2180842480cf127f1fd31ac38bd323405573cb5240c0b4f28a9365ae20cefe077a03d88e7edef52d2fabde66891001531c108f42cadc34c0e0a36978b5722db9eb9cbf77fb03d6c0d9804c85d2f9edd2801f952f48734fa58f862ca9951142ce76da85fb1897858fa1ea71b3e0a885968369bd8a9bda43e4d74a2d068959469caec019af3ac1e55ce7e08a47835c4f09e27b75261f3f8222fd580a3810aafe3c99629404d67bf482fb4fe2dc942718223c4f31fbc00908d4c07a3b5525f9e3b5d6da1487510f1f07aee88488055393c442cdc02c0dc1d514723c83a1753098389f909d7a0a58d348d660f21690f152e8fd2c5e8da35f97066aa2da40e564c6d9ce90b6cd8106873ac85e8f80047d598680d3ebd496974c9afb6617678fc607b2d619b7a76edb7e17b6f8c42a04bde921b1459c516233783425e0606ccb472b70ac57ef9ec5a47080da2833ad7a864e7054c4f05a61b3c62ecf73f03e5f42d1ecea1ada9a8017b90a8ebe838001fbf5f8a4b0dbc3315f89af499c8d24cb0eb9cc131add147f1476c156da220ae92d15847dfd7f4dcc5b4e927c9b8e8197288f39af47be7d84db78274333b2382818f378d6b21c96a68ad4a6d138cbacd1a0f15e516b3367bedc5354dcf0e695cf6e8918ec739ed86705a94851ee3f1e3d5b4e6f727ac0522fc1e6dd237f8e425bd36828fe8bf36afed310761ec3a8fb7f27e15778cb930dded1965817cbf60e43be161b52f5e7e48b2fa548add35f126ec64b056afcb21916af2af54b4d3665364de37565976da0b140edbbe01b7efcce7b85f4964bcc80fb732164a6612aa70229e4599a68030b5418451a10acc3e07fb97fc772f0745adddb919fbbb88ccd905bd10b23aa4a4e849ebe66328fd44e3ce2e247f1c8203795055b1fb6b43c13e9d8b5ccb10fa2a65b382f699f55ccb62e548b15e0b9547ab35a2649a370dc2d74b3b26fc546f7189a885575b2b22b8377d4355d7654f71724b1cce70d4a0c2dfde7fa017904b6561768dc4c2577e42f3fc4005af58ff62c737ae7eaf6c3ed6c171f65f49909f05a6b8af340fac0c27dd4411df8aba4eab53cb7996a5ccafb7bf6c8a7db0c356c46c2d914a83c51df76b06bf1c88c040eea5a88545c0ec3ca5e851c45e198040662ed959b4bb558be22ee5e610f6c5673835629546c39943f4ed8a3db7c27766d890a7f6241ea8d2d7cad42dd173639dc372c6a2ef80686e5c3552265e422983b5583650980027067f4bcc717d87c2643696d2d9b847b204b2dc1146668dc6cb0e2b78fa25ee5797fe38380a239baa4900f0aad29b880854b9d4024967044afe481d3226a49784b3183de20f4288c17dedc8847b30e28382befbd1ffce7c45a7fabe5eb538552808bdee3ca3981e203afa50f51c93d10d814a531f423f038581be4eeef2e7bcb50961f80370f241fac410bee2cfc6985de145a8e75f9de37bf94b4561b42a408e34fa3ed47e1ada47c43a13c81d0254697f2ff1bc36680e4f8ca77b5436c9dfcd7f6741ac2f71c76a4e72483848ca812fb203b60177fcecc3e1aeba5a02f6b857f9c89c349ead5d83ebe012456402970896b8ec63839a019cc487cc5d8816b10bc3bf8278f0fcc8aa4798e6427134d47641c81efe314964bbdc36e5c350e9e7fb3de7ec9b29e19bd06289b46c68817fde92c055837a36314ffcddef08185dcc2165f191840247c42bd8769fdace42b66cd75258a6959123970ad8cd93f30ac9c2a8d02ff02b8bbe20ac694f24ba07282dc646915c07c6f20bb10d3c635be93b68a74d3796afa357660cdba3311f59db1043f8bfb9ca55765b81482) (ex := []) (ks := [11048, 11040, 10664, 10656, 10580, 10576, 10538, 10536, 8660, 8656, 8616, 8564, 8560, 8533, 8490, 4032, 4000, 3968, 3936, 3904, 3872, 3552, 3520, 3424]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_step (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 360 0) (N := 0x2b433cc7cd56dd009eaf0861c0407a99a09cc2f0fe7a47b7557c4da4e83fe57f2d1fc92f6f175c39965a16f9824e81648e6f4de3782a231139f0c4a4b5f4f2e52994352bae21d344038c0d1eae4284d5e927e9ac7e9f94af14a40493330ea4662442db97e9af28cc90b7908d2a9a3672d19fc012ac0159bf0d8437512d69345f40072694c00a81c64f849191c18207b6b5ddea943f470e12f4658ae5e858d6113c113007f90687dccb321dc68a0bf291c96d7bf59fbf9cea3545d8826ae7f33021e9ff01ede8fb8604cfe028ef26567fed0428a784cace98b9fcb30e3ad906596e51a09e2a0e6298145b4ad9abe14674ddced7a96ed2895475828c9ca7ef0f74309e7e0597a6f94201c992b42aa34aa9df01afda045cc6cec6ad7df2ddb8b78274c0a62cf1d2120c37a3402112b5af9911da2d03dad5bcebdf963b6c4d50f5611e6478eb0c155d4a9cc2f07f2ee004589a5aa42f0223daa5c43589c5d8dece0213f3bc024752be200c1875f41eeb4e11e962016d5b7dc3cc0446e244a321c2baa3aab70e234480c5cafb3a695acde5a497c8d7aa7ae929660b5be4841f0f79d0f0b0dc14e6d694263eace72d667812ded9b3913f53c23fba8fc423d821c636ce4598c6b26661ae295fcc123307a1b48bf8f590a3aa2dfcb0c1bfa589534515a9aa46ff3bb02d2c6e6ed18a9992f64a489523f1a5c48318e5d2c88390b1869f3d130e2cd1b722cd216f060564caac8d24b3f44d5b63f67b1fd5de10092fe37b446e81046fd009dedb42a6a36a3ed62e6e541e33024525f96f8caa13cd7d57f1a71cb10ec90e91c33bbc3766290e11ba7eea4e7b6cb0f09476bfa9ade43aae4fdb7899fdd117700b7d4c1c668ee15f67aa770ccb78995253ab0fffa1e8a9ca6e4307f8c44ee361d69405517de6a0ba092071a8b0aebcdfcf2bd45174d39abd7e2e6f37d098f357d3113beef973145debb3b37186b2c3722aeb0f43d57cf18c4d0d8397dd3a5df1cf259c2f547a35b675d53fc069fcd4f4dd839442b82c5cf24d4c1c5be0107da43ba0545d525f4d7f9d1447a59b70285d78e134c86e03f6abf4260ecd645a12e66e74b3901cd197ca8df75074ce0024bb0279a92f9237e6b995847348aa87c5d0040ede2050a6e54f754840fd31448a9b9738d20744b614035c8cedf30449dab1efd80b4dfbc258b58ea78bc09afd4bdb2a6155c267fe83ac026f1e8085a4be6d06620b0cf577c66367ef54b67763bc952abae7c4c1482ab6fd82b2132a023e17ee866ee8efa359935bf947aa1d08549064715447264597287cf42a23a17b2a8e334391371d4bf73b39e9ee63f28cb6457723367c06af8e970df4af7850635b49102da41f116e7d36342ad3b643a1b3d73fadb118b000508803c9da337b8bbd7032c2c3cea50466a40b355f864bd1dff0aabf7f5f760732905c3119593ac9c4c640e63124d6af6eae1dcc1a518984e34b8d586ee2e47da5d7c45f05e959a025e48f03446fe7fcf9cc94912a444a109e80c93a26275199ba87b49846900a4a959171e902f5c046de9e5892c5d0a3f60fde943ff948f438e6fba6b1eec6cb39f081094ec554db69c98f99e089709f32ad4595fe4630e3dbe75077862ae8a7e42bfc8af5b9b4a0f51b0a8177509aee51e5890948422d8d261909a6bed1e592d18899f653b83214e4911b01bfb25679a34fd0593ea09456842233646c26ba330f8158b3559536a5e65ffa7f1dc02ff43800a29876da2a37af48a72f66eac20a9a9e6c938c21c1b5f0c6d308f047484e01771468a24a348f9f49efe37f9300cdf5044113da23a778b502e8e9b433681771edffb2868ecce73f8563efceb179d252b1560a60af3678af2645cf54e5609fd57d228b319f13069a37fd75f5bcb710ea16df28ae6c3f56f047f836847a2bc7e45eb534c7324a42081f6e2d86c6dcff95b4ff4dc26f451e7e9e78e9dc8a9a6478f5598cedd002d87449ae23dfb8b013a2cf6e77b22214617041125b6a9e1d47b68c84262f2e9f3cb2bb3add781bdf7ac8e413f75a45889206d774b66a9156db848cd40c3ac8adc0d84395b0e220ebf23d2b0239bf0dfac8ef6255de0fa866946dc39665d44cb9ae9b926a2350ac30203231dafff7e186d48bfac1f8fe56b190bf2af77ed55ad85c78ed3949fd03ae8e1fed23e2788e5b902da79211f8281a88925b00e98ea201f6af317bfc92d0a8dd0544161738e67ba76e252982ab40d719dc23a6571a7ae93d8e626d3bf49c32bc2619e2c321bbf15f6d103abe92237387f6e6842a453342a1df689ff69786cdaec41c4be659d9ac6285f61fbdb0ac5d98ae225f6e8a864856653229b700d43) (ex := [11048, 11040, 10664, 10656, 10580, 10576, 10538, 10536, 8660, 8656, 8616, 8564, 8560, 8533, 8490, 4032, 4000, 3968, 3936, 3904, 3872, 3552, 3520, 3424]) (ks := [3412]) (by norm_num) (by norm_num) (by decide +kernel)
    (segN_last (Tb := Tb) (m := 14) (d := 6) (G0 := L14.getD 360 0) (N := 0x28884e60fc3a3e8e95f141e54b3b3c2e80ca20cb0fff84b9bab1335b72bc4b94d94d2d4f029c21a0edd7ed4789a63d6c2379da036c081d446a4cad984173c3d645690989df775eeb7c663c0850d8202b273bb88f1fd9381f4b4012c2d48d5a69b2e7cd81b4c3abcd25795d9f7b066a5fbc361612b4260e63c430829da2fe4db8b49bf1a679c3fba5742a2cee02d65e90295ad08fbe82856bbcd873ba461f7ef58816f8a4d2cc1ce55018d1b66b6357de999d79c4424ac6db83e384c43d7ba92b58a7f5a9c9073a0260a218977e31bf79dec69847e410f17c8352807fb4e8f642c9c16da40a89ea546fabcb77b0389b89e9ef1d9c481259f9a8cebe05eb8c0e78b46f4beb81383b55d501ec4f61fe4562c1e0035fd56d8d310b09b325fe8706074ae6f749d0d04398735ca9008e6fbf60b984e548ba55bf11b117ccc7db1a9793943183e5a0c33dea3f8a78f18418d07a068e9c451c7437d76ce881ac00cf93ddca1c262fb436f88a8d9d14ee4b3fb974448b8aac621df1dcdaa3395046bb2be157d55f4a7bcfec42ba517dba0b0b37493136f599ad32d6bb5037cbda0ccf42124c05c531296dbff3f0eb27ce6ad0d2d3bc529297d09167ad1aaabb1f39306f0c0ac06d742c02451537d337da04d75beaa194eb4a23302a77392f3264b53e8ad4c908a81b4566d4508d487f0cbc172b121c9a6e29c20acd69dc1ab018225d65c076ac341f2e860660adbdec16e160d810d821a18c08799bc933fea20092a72ce65776fe7d4ce588e5fab887720fa2bde56605df7dbf6a095b37e212f981d1feb28bc819b4f992a19cf627df034a151f9aa54d854247f407b5795db2d6b5b98496bae6838154656caf0844734c649a9dbb5e9fa1f5e33b5401f8b1d2d0f3815c79899059f93b6713d2691e380c0018ce273cd49c8ebc10d18739abdff6c8688e0b12a403e73cf5aa2a392d8db9c90fc9653545b30687695f2e551e44b6ab8be9134a635230df47e3122e9cf6a582b1212509529ff39f0315d5f9919462fcf3056051feadbcc342efd80ab4f537fbaa6199b361ebb660c5b0c6594e95e22e52f4174dd3f91c08ad6f6e0930780b349fd900b9227d767e875ca8aa9bab83be620daa776beb0701ebf02266d584ed8380e11d2f6332bbd906a8a4917131e96b7f37e0da392aeb13fee3129a5647c4b8280c23eababb6abacd651c72286584872f1b04c8ca87fc4097f42c7a8cf7262bb6639c7fec0b97335a4c4f66e6732784de9c5db751c0fc6285f61fbdb0ac5d98ae225f6e8a864856653229b701263) (ex := [11048, 11040, 10664, 10656, 10580, 10576, 10538, 10536, 8660, 8656, 8616, 8564, 8560, 8533, 8490, 4032, 4000, 3968, 3936, 3904, 3872, 3552, 3520, 3424, 3412]) (by norm_num) (by norm_num) (by decide +kernel)))))


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_checked : Cov 14 L14 ∧
    (∀ M ∈ L14, isTF 14 M = true) ∧
    (∀ M ∈ L14, 73 ≤ edgeSum 14 M → edgeSum 14 M ≤ 999 → NoCfg 14 6 M) :=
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
    ((tf14 120 13 (by decide +kernel)).trans
    ((tf14 133 1 (by decide +kernel)).trans
    ((tf14 134 5 (by decide +kernel)).trans
    ((tf14 139 15 (by decide +kernel)).trans
    ((tf14 154 15 (by decide +kernel)).trans
    ((tf14 169 15 (by decide +kernel)).trans
    ((tf14 184 15 (by decide +kernel)).trans
    ((tf14 199 15 (by decide +kernel)).trans
    ((tf14 214 15 (by decide +kernel)).trans
    ((tf14 229 15 (by decide +kernel)).trans
    ((tf14 244 6 (by decide +kernel)).trans
    ((tf14 250 1 (by decide +kernel)).trans
    ((tf14 251 15 (by decide +kernel)).trans
    ((tf14 266 15 (by decide +kernel)).trans
    ((tf14 281 15 (by decide +kernel)).trans
    ((tf14 296 15 (by decide +kernel)).trans
    ((tf14 311 15 (by decide +kernel)).trans
    ((tf14 326 15 (by decide +kernel)).trans
    ((tf14 341 4 (by decide +kernel)).trans
    (chain_14_345.trans
    ((tf14 346 9 (by decide +kernel)).trans
    (chain_14_355.trans
    ((tf14 356 2 (by decide +kernel)).trans
    ((tf14 358 1 (by decide +kernel)).trans
    (chain_14_359.trans
    (chain_14_360.trans
    ((tf14 361 2 (by decide +kernel)).trans
    ((tf14 363 1 (by decide +kernel)).trans
    ((tf14 364 2 (by decide +kernel)).trans
    ((tf14 366 2 (by decide +kernel)).trans
    ((tf14 368 1 (by decide +kernel)).trans
    (tf14 369 1 (by decide +kernel))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)⟩

end OpenTarget

open OpenTarget in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H4_R1_H3_R1.H3 := by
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
